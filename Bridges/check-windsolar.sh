#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the repository root, after `lake build EnergyLib.Reliability.Dependence.Adequacy`:
#   lake env bash Bridges/check-windsolar.sh /path/to/matheconlib
# Compiles the client against unchanged MathEconLib, withdraws the two donor
# theorems it uses, restores them, and rejects falsified statements.
set -euo pipefail
mel=$(realpath "$1")
rev=830ae6b911fd687c33b2ab08622a62d09da98cd5
test "$(git -C "$mel" rev-parse HEAD)" = "$rev"
git -C "$mel" diff --exit-code HEAD -- MathEconLib
cmp lean-toolchain "$mel/lean-toolchain"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/lib" "$out/src"
cp -r "$mel/MathEconLib" "$out/src/"
export LEAN_PATH="$out/lib:$LEAN_PATH"
donor() {
  mkdir -p "$out/lib/$(dirname "$1")"
  lean -R "$out/src" -DautoImplicit=false -DmaxSynthPendingDepth=3 -o "$out/lib/$1.olean" "$out/src/$1.lean"
}
client() { lean -R Bridges -DautoImplicit=false -DwarningAsError=true -o "$out/lib/WindSolar.olean" Bridges/WindSolar.lean; }
echo "ENERGYLIB=$(git rev-parse HEAD) BRIDGE=$(git hash-object Bridges/WindSolar.lean) MATHECONLIB=$rev"
dist=MathEconLib/Probability/FinDist
for f in $dist/Basic $dist/ConditionalOn MathEconLib/ForMathlib/WeightedSum $dist/Expect $dist/Map \
    $dist/TotalVariation $dist/Coupling; do donor "$f"; done
client
echo 'PASS client compiles against the unchanged donor'
withdraw() { # module, theorem, modules to rebuild
  echo "== without $2"
  sed -E "s/\b$2\b/${2}_withdrawn/g" "$mel/$1.lean" > "$out/src/$1.lean"
  test "$(grep -cE "^theorem ${2}_withdrawn" "$out/src/$1.lean")" = 1
  for f in $3; do donor "$f"; done
  if client > "$out/log" 2>&1; then echo "client does not need $2"; exit 1; fi
  grep -Eq "$2" "$out/log"
  cp "$mel/$1.lean" "$out/src/$1.lean"
  for f in $3; do donor "$f"; done
  client
  echo "PASS needed $2, and restoring it restores the client"
}
withdraw $dist/Coupling map_pmf_eq_probEvent "$dist/Coupling"
withdraw $dist/TotalVariation abs_expect_sub_le_tv "$dist/TotalVariation $dist/Coupling"
try() {
  sed "$1" Bridges/WindSolar.lean > "$out/Edited.lean"
  if cmp -s Bridges/WindSolar.lean "$out/Edited.lean"; then echo "edit matched nothing: $1"; exit 1; fi
  if lean -R "$out" -DautoImplicit=false "$out/Edited.lean" > "$out/log" 2>&1; then
    echo "false statement accepted: $1"; exit 1; fi
  grep -q error "$out/log"
  echo "rejected: $1"
}
try 's|≤ ε ^ 2 / 2) :|≤ ε ^ 2) :|'
try 's|(hJ : Couples μ ν J) {ε|(hJ : J.map Prod.fst = μ) {ε|'
python3 - "$out" <<'PY'
import pathlib, re, sys
names = re.findall(r'^(?:theorem|def) (\w+)', pathlib.Path('Bridges/WindSolar.lean').read_text(), re.M)
pathlib.Path(sys.argv[1], 'Audit.lean').write_text('import WindSolar\n' +
    ''.join(f'#print axioms WindSolar.{n}\n' for n in names))
PY
lean "$out/Audit.lean" | tee "$out/audit.log"
python3 - "$out" <<'PY'
import pathlib, re, sys
log = pathlib.Path(sys.argv[1], 'audit.log').read_text()
hits = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log)
wanted = pathlib.Path(sys.argv[1], 'Audit.lean').read_text().count('#print axioms')
assert len(hits) + log.count('does not depend on any axioms') == wanted
for h in hits:
    assert {a.strip() for a in h.split(',')} <= {'propext', 'Classical.choice', 'Quot.sound'}, h
print('PASS', wanted, 'client declarations, standard axioms only')
PY
leanchecker WindSolar
echo 'PASS client replayed by the kernel'
