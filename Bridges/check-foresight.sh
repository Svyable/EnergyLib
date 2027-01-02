#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the repository root, after `lake build EnergyLib.Dispatch.Foresight.Devices`:
#   lake env bash Bridges/check-foresight.sh /path/to/matheconlib
# Compiles the forecast-purchase client against both unchanged libraries.
set -euo pipefail
mel=$(realpath "$1")
rev=fa587ebd8f788ecc3abae535c23f346dd442a405
test "$(git -C "$mel" rev-parse HEAD)" = "$rev"
git -C "$mel" diff --exit-code HEAD -- MathEconLib
cmp lean-toolchain "$mel/lean-toolchain"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
echo "ENERGYLIB=$(git rev-parse HEAD) BRIDGE=$(git hash-object Bridges/ForecastValue.lean) MATHECONLIB=$rev"
for f in ForMathlib/Order/Refinement Preferences/Basic Preferences/Complete Preferences/Refinement \
    Preferences/Representation/Basic Preferences/Representation/Finite Choice/Maximizers \
    DynamicProgramming/Bellman; do
  mkdir -p "$out/MathEconLib/$(dirname "$f")"
  lean -R "$mel" -DautoImplicit=false -DmaxSynthPendingDepth=3 \
    -o "$out/MathEconLib/$f.olean" "$mel/MathEconLib/$f.lean"
done
strict=(-DautoImplicit=false -DwarningAsError=true)
lean -R Bridges "${strict[@]}" -o "$out/ForecastValue.olean" Bridges/ForecastValue.lean
python3 - "$out" <<'PY'
import pathlib, re, sys
names = re.findall(r'^(?:theorem|def) (\w+)', pathlib.Path('Bridges/ForecastValue.lean').read_text(), re.M)
pathlib.Path(sys.argv[1], 'Audit.lean').write_text('import ForecastValue\n' +
    ''.join(f'#print axioms ForecastValue.{n}\n' for n in names))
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
# Each edit states something false. The proof has to fail.
try() {
  sed "$1" Bridges/ForecastValue.lean > "$out/Edited.lean"
  if cmp -s Bridges/ForecastValue.lean "$out/Edited.lean"; then echo "edit matched nothing: $1"; exit 1; fi
  if lean -R "$out" -DautoImplicit=false "$out/Edited.lean" > "$out/edited.log" 2>&1; then
    echo "false statement accepted: $1"; exit 1; fi
  grep -q 'error' "$out/edited.log"
  echo "rejected: $1"
}
try 's|penalty \* ((p + q) / 2) - cost|penalty * (p + q) - cost|'
try 's|(h : build \* (1 - β) ≤ margin|(h : 0 ≤ margin|'
leanchecker ForecastValue
echo 'PASS client replayed by the kernel'
