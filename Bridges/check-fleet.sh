#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the repository root, after `lake build EnergyLib.Foundations.Reliability`:
#   lake env bash Bridges/check-fleet.sh /path/to/CancerLib [controls|fresh-replay]
# Without a second argument both parts run.
set -euo pipefail
cancer=$(realpath "$1")
part=${2:-all}
case $part in all|controls|fresh-replay) ;; *) echo "unknown part: $part"; exit 2;; esac
donor_rev=4455f05a91b1949d81fe1949bc9fd32f9a62e621
trials=CancerLib/Trials
test "$(git -C "$cancer" rev-parse HEAD)" = "$donor_rev"
git -C "$cancer" diff --exit-code HEAD -- mathlib/CancerLib
cmp lean-toolchain "$cancer/mathlib/lean-toolchain"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/lib" "$out/src"
cp -r "$cancer/mathlib/CancerLib" "$out/src/"
export LEAN_PATH="$out/lib:$LEAN_PATH"
strict=(-DautoImplicit=false -DwarningAsError=true)
compile() { # source root, module path
  mkdir -p "$out/lib/$(dirname "$2")"
  lean -R "$1" "${strict[@]}" -o "$out/lib/$2.olean" "$1/$2.lean"
}
echo "ENERGYLIB=$(git rev-parse HEAD) BRIDGE=$(git hash-object Bridges/FleetOutage.lean)"
echo "CANCERLIB=$donor_rev DONORS=$(git -C "$cancer" hash-object mathlib/$trials/*.lean | tr '\n' ' ')"
for module in UnequalChances TwoStageWorstCase TwoStageDesigns; do compile "$out/src" "$trials/$module"; done
compile Bridges FleetOutage
echo 'The bridge compiles against the unchanged donor'

if [ "$part" != fresh-replay ]; then
  bridge=$(sha256sum Bridges/FleetOutage.lean)
  # The donor theorem gets another name, in its own file and where later donor files use it.
  rename() { # module that states it, name
    for module in UnequalChances TwoStageWorstCase TwoStageDesigns; do
      sed -E "s/\b$2\b/${2}_withdrawn/g" "$cancer/mathlib/$trials/$module.lean" > "$out/src/$trials/$module.lean"
    done
    test "$(grep -c "^theorem ${2}_withdrawn" "$out/src/$trials/$1.lean")" = 1
    for module in UnequalChances TwoStageWorstCase TwoStageDesigns; do compile "$out/src" "$trials/$module"; done
  }
  while read -r module name; do
    echo "== without $name"
    rename "$module" "$name"
    code=0; lean -R Bridges "${strict[@]}" Bridges/FleetOutage.lean > "$out/without.log" 2>&1 || code=$?
    cat "$out/without.log"
    test "$code" = 1
    grep -Eq "Unknown (identifier|constant) .*$name" "$out/without.log"
  done <<'NAMES'
TwoStageDesigns meanScore_le_equal
TwoStageWorstCase measureReal_successes
NAMES
  echo '== without an unrelated theorem, randomOrder_le'
  rename TwoStageDesigns randomOrder_le
  compile Bridges FleetOutage
  echo '== donor restored'
  for module in UnequalChances TwoStageWorstCase TwoStageDesigns; do
    cp "$cancer/mathlib/$trials/$module.lean" "$out/src/$trials/$module.lean"
    compile "$out/src" "$trials/$module"
  done
  compile Bridges FleetOutage
  test "$(sha256sum Bridges/FleetOutage.lean)" = "$bridge"

  # Each edit makes a false statement or drops a hypothesis the proof uses; the proof has to break.
  try() {
    sed "$1" Bridges/FleetOutage.lean > "$out/Edited.lean"
    if cmp -s Bridges/FleetOutage.lean "$out/Edited.lean"; then echo "edit matched nothing: $1"; exit 1; fi
    code=0; lean -R "$out" -DautoImplicit=false "$out/Edited.lean" > "$out/edited.log" 2>&1 || code=$?
    if [ "$code" != 1 ]; then echo "exit $code: $1"; exit 1; fi
    echo "== $1"; grep -m2 error "$out/edited.log"
  }
  try '/^theorem measureReal_shortage/,/:= by/s/ (hA : ∀ i, MeasurableSet (A i))//'
  try '/^theorem lossOfLoad_le_equal/,/:= by/s/^    (hp : ∀ i, p i ∈ Set.Icc 0 1) /    /'
  try '/^private theorem check_2000/,/:= by/s/400 100 2000/400 100 2200/g'
  try '/^theorem lossOfLoad_lt_2000/,/:= by/s/< 3 \/ 2000/< 3 \/ 2100/'
  try '/^theorem lossOfLoad_le_2200/,/:= by/s/≤ 43 \/ 5000/≤ 42 \/ 5000/'
  try '/^theorem lossOfLoad_hiddenRates/,/:= by/s/17 \/ 2000 </18 \/ 2000 </'
  try '/^theorem exists_hidden_risk_2200/,/:= by/s/9 \/ 1250/8 \/ 1250/'

  python3 -I - "$out" <<'PY'
import pathlib, re, subprocess, sys
folder = pathlib.Path(sys.argv[1])
src = pathlib.Path("Bridges/FleetOutage.lean").read_text()
assert not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b", src)
names = re.findall(r"^(?:noncomputable )?(?:theorem|def) ([\w.]+)", src, re.M)
assert len(names) == len(set(names)) == 18, (len(names), names)
names = ["EnergyLib.FleetOutage." + n for n in names]
names += ["CancerLib.Trials." + n for n in ("exists_equal_inside", "meanScore_le_of_worstTwo", "meanScore_le_equal", "measureReal_successes")]
audit = folder / "FleetAudit.lean"
audit.write_text("import FleetOutage\n" + "".join(f"#print axioms {n}\n" for n in names))
log = subprocess.check_output(["lean", "-DwarningAsError=true", str(audit)], text=True)
print(log)
rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
assert {n for n, _ in rows} == set(names)
for n, a in rows:
    assert set(filter(None, map(str.strip, a.split(",")))) <= {"propext", "Classical.choice", "Quot.sound"}, (n, a)
print("Checked", len(names), "declarations")
PY
fi

if [ "$part" != controls ]; then
  echo 'Replaying the bridge and all its imports from scratch'
  leanchecker --verbose --fresh FleetOutage > "$out/fresh.log" 2>&1 || { tail -40 "$out/fresh.log"; exit 1; }
  tail -3 "$out/fresh.log"
fi
