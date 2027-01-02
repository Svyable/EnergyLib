#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the root of a mathfinlib checkout in which the module `donor` below is built:
#   lake env bash /path/to/EnergyLib/Bridges/check-classes.sh /path/to/EnergyLib [controls|fresh-replay]
# Without a second argument both parts run.
set -euo pipefail
energy=$(realpath "$1")
part=${2:-all}
case $part in all|controls|fresh-replay) ;; *) echo "unknown part: $part"; exit 2;; esac
donor_rev=387a5eed5f72efff8391a23e355cafa119f0833a
donor=MathFinLib/Probability/Laws/AveragedLoss
bridge=$energy/Bridges/OutageClasses.lean
test "$(git rev-parse HEAD)" = "$donor_rev"
git diff --exit-code HEAD -- MathFinLib lake-manifest.json lean-toolchain
cmp lean-toolchain "$energy/lean-toolchain"
python3 -I - lake-manifest.json "$energy/lakefile.toml" <<'PY'
import json, sys, tomllib
a = next(p["rev"] for p in json.load(open(sys.argv[1]))["packages"] if p["name"] == "mathlib")
b = next(p["rev"] for p in tomllib.load(open(sys.argv[2], "rb"))["require"] if p["name"] == "mathlib")
assert a == b, (a, b)
print("MATHLIB=" + a)
PY
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/lib" "$out/src/$(dirname $donor)"
cp -r .lake/build/lib/lean/MathFinLib "$out/lib/"
export LEAN_PATH="$out/lib:$LEAN_PATH"
strict=(-DautoImplicit=false -DwarningAsError=true)
compile() { # source root, module path, further options
  mkdir -p "$out/lib/$(dirname "$2")"
  lean -R "$1" -DautoImplicit=false "${@:3}" -o "$out/lib/$2.olean" "$1/$2.lean"
}
bridge() { compile "$energy/Bridges" OutageClasses -DwarningAsError=true; }
echo "ENERGYLIB=$(git -C "$energy" rev-parse HEAD) BRIDGE=$(git hash-object "$bridge")"
echo "MATHFINLIB=$donor_rev DONOR=$(git hash-object $donor.lean)"
compile "$energy" EnergyLib/Foundations/Reliability -DwarningAsError=true
bridge
echo 'The bridge compiles against the unchanged donor'

if [ "$part" != fresh-replay ]; then
  before=$(sha256sum "$bridge")
  rename() { # donor declaration to withdraw
    sed -E "s/\b$1\b/${1}_withdrawn/g" $donor.lean > "$out/src/$donor.lean"
    test "$(grep -Ec "^(theorem|lemma) ${1}_withdrawn" "$out/src/$donor.lean")" = 1
    compile "$out/src" $donor > /dev/null
  }
  for name in lossMean_le_gradeMean gradeMean_mem_Icc lossMean_insert; do
    echo "== without $name"
    rename $name
    code=0; lean -R "$energy/Bridges" "${strict[@]}" "$bridge" > "$out/without.log" 2>&1 || code=$?
    grep -m3 error "$out/without.log" || true
    test "$code" = 1
    grep -Eq "Unknown (identifier|constant) .*$name" "$out/without.log"
  done
  echo '== without an unrelated theorem, lossMean_pair_le_average_iff'
  rename lossMean_pair_le_average_iff
  bridge
  echo '== donor restored'
  cp $donor.lean "$out/src/$donor.lean"
  compile "$out/src" $donor > /dev/null
  bridge
  test "$(sha256sum "$bridge")" = "$before"

  # Each edit makes a false statement or drops a hypothesis the proof uses; the proof has to break.
  try() {
    sed "$1" "$bridge" > "$out/Edited.lean"
    if cmp -s "$bridge" "$out/Edited.lean"; then echo "edit matched nothing: $1"; exit 1; fi
    code=0; lean -R "$out" -DautoImplicit=false "$out/Edited.lean" > "$out/edited.log" 2>&1 || code=$?
    if [ "$code" != 1 ]; then echo "exit $code: $1"; exit 1; fi
    echo "== $1"; grep -m2 error "$out/edited.log"
  }
  try '/^theorem meanUnserved_le_classAverage/,/:= by/s/ (hcap : ∀ i, 0 ≤ cap i)//'
  try '/^theorem meanUnserved_le_classAverage/,/:= by/s/(hcls : ∀ i j, cls i = cls j → cap i = cap j) //'
  try '/^theorem meanUnserved_le_classAverage/,/:= by/s/demand rate ≤ meanUnserved/demand rate ≥ meanUnserved/'
  try '/^theorem scenarioEUE_le_classAverage/,/:=$/s/(hw : ∀ k, 0 ≤ weight k) //'
  try '/^theorem three_units/,/:= by/s/1427/1426/'
  try '/^theorem three_units/,/:= by/s/4781/5465/'
  try '/^theorem unequal_capacity_not_safe/,/:= by/s/= 2 := by/= 3 := by/'
  try '/^theorem shortage_chance_not_safe/,/:= by/s/16 \/ 25/17 \/ 25/'

  python3 -I - "$out" "$bridge" <<'PY'
import pathlib, re, subprocess, sys
folder = pathlib.Path(sys.argv[1])
src = pathlib.Path(sys.argv[2]).read_text()
assert not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b", src)
names = re.findall(r"^(?:theorem|def) ([\w.]+)", src, re.M)
assert len(names) == len(set(names)) == 15, (len(names), names)
names = ["EnergyLib.OutageClasses." + n for n in names]
names += ["MathFinLib." + n for n in ("lossMean_le_gradeMean", "gradeMean_mem_Icc", "lossMean_insert")]
audit = folder / "ClassesAudit.lean"
audit.write_text("import OutageClasses\n" + "".join(f"#print axioms {n}\n" for n in names))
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
  leanchecker --verbose --fresh OutageClasses > "$out/fresh.log" 2>&1 || { tail -40 "$out/fresh.log"; exit 1; }
  tail -3 "$out/fresh.log"
fi
