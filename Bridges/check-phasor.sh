#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the repository root, after `lake build EnergyLib.Foundations.Transmission`:
#   lake env bash Bridges/check-phasor.sh /path/to/WaveLib [controls|fresh-replay]
# Without a second argument both parts run.
set -euo pipefail
wave=$(realpath "$1")
part=${2:-all}
case $part in all|controls|fresh-replay) ;; *) echo "unknown part: $part"; exit 2;; esac
donor_rev=5f2eadcaa382ab8aa1cb0ca9bf1a33bdf39ec54c
donor=WaveLib/Sampling/Unwrap
test "$(git -C "$wave" rev-parse HEAD)" = "$donor_rev"
git -C "$wave" diff --exit-code HEAD -- WaveLib
cmp lean-toolchain "$wave/lean-toolchain"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/lib" "$out/src"
cp -r "$wave/WaveLib" "$out/src/"
export LEAN_PATH="$out/lib:$LEAN_PATH"
strict=(-DautoImplicit=false -DwarningAsError=true)
compile() { # source root, module path
  mkdir -p "$out/lib/$(dirname "$2")"
  lean -R "$1" "${strict[@]}" -o "$out/lib/$2.olean" "$1/$2.lean"
}
echo "ENERGYLIB=$(git rev-parse HEAD) BRIDGE=$(git hash-object Bridges/PhasorAngle.lean)"
echo "WAVELIB=$donor_rev DONOR=$(git -C "$wave" hash-object "$donor.lean")"
for module in WaveLib/Seed/Sampling WaveLib/Sampling/Slew "$donor"; do compile "$out/src" "$module"; done
compile Bridges PhasorAngle
echo 'The bridge compiles against the unchanged donor'

if [ "$part" != fresh-replay ]; then
  bridge=$(sha256sum Bridges/PhasorAngle.lean)
  rename() {
    sed -E "s/\b$1\b/${1}_withdrawn/g" "$wave/$donor.lean" > "$out/src/$donor.lean"
    test "$(grep -c "^theorem ${1}_withdrawn" "$out/src/$donor.lean")" = 1
    compile "$out/src" "$donor"
  }
  for name in abs_unwrap_sub_le min_le_error exists_bounded_error_iff; do
    echo "== without $name"
    rename "$name"
    code=0; lean -R Bridges "${strict[@]}" Bridges/PhasorAngle.lean > "$out/without.log" 2>&1 || code=$?
    cat "$out/without.log"
    test "$code" = 1
    grep -Eq "Unknown (identifier|constant) .*$name" "$out/without.log"
  done
  echo '== without an unrelated theorem, recoversWithin_zero_of_slew_zero'
  rename recoversWithin_zero_of_slew_zero
  compile Bridges PhasorAngle
  echo '== donor restored'
  cp "$wave/$donor.lean" "$out/src/$donor.lean"
  compile "$out/src" "$donor"
  compile Bridges PhasorAngle
  test "$(sha256sum Bridges/PhasorAngle.lean)" = "$bridge"

  # Each edit makes a false statement or drops a hypothesis the proof uses; the proof has to break.
  try() {
    sed "$1" Bridges/PhasorAngle.lean > "$out/Edited.lean"
    if cmp -s Bridges/PhasorAngle.lean "$out/Edited.lean"; then echo "edit matched nothing: $1"; exit 1; fi
    code=0; lean -R "$out" -DautoImplicit=false "$out/Edited.lean" > "$out/edited.log" 2>&1 || code=$?
    if [ "$code" != 1 ]; then echo "exit $code: $1"; exit 1; fi
    echo "== $1"; grep -m2 error "$out/edited.log"
  }
  try 's/TracksFlowWithin b S ε n D C) ↔ 2 \* S + 4 \* ε < 2 \* π :=/TracksFlowWithin b S ε n D C) ↔ 2 * S + 4 * ε ≤ 2 * π :=/'
  try 's/^      4 \* S + 8 \* ε < 2 \* π := by/      2 * S + 4 * ε < 2 * π := by/'
  try '/^theorem exists_bounded_flowError_iff/s/ (hS : 0 < S)//'
  try '/^theorem exists_bounded_flowError_iff/s/ (hb : b ≠ 0)//'
  try '/^theorem exists_bounded_flowError_of_difference_iff/s/ (hb : b ≠ 0)//'
  try '/^theorem isLeast_flowError/s/ (h : 2 \* S + 4 \* ε < 2 \* π)//'

  python3 - "$out" <<'PY'
import pathlib, re, subprocess, sys
folder = pathlib.Path(sys.argv[1])
src = pathlib.Path("Bridges/PhasorAngle.lean").read_text()
assert not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b", src)
names = re.findall(r"^(?:theorem|def|abbrev|local instance) ([\w.]+)", src, re.M)
assert len(names) == len(set(names)) == 16, (len(names), names)
names = ["EnergyLib.PhasorAngle." + n for n in names]
names += ["WaveLib.Sampling." + n for n in ("abs_unwrap_sub_le", "min_le_error", "exists_bounded_error_iff")]
audit = folder / "PhasorAudit.lean"
audit.write_text("import PhasorAngle\n" + "".join(f"#print axioms {n}\n" for n in names))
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
  leanchecker --verbose --fresh PhasorAngle > "$out/fresh.log" 2>&1 || { tail -40 "$out/fresh.log"; exit 1; }
  tail -3 "$out/fresh.log"
fi
