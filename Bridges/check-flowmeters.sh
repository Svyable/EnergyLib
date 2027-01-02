#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the repository root, after `lake build EnergyLib.Foundations.Transmission`:
#   lake env bash Bridges/check-flowmeters.sh /path/to/WaveLib [controls|fresh-replay]
# Without a second argument both parts run.
set -euo pipefail
wave=$(realpath "$1")
part=${2:-all}
case $part in all|controls|fresh-replay) ;; *) echo "unknown part: $part"; exit 2;; esac
donor_rev=76dd6d9e6018e595215b8728fc25c76d7235b002
donor=WaveLib/Recovery/WeightedSum
bridge=Bridges/FlowMeters.lean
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
echo "ENERGYLIB=$(git rev-parse HEAD) BRIDGE=$(git hash-object "$bridge")"
echo "WAVELIB=$donor_rev DONOR=$(git -C "$wave" hash-object "$donor.lean")"
compile "$out/src" "$donor"
compile Bridges FlowMeters
echo 'The bridge compiles against the unchanged donor'

if [ "$part" != fresh-replay ]; then
  before=$(sha256sum "$bridge")
  rename() {
    sed -E "s/\b$1\b/${1}_withdrawn/g" "$wave/$donor.lean" > "$out/src/$donor.lean"
    test "$(grep -c "^theorem ${1}_withdrawn" "$out/src/$donor.lean")" = 1
    compile "$out/src" "$donor"
  }
  echo '== without exists_few_readings'
  rename exists_few_readings
  code=0; lean -R Bridges "${strict[@]}" "$bridge" > "$out/without.log" 2>&1 || code=$?
  cat "$out/without.log"
  test "$code" = 1
  grep -Eq "Unknown (identifier|constant) .*exists_few_readings" "$out/without.log"
  echo '== without an unrelated theorem, convexity_needed'
  rename convexity_needed
  compile Bridges FlowMeters
  echo '== donor restored'
  cp "$wave/$donor.lean" "$out/src/$donor.lean"
  compile "$out/src" "$donor"
  compile Bridges FlowMeters
  test "$(sha256sum "$bridge")" = "$before"

  # Each edit makes a false statement or drops a hypothesis the proof uses; the proof has to break.
  try() {
    sed "$1" "$bridge" > "$out/Edited.lean"
    if cmp -s "$bridge" "$out/Edited.lean"; then echo "edit matched nothing: $1"; exit 1; fi
    code=0; lean -R "$out" -DautoImplicit=false "$out/Edited.lean" > "$out/edited.log" 2>&1 || code=$?
    if [ "$code" != 1 ]; then echo "exit $code: $1"; exit 1; fi
    echo "== $1"; grep -m2 error "$out/edited.log"
  }
  try '/^theorem card_lt_of_linearIndependent/,/:= by/s/(hm : ∀ i, m i (fun _ => 1) = 0) //'
  try '/^theorem card_lt_of_linearIndependent/,/:= by/s/ (h : LinearIndependent ℝ m)//'
  try '/^theorem exists_few_meters/,/:= by/s/^    (hm : ∀ i, m i (fun _ => 1) = 0) /    /'
  try '/^theorem exists_few_meters/,/:= by/s/^    (hK : Convex ℝ K) /    /'
  try '/^theorem exists_few_meters/,/:= by/s/< Fintype.card V ∧/< Fintype.card V - 1 ∧/'
  try '/^theorem exists_few_line_and_bus_meters/,/:= by/s/< Fintype.card V ∧/< Fintype.card V - 1 ∧/'
  try '/^theorem no_bound_without_meter/,/:= by/s/ (hβ : β ≠ 0)//'
  try '/^theorem no_bound_without_meter/,/:= by/s/(hD : .*) :$/(_ : D = D) :/'

  python3 - "$out" <<'PY'
import pathlib, re, subprocess, sys
folder = pathlib.Path(sys.argv[1])
src = pathlib.Path("Bridges/FlowMeters.lean").read_text()
assert not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b", src)
names = re.findall(r"^(?:@\[simp\] )?(?:theorem|def) ([\w.]+)", src, re.M)
assert len(names) == len(set(names)) == 9, (len(names), names)
names = ["EnergyLib.FlowMeters." + n for n in names] + ["WaveLib.Recovery.exists_few_readings"]
audit = folder / "MeterAudit.lean"
audit.write_text("import FlowMeters\n" + "".join(f"#print axioms {n}\n" for n in names))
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
  leanchecker --verbose --fresh FlowMeters > "$out/fresh.log" 2>&1 || { tail -40 "$out/fresh.log"; exit 1; }
  tail -3 "$out/fresh.log"
fi
