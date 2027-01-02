#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From EnergyLib root after lake build EnergyLib.Storage.RampSurprise:
# lake env bash Bridges/check-smooth-reserve.sh /path/to/pinned/WaveLib
set -euo pipefail
wave=$(realpath "$1")
root=$PWD
donor_rev=c23af2242f9ad407b8c7c67e2b91689c511cf1d8
donor=WaveLib/Forecasting/SmoothHorizon
donor_blob=ea1fa8e6ddf5a7b20d05ac1e62b498ec613bb5a7
test "$(git -C "$wave" rev-parse HEAD)" = "$donor_rev"
test "$(git -C "$wave" hash-object "$donor.lean")" = "$donor_blob"
test "$(git -C "$wave" hash-object lakefile.toml)" = 5233d15dbc9643805cde86542ecf46607089641a
git -C "$wave" diff --exit-code HEAD -- WaveLib lean-toolchain lakefile.toml
cmp lean-toolchain "$wave/lean-toolchain"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/lib/WaveLib/Forecasting" "$out/src/WaveLib/Forecasting" "$out/lib/Bridges" "$out/lib/tests"
cp "$wave/$donor.lean" "$out/src/$donor.lean"
export LEAN_PATH="$out/lib:${LEAN_PATH:-}"
strict=(-DautoImplicit=false -DwarningAsError=true)
compile_donor() {
  lean -R "$out/src" -DwarningAsError=true -o "$out/lib/$donor.olean" "$out/src/$donor.lean"
}
compile_bridge() {
  lean -R "$root" "${strict[@]}" -o "$out/lib/Bridges/SmoothReserve.olean" Bridges/SmoothReserve.lean
}
compile_donor
lean "${strict[@]}" -o "$out/lib/tests/RampSurpriseAudit.olean" tests/RampSurpriseAudit.lean
compile_bridge

# Each selected donor is a load-bearing theorem, not merely a matching file.
for theorem in admissible_secant_bound admissible_future_bound admissible_pair_near; do
  echo "== without $theorem"
  sed -E "s/\b$theorem\b/${theorem}_withdrawn/g" "$wave/$donor.lean" > "$out/src/$donor.lean"
  test "$(grep -c "^theorem ${theorem}_withdrawn" "$out/src/$donor.lean")" = 1
  compile_donor
  code=0
  lean -R "$root" "${strict[@]}" Bridges/SmoothReserve.lean > "$out/without.log" 2>&1 || code=$?
  cat "$out/without.log"
  test "$code" = 1
  grep -Eq "Unknown (identifier|constant).*$theorem" "$out/without.log"
  cp "$wave/$donor.lean" "$out/src/$donor.lean"
  compile_donor
  compile_bridge
done

# Negative control: an unrelated donor example may be withdrawn without damage.
sed -E 's/\btwo_second_sensor\b/two_second_sensor_withdrawn/g' "$wave/$donor.lean" > "$out/src/$donor.lean"
test "$(grep -c '^theorem two_second_sensor_withdrawn' "$out/src/$donor.lean")" = 1
compile_donor
compile_bridge
cp "$wave/$donor.lean" "$out/src/$donor.lean"
test "$(git hash-object "$out/src/$donor.lean")" = "$donor_blob"
compile_donor
compile_bridge

python3 - "$out" <<'PY'
import pathlib, re, subprocess, sys
folder = pathlib.Path(sys.argv[1])
items = [
    ("EnergyLib.Storage.RampSurprise", "EnergyLib/Storage/RampSurprise.lean", 8),
    ("EnergyLib.Storage.RampSurprise.Tests", "tests/RampSurpriseAudit.lean", 4),
    ("EnergyLib.SmoothReserve", "Bridges/SmoothReserve.lean", 8),
]
names = []
for ns, path, count in items:
    src = pathlib.Path(path).read_text()
    assert not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b", src)
    declarations = re.findall(r"^(?:theorem|def|abbrev) ([\w.]+)", src, re.M)
    assert len(declarations) == count, (path, declarations)
    names += [f"{ns}.{n}" for n in declarations]
names += ["WaveLib.SmoothHorizon." + n for n in
          ("Admissible", "admissible_secant_bound", "admissible_future_bound", "admissible_pair_near")]
audit = folder / "Audit.lean"
audit.write_text("import Bridges.SmoothReserve\nimport tests.RampSurpriseAudit\n" +
                 "".join(f"#print axioms {n}\n" for n in names))
log = subprocess.check_output(["lean", "-DwarningAsError=true", str(audit)], text=True)
print(log)
rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
assert len(rows) == len(names) == 24 and {n for n, _ in rows} == set(names)
for n, a in rows:
    assert set(filter(None, map(str.strip, a.split(",")))) <= {"propext", "Classical.choice", "Quot.sound"}, (n, a)
print("24 named standard-only declarations")
PY

# Replay restored actual donor and actual EnergyLib source and regression.
for module in EnergyLib.Storage.RampSurprise tests.RampSurpriseAudit Bridges.SmoothReserve; do
  leanchecker --verbose --fresh "$module" > "$out/fresh.log" 2>&1 || {
    tail -40 "$out/fresh.log"; exit 1;
  }
  tail -3 "$out/fresh.log"
done
git diff --exit-code HEAD -- EnergyLib/Storage/RampSurprise.lean tests/RampSurpriseAudit.lean Bridges/SmoothReserve.lean
git -C "$wave" diff --exit-code HEAD -- WaveLib
