#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# Run from EnergyLib root: lake env bash Bridges/check-drought-bellman.sh /path/to/exact/mel
set -euo pipefail
mel=$(realpath "$1")
rev=e977393ebf6032f60a334d9379b3d100f4216635
donor=MathEconLibExamples/DynamicProgramming/StressRunReserve.lean
donorBlob=d6fc6f8368aeac8436edce654d9c1989aa1d03c2
bridge=Bridges/DroughtBellman.lean
test "$(git -C "$mel" rev-parse HEAD)" = "$rev"
git -C "$mel" diff --exit-code HEAD -- MathEconLib "$donor"
cmp lean-toolchain "$mel/lean-toolchain"
test "$(git hash-object "$mel/$donor")" = "$donorBlob"
test "$(git hash-object "$mel/MathEconLib/ForMathlib/Order/Refinement.lean")" = "5889f987124897345bf5cd5894fc238cc9858830"
test "$(git hash-object "$mel/MathEconLib/Preferences/Basic.lean")" = "707d2e156ce40456a20f751bce1b1744f2f53e95"
test "$(git hash-object "$mel/MathEconLib/Preferences/Complete.lean")" = "636f563f1338ccd34eb8ceab268f001e07698403"
test "$(git hash-object "$mel/MathEconLib/Preferences/Refinement.lean")" = "821cbec44cff863f85998c6963177a45ad95a319"
test "$(git hash-object "$mel/MathEconLib/Preferences/Representation/Basic.lean")" = "62839bb32e8ddf4bca6f33117afc2c5c463d6502"
test "$(git hash-object "$mel/MathEconLib/Preferences/Representation/Finite.lean")" = "5e7eddd5ce2ac824dbadc1ba9578e40614a25632"
test "$(git hash-object "$mel/MathEconLib/Choice/Maximizers.lean")" = "c2dafd4fda8dbae11bd953521929cac755ab84da"
test "$(git hash-object "$mel/MathEconLib/DynamicProgramming/Bellman.lean")" = "1cdce112f041ed82128f010de107f6ee07f84c69"
python3 - "$mel" <<'PY'
import json, pathlib, sys
def pins(path):
    return {p['name']: p['rev'] for p in json.loads(pathlib.Path(path).read_text())['packages']}
assert pins('lake-manifest.json') == pins(pathlib.Path(sys.argv[1])/'lake-manifest.json')
PY
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/src" "$out/lib"
# Copy only the exact source into a disposable tree, never the repository.
mkdir -p "$out/src/$(dirname MathEconLib/ForMathlib/Order/Refinement.lean)"
cp "$mel/MathEconLib/ForMathlib/Order/Refinement.lean" "$out/src/MathEconLib/ForMathlib/Order/Refinement.lean"
mkdir -p "$out/src/$(dirname MathEconLib/Preferences/Basic.lean)"
cp "$mel/MathEconLib/Preferences/Basic.lean" "$out/src/MathEconLib/Preferences/Basic.lean"
mkdir -p "$out/src/$(dirname MathEconLib/Preferences/Complete.lean)"
cp "$mel/MathEconLib/Preferences/Complete.lean" "$out/src/MathEconLib/Preferences/Complete.lean"
mkdir -p "$out/src/$(dirname MathEconLib/Preferences/Refinement.lean)"
cp "$mel/MathEconLib/Preferences/Refinement.lean" "$out/src/MathEconLib/Preferences/Refinement.lean"
mkdir -p "$out/src/$(dirname MathEconLib/Preferences/Representation/Basic.lean)"
cp "$mel/MathEconLib/Preferences/Representation/Basic.lean" "$out/src/MathEconLib/Preferences/Representation/Basic.lean"
mkdir -p "$out/src/$(dirname MathEconLib/Preferences/Representation/Finite.lean)"
cp "$mel/MathEconLib/Preferences/Representation/Finite.lean" "$out/src/MathEconLib/Preferences/Representation/Finite.lean"
mkdir -p "$out/src/$(dirname MathEconLib/Choice/Maximizers.lean)"
cp "$mel/MathEconLib/Choice/Maximizers.lean" "$out/src/MathEconLib/Choice/Maximizers.lean"
mkdir -p "$out/src/$(dirname MathEconLib/DynamicProgramming/Bellman.lean)"
cp "$mel/MathEconLib/DynamicProgramming/Bellman.lean" "$out/src/MathEconLib/DynamicProgramming/Bellman.lean"
mkdir -p "$out/src/$(dirname MathEconLibExamples/DynamicProgramming/StressRunReserve.lean)"
cp "$mel/MathEconLibExamples/DynamicProgramming/StressRunReserve.lean" "$out/src/MathEconLibExamples/DynamicProgramming/StressRunReserve.lean"
export LEAN_PATH="$out/lib:$LEAN_PATH"
native=(-DautoImplicit=false -DmaxSynthPendingDepth=3)
strict=("${native[@]}" -DwarningAsError=true)
compile() {
  mkdir -p "$out/lib/$(dirname "$2")"
  lean -R "$1" "${native[@]}" -o "$out/lib/$2.olean" "$1/$2.lean"
}
for p in MathEconLib/ForMathlib/Order/Refinement MathEconLib/Preferences/Basic MathEconLib/Preferences/Complete MathEconLib/Preferences/Refinement MathEconLib/Preferences/Representation/Basic MathEconLib/Preferences/Representation/Finite MathEconLib/Choice/Maximizers MathEconLib/DynamicProgramming/Bellman; do
  compile "$out/src" "$p"
done
compile_donor() {
  mkdir -p "$out/lib/$(dirname "$donor")"
  lean -R "$out/src" "${strict[@]}" -o "$out/lib/${donor%.lean}.olean" "$out/src/$donor"
}
compile_bridge() {
  lean -R Bridges "${strict[@]}" -o "$out/lib/DroughtBellman.olean" "$bridge"
}
compile_donor
compile_bridge
before=$(git hash-object "$bridge")
for theorem in attained_peak_iff summary_only_minimax; do
  # Rename through the entire donor to preserve its internal uses while
  # actually withdrawing the one public declaration consumed by the bridge.
  sed -E "s/\b$theorem\b/${theorem}_withdrawn/g" "$mel/$donor" > "$out/src/$donor"
  test "$(grep -c "^theorem ${theorem}_withdrawn" "$out/src/$donor")" = 1
  compile_donor
  code=0
  lean -R Bridges "${strict[@]}" "$bridge" > "$out/without.log" 2>&1 || code=$?
  cat "$out/without.log"
  test "$code" = 1
  grep -Eq "Unknown (identifier|constant) .*$theorem" "$out/without.log"
  cp "$mel/$donor" "$out/src/$donor"
  test "$(git hash-object "$out/src/$donor")" = "$donorBlob"
  compile_donor
  compile_bridge
  test "$(git hash-object "$bridge")" = "$before"
done
python3 - "$out" <<'PY'
import pathlib, re, subprocess, sys
out=pathlib.Path(sys.argv[1])
src=pathlib.Path('Bridges/DroughtBellman.lean').read_text()
assert not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b",src)
names=['EnergyLib.Storage.DroughtBellman.'+n for n in re.findall(r'^theorem (\w+)',src,re.M)]
assert len(names)==len(set(names))==4
names += ['MathEconLibExamples.StressRunReserve.attained_peak_iff',
          'MathEconLibExamples.StressRunReserve.summary_only_minimax',
          'EnergyLib.Storage.DroughtRuns.maximum_iff',
          'EnergyLib.Storage.DroughtRuns.listed_trace_capacity_iff']
audit=out/'BridgeAudit.lean'
audit.write_text('import DroughtBellman\n' + ''.join('#print axioms '+n+'\n' for n in names))
log=subprocess.check_output(['lean','-DwarningAsError=true',str(audit)],text=True)
print(log)
rows=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)
assert len(rows)==len(names) and set(n for n,_ in rows)==set(names)
for name,aa in rows:
    assert set(filter(None,map(str.strip,aa.split(','))))<={'propext','Classical.choice','Quot.sound'},(name,aa)
print(len(names),'named standard-only audits')
PY
leanchecker --verbose --fresh DroughtBellman > "$out/fresh.log" 2>&1 || { tail -40 "$out/fresh.log"; exit 1; }
tail -3 "$out/fresh.log"
