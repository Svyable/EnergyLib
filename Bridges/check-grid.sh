#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the repository root, after building EnergyLib.Foundations.Transmission:
# lake env bash Bridges/check-grid.sh /path/to/matheconlib
set -euo pipefail
mel=$(realpath "$1")
test "$(git -C "$mel" rev-parse HEAD)" = be6aed147eeeaeef264c4805275f0115e3586110
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
for path in MathEconLib/ForMathlib/LinearAlgebra/Farkas MathEconLib/Optimization/FiniteLP MathEconLibExamples/Choice/AidEntry MathEconLibExamples/Energy/GridCuts; do
  mkdir -p "$out/$(dirname "$path")"
  git -C "$mel" diff --exit-code HEAD -- "$path.lean"
  echo "$path $(git -C "$mel" hash-object "$path.lean")"
  lean -R "$mel" -DautoImplicit=false -DwarningAsError=true -o "$out/$path.olean" "$mel/$path.lean"
done
if [[ -f Bridges/LineValue.lean ]]; then
  echo "LINE_BLOB=$(git hash-object Bridges/LineValue.lean)"
  if grep -En '\b(sorry|admit|native_decide|unsafe|implemented_by)\b|^[[:space:]]*(axiom|constant)\b' Bridges/LineValue.lean; then exit 1; fi
fi
echo "HEAD=$(git rev-parse HEAD) BLOB=$(git hash-object Bridges/GridReserve.lean)"
if grep -En '\b(sorry|admit|native_decide|unsafe|implemented_by)\b|^[[:space:]]*(axiom|constant)\b' Bridges/GridReserve.lean; then exit 1; fi
lean -R Bridges -DautoImplicit=false -DwarningAsError=true -o "$out/GridReserve.olean" Bridges/GridReserve.lean
if [[ -f Bridges/LineValue.lean ]]; then
  lean -R Bridges -DautoImplicit=false -DwarningAsError=true -o "$out/LineValue.olean" Bridges/LineValue.lean
fi
echo "PORTFOLIO_BLOB=$(git hash-object Bridges/Portfolio.lean)"
if grep -En '\b(sorry|admit|native_decide|unsafe|implemented_by)\b|^[[:space:]]*(axiom|constant)\b' Bridges/Portfolio.lean; then exit 1; fi
lean -R Bridges -DautoImplicit=false -DwarningAsError=true -o "$out/Portfolio.olean" Bridges/Portfolio.lean
python3 - "$out" <<'PY'
import pathlib,re,sys
folder=pathlib.Path(sys.argv[1])
names=re.findall(r'^(?:theorem|def) (\w+)',pathlib.Path('Bridges/GridReserve.lean').read_text(),re.M)
assert len(names)>=10
imports='import GridReserve\n'
line=pathlib.Path('Bridges/LineValue.lean')
if line.is_file():
    extra=re.findall(r'^(?:theorem|def) (\w+)',line.read_text(),re.M)
    assert len(extra)>=18
    names+=['LineValue.'+n for n in extra]
    imports+='import LineValue\n'
extra=re.findall(r'^(?:theorem|def) (\w+)',pathlib.Path('Bridges/Portfolio.lean').read_text(),re.M)
assert len(extra)>=13
names+=['Portfolio.'+n for n in extra]
imports+='import Portfolio\n'
(folder/'Audit.lean').write_text(imports+''.join('#print axioms EnergyLib.GridReserve.'+n+'\n' for n in names))
PY
lean -DwarningAsError=true "$out/Audit.lean" | tee "$out/audit.log"
python3 - "$out" <<'PY'
import pathlib,re,sys
folder=pathlib.Path(sys.argv[1])
log=(folder/'audit.log').read_text()
names=re.findall(r'#print axioms (\S+)',(folder/'Audit.lean').read_text())
for n in names:
    hit=re.search("'"+re.escape(n)+r"' depends on axioms: \[([^\]]*)\]",log)
    if hit:
        assert set(map(str.strip,hit[1].split(','))) <= {'propext','Classical.choice','Quot.sound'}, n
    else:
        assert "'"+n+"' does not depend on any axioms" in log,n
print('Checked',len(names),'bridge declarations')
PY
echo 'Starting independent replay'
if [[ -f Bridges/LineValue.lean ]]; then
  leanchecker --fresh Portfolio
else
  leanchecker --fresh GridReserve
fi
echo 'Independent replay passed'
