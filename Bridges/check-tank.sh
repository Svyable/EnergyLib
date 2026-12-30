#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the repository root, after building EnergyLib:
# lake env bash Bridges/check-tank.sh /path/to/AgriLib
set -euo pipefail
agri=$(realpath "$1")
test "$(git -C "$agri" rev-parse HEAD)" = 6305233bfad36840de9a55c5a881d64c0d73f51b
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
mkdir -p "$out/AgriLib"
git -C "$agri" diff --exit-code HEAD -- AgriLib/WaterIrrigation.lean
echo "HEAD=$(git rev-parse HEAD) BLOB=$(git hash-object Bridges/SolarTank.lean)"
for f in DailyRefill SolarLift PeriodicRefill SwitchingDays; do echo "$f BLOB=$(git hash-object EnergyLib/Storage/$f.lean)"; done
echo "AGRILIB=$(git -C "$agri" rev-parse HEAD) BLOB=$(git -C "$agri" hash-object AgriLib/WaterIrrigation.lean)"
if grep -En '\b(sorry|admit|native_decide|unsafe|implemented_by)\b|^[[:space:]]*(axiom|constant)\b' Bridges/SolarTank.lean EnergyLib/Storage/{DailyRefill,SolarLift,PeriodicRefill,SwitchingDays}.lean; then exit 1; fi
lean -R "$agri" -DautoImplicit=false -DwarningAsError=true -o "$out/AgriLib/WaterIrrigation.olean" "$agri/AgriLib/WaterIrrigation.lean"
lean -R Bridges -DautoImplicit=false -DwarningAsError=true -o "$out/SolarTank.olean" Bridges/SolarTank.lean
python3 - "$out" <<'PY'
import pathlib,re,sys
folder=pathlib.Path(sys.argv[1])
names=re.findall(r'^(?:theorem|def|structure) (\w+)',pathlib.Path('Bridges/SolarTank.lean').read_text(),re.M)
assert len(names)>=12
full=['SolarTank.'+n for n in names]
for f in ('DailyRefill','SolarLift','PeriodicRefill','SwitchingDays'):
    path='EnergyLib/Storage/'+f+'.lean'
    found=re.findall(r'^(?:theorem|def) ([\w.]+)',pathlib.Path(path).read_text(),re.M)
    assert found,path
    full+=['EnergyLib.Storage.'+n for n in found]
imports = ['SolarTank', 'EnergyLib.Storage.PeriodicRefill', 'EnergyLib.Storage.SwitchingDays']
assert len(full) == len(set(full)) and len(full) >= 70
(folder/'TankAudit.lean').write_text(''.join('import '+m+'\n' for m in imports)
    + ''.join('#print axioms '+n+'\n' for n in full))
PY
lean -R "$out" -DwarningAsError=true -o "$out/TankAudit.olean" "$out/TankAudit.lean" | tee "$out/audit.log"
python3 - "$out" <<'PY'
import pathlib,re,sys
folder=pathlib.Path(sys.argv[1])
log=(folder/'audit.log').read_text()
names=re.findall(r'#print axioms (\S+)',(folder/'TankAudit.lean').read_text())
for n in names:
    hit=re.search("'"+re.escape(n)+r"' depends on axioms: \[([^\]]*)\]",log)
    if hit:
        assert set(map(str.strip,hit[1].split(','))) <= {'propext','Classical.choice','Quot.sound'}, n
    else:
        assert "'"+n+"' does not depend on any axioms" in log,n
print('Checked',len(names),'named declarations')
PY
echo 'Starting independent replay'
leanchecker -v --fresh TankAudit
echo 'Independent replay passed'
