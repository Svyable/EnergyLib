#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the repository root, after `lake build EnergyLib.Planning.FairShares`:
#   lake env bash tests/check-fair-shares.sh [controls|fresh-replay]
# Without an argument both parts run.
set -euo pipefail
part=${1:-all}
case $part in all|controls|fresh-replay) ;; *) echo "unknown part: $part"; exit 2;; esac
src=EnergyLib/Planning/FairShares.lean
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
echo "HEAD=$(git rev-parse HEAD) SOURCE=$(git hash-object $src)"

if [ "$part" != fresh-replay ]; then
  # Each edit makes a false statement or drops a hypothesis the proof uses; the proof has to break.
  try() {
    sed "$1" $src > "$out/Edited.lean"
    if cmp -s $src "$out/Edited.lean"; then echo "edit matched nothing: $1"; exit 1; fi
    code=0; lean -DautoImplicit=false "$out/Edited.lean" > "$out/edited.log" 2>&1 || code=$?
    if [ "$code" != 1 ]; then echo "exit $code: $1"; exit 1; fi
    echo "== $1"; grep -m2 error "$out/edited.log"
  }
  cp $src "$out/Same.lean"
  lean -DautoImplicit=false -DwarningAsError=true "$out/Same.lean"
  try '/^theorem IsProportionallyFair.best_le/,/:= by/s/(h0 : ∀ u ∈ U, ∀ j, 0 ≤ u j)//'
  try '/^theorem isProportionallyFair_of_isMaxOn/s/ (hconv : Convex ℝ U)//'
  try '/^theorem exists_isProportionallyFair/s/ (hconv : Convex ℝ U)//'
  try '/^theorem IsProportionallyFair.total_ge/,/:= by/s/ (hML : ∀ j, M j ≤ L)//'
  try '/^theorem IsProportionallyFair.total_ge/,/:= by/s/ (hatt : ∀ j, ∃ u ∈ U, u j = M j)//'
  try '/^theorem IsProportionallyFair.total_ge/,/:= by/s|/ L) - 1) /|/ L) - 1 / 2) /|'
  try '/^theorem IsEqualShare.one_le_mul/,/:= by/s/^    (hdown : .*$//'
  try '/^theorem equalShare_total_ge/,/:= by/s|(Fintype.card ι + 1) ^ 2|(Fintype.card ι) ^ 2|'
  try '/^theorem equal_guarantee_le/,/:= by/s/(hm : 1 ≤ m)/(hm : 0 ≤ m)/'
  try '/^theorem exists_fair_curtailment/,/:= by/s/^    (halone : .*$/    :/'
  try '/^theorem four_equal_plants/,/:= by/s|3 / 4 \*|4 / 5 *|'
  try '/^theorem proportional_sharp/,/:= by/s/A.card ^ 2)/A.card ^ 2 + 1)/'
  try '/^theorem equal_sharp/,/:= by/s/ι + 1 = 2 \* A.card/ι = 2 * A.card/'
  try '/^theorem no_guarantee_without_convexity/s/ (hc : 0 < c)//'

  lean -DwarningAsError=true tests/FairSharesAudit.lean | tee "$out/audit.log"
  python3 -I - "$out/audit.log" <<'PY'
import pathlib, re, sys
src = pathlib.Path("EnergyLib/Planning/FairShares.lean").read_text()
assert not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b", src)
names = {"EnergyLib.FairShares." + n for n in re.findall(r"^(?:theorem|def) ([\w.]+)", src, re.M)}
log = pathlib.Path(sys.argv[1]).read_text()
rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
assert len(rows) == len(names) == 29 and {n for n, _ in rows} == names, (len(rows), len(names))
for n, a in rows:
    assert set(filter(None, map(str.strip, a.split(",")))) <= {"propext", "Classical.choice", "Quot.sound"}, (n, a)
print("Checked", len(names), "declarations, standard axioms only")
PY
fi

if [ "$part" != controls ]; then
  echo 'Replaying the module and all its imports from scratch'
  leanchecker --verbose --fresh EnergyLib.Planning.FairShares > "$out/fresh.log" 2>&1 || { tail -40 "$out/fresh.log"; exit 1; }
  tail -3 "$out/fresh.log"
fi
