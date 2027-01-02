#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the repository root, after `lake build EnergyLib.Planning.SharingGap`:
#   lake env bash tests/check-sharing-gap.sh [controls|fresh-replay]
# Without an argument both parts run.
set -euo pipefail
part=${1:-all}
case $part in all|controls|fresh-replay) ;; *) echo "unknown part: $part"; exit 2;; esac
src=EnergyLib/Planning/SharingGap.lean
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
echo "HEAD=$(git rev-parse HEAD) SOURCE=$(git hash-object $src)"

if [ "$part" != fresh-replay ]; then
  cp $src "$out/Same.lean"
  lean -DautoImplicit=false -DwarningAsError=true "$out/Same.lean"
fi

if [ "$part" != fresh-replay ]; then
  # Each edit makes a false statement or drops a hypothesis the proof uses; the proof has to break.
  try() {
    sed "$1" $src > "$out/Edited.lean"
    if cmp -s $src "$out/Edited.lean"; then echo "edit matched nothing: $1"; exit 1; fi
    code=0; lean -DautoImplicit=false "$out/Edited.lean" > "$out/edited.log" 2>&1 || code=$?
    if [ "$code" != 1 ]; then echo "exit $code: $1"; exit 1; fi
    echo "== $1"; grep -m2 error "$out/edited.log"
  }
  try '/^theorem sum_cutCapacity_singleton_le/,/:= by/s/≤ 2 \* ∑ e, c e := by/≤ ∑ e, c e := by/'
  try '/^theorem sum_cutCapacity_singleton_le/,/:= by/s/    (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :/    (c : E → ℝ) :/'
  try '/^theorem half_card_le_of_feasible/,/:= *$/s/ (hV : 2 ≤ Fintype.card V)$//'
  try 's/    Fintype.card V ≤ ∑ e, c e + 1 := by/    Fintype.card V ≤ ∑ e, c e := by/'
  try '/^theorem exists_leave/,/:= by/s/    (hb : b ∉ A) : ∃ i/    : ∃ i/'
  try 's%  if p.2 = p.1 + 1 then 1 / 2 else 0%  if p.2 = p.1 + 1 then 1 / 3 else 0%'
  try 's/^theorem isLeast_complete (n : ℕ) \[NeZero n\] (hn : 2 ≤ n) :/theorem isLeast_complete (n : ℕ) [NeZero n] (hn : 1 ≤ n) :/'
  try 's/ ∧ s = ∑ p, c p} m := by/ ∧ s = ∑ p, c p} (m + 1) := by/'
  try 's%(fun v : Fin 3 => ((v : ℕ) : ℝ)) ≤ 1) ∧%(fun v : Fin 3 => ((v : ℕ) : ℝ)) ≤ 1 / 2) ∧%'

  lean -DwarningAsError=true tests/SharingGapAudit.lean | tee "$out/audit.log"
  python3 -I - "$out/audit.log" <<'PY'
import pathlib, re, sys
src = pathlib.Path("EnergyLib/Planning/SharingGap.lean").read_text()
assert not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b", src)
names = {"EnergyLib.SliceBound." + n for n in re.findall(r"^(?:theorem|def) (\w+)", src, re.M)}
log = pathlib.Path(sys.argv[1]).read_text()
rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
assert len(rows) == len(names) == 20 and {n for n, _ in rows} == names, (len(rows), len(names))
for n, a in rows:
    assert set(filter(None, map(str.strip, a.split(",")))) <= {"propext", "Classical.choice", "Quot.sound"}, (n, a)
print("Checked", len(names), "declarations, standard axioms only")
PY
fi

if [ "$part" != controls ]; then
  echo 'Replaying the module and all its imports from scratch'
  leanchecker --verbose --fresh EnergyLib.Planning.SharingGap > "$out/fresh.log" 2>&1 || { tail -40 "$out/fresh.log"; exit 1; }
  tail -3 "$out/fresh.log"
fi
