#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the repository root, after `lake build EnergyLib.Planning.SliceBound`:
#   lake env bash tests/check-slice-bound.sh [controls|fresh-replay]
# Without an argument both parts run.
set -euo pipefail
part=${1:-all}
case $part in all|controls|fresh-replay) ;; *) echo "unknown part: $part"; exit 2;; esac
src=EnergyLib/Planning/SliceBound.lean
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
  try 's/    ∑ τ ∈ T.filter (fun τ => x ≤ τ ∧ τ < y), gap T τ = y - x := by/    ∑ τ ∈ T.filter (fun τ => x ≤ τ ∧ τ < y), gap T τ = y - x + 1 := by/'
  try 's/    ∑ i, b i \* width (S i) t ≤ ∑ e, c e \* |t (src e) - t (dst e)| := by/    2 * ∑ i, b i * width (S i) t ≤ ∑ e, c e * |t (src e) - t (dst e)| := by/'
  try '/^theorem sum_mul_width_le/,/:= by/s/^    (h : ∀ τ : ℝ, cutDemand.*) :$/    :/'
  try '/^theorem sum_mul_weighted_le/,/:= by/s/    (hlam : ∀ j, 0 ≤ lam j) (hc : ∀ e, 0 ≤ c e)/    (hlam : ∀ j, 0 ≤ lam j)/'
  try '/^theorem sum_mul_weighted_le/,/:= by/s/    (hlam : ∀ j, 0 ≤ lam j) (hc : ∀ e, 0 ≤ c e)/    (hc : ∀ e, 0 ≤ c e)/'
  try '/^theorem dual_value_le/,/:= by/s/    (hy : ∀ k, 0 ≤ y k) (hc : ∀ e, 0 ≤ c e)/    (hc : ∀ e, 0 ≤ c e)/'
  try '/^theorem dual_value_le/,/:= by/s/    (hy : ∀ k, 0 ≤ y k) (hc : ∀ e, 0 ≤ c e)/    (hy : ∀ k, 0 ≤ y k)/'
  try '/^theorem triangle_feasible/,/:= by/s|(fun _ => 1 / 2)|(fun _ => 1 / 3)|'
  try '/^theorem triangle_sum_eq_width/,/:= by/s%1 / 2 \* |t e%1 / 3 * |t e%'
  try '/^theorem three_abs_le/,/:= by/s/≤ 2 \* W := by/≤ W := by/'

  lean -DwarningAsError=true tests/SliceBoundAudit.lean | tee "$out/audit.log"
  python3 -I - "$out/audit.log" <<'PY'
import pathlib, re, sys
src = pathlib.Path("EnergyLib/Planning/SliceBound.lean").read_text()
assert not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b", src)
names = {"EnergyLib.SliceBound." + n for n in re.findall(r"^(?:theorem|def) (\w+)", src, re.M)}
log = pathlib.Path(sys.argv[1]).read_text()
rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
assert len(rows) == len(names) == 28 and {n for n, _ in rows} == names, (len(rows), len(names))
for n, a in rows:
    assert set(filter(None, map(str.strip, a.split(",")))) <= {"propext", "Classical.choice", "Quot.sound"}, (n, a)
print("Checked", len(names), "declarations, standard axioms only")
PY
fi

if [ "$part" != controls ]; then
  echo 'Replaying the module and all its imports from scratch'
  leanchecker --verbose --fresh EnergyLib.Planning.SliceBound > "$out/fresh.log" 2>&1 || { tail -40 "$out/fresh.log"; exit 1; }
  tail -3 "$out/fresh.log"
fi
