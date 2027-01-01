#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the repository root, after `lake build EnergyLib.Planning.PriceCertificate`:
#   lake env bash tests/check-price-certificate.sh [controls|fresh-replay]
# Without an argument both parts run.
set -euo pipefail
part=${1:-all}
case $part in all|controls|fresh-replay) ;; *) echo "unknown part: $part"; exit 2;; esac
src=EnergyLib/Planning/PriceCertificate.lean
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
  try 's/↔ (Fintype.card κ : ℝ) ≤ c := by/↔ (Fintype.card κ : ℝ) < c := by/'
  try '/^theorem exists_few_fractional/,/:= by/s/card ≤ Fintype.card κ/card < Fintype.card κ/'
  try '/^theorem exists_certificate/s/ (hcost : ∀ k i, 0 ≤ cost k i)//'
  try '/^theorem exists_certificate/s/ (hbudget : ∀ k, 0 ≤ budget k)//'
  try '/^theorem exists_certificate/,/:= by/s/{V : ℝ} (hV : 0 < V)/{V : ℝ}/'
  try '/^theorem exists_certificate/,/:= by/s/ (hv : ∀ i, v i ≤ V)//'
  try '/^theorem value_le_priceBound/,/:= by/s/ (hy : ∀ k, 0 ≤ y k)//'
  try 's|∑ i ∈ s, v i + n / 2 ≤ priceBound|∑ i ∈ s, v i + n ≤ priceBound|'
  try '/^theorem retrofit_example/,/:= by/s/retrofitValue i ≤ 58/retrofitValue i ≤ 57/'

  lean -DwarningAsError=true tests/PriceCertificateAudit.lean | tee "$out/audit.log"
  python3 -I - "$out/audit.log" <<'PY'
import pathlib, re, sys
src = pathlib.Path("EnergyLib/Planning/PriceCertificate.lean").read_text()
assert not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b", src)
names = {"EnergyLib.PriceCertificate." + n for n in re.findall(r"^(?:theorem|def) (\w+)", src, re.M)}
log = pathlib.Path(sys.argv[1]).read_text()
rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
assert len(rows) == len(names) == 21 and {n for n, _ in rows} == names, (len(rows), len(names))
for n, a in rows:
    assert set(filter(None, map(str.strip, a.split(",")))) <= {"propext", "Classical.choice", "Quot.sound"}, (n, a)
print("Checked", len(names), "declarations, standard axioms only")
PY
fi

if [ "$part" != controls ]; then
  echo 'Replaying the module and all its imports from scratch'
  leanchecker --verbose --fresh EnergyLib.Planning.PriceCertificate > "$out/fresh.log" 2>&1 || { tail -40 "$out/fresh.log"; exit 1; }
  tail -3 "$out/fresh.log"
fi
