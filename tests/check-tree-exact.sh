#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the repository root, after `lake build EnergyLib.Planning.TreeExact`:
#   lake env bash tests/check-tree-exact.sh [controls|fresh-replay]
# Without an argument both parts run.
set -euo pipefail
part=${1:-all}
case $part in all|controls|fresh-replay) ;; *) echo "unknown part: $part"; exit 2;; esac
src=EnergyLib/Planning/TreeExact.lean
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
  try '/^theorem below_feasible/,/:= by/s/ (hb : ∀ i, 0 ≤ b i) :/ :/'
  try 's/ (w : T.Edge → ℝ) (hw : ∀ e, 0 ≤ w e) :/ (w : T.Edge → ℝ) :/'
  try 's%    cutDemand S b (T.below e.1) ≤ c e := by%    cutDemand S b (T.below e.1) ≤ c e / 2 := by%'
  try '/^theorem exists_crossing/s/ (ha : a ∈ A) (hb : b ∉ A) :/ (ha : a ∈ A) :/'
  try 's/^theorem not_realizes_cycle (n : ℕ) \[NeZero n\] (hn : 3 ≤ n) :/theorem not_realizes_cycle (n : ℕ) [NeZero n] (hn : 2 ≤ n) :/'
  try 's/^theorem single_feasible (p : Fin 2 × Fin 2) (hp : p.1 ≠ p.2) :/theorem single_feasible (p : Fin 2 × Fin 2) :/'
  try 's/^theorem realizes_two {c : Fin 2 × Fin 2 → ℝ} (hc : ∀ p, 0 ≤ c p)$/theorem realizes_two {c : Fin 2 × Fin 2 → ℝ}/'

  lean -DwarningAsError=true tests/TreeExactAudit.lean | tee "$out/audit.log"
  python3 -I - "$out/audit.log" <<'PY'
import pathlib, re, sys
src = pathlib.Path("EnergyLib/Planning/TreeExact.lean").read_text()
assert not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b", src)
names, ns = set(), ""
for line in src.splitlines():
    if line.startswith("namespace RootedTree"): ns = "RootedTree."
    elif line.startswith("end RootedTree"): ns = ""
    m = re.match(r"^(?:theorem|def|abbrev) (\w+)", line)
    if m: names.add("EnergyLib.SliceBound." + ns + m.group(1))
log = pathlib.Path(sys.argv[1]).read_text()
rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
assert len(rows) == len(names) == 24 and {n for n, _ in rows} == names, (len(rows), len(names))
for n, a in rows:
    assert set(filter(None, map(str.strip, a.split(",")))) <= {"propext", "Classical.choice", "Quot.sound"}, (n, a)
print("Checked", len(names), "declarations, standard axioms only")
PY
fi

if [ "$part" != controls ]; then
  echo 'Replaying the module and all its imports from scratch'
  leanchecker --verbose --fresh EnergyLib.Planning.TreeExact > "$out/fresh.log" 2>&1 || { tail -40 "$out/fresh.log"; exit 1; }
  tail -3 "$out/fresh.log"
fi
