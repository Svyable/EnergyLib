# SPDX-License-Identifier: 0BSD
set -euo pipefail
mkdir -p .bridge
export LEAN_PATH="$PWD/.bridge:$LEAN_PATH"
build_module() {
  local root="$1" name="$2"
  mkdir -p ".bridge/$(dirname "$name")"
  echo "$name $(git hash-object "$root/$name.lean")"
  local fatal=true
  lean -R "$root" -DautoImplicit=false -DwarningAsError="$fatal" -o ".bridge/$name.olean" "$root/$name.lean"
}
test "$(git -C .matheconlib rev-parse HEAD)" = be6aed147eeeaeef264c4805275f0115e3586110
build_module .matheconlib MathEconLib/ForMathlib/LinearAlgebra/Farkas
build_module .matheconlib MathEconLib/Optimization/FiniteLP
build_module Bridges OddVote
build_module Bridges Timing
