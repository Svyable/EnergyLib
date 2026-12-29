# SPDX-License-Identifier: 0BSD
set -euo pipefail
mkdir -p .bridge
export LEAN_PATH="$PWD/.bridge:$LEAN_PATH"
build_module() {
  local root="$1" name="$2"
  mkdir -p ".bridge/$(dirname "$name")"
  echo "$name $(git hash-object "$root/$name.lean")"
  local fatal=true
  if [[ "$root" == .matheconlib ]]; then fatal=false; fi
  lean -R "$root" -DautoImplicit=false -DwarningAsError="$fatal" -o ".bridge/$name.olean" "$root/$name.lean"
}
test "$(git -C .WaveLib rev-parse HEAD)" = 345db75f21d4497ae9b1ef46b245e46dffabf7c5
test "$(git -C .matheconlib rev-parse HEAD)" = aeb20b405adcb2c4cd15592a401380b142e36958
build_module .WaveLib WaveLib/Seed/Sampling
build_module .WaveLib WaveLib/Seed/Channels
build_module .matheconlib MathEconLib/Probability/FinDist/Basic
build_module .matheconlib MathEconLib/Probability/FinDist/Expect
build_module Bridges Correlated
