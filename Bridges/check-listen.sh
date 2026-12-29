# SPDX-License-Identifier: 0BSD
set -euo pipefail
mkdir -p .bridge
export LEAN_PATH="$PWD/.bridge:$LEAN_PATH"
build_module() {
  local root="$1" name="$2"
  mkdir -p ".bridge/$(dirname "$name")"
  echo "$name $(git hash-object "$root/$name.lean")"
  local fatal=true
  # Three legacy simplex names in the pinned donor. Keep warnings visible.
  if [[ "$name" == MathEconLib/Probability/FinDist/Basic ]]; then fatal=false; fi
  lean -R "$root" -DautoImplicit=false -DwarningAsError="$fatal" -o ".bridge/$name.olean" "$root/$name.lean"
}
test "$(git -C .matheconlib rev-parse HEAD)" = aeb20b405adcb2c4cd15592a401380b142e36958
test "$(git -C .wavelib rev-parse HEAD)" = b480015954b3ed723291df680c9cb786e75d9e8c
build_module .matheconlib MathEconLib/Probability/FinDist/Basic
build_module .matheconlib MathEconLib/Probability/FinDist/Expect
build_module .wavelib WaveLib/Seed/Sampling
build_module .wavelib WaveLib/Seed/Channels
build_module Bridges Listen
