#!/usr/bin/env bash
# Adapted from openai/math lean/scripts/plane-coloring/README.md (a2bbc6fd).
# Run in the workspace where Lake was used. The challenge is *only* a reference type.
set -euo pipefail
unset LEAN_PATH
cd -P .
lib="$PWD/.lake/build/lib/lean"
paths=$(lake env printenv LEAN_PATH)
deps=$(tr ':' '\n' <<< "$paths" | grep -vxF "$lib" | paste -sd: -)
test "$deps" != "$paths"
test -n "$deps"
trusted="$PWD/.lake/trusted508"
module=ComparatorChallenges/PlaneColoring
if [[ $1 = prepare ]];then
  mkdir -p "$trusted/ComparatorChallenges"
  LEAN_PATH="$deps" lean -DautoImplicit=false -o "$trusted/$module.olean" "$module.lean"
  sha256sum "$module.lean" "$trusted/$module.olean"
  exit 0
fi
test "$1" = compare
test -f "$trusted/$module.olean"
test -f "$lib/OAI/Geometry/PlaneColoring/Erdos508.olean"
checker=${CHECKER:-con-leche}
export GLIBC_TUNABLES=glibc.malloc.mmap_max=0
exec "$checker" --verified --olean --compare --jobs="${CHECK_JOBS:-4}" --progress=30s \
   --trusted-search-path="$trusted:$deps" --search-path="$lib" \
   --constant=Erdos508.HadwigerNelsonProblem \
   -- ComparatorChallenges.PlaneColoring OAI.Geometry.PlaneColoring.Erdos508

