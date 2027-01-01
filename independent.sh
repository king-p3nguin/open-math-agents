#!/usr/bin/env bash
# Optional build of the comparison checker used in the upstream instructions.
set -euo pipefail
cd -P -- "$(dirname -- "$0")"
mkdir -p work/home-checker work/tmp-checker
export TMPDIR=$PWD/work/tmp-checker HOME=$PWD/work/home-checker
export ELAN_HOME=${ELAN_HOME:-"$PWD/work/elan"}
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
export GIT_TERMINAL_PROMPT=0
unset LEAN_SRC_PATH LEAN_PATH LEAN_SYSROOT
rev=80cb2127a8f3c8682cf2e6df4715a0b0052b3506
if [[ ! -d work/con-leche ]];then
  git init -q work/con-leche
  git -C work/con-leche remote add origin https://github.com/leanprover/con-leche.git
  git -C work/con-leche fetch --depth=1 --no-tags origin "$rev"
  git -C work/con-leche checkout --detach "$rev"
fi
cd work/con-leche
test "$(git rev-parse HEAD)" = "$rev"
git diff --quiet HEAD
lean --version |grep -F 'version 4.37.0,'
lake build con-leche
echo "$PWD/.lake/build/bin/con-leche"

