#!/usr/bin/env bash
# Copyright 2026 king-p3nguin. Distributed under the Apache License, Version 2.0.
# Rebuild from the enclosed sources on Linux, using the selected Lean toolchain.
set -euo pipefail
cd -P -- "$(dirname -- "$0")"
root=$PWD
edition=${1:-pinned}
phase=${2:-verify}
case "$edition" in published|pinned) ;; *) echo 'Choose published or pinned' >&2;exit 2;;esac
case "$phase" in prepare|cache|verify|audit|compare|inventory|direct) ;; *) echo 'Choose prepare, cache, verify, audit, compare, inventory or direct' >&2;exit 2;;esac
mkdir -p work/home-"$edition" work/tmp-"$edition"
export PYTHONDONTWRITEBYTECODE=1 TMPDIR="$root/work/tmp-$edition"
export HOME="$root/work/home-$edition" XDG_CACHE_HOME="$root/work/home-$edition/.cache"
export MATHLIB_CACHE_DIR="$root/work/home-$edition/mathlib-cache"
export ELAN_HOME=${ELAN_HOME:-"$root/work/elan"}
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4} OAI_PLANE_COLORING_JOBS=${OAI_PLANE_COLORING_JOBS:-1}
export GIT_TERMINAL_PROMPT=0
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
python3 -B prepare.py "$edition"
if [[ $phase == prepare ]];then exit 0;fi
cd "work/$edition"
version=$(sed -n 's/^leanprover\/lean4:v//p' lean-toolchain)
lean --version | grep -F "version $version,"
lake --version
rustc --version
python3 -c 'import sys,lzma;assert sys.version_info >= (3,11);print(sys.version)'
if [[ $phase == cache || $phase == verify ]];then
  mkdir -p .lake/packages
  while read -r name url rev;do
    [[ $name =~ ^[a-zA-Z0-9_]+$ && $url =~ ^https://github.com/[a-zA-Z0-9_.-]+/[a-zA-Z0-9_.-]+$ && $rev =~ ^[0-9a-f]{40}$ ]]
    dep=.lake/packages/$name
    if [[ ! -d $dep ]];then
      git init -q "$dep"
      git -C "$dep" remote add origin "$url"
      git -c protocol.version=2 -C "$dep" fetch --no-tags --depth=1 -q origin "$rev"
      git -C "$dep" checkout -q --detach "$rev"
    fi
    test "$(git -C "$dep" rev-parse HEAD)" = "$rev"
    git -C "$dep" diff --quiet HEAD
  done <pinned.tsv
  lake exe cache get Mathlib
  if [[ $phase == cache ]];then exit 0;fi
fi
if [[ $phase == verify || $phase == compare ]];then
  if [[ $edition == pinned ]];then
    lake build +Adapt508
  fi
  lake build +OAI.Geometry.PlaneColoring.Erdos508
fi
if [[ $phase == verify || $phase == audit ]];then
  if [[ $edition == pinned ]];then
    lake env lean Guard508.lean | tee "$root/work/guard.log"
    python3 -B "$root/checks/axioms.py" pinned "$root/work/guard.log"
  else
    lake env lean AuditOpenAI.lean | tee "$root/work/openai.log"
    python3 -B "$root/checks/axioms.py" published "$root/work/openai.log"
  fi
fi
if [[ $phase == compare ]];then
  bash compare.sh prepare
  bash compare.sh compare
fi


if [[ $phase == inventory ]];then
  lake env lean "$root/checks/Closure.lean" >"$root/work/$edition-modules.txt"
  python3 -B "$root/checks/inventory.py" "$root/work/$edition-modules.txt" | tee "$root/work/$edition-inventory.txt"
fi
if [[ $phase == direct ]];then
  [[ $edition == pinned ]] || { echo 'Use pinned direct' >&2;exit 2; }
  export GLIBC_TUNABLES=glibc.malloc.mmap_max=0
  "${CHECKER:-con-leche}" --verified --jobs="${CHECK_JOBS:-4}" --olean --search-path="$(lake env printenv LEAN_PATH)" \
    --constant=plane_seven_508 --progress=30s -- Adapt508
fi
