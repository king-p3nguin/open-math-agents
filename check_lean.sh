#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Run using 'lake env bash /path/to/check_lean.sh' from the pinned Lean 4.33.1 project.
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/a49-pair.XXXXXXXX")
name=OMAStatements/S_maximum_seven_qubit_distance_two_code
mkdir "$tmp/OMAStatements"
trap 'rm -f "$tmp/$name.olean" "$tmp/$name.olean.private" "$tmp/$name.olean.server" "$tmp/$name.ir" "$tmp/audit"; rmdir "$tmp/OMAStatements" "$tmp"' EXIT
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
lean --version
lean -R "$root" -o "$tmp/$name.olean" "$root/$name.lean"
for src in Saturation ExtraDetection; do
    lean -R "$root" "$root/$src.lean" >"$tmp/audit" || { cat "$tmp/audit"; exit 1; }
    cat "$tmp/audit"
    diff -u "$root/$(if [[ "$src" = Saturation ]]; then echo saturation; else echo extra; fi).log" "$tmp/audit"
done
