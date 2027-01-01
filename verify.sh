#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Run the finite calculations. Lean uses two separate pinned projects, see README.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/a49-verify.XXXXXXXX")
trap 'rm -f "$tmp/discrete" "$tmp/swap"; rmdir "$tmp"' EXIT
case "${1:-}" in ''|--full) ;; *) echo 'Usage: bash verify.sh [--full]' >&2; exit 2 ;; esac
if [[ -f SHA256SUMS ]]; then sha256sum --check --quiet SHA256SUMS; fi
run() {
    echo "Checking $1"
    (cd "$(dirname "$1")" && python3 -I -B "$(basename "$1")")
}
for src in five/{rigidity,combinatorics,overlap} parity/check swap/{verify,product,full/control} \
    three/verify spin/check order3/{verify,control,cubic,cubic_control,paired} \
    involutions/check corr/{verify,impure,verify5,general} check_candidate
do
    run "$src.py"
done
echo "Checking Pauli symmetries"
"${CXX:-g++}" -std=c++17 -O3 -o "$tmp/discrete" discrete/check.cpp
"$tmp/discrete"
echo "Checking the product group with a pair symmetry"
"${CXX:-g++}" -std=c++17 -O3 -o "$tmp/swap" swap/full/check.cpp
python3 -I -B swap/full/data.py | "$tmp/swap"
if [[ ${1:-} == --full ]]; then
    "$tmp/discrete" full
    python3 -I -B swap/full/data.py --all | "$tmp/swap"
fi
echo "All finite calculations completed."
