#!/usr/bin/env bash
# Reproduce the proof from extracted sources. Run in a fresh directory.
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
export TMPDIR="$root/tmp"
mkdir -p "$TMPDIR"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
case ${1:-all} in
  all|bridge|data|finish|plan) mode=${1:-all} ;;
  *) echo 'Usage: ./replay.sh [all|plan|bridge|data|finish]' >&2; exit 2 ;;
esac
sha256sum -c --quiet SOURCES.sha256
parent=OMAReductions/R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1_H1_R2
python3 path_check.py "upstream/$parent.lean"
if [[ $mode == all || $mode == data || $mode == plan ]]; then
  python3 dispatch.py generate
  python3 stitch.py plan
  sha256sum -c --quiet GENERATED.sha256
fi
if [[ $mode == plan ]]; then exit 0; fi
export ELAN_TOOLCHAIN=$(cat lean-toolchain)
lean="$(lean --print-prefix)/bin/lean"
"$lean" --version | grep -F 'version 4.33.1'
ulimit -n 16384
export LEAN_PATH="$root/certified"
pure() {
  (cd certified && "$lean" -j1 -o "$1.olean" "$1.lean")
}
if [[ $mode != finish ]]; then
  pure HarshadSweep
  pure HarshadRoute
fi
project_path() {
  : "${OMA_FC:?Set OMA_FC to the absolute path of the prepared formal-conjectures checkout}"
  test "$(git -C "$OMA_FC" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
  local deps
  deps=$(cd "$OMA_FC" && env -u LEAN_PATH lake env printenv LEAN_PATH)
  export LEAN_PATH="$root/certified:$root/upstream:$deps"
}
with_project() {
  (cd "$1" && "$lean" -j2 -o "$2.olean" "$2.lean")
}
if [[ $mode == all || $mode == bridge ]]; then
  (
    project_path
    for mod in OMAStatements/S_harshad_quotient_sequences_from_one_terminate \
      OMAReductions/R_harshad_quotient_sequences_from_one_terminate_R1 \
      OMAReductions/R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1 "$parent"; do
      with_project upstream "$mod"
    done
    for mod in PackedLanes HarshadFold HarshadTile HarshadFrontier HarshadTerminal; do
      with_project certified "$mod"
    done
  )
fi
if [[ $mode == all || $mode == data ]]; then
  python3 dispatch.py run "$lean" "${JOBS:-1}" | tee data-run.log
  python3 stitch.py groups "$lean" "${GROUP_JOBS:-1}" | tee group-run.log
  pure HarshadEndpoint
fi
if [[ $mode == all || $mode == finish ]]; then
  project_path
  with_project certified Result
  with_project certified Audit | tee audit.log
  python3 check_audit.py audit.log
fi
