#!/bin/sh
# Run after ./verify.sh, or after extract.sh and lake build Qum.Funs.
set -eu
cd "$(dirname "$0")"
mkdir -p .work
run_dir=$(mktemp -d "$PWD/.work/trace.XXXXXX")
trap 'rm -rf "$run_dir"' EXIT
python3 instrument.py > "$run_dir/TagTrace.lean"
cd ../../proofs/lean
export LEAN_NUM_THREADS=1
lake env lean "$run_dir/TagTrace.lean"
