#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
# The gate measures every original input in five fixed batches, and the limit of
# two minutes holds for each batch (H15079). Mode or --input arguments select
# preparatory or subset work, so refuse them instead of silently dropping them.
# The one accepted option is --concurrent [N] (H10013): the same whole-corpus
# run and budgets with inputs measured in N workers at once (default one per
# core); its rows are labelled as measured under that load. Without it the run
# stays serial, and a concurrent pass says nothing about the serial run.
# A corpus with a single source has nothing to run beside it: that run is
# measured and labelled serial even with --concurrent.
refuse() {
  echo "editor-perf.sh takes no arguments except --concurrent [N]; run node vscode/test/perf/editor-perf.cjs for preparatory or subset modes" >&2
  exit 2
}
mode=()
if [ $# -ne 0 ]; then
  [ "$1" = --concurrent ] || refuse
  case $# in
    1) mode=(--concurrent) ;;
    2) [[ "$2" =~ ^[1-9][0-9]*$ ]] || refuse; mode=("--concurrent=$2") ;;
    *) refuse ;;
  esac
fi
# The runner stops a batch after 117 s, startup, compilation, samples and
# shutdown included. This outer limit covers its five batches and the final check.
timeout --signal=TERM --kill-after=5s 620s node vscode/test/perf/editor-perf.cjs --corpus --batches ${mode[@]+"${mode[@]}"}
