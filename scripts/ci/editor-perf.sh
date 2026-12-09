#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
# The gate is the default whole-corpus run. Mode or --input arguments select
# preparatory or subset work, so refuse them instead of silently dropping them.
if [ $# -ne 0 ]; then
  echo "editor-perf.sh takes no arguments; run node vscode/test/perf/editor-perf.cjs for preparatory or subset modes" >&2
  exit 2
fi
# Includes startup, compilation, samples and shutdown; hung requests fail.
timeout --signal=TERM --kill-after=1s 117s node vscode/test/perf/editor-perf.cjs
