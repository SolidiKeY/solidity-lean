#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
# Includes startup, compilation, samples and shutdown; hung requests fail.
timeout --signal=TERM --kill-after=2s 119s node vscode/test/perf/editor-perf.cjs
