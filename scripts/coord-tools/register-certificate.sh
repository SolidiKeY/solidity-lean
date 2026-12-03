#!/usr/bin/env bash
# Native merge adapter: unlike register.sh --check, this checks the full graph.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
if [[ ${1-} == --check ]]; then
  [[ $# == 1 ]] || { echo "register-certificate: --check takes no arguments" >&2; exit 2; }
  # Keep the legacy roots interface Lean-free; native admission requires both.
  status=0
  bash scripts/coord-tools/register.sh --check || status=$?
  bash scripts/coord-tools/register.sh --certificate-check || status=$?
  exit "$status"
fi
exec bash scripts/coord-tools/register.sh "$@"
