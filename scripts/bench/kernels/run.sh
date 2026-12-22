#!/usr/bin/env bash
# Time the kernels built by setup.sh on one module (docs/audits/kernel-bench.md).
# Usage: run.sh MODULE [module|fresh]
#   module: only MODULE's own declarations, imports trusted (lean4checker/lean4lean
#           default mode). nanoda has no such mode: it checks closure(MODULE) and
#           closure(imports of MODULE); their difference is its module time.
#   fresh:  MODULE and its whole import closure, Init included.
# Needs MODULE's .olean files (lake build MODULE, then scripts/ci/restore-lake-artifacts.py
# after a cache fetch). Prints TSV: module mode checker threads wall_s maxrss_kb status.
# Env: BENCH_TIMEOUT (s, default 1800), NANODA_THREADS (default "1 4"), SKIP_L4L=1,
#      KERNELS_DIR, BENCH_OUT (logs and exports; exports are 0.3-1.5 GB each).
set -uo pipefail
mod=$1; mode=${2:-module}
cd "$(git rev-parse --show-toplevel)"
here=$PWD/scripts/bench/kernels
K=${KERNELS_DIR:-$PWD/.lake/kernels}
OUT=${BENCH_OUT:-$PWD/.lake/kernel-bench}
TO=${BENCH_TIMEOUT:-1800}
mkdir -p "$OUT"
export PATH=$HOME/.elan/bin:$PATH LEAN_NUM_THREADS=1

run() { # name threads cmd...
  local name=$1 thr=$2; shift 2
  local log="$OUT/$mod.$mode.$name.$thr.log"
  rm -f "$log.time" # a timeout or crash must not report the previous run's time
  timeout "$TO" python3 -I "$here/ptime.py" "$log.time" "$@" > "$log" 2>&1
  local rc=$? wall=NA rss=NA
  [[ -s "$log.time" ]] && read -r wall rss < "$log.time"
  local st=ok; [[ $rc == 124 ]] && st=timeout; [[ $rc != 0 && $rc != 124 ]] && st="fail($rc)"
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$mod" "$mode" "$name" "$thr" "$wall" "$rss" "$st"
}
fresh=(); [[ $mode == fresh ]] && fresh=(--fresh)
olean=.lake/build/lib/lean/$(tr . / <<< "$mod").olean
[[ -f $olean ]] || { echo "$olean missing: lake build $mod, then python3 scripts/ci/restore-lake-artifacts.py" >&2; exit 2; }

run cpp-kernel 1 lake env "$K/lean4checker/.lake/build/bin/lean4checker" "${fresh[@]}" "$mod"
[[ ${SKIP_L4L:-0} == 1 ]] || run lean4lean 1 lake env "$K/lean4lean/.lake/build/bin/lean4lean" "${fresh[@]}" "$mod"

cfg() { # file export threads
  printf '{"export_file_path":"%s","num_threads":%s,"stack_size_bytes":1073741824,
 "permitted_axioms":["propext","Classical.choice","Quot.sound","Lean.trustCompiler"],
 "unpermitted_axiom_hard_error":false,"nat_extension":true,"string_extension":true,
 "print_success_message":true,"print_axioms":false}\n' "$2" "$3" > "$1"
}
nanoda() { # tag export modules...
  # Re-export when the module was rebuilt after the last export.
  [[ -s $2 && $2 -nt $olean ]] || rm -f "$2"
  if [[ ! -s $2 ]]; then # write to a temporary name: a failed export must not be checked
    run "export-$1" 1 bash -c 'lake env "$0" "${@:2}" > "$1.part" && mv "$1.part" "$1"' \
      "$K/lean4export/.lake/build/bin/lean4export" "$2" "${@:3}"
    [[ -s $2 ]] || { echo "export for $1 failed; see $OUT" >&2; return 1; }
  fi
  for t in ${NANODA_THREADS:-1 4}; do
    cfg "$OUT/$mod.$1.$t.json" "$2" "$t"
    run "$1" "$t" "$K/nanoda_lib/target/release/nanoda_bin" "$OUT/$mod.$1.$t.json"
  done
}
nanoda nanoda "$OUT/$mod.ndjson" "$mod"
if [[ $mode == module ]]; then
  read -ra imps < <(sed -n 's/^\(public \)\?import \+\([A-Za-z0-9_.]*\).*/\2/p' "$(tr . / <<< "$mod").lean" | tr '\n' ' ')
  nanoda nanoda-imports "$OUT/$mod.imports.ndjson" "${imps[@]}"
fi
