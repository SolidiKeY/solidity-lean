#!/usr/bin/env bash
set -uo pipefail
usage() { echo "usage: gate.sh per-file FILE... | touched | checkpoint | full" >&2; exit 2; }
[ $# -gt 0 ] || usage
mode=$1; shift
case "$mode" in per-file) [ $# -gt 0 ] || usage;; touched|checkpoint|full) [ $# -eq 0 ] || usage;; *) usage;; esac
root=$(git rev-parse --show-toplevel) || exit 2
# Every Lake call below uses a private copy of Lake's artifact cache: Lake rewrites a shared
# artifact in place, which kills a Lean process that has it mapped (H12608). The session owns
# the copy and removes it when this script ends. A tree without a lakefile has nothing to build.
isolate=scripts/coord-tools/lake-cache-isolate.py
if [ -f "$root/lakefile.toml" ] && [ -z "${LAKE_CACHE_ISOLATION:-}" ]; then
  exec python3 -B "$root/$isolate" session -- bash "${BASH_SOURCE[0]}" "$mode" "$@"
fi
lake_session=${LAKE_CACHE_ISOLATION:-}; unset LAKE_CACHE_ISOLATION
# Opt-in heartbeat ratchet (H1076); unset so the test gates of checks-fast do not inherit it.
heartbeats=${GATE_HEARTBEATS:-0}; unset GATE_HEARTBEATS
# Opt-in oracle ratchet (or1-oracle-ratchet); unset for the same reason.
oracle=${GATE_ORACLE:-0}; unset GATE_ORACLE
# Opt-in size ratchet (ec4-size-ratchet, H13937); unset for the same reason.
size_ratchet=${GATE_SIZE_RATCHET:-0}; unset GATE_SIZE_RATCHET
logs=${GATE_LOGS:-$(mktemp -d "${TMPDIR:-/tmp}/coord-gates.XXXXXXXX")}; mkdir -p "$logs" || exit 2
logs=$(cd "$logs" && pwd); : > "$logs/gates.tsv"
git rev-parse HEAD > "$logs/HEAD" || exit 2
if [ "$mode" = per-file ]; then
  # FILE paths are relative to the caller's directory; gates run from the root.
  files=(); here=$(pwd -P)
  for file in "$@"; do
    if [ "$here" = "$(cd "$root" && pwd -P)" ]; then files+=("$file"); else files+=("$(realpath -m -s --relative-to="$root" -- "$file")"); fi
  done
fi
cd "$root" || exit 2
# Side-channel only: commands retain their existing foreground execution and routes.
# No traps and no process signalling: the observer exits on gate identity loss.
: > "$logs/process-stages.nul"
gate_process_pid=$BASHPID
gate_process_stat=
IFS= read -r gate_process_stat < "/proc/$gate_process_pid/stat" || :
python3 -B scripts/coord-tools/gate-process-receipt.py "$gate_process_pid" "$logs" "$gate_process_stat" >"$logs/process-observer.log" 2>&1 < /dev/null &
process_event() {
  printf '%s\0' "$1" "${index:-0}" "${name:-}" "${attempt:-}" "$2" "${EPOCHREALTIME:-unknown}" "${cmd:-}" >> "$logs/process-stages.nul" || :
}
failed=0; index=0
# isolated OPTIONS COMMAND...: OPTIONS name what COMMAND builds ("" for a plain `lake build`
# or `lake lean`, which say so themselves). gates.tsv records COMMAND alone.
isolated() {
  local options=$1; shift
  if [ -z "$lake_session" ]; then "$@"; return; fi
  # shellcheck disable=SC2086
  LAKE_CACHE_ISOLATION=$lake_session python3 -B "$isolate" step $options -- "$@"
}
run_gate() {
  local name=$1; shift
  local runner=()
  if [ "$1" = isolated ]; then runner=(isolated "$2"); shift 2; fi
  index=$((index+1)); local log="$logs/$index.log" start end seconds status cmd attempt=1 command_status
  printf -v cmd "%q " "$@"; start=$(date +%s)
  process_event start ""
  if "${runner[@]}" "$@" >"$log" 2>&1; then
    process_event end 0
    status=PASS
  else
    command_status=$?; process_event end "$command_status"
    status=FAIL
    # Retry only failed build steps with the observed shared-cache SIGBUS marker.
    case "$name" in
      build-touched|library|examples|run-lean|lean:*)
        if grep -Fq -- 'Lean exited with code 135' "$log"; then
          if ! cp -- "$log" "$log.first"; then
            failed=1
            printf "FAIL %s log-preservation %s\n" "$name" "$log" >&2
            return 1
          fi
          echo "RETRY-SIGBUS $name" | tee -a "$log"
          attempt=2; process_event start ""
          if "${runner[@]}" "$@" >>"$log" 2>&1; then
            process_event end 0; status=PASS
          else
            command_status=$?; process_event end "$command_status"
          fi
        fi;;
    esac
    [ "$status" = PASS ] || failed=1
  fi
  end=$(date +%s); seconds=$((end-start))
  printf "%s %s %ss %s\n" "$status" "$name" "$seconds" "$log"
  printf "%s\t%s\t%s\t%s\t%s\n" "$status" "$name" "$seconds" "$log" "$cmd" >> "$logs/gates.tsv"
}
build_touched() {
  local base=${GATE_BASE:-origin/master}; local targets
  rm -f "$logs/core" "$logs/core.split"
  targets=$(GATE_CORE_FILE="$logs/core" GATE_MODE="$mode" python3 - "$base" <<'PY'
import os,pathlib,re,subprocess,sys
base=sys.argv[1]
def git(*args): return subprocess.check_output(["git",*args],text=True).splitlines()
merge=git("merge-base",base,"HEAD")[0]
files=set(git("diff","--name-only","--no-renames",merge,"--")) | set(git("ls-files","--others","--exclude-standard"))
def eligible(p):
    return p == "Solidity.lean" or (p.startswith("Solidity/") and p.endswith(".lean") and not p.startswith("Solidity/Scratch/"))
mods={}
for p in pathlib.Path("Solidity").rglob("*.lean"):
    if not eligible(str(p)): continue
    mods[str(p)[:-5].replace("/",".")]=[line.split()[1] for line in p.read_text(errors="replace").splitlines() if line.startswith("import ") and len(line.split())>1]
rev={}
for m,imports in mods.items():
    for dep in imports: rev.setdefault(dep,set()).add(m)
touched={p[:-5].replace("/",".") for p in files if eligible(p)}
out=set(touched); stack=list(out)
while stack:
    for m in rev.get(stack.pop(),()):
        if m not in out: out.add(m); stack.append(m)
# The examples, the TestSuite and the corpus are their own libraries: a lane
# builds the dependents it touched among them only when it touches the core
# (Syntax, Semantics, Calculus) or sets GATE_EXAMPLES=1 (docs/contributing.md).
core=any("." in m and m.split(".")[1] in ("Syntax","Semantics","Calculus") for m in touched) or "SolidityExamples.lean" in files
wide=core or os.environ.get("GATE_EXAMPLES")=="1"
leaf=lambda m: "." in m and m.split(".")[1] in ("Examples","TestSuite","Corpus")
# what a touched example, TestSuite or corpus module reaches among those leaves
leafs={m for m in touched if leaf(m)}; stack=list(leafs)
while stack:
    for m in rev.get(stack.pop(),()):
        if leaf(m) and m not in leafs: leafs.add(m); stack.append(m)
out={m for m in out if wide or m in leafs or not leaf(m)}
# pk1-verifier-package-split: a change whose Lean files are all verifier modules (the import
# closure of the SolidityVerifier roots, register.sh) and that leaves the build configuration
# alone builds its verifier importers only; GATE_SPLIT=0 builds every importer as before.
split=""
VERIFIER_ROOTS=("SolidityVerifier","SolidityVerifierExamples","SolidityVerifierControls","SolkeyTestSuite","SolidityCorpus")
if os.environ.get("GATE_SPLIT","1")!="0" and all(pathlib.Path(r+".lean").is_file() for r in VERIFIER_ROOTS):
    def root_imports(r): return [line.split()[1] for line in pathlib.Path(r+".lean").read_text(errors="replace").splitlines() if line.startswith("import ") and len(line.split())>1]
    verifier=set(VERIFIER_ROOTS); stack=[i for r in VERIFIER_ROOTS for i in root_imports(r)]
    while stack:
        m=stack.pop()
        if m in verifier: continue
        verifier.add(m); stack.extend(mods.get(m,()))
    # The slow examples stay in their own library; those importing only verifier modules count.
    slow=set(root_imports("SoliditySlowExamples")) if pathlib.Path("SoliditySlowExamples.lean").is_file() else set()
    grew=True
    while grew:
        grew=False
        for m in sorted(slow-verifier):
            if m in mods and {i for i in mods[m] if i in mods}<=verifier: verifier.add(m); grew=True
    # Generated roots only register modules (register.sh --check gates them): a new
    # verifier module also changes the default roots without making the change wider.
    generated={"Solidity","SolidityExamples","SolidityControls","SoliditySlowExamples","Solidity.Goals",
               "SolidityCompiler","SolidityCompilerExamples","SolidityCompilerControls"}
    lean={p[:-5].replace("/",".") for p in files if p.endswith(".lean")}-generated
    config={"lakefile.toml","lean-toolchain","lake-manifest.json"}
    # A compiler-classified module the verifier closure still reaches (a crossing,
    # Solidity/Controls/VerifierPackageImports.lean) keeps every importer.
    spec=pathlib.Path("Solidity/Controls/VerifierPackageImports.lean")
    block=re.search(r"def compilerRoots[^=]*:=\s*\[([^\]]*)\]",spec.read_text()) if spec.is_file() else None
    compiler=re.findall(r'"([^"]+)"',block[1]) if block else []
    crossing=any(m==c or m.startswith(c+".") for m in lean for c in compiler)
    if block and lean and lean<=verifier and not crossing and not files&config:
        split="verifier"; out&=verifier
# H109: checkpoint never builds the slow library, including transitive importers.
if os.environ.get("GATE_MODE") == "checkpoint":
    slow={line.split()[1] for line in pathlib.Path("SoliditySlowExamples.lean").read_text().splitlines() if line.startswith("import ")}
    out.difference_update(slow)
    # t2-controls-off-path: nor the SolidityControls library (built by full).
    ctl=pathlib.Path("SolidityControls.lean")
    if ctl.is_file():
        out.difference_update(l.split()[1] for l in ctl.read_text().splitlines() if l.startswith("import "))
print(" ".join(sorted(m for m in out if pathlib.Path(m.replace(".","/")+".lean").is_file())))
open(os.environ["GATE_CORE_FILE"],"w").write("core" if core else "")
open(os.environ["GATE_CORE_FILE"]+".split","w").write(split)
PY
) || return 1
  [ ! -s "$logs/core.split" ] || echo "split: verifier-only change; building verifier importers only (GATE_SPLIT=0 builds all)"
  echo "targets: ${targets:-none}"
  [ -n "$targets" ] || return 0
  if [ "$heartbeats" = 1 ] && [ "$mode" = touched ]; then
    # The same build; each module Lean compiles also records its heartbeats.
    LAKE_CACHE_ISOLATION=$lake_session LEAN_NUM_THREADS=1 python3 -B scripts/heartbeats/library/ratchet.py build "$logs/heartbeats" $targets
  else
    LEAN_NUM_THREADS=1 isolated "" lake build $targets
  fi
}
if [ "$mode" = per-file ]; then
  for file in "${files[@]}"; do run_gate "lean:$file" isolated "" lake lean "$file" -- --tstack=131072; done
else
  # Merge pre-gates use touched mode: reject the prospective tree before builds.
  run_gate layers node scripts/check-layers.mjs
  run_gate private-paths bash scripts/check-private-paths.sh
  run_gate evidence-files bash scripts/check-evidence-files.sh
  # CI's `checks` job runs this same script (.github/workflows/lean.yml), so a
  # tree that passes the gate cannot turn `checks` red.
  run_gate checks-fast bash scripts/ci/checks-fast.sh
  # The workflow steps a merge adds or changes, run on the merged tree as CI would (Lean steps
  # skipped); its changed tests and validators only print (scripts/hygiene/run_changed.py).
  if [ "$mode" = touched ] && [ -f scripts/hygiene/run_changed.py ]; then
    run_gate run-changed python3 -B scripts/hygiene/run_changed.py --block workflow --validators \
      --base "$(git merge-base "${GATE_BASE:-origin/master}" HEAD)" --head HEAD
  fi
  # A factory task step's write scope (GATE_TASK_SCOPE, set by the factory pre-gate for task lanes).
  if [ "$mode" = touched ] && [ -n "${GATE_TASK_SCOPE:-}" ]; then
    run_gate task-scope bash scripts/coord-tools/task-gate.sh scope
  fi
  # t2-controls-off-path: every *Controls module in exactly one root, moved ones unreachable.
  run_gate controls-roots python3 scripts/coord-tools/controls-classify.py --check
  # bp1-statement-first: open stubs under Solidity/Goals/Stubs/ are one theorem per file, signature
  # fixed since the merge base; after the build, no goal and no proof a goal names reaches one.
  if [ -d Solidity/Goals ]; then
    run_gate stub-layout node scripts/coord-tools/statement-first.mjs layout
  fi
  # Size ratchet (ec4-size-ratchet), opt-in: no area of Solidity/ grows unless the change names
  # an open @[goal].
  if [ "$size_ratchet" = 1 ]; then
    run_gate size-ratchet isolated "--target Solidity.Goals.EndCleanup" python3 -B scripts/coord-tools/size-ratchet.py check
  fi
  [ "$failed" -eq 0 ] || { process_event gate-end "$failed"; exit "$failed"; }
  [ "$heartbeats" != 1 ] || rm -rf "$logs/heartbeats"  # a reused GATE_LOGS: no old records
  run_gate build-touched build_touched
  if [ -d Solidity/Goals ] && [ "$failed" -eq 0 ]; then
    stub_slow=0; [ "$mode" != full ] || stub_slow=1  # H109: only full builds the slow examples
    run_gate stub-closure isolated --stubs env STUB_SLOW="$stub_slow" node scripts/coord-tools/statement-first.mjs closure
  fi
  # A factory task step's done test: its target is proved (GATE_TASK_GOAL, set for task lanes).
  if [ "$mode" = touched ] && [ -n "${GATE_TASK_GOAL:-}" ] && [ "$failed" -eq 0 ]; then
    run_gate task-goal isolated --task-goal bash scripts/coord-tools/task-gate.sh goal
  fi
  # Checking-speed ratchet (scripts/heartbeats/library/ratchet.py), opt-in: the factory sets
  # it. Fails when a rebuilt module exceeds its heartbeat baseline by more than the tolerance.
  if [ "$heartbeats" = 1 ] && [ "$mode" = touched ] && [ "$failed" -eq 0 ]; then
    LAKE_CACHE_ISOLATION=$lake_session run_gate heartbeats python3 -B scripts/heartbeats/library/ratchet.py check "$logs/heartbeats"
  fi
  # Statement-level duplicates and changes (scripts/decl-index/decl_index.py), opt-in because
  # a checkpoint indexes the whole library (about 4 min, 5 GB): the factory sets it.
  if [ "${GATE_DECL_INDEX:-0}" = 1 ] && [ "$mode" = touched ] && [ "$failed" -eq 0 ]; then
    run_gate decl-index isolated --changed python3 -B scripts/decl-index/decl_index.py gate touched
  fi
  # Oracle ratchet (or1-oracle-ratchet), opt-in: solc/EVM and semanticTests vs the committed baseline.
  if [ "$oracle" = 1 ]; then run_gate oracle isolated "--target Solidity.Goals.OracleRatchetGated --target Solidity.Tools.Upstream" env GATE_ORACLE=1 bash scripts/oracle-ratchet/gate.sh; fi
  if [ "$mode" != touched ]; then
    if [ "$mode" = full ]; then
      # H134: each slow example under its own 600 s one-core budget, as in CI
      # (after the libraries it imports); run-lean.sh then finds them built.
      run_gate library isolated "" lake build Solidity SolidityExamples SolidityControls
      if [ "${GATE_DECL_INDEX:-0}" = 1 ] && [ "$failed" -eq 0 ]; then
        run_gate decl-index isolated "--target Solidity" python3 -B scripts/decl-index/decl_index.py gate full
      fi
      run_gate slow-examples isolated "--target SoliditySlowExamples --target hbcollect" bash scripts/ci/build-slow-examples.sh
      run_gate run-lean isolated "--defaults --target SolkeyTestSuite --target SoliditySlowExamples" bash run-lean.sh
    else
      # A checkpoint builds the library alone; a lane touching the core also
      # builds the examples and the TestSuite (`docs/contributing.md`).
      # A verifier-only change (build-touched wrote core.split) builds the verifier roots.
      if [ -s "$logs/core.split" ]; then
        run_gate library isolated "" lake build +SolidityVerifier
      else
        run_gate library isolated "" lake build Solidity
      fi
      if [ "${GATE_DECL_INDEX:-0}" = 1 ] && [ "$failed" -eq 0 ]; then
        run_gate decl-index isolated "--target Solidity" python3 -B scripts/decl-index/decl_index.py gate checkpoint
      fi
      if [ -s "$logs/core" ] || [ "${GATE_EXAMPLES:-0}" = 1 ]; then
        if [ -s "$logs/core.split" ]; then
          run_gate examples isolated "" lake build +SolidityVerifierExamples SolkeyTestSuite
        else
          run_gate examples isolated "" lake build SolidityExamples SolkeyTestSuite
        fi
      fi
    fi
    # trust, roots, fragments, doc-paths and axiom-pins ran in checks-fast.
    run_gate orphans node scripts/check-orphans.mjs
    run_gate p16-generated python3 -B scripts/h62/item1/p16-generator/check.py
  fi
  if [ "$mode" = full ]; then
    run_gate testsuite bash scripts/check-testsuite.sh
    run_gate corpus isolated "--target SolidityCorpus" bash scripts/check-corpus.sh
    run_gate automatic-strict node scripts/check-automatic.mjs --strict
  fi
fi
process_event gate-end "$failed"
exit "$failed"
