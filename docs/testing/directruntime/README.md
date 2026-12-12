# Direct-runtime native/browser wrappers

Scripts under `tests/directruntime-20261104/native-browser/` are review
artifacts, not replay launchers. They need external pinned sources, toolchains,
caches and request journals, and keep their original `.lake` paths; a present
wrapper does not show that its inputs exist or that its checks pass today.
Recorded failures and timing stops stay open; do not rerun a stopped workload
unchanged. Heavy checks need the writer lock, a 12 GiB no-swap scope, one job
and `LEAN_NUM_THREADS=1`. Raw results go to the coordination evidence.

- `environment/`: snapshot wrappers indexed by `wrapper-index.json`. Check them
  read-only with `python3 tests/directruntime-20261104/native-browser/environment/verify-wrapper-index.py`
  (add `--archive PATH` to compare with the sealed archive).
  `known-stack-continuation.py` allows a browser-gate continuation only for the
  one reviewed stack overflow; the gate still reports FAIL.
- `readbounds/`: build, closure, axiom and functional-check wrappers. The
  closure audit needs `--baseline-evidence-dir DIR` (or
  `NATIVE_BROWSER_BASELINE_EVIDENCE`) holding the original receipts, which
  `baseline-inputs.py` checks by hash.
- `h109/`: sources for a planned serial slow-example runner. It is a design,
  not an executable measurement runner; the full pre-use contract is in Git
  history (`docs/testing/directruntime/native-browser-runner-design.md` at
  `a0fd075a7`).
