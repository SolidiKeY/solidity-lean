#!/usr/bin/env bash
# Fetch and build the Lean 4 kernels compared in docs/audits/kernel-bench.md, pinned
# to revisions that read v4.24.0 .olean files. Never a Lake dependency of the core.
# Installs into .lake/kernels/ (git-ignored); set KERNELS_INSTALL=1 to allow the download.
#   cpp-kernel  lean4checker v4.24.0: Lean's own C++ kernel replaying .olean files
#               (the revision scripts/trust/trust-recheck.sh pins)
#   lean4lean   the kernel reimplemented in Lean, last pre-v4.26 commit + lean4lean.patch
#   nanoda      independent Rust kernel + nanoda.patch, fed by lean4export v4.24.0
# Patches: nanoda.patch maps string literals to `String.mk` when the export has no
# `String.ofList` (Lean <= 4.24, as the C++ kernel does) and prints per-declaration
# times under NANODA_TRACE=1. lean4lean.patch ports it to v4.24 (private
# `ImportedModule.mainModule?`), backports upstream's `--fresh` fixes (import the
# module, `stage₁ := false`, no quot check), raises its 1000-step unfolding fuel, and
# with --compare prints lean4lean's and the C++ kernel's time for every declaration.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
here=scripts/bench/kernels
dir=${KERNELS_DIR:-$PWD/.lake/kernels}
export PATH="$HOME/.elan/bin:$PATH"
fetch() { # name url rev
  local d="$dir/$1"
  if [[ ! -d "$d/.git" ]]; then
    [[ ${KERNELS_INSTALL:-0} == 1 ]] || { echo "$1 missing in $dir; rerun with KERNELS_INSTALL=1 to download it" >&2; exit 2; }
    git init -q "$d"; git -C "$d" fetch -q --depth=1 "$2" "$3"; git -C "$d" checkout -q --detach FETCH_HEAD
  fi
  [[ $(git -C "$d" rev-parse HEAD) == "$3" ]] || { echo "$1: revision mismatch" >&2; exit 2; }
}
fetch lean4checker https://github.com/leanprover/lean4checker.git da26eb05e9959402afcb9bd6dfe5dc4f700f70d6
fetch lean4export  https://github.com/leanprover/lean4export.git  f7f95b22c1bff79cfbec7f32c13ced73a1b4fdcd
fetch lean4lean    https://github.com/digama0/lean4lean.git       4faf51403bc4cb35cf6666d91fc9c938ae46d3aa
fetch nanoda_lib   https://github.com/ammkrn/nanoda_lib.git       7aa17cf6d5aca6a298db935f5a317076db2d1e25
patch_once() { # repo patch
  git -C "$dir/$1" apply --check "$PWD/$here/$2" 2>/dev/null && git -C "$dir/$1" apply "$PWD/$here/$2" || \
    git -C "$dir/$1" apply --reverse --check "$PWD/$here/$2" || { echo "$2 does not apply" >&2; exit 2; }
}
patch_once lean4lean lean4lean.patch
patch_once nanoda_lib nanoda.patch
for d in lean4checker lean4export; do cmp -s lean-toolchain "$dir/$d/lean-toolchain" || { echo "$d toolchain mismatch" >&2; exit 2; }; done
(cd "$dir/lean4checker" && lake build lean4checker)
(cd "$dir/lean4export" && lake build lean4export)
(cd "$dir/lean4lean" && lake build lean4lean)
(cd "$dir/nanoda_lib" && cargo build --release)
echo "kernels ready in $dir"
