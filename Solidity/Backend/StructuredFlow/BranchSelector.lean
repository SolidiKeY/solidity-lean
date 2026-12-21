import Solidity.Evm.Machine

/-! Target selector over the EVM instruction semantics. A condition prefix
may have effects; callers supply the condition/body compilation and
representation facts at the post-condition machine. Nonzero body skips are preserved, never silently interpreted as source return.
-/
namespace Solidity.Backend.StructuredFlow.Branch
open Solidity.Evm

/-- Existing relative-jump shape, with arbitrary already-emitted arm code. -/
def emit (condition left right : List Instr) : List Instr :=
  condition ++ ([.iszero, .jumpi (left.length + 1)] ++
    (left ++ ([.jump right.length] ++ right)))

/-- False selects the entire right outcome, including an escaping skip.
-/
theorem false_run {condition left right : List Instr} {initial post : Machine}
    (test : run condition initial = .ok (post.push (.val (bword false))) 0) :
    run (emit condition left right) initial = run right post := by
  unfold emit
  rw [run_append_ok test]
  rw [run_append_skip (m' := post) (k := left.length + 1) rfl,
    exec_skip_append]
  rfl

/-- True executes the left code and retains its pending skip. -/
theorem true_run {condition left right : List Instr} {initial post : Machine}
    (test : run condition initial = .ok (post.push (.val (bword true))) 0) :
    run (emit condition left right) initial =
      (run left post).bind (fun next skip => exec ([.jump right.length] ++ right) skip next) := by
  unfold emit
  rw [run_append_ok test]
  rw [run_append_skip (m' := post) (k := 0) rfl]
  rw [exec_append]
  rfl

/-- Normally completing left code skips the entire right arm. -/
theorem true_success {condition left right : List Instr} {initial post final : Machine}
    (test : run condition initial = .ok (post.push (.val (bword true))) 0)
    (body : run left post = .ok final 0) :
    run (emit condition left right) initial = .ok final 0 := by
  rw [true_run test, body]
  change exec right right.length final = .ok final 0
  exact exec_length right final


theorem true_pending_skip {condition left right : List Instr}
    {initial post final : Machine} {skip : Nat}
    (test : run condition initial = .ok (post.push (.val (bword true))) 0)
    (body : run left post = .ok final (skip + 1)) :
    run (emit condition left right) initial = exec right skip final := by
  rw [true_run test, body]
  rfl


end Solidity.Backend.StructuredFlow.Branch
