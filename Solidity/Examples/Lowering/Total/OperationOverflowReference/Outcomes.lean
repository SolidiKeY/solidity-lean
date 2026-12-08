import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Outcomes

namespace Solidity.Examples.Lowering.Total.OperationOverflowReference.Outcomes
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference
open Candidate

example (E : Env) (f g : CheckFailure E) :
    StageHalt.source .timeout ≠ .refused f ∧ StageHalt.source .timeout ≠ .assertion g ∧
      StageHalt.refused f ≠ .assertion g :=
  ⟨source_ne_refused .timeout f, source_ne_assertion .timeout g, refused_ne_assertion f g⟩

example (E : Env) (a : α) (s : StageState E Γ) :
    (pure a : SM E Γ α).run s = (.ok a, s) := sm_pure_run a s

example (E : Env) (h : StageHalt E) (s : StageState E Γ) :
    (SM.halt h : SM E Γ α).run s = (.error h, s) := sm_halt_run h s

example (E : Env) (r : R α) (s : StageState E Γ) :
    (SM.liftSource r).run s = (r.mapError StageHalt.source, s) := sm_liftSource_run r s

theorem bind_run_control (E : Env) (m : SM E Γ α) (k : α → SM E Γ β) (s : StageState E Γ) :
    (m >>= k).run s = match m.run s with
      | (.ok a, reached) => (k a).run reached
      | (.error h, reached) => (.error h, reached) := by
  rw [sm_bind_run]
  rcases m.run s with ⟨r, reached⟩
  cases r <;> rfl

example (E : Env) (m : SM E Γ α) (k : α → SM E Γ β) (s t : StageState E Γ)
    (h : StageHalt E) (hr : m.run s = (.error h, t)) :
    (m >>= k).run s = (.error h, t) := sm_bind_error m k s t h hr

example (E : Env) (m : SM E Γ α) (k : α → SM E Γ β) (s t : StageState E Γ)
    (a : α) (hr : m.run s = (.ok a, t)) :
    (m >>= k).run s = (k a).run t := sm_bind_ok m k s t a hr

/-- Every halt retains the full state reached before it and skips the later update. -/
example (E : Env) (s t u : StageState E Γ) (h : StageHalt E) :
    ((do set t; SM.halt (α := Unit) h; set u) : SM E Γ Unit).run s = (.error h, t) := rfl

/-- Pure Source injection preserves the exact revert payload. -/
example (E : Env) (s : StageState E Γ) (payload : Solidity.Roadmap.Bytes) :
    (SM.liftSource (.error (.revert payload)) : SM E Γ Unit).run s =
      (.error (.source (.revert payload)), s) := rfl

/-- A normal result owns successor locals even when a pending initializer has no narrow value. -/
theorem pending_normal_control (E : Env) :
    let t : IntTy := ⟨false, 8, by decide⟩
    let v : Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.SVal E.layout (.int t) := .wideInt false (.int 256 (by decide))
    let result : StageOut E [] [.int t] := .normal (.cons v .nil)
    match result with
    | .normal l => l.get .here = v
    | _ => False := rfl

end Solidity.Examples.Lowering.Total.OperationOverflowReference.Outcomes
