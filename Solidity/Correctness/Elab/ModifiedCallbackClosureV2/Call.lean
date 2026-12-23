import Solidity.Correctness.Elab.ModifiedCallbackClosureV2.Refine

/-! # The call arm refines with its dispatch callbacks -/

namespace Solidity.ElabRefine

open Solidity Semantics ElabAgree

variable {C : Contract} [FreshNames] {b : String} {sc : ElabScope}

variable {rc rd : ElabRec C} {f : String} {args : List RawExpr} {res : Option (Var × PrimTy)}
  {resW : Nat} {targets ctor resNew selfFrame : Bool}

/-- **The call arm** refines with its dispatch callbacks, reached only by a call
through a value; the callee's body, at its own scope, agrees exactly. -/
theorem elabCallRetCore_up
    (hm : (!ctor && f == callValueName) = true ∨ (!ctor && sc.funs.all (·.1 != f)) = true →
      ∀ h ty as, Up b sc (rc.fnMemoryDispatch h ty as) (rd.fnMemoryDispatch h ty as))
    (hv : (!ctor && f == callValueName) = true → ∀ h as,
      Up b sc (rc.callValue h as res resW resNew) (rd.callValue h as res resW resNew))
    (hd : (!ctor && sc.funs.all (·.1 != f)) = true → ∀ ty,
      Up b sc (rc.fnDispatch f ty args res resW resNew) (rd.fnDispatch f ty args res resW resNew))
    (hin : ∀ sc' body, sc'.top = false → sc'.recs = sc.recs →
      (ctor = true ∨ ∃ i, sc.funs.findIdx? (·.1 == f) = some i ∧ sc'.funs = sc.funs.take i) →
      Agree sc' (rc.elabStmtsP body) (rd.elabStmtsP body))
    (hfr : isRecursiveC C f = true → sc.recs.find? (·.name == f) = none →
      ∀ (rf : RecFrame) (sc' : ElabScope) body, rf.name = f → sc'.top = false →
        sc'.recs = rf :: sc.recs → Agree sc' (rc.elabStmtsP body) (rd.elabStmtsP body)) :
    Up b sc (elabCallRetWith C rc f args res resW targets ctor resNew selfFrame)
      (elabCallRetWith C rd f args res resW targets ctor resNew selfFrame) := by
  unfold elabCallRetWith
  up_run
  unfold elabCallRetCore
  up_run 2
  all_goals first
    | exact hd ‹_› _
    | exact hv ‹_› _ _
    | exact hm (.inl ‹_›) _ _ _
    | exact hm (.inr ‹_›) _ _ _
    | (apply up_of_agree; apply inlinedBody_agree; intro body k₁ _
       exact hin _ _ rfl rfl (Or.inl ‹ctor = true›))
    | (apply up_of_agree; apply inlinedBody_agree; intro body k₁ _
       exact hin _ _ rfl rfl (Or.inr ⟨_, ‹_ = some _›, rfl⟩))
    | contradiction
    | exact (frame_ctor ‹ctor = true› ‹(!ctor && _) = true›).elim
    | (obtain ⟨h1, h2⟩ := frame_facts C ‹¬ctor = true› ‹none = _› ‹(!ctor && _) = true›
       funext n bt
       dsimp only
       rw [(hfr h1 h2 _ _ _ rfl rfl rfl).runFrom])

end Solidity.ElabRefine
