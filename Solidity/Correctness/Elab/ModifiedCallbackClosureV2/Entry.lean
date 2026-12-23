import Solidity.Correctness.Elab.ModifiedCallbackClosureV2.Hoist

/-! # Statement preprocessing and the statement entry refine with their callbacks -/

namespace Solidity.ElabRefine

open Solidity Semantics ElabAgree

variable {C : Contract} [FreshNames] {b : String} {sc : ElabScope}

omit [FreshNames] in
/-- The statement map threads its captures through refining callbacks. -/
theorem up_mapExprsM {σ : Type} (f g : RawExpr → StateT σ ElabM RawExpr) (s : RawStmt)
    (h : ∀ e t, Up b sc ((f e).run t) ((g e).run t)) (t : σ) :
    Up b sc ((s.mapExprsM f).run t) ((s.mapExprsM g).run t) := by
  have hb {α β : Type} {x y : StateT σ ElabM α} {k l : α → StateT σ ElabM β}
      (hx : ∀ t, Up b sc (x.run t) (y.run t)) (hk : ∀ a t, Up b sc ((k a).run t) ((l a).run t))
      (t : σ) : Up b sc ((x >>= k).run t) ((y >>= l).run t) := by
    simp only [StateT.run_bind]
    exact up_bind (hx t) fun p _ => hk p.1 p.2
  have hl {α β : Type} (f g : α → StateT σ ElabM β) (xs : List α)
      (h : ∀ a t, Up b sc ((f a).run t) ((g a).run t)) (t : σ) :
      Up b sc ((xs.mapM f).run t) ((xs.mapM g).run t) := by
    induction xs generalizing t with
    | nil => exact up_refl _ _ _
    | cons a as ih =>
      simp only [List.mapM_cons]
      exact hb (h a) (fun _ => hb ih fun _ _ => up_refl _ _ _) t
  have ho {α β : Type} (f g : α → StateT σ ElabM β) (x : Option α)
      (h : ∀ a t, Up b sc ((f a).run t) ((g a).run t)) (t : σ) :
      Up b sc ((x.mapM f).run t) ((x.mapM g).run t) := by
    cases x with
    | none => exact up_refl _ _ _
    | some a =>
      simp only [Option.mapM, ← bind_pure_comp]
      exact hb (h a) (fun _ _ => up_refl _ _ _) t
  cases s <;> try cases ‹Option RawTy›
  all_goals simp only [RawStmt.mapExprsM, RawLoopSpec.mapM]
  all_goals revert t
  all_goals repeat' first
    | exact fun _ => up_refl _ _ _
    | exact h _
    | (refine hb ?_ fun _ => ?_)
    | (refine hl _ _ _ fun _ => ?_)
    | (refine ho _ _ _ fun _ => ?_)

/-- **Statement preprocessing** refines with its callbacks. -/
theorem hoistStmtWith_up {rc rd : ElabRec C} (h : RecUp C b sc rc rd) (s : RawStmt) :
    Up b sc (hoistStmtWith C rc s) (hoistStmtWith C rd s) := by
  cases s
  all_goals (unfold hoistStmtWith; show Up b sc _ _; up_run)
  all_goals first
    | up_field h
    | exact eagerArgsWith_up h.hoist _ _ _
    | (refine up_mapExprsM _ _ _ (fun e t => ?_) _
       simp only [StateT.run_bind, liftM, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
       exact up_bind (h.hoist e) fun _ _ => up_refl _ _ _)

/-- **The statement entry** refines with its callbacks. -/
theorem elabStmtPWith_up {rc rd : ElabRec C} (h : RecUp C b sc rc rd) (s : RawStmt) :
    Up b sc (elabStmtPWith C rc s) (elabStmtPWith C rd s) := by
  unfold elabStmtPWith
  up_run
  all_goals up_field h

end Solidity.ElabRefine
