import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
import Solidity.Correctness.Elab.KnotStable.HoistStructConditional
import Solidity.Correctness.Elab.KnotStable.HoistConditional

/-!
Allocation floors for user-call arms. The parent must discharge the local
callback obligations from its actual recursive callbacks. This module imports
the immutable Above framework as a joint-integration input.
-/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

open Semantics ElabAgree
open ElabAgree.HoistStructConditional
open ElabAgree.HoistConditional

/-- Keep the actual fresh name when composing a callback floor. -/
private theorem fresh_bind_above {α : Type} (n : Nat) (base : String)
    (f : Var → ElabM α) (hf : ∀ i, Above n (f (.fresh base i))) :
    Above n (freshCapture base >>= f) := by
  intro sc st m b st' m' hn h
  obtain ⟨x, st1, m1, hx, hr⟩ := (bind_ran _ _ _ _ _ _).1 h
  obtain ⟨rfl, rfl, rfl⟩ := freshCapture_ran hx
  exact hf st.2 sc (st.1, st.2 + 1) _ b st' m' (Nat.le_trans hn (Nat.le_succ _)) hr

/-- A loop needs a floor only for members of its actual input list. -/
private theorem forIn_above_mem {α β : Type} (n : Nat) (xs : List α) (init : β)
    (f : α → β → ElabM (ForInStep β))
    (hf : ∀ a ∈ xs, ∀ b, Above n (f a b)) : Above n (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact above_pure _ _
  | cons a xs ih =>
    rw [List.forIn_cons]
    apply above_bind (hf a (List.mem_cons_self ..) init)
    intro step
    cases step with
    | done b => exact above_pure _ _
    | yield b => exact ih b (fun a ha => hf a (List.mem_cons_of_mem _ ha))

variable (C : Contract) [FreshNames]

/-- A member capture needs only its generated declaration callback. -/
theorem fieldCapture_above (n : Nat) (p : List RawStmt → ElabM (SProg C))
    (name : Name) (member : (Name × Ty) × RawExpr)
    (r : MProd (SProg C) (List RawExpr))
    (hp : ∀ i, Above n (p [captureDecl name member
      (toString (Var.fresh (captureBase member.1.2) i))])) :
    Above n (fieldCapture C p name member r) := by
  unfold fieldCapture
  apply fresh_bind_above
  intro i
  exact above_bind (hp i) (fun _ => above_pure _ _)

/-- Both evaluation orders, with exact generated callback shapes. Refusals
before a callback require no successful-run assumption about that callback. -/
theorem structLiteral_above (n : Nat) (p : List RawStmt → ElabM (SProg C))
    (f : String) (args : List RawExpr)
    (fields : C.evalOrder.binaryLeftToRight = true →
      ∀ name, C.structName? f = some name →
      ∀ member ∈ (C.structFields f).zip args, ∀ i, Above n (p [captureDecl name member
      (toString (Var.fresh (captureBase member.1.2) i))]))
    (writes : ∀ i values, Above n (p (finalStmts C f values
      (toString (Var.fresh "mv" i))))) :
    Above n (structLiteral C p f args) := by
  unfold structLiteral
  repeat (any_goals (first
    | with_reducible exact above_pure _ _
    | with_reducible exact above_throw _ _
    | apply writes
    | (apply fieldCapture_above; intro i; apply fields <;> assumption)
    | with_reducible apply fresh_bind_above
    | with_reducible apply above_bind
    | with_reducible apply forIn_above_mem
    | (with_reducible intro _; try dsimp only)
    | split
    | dsimp only))

/-- The actual production struct arm, at its caller scope, complete initial
state and memo. The existing exact arm equality retains the entire output;
only its counter projection is used for the floor conclusion. -/
theorem hoistWith_struct_above (n : Nat) (rc : ElabRec C) (sc : ElabScope)
    (f : String) (args : List RawExpr)
    (generic : Conversion.dedicated f args = false)
    (bytes : (RawExpr.call f args).bytesLit? = none)
    (earlier : (sc.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false)
    (selected : Conversion.select C sc f args = none)
    (hstruct : (sc.funs.all (·.1 != f) && !(C.structFields f).isEmpty) = true)
    (fields : C.evalOrder.binaryLeftToRight = true →
      ∀ name, C.structName? f = some name →
      ∀ member ∈ (C.structFields f).zip args, ∀ i, Above n (rc.elabStmtsP [captureDecl name member
      (toString (Var.fresh (captureBase member.1.2) i))]))
    (writes : ∀ i values, Above n (rc.elabStmtsP (finalStmts C f values
      (toString (Var.fresh "mv" i)))))
    (st st' : ECtx × Nat) (m m' : CallMemo) (out : SProg C × RawExpr)
    (floor : n ≤ st.2)
    (ran : run (hoistWith C rc (.call f args)) sc st m = .ok ((out, st'), m')) :
    n ≤ st'.2 := by
  have eq := struct_entry_run rc sc f args generic bytes earlier selected hstruct
  change hoistWith C rc (.call f args) sc st m = _ at ran
  rw [eq] at ran
  exact structLiteral_above C n rc.elabStmtsP f args fields writes
    sc st m out st' m' floor ran

/-- The actual production continuation after argument hoisting, extracted by
an existing fail-closed elaborator rather than a second evaluator. -/
abbrev userCallResult (rc : ElabRec C) (f : String) (P : SProg C)
    (args : List RawExpr) : ElabM (SProg C × RawExpr) :=
  production_call_result% C, rc, f, (P, args)

/-- The three result callbacks are induction obligations only at their actual
return kind. Storage and memory binders are the production binders. -/
theorem userCallResult_above (n : Nat) (rc : ElabRec C) (f : String)
    (P : SProg C) (args : List RawExpr)
    (scalar : ∀ (sc : ElabScope) g (d : FunDecl) r p i,
      sc.funs.find? (·.1 == f) = some (g, d) → d.ret = some (r, .prim p) →
      Above n (rc.elabCall f args (some (.fresh "se" i, p))
        ((lookupBy r d.widths).getD 256) true))
    (storage : ∀ (sc : ElabScope) g (d : FunDecl) r R i,
      sc.funs.find? (·.1 == f) = some (g, d) → d.ret = some (r, .ref R) →
      d.retStorage = true → Above n (rc.elabStorageCall f args R fun Γ v =>
        pure (.of ((v, .alias R) :: Γ) (.declStorage R (.fresh "sp" i)
          (some (.path (.alias .here)))))))
    (memory : ∀ (sc : ElabScope) g (d : FunDecl) r R i,
      sc.funs.find? (·.1 == f) = some (g, d) → d.ret = some (r, .ref R) →
      d.retStorage = false → Above n (rc.elabMemCall f args R fun Γ v hm =>
        pure (.of ((v, .mem R) :: Γ) (.declMem R (.fresh "mv" i)
          (some (.alias (.var .here hm))) rfl hm)))) :
    Above n (userCallResult C rc f P args) := by
  unfold userCallResult
  repeat (any_goals (first
    | with_reducible exact above_pure _ _
    | with_reducible exact above_throw _ _
    | with_reducible exact nctx_above _
    | with_reducible exact declare_above C _ _ _
    | with_reducible exact declareShape_above _ _ _
    | (with_reducible apply scalar <;> assumption)
    | (with_reducible apply storage <;> assumption)
    | (with_reducible apply memory <;> first | assumption | simp_all only [Bool.not_eq_true])
    | with_reducible apply fresh_bind_above
    | with_reducible apply above_read
    | with_reducible apply above_bind
    | (with_reducible intro _; try dsimp only)
    | split
    | dsimp only))

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
