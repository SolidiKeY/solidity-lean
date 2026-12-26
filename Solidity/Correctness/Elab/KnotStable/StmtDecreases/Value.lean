import Solidity.Correctness.Elab.KnotStable.StmtDecreases.AnyHoist
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Settled

/-! Hoisting a right-hand side with its top operation left in place, and the final arm
of a value declaration bound to no call. -/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2 StmtTraceExistence ElabControlProof

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- Hoisting `e` with its top operation kept reaches only `B` sites. -/
abbrev TopHoists (k : DecodeKnot C) (B : DecodeSite → Prop) (sc : ElabScope) (e : RawExpr) : Prop :=
  ∀ st memo, Below C k B (fun K => hoistTopWith C (callBodyRec C K).hoist e) sc st memo

theorem binop_hoists (op : BinOp) {a b : RawExpr} {sc : ElabScope} (ha : Hoists k B sc a)
    (hb : Hoists k B sc b) (st memo) :
    Below C k B (fun K => hoistBinopWith C (callBodyRec C K).hoist op a b) sc st memo := by
  have pair {a b} (ha : Hoists k B sc a) (hb : Hoists k B sc b) (st memo) :
      Below C k B (fun K => hoistPairWith C (callBodyRec C K).hoist a b) sc st memo := by
    unfold hoistPairWith
    refine .bind (ha _ _) fun _ _ _ _ => ?_
    repeat' first
      | exact .const _ _ _ _
      | exact .bind (hb _ _) fun _ _ _ _ => .const _ _ _ _
      | refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
      | refine .ite (fun _ => ?_) fun _ => ?_
  unfold hoistBinopWith
  exact .ite (fun _ => .bind (pair ha hb _ _) fun _ _ _ _ => .const _ _ _ _)
    fun _ => .bind (pair hb ha _ _) fun _ _ _ _ => .const _ _ _ _

/-- The hoisted top operation, from the folded expression and its operands. -/
theorem top_hoists {e : RawExpr} {sc : ElabScope}
    (own : ∀ e', e.foldConst = .ok e' → Hoists k B sc e' ∧
      ∀ a ∈ HoistCallTailDecreases.operands e', Hoists k B sc a) : TopHoists k B sc e := by
  · intro st memo
    unfold hoistTopWith
    refine .bind (.const _ _ _ _) fun e' _ _ run => ?_
    obtain ⟨fact, same⟩ := lift_ok (sc := sc) run
    cases same
    obtain ⟨whole, parts⟩ := own e' fact
    cases e' with
    | binop op a b =>
      have top := binop_hoists op (parts a (by simp [HoistCallTailDecreases.operands]))
        (parts b (by simp [HoistCallTailDecreases.operands]))
      repeat' first
        | exact whole _ _
        | exact top _ _
        | refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
        | refine .ite (fun _ => ?_) fun _ => ?_
    | unop op a =>
      exact .bind (parts a (by simp [HoistCallTailDecreases.operands]) _ _) fun _ _ _ _ => .const _ _ _ _
    | _ => exact whole _ _

/-- Keeping the top operation of a settled expression leaves no call either. -/
theorem top_settled (k : DecodeKnot C) (e : RawExpr) (h : settled e = true) :
    Obs (hoistTopWith C (callBodyRec C k).hoist e) fun out => isCall out.2 = false := by
  unfold hoistTopWith
  refine obs_bind (P := fun e' => settled e' = true) (obs_lift fun _ fact => settled_fold h fact) fun e' form => ?_
  have whole := hoist_settled k e' form
  cases e' with
  | binop op a b =>
    refine obs_any fun _ => obs_any fun _ => ?_
    dsimp only
    split
    · exact whole
    · exact binop_settled _ _ _ _
  | unop op a => exact obs_any fun _ => obs_pure rfl
  | _ => exact whole

/-- The final arm of a value declaration bound to no call calls nothing. -/
theorem declValue_final (T : RawTy) (x : String) (r : RawExpr) (value : isCall r = false) (sc st memo) :
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (.decl T x (some r))) sc st memo := by
  refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
  cases r <;> first | cases value; done | exact .const _ _ _ _

theorem declValue_shape (T : RawTy) (x : String) (r : RawExpr) (value : isCall r = false) (K : DecodeKnot C) :
    (callBodyRec C K).hoistStmt (.decl T x (some r)) = hoistTopWith C (callBodyRec C K).hoist r >>= fun v =>
      pure (v.1, .decl T x (some v.2)) := by
  rw [StmtConditional.statementPrepare_eq]
  cases r <;> first | cases value; done | rfl

theorem bytes_declValue {Γ : ECtx} {T : RawTy} {x : String} {r : RawExpr} {s' : RawStmt}
    (h : bytesStmt C Γ (.decl T x (some r)) = .ok s') : ∃ r', s' = .decl T x (some r') := by
  obtain ⟨_, step, rest⟩ := bind_ok h
  obtain ⟨_, outer, eq⟩ := bind_ok step
  obtain ⟨_, _, eq'⟩ := bind_ok outer
  cases eq'; cases eq
  cases T <;> first
    | (obtain ⟨_, _, eq⟩ := bind_ok rest; cases eq; exact ⟨_, rfl⟩)
    | (cases rest; exact ⟨_, rfl⟩)

omit [FreshNames] in
/-- A choice before a continuation is a choice between the two continued stages. -/
theorem choose_bind {β γ : Type} {c : Prop} [Decidable c] {F G : DecodeKnot C → ElabM β}
    {H : DecodeKnot C → β → ElabM γ} {sc st memo}
    (yes : c → Below C k B (fun K => F K >>= H K) sc st memo)
    (no : ¬c → Below C k B (fun K => G K >>= H K) sc st memo) :
    Below C k B (fun K => (if c then F K else G K) >>= H K) sc st memo := by
  split
  · exact yes ‹_›
  · exact no ‹_›

end Solidity.ElabAgree.StmtDecreases
