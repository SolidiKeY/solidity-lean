import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreases.Traces

/-! Hoisting an expression that is no call, named construction or assignment leaves
no call, for every knot: each arm rebuilds its constructor or returns a name. -/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2 ElabControlProof

/-- A call, whose binding is the callee's business. -/
def isCall : RawExpr → Bool
  | .call .. => true
  | _ => false

/-- Expressions whose hoisting returns their own constructor or a name; an
assignment returns an operand, which may be a call. -/
def settled : RawExpr → Bool
  | .call .. | .named .. | .assign .. | .opAssign .. => false
  | _ => true

variable {C : Contract}

/-- Folding a constant keeps an expression settled. -/
theorem settled_fold {e e' : RawExpr} (h : settled e = true) (fold : e.foldConst = .ok e') : settled e' = true := by
  rcases ElabHoist.foldConst_same_or_lit e e' fold with rfl | lit
  · exact h
  · unfold RawExpr.isLit at lit
    split at lit <;> first | rfl | cases lit

variable [FreshNames]

theorem binop_settled (H : RawExpr → ElabM (SProg C × RawExpr)) (op : BinOp) (a b : RawExpr) :
    Obs (hoistBinopWith C H op a b) fun out => isCall out.2 = false := by
  unfold hoistBinopWith
  dsimp only
  split <;> exact obs_any fun _ => obs_pure rfl

private theorem capture_settled {e : RawExpr} (h : isCall e = false) :
    Obs (narrowCapture C e) fun out => isCall out.2 = false := by
  unfold narrowCapture
  repeat' first
    | exact obs_pure h
    | exact obs_pure rfl
    | exact obs_throw
    | (with_reducible apply obs_any; intro _)
    | split

/-- Run the hoister to the arm of the folded expression, then to what it returns. -/
local macro "settle_arm " hf:ident hb:term:max : tactic => `(tactic|
  (unfold hoistWith
   rw [show (liftM (RawExpr.foldConst _) : ElabM RawExpr) = pure _ by rw [$hf:ident]; rfl]
   simp -zeta only [pure_bind]
   try dsimp +zetaDelta only
   repeat' first
     | with_reducible exact obs_throw
     | with_reducible exact obs_pure rfl
     | with_reducible exact obs_pure ‹_›
     | with_reducible exact $hb
     | (with_reducible apply obs_bind $hb; intro _ _)
     | (with_reducible apply obs_bind (capture_settled (by first | rfl | assumption)); intro _ _)
     | (with_reducible apply obs_any; intro _)
     | split))

section Arms
variable {rc : ElabRec C} {e : RawExpr}

private theorem field_arm {a : RawExpr} {f : String} (hf : e.foldConst = .ok (.field a f)) :
    Obs (hoistWith C rc e) fun out => isCall out.2 = false := by
  settle_arm hf (capture_settled rfl)

private theorem index_arm {a b : RawExpr} (hf : e.foldConst = .ok (.index a b)) :
    Obs (hoistWith C rc e) fun out => isCall out.2 = false := by
  settle_arm hf (capture_settled rfl)

private theorem unop_arm {op : UnOp} {a : RawExpr} (hf : e.foldConst = .ok (.unop op a)) :
    Obs (hoistWith C rc e) fun out => isCall out.2 = false := by
  settle_arm hf (capture_settled rfl)

private theorem incDec_arm {op : IncDec} {a : RawExpr} (hf : e.foldConst = .ok (.incDec op a)) :
    Obs (hoistWith C rc e) fun out => isCall out.2 = false := by
  settle_arm hf (capture_settled rfl)

private theorem newArr_arm {T : RawTy} {a : RawExpr} (hf : e.foldConst = .ok (.newArr T a)) :
    Obs (hoistWith C rc e) fun out => isCall out.2 = false := by
  settle_arm hf (capture_settled rfl)

private theorem ternary_arm {c a b : RawExpr} (hf : e.foldConst = .ok (.ternary c a b)) :
    Obs (hoistWith C rc e) fun out => isCall out.2 = false := by
  settle_arm hf (capture_settled rfl)

private theorem modular_arm {op : ModOp} {a b c : RawExpr} (hf : e.foldConst = .ok (.modular op a b c)) :
    Obs (hoistWith C rc e) fun out => isCall out.2 = false := by
  settle_arm hf (capture_settled rfl)

private theorem binop_arm {op : BinOp} {a b : RawExpr} (hf : e.foldConst = .ok (.binop op a b))
    (hb : Obs (rc.hoistBinop op a b) fun out => isCall out.2 = false) :
    Obs (hoistWith C rc e) fun out => isCall out.2 = false := by
  settle_arm hf hb
end Arms

private theorem arm_settled (rc : ElabRec C)
    (hb : ∀ op a b, Obs (rc.hoistBinop op a b) fun out => isCall out.2 = false)
    (e : RawExpr) (h : settled e = true) : Obs (hoistWith C rc e) fun out => isCall out.2 = false := by
  cases hf : e.foldConst with
  | error err =>
    unfold hoistWith
    exact obs_bind (P := fun _ => False) (obs_lift fun _ fact => by rw [hf] at fact; cases fact) fun _ h => h.elim
  | ok e' =>
    have form := settled_fold h hf
    cases e' <;> first
      | cases form; done
      | exact field_arm hf
      | exact index_arm hf
      | exact unop_arm hf
      | exact incDec_arm hf
      | exact newArr_arm hf
      | exact ternary_arm hf
      | exact modular_arm hf
      | exact binop_arm hf (hb _ _ _)
      | settle_arm hf (capture_settled rfl)

/-- **Hoisting a settled expression leaves no call**, for every knot. -/
theorem hoist_settled (k : DecodeKnot C) (e : RawExpr) (h : settled e = true) :
    Obs ((callBodyRec C k).hoist e) fun out => isCall out.2 = false := by
  have fuel (record stmts fallback) (n : Nat) (hn : 0 < n) :
      Obs (ElabHoist.hoistFuel C record stmts fallback n e) fun out => isCall out.2 = false := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have node : ElabHoist.structural e = true := by cases e <;> first | rfl | cases h
    simp only [ElabHoist.hoistFuel, if_pos node]
    exact arm_settled _ (fun op a b => binop_settled _ op a b) e h
  exact fuel _ _ _ e.nodes (RawExpr.nodes_pos e)

end Solidity.ElabAgree.StmtDecreases
