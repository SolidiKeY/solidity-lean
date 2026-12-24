import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreases.Operands

/-! Structural hoisting requests only what `Requests` lists: the outermost
calls of the expression and the statements its own nodes write, for every
knot whose hoisted outputs are related to their sources by `R`. -/
namespace Solidity.ElabAgree.HoistCallTailDecreases
open Semantics ElabV2 HoistSlice ElabControlProof ElabHoist
variable {C : Contract} [FreshNames] {R : RawExpr → RawExpr → Prop}

section Step
variable {k : DecodeKnot C} {sc : ElabScope} {P : DecodeSite → Prop}

/-- One structural arm: its operands' requests and its own generated blocks. -/
private theorem step (Rec : DecodeKnot C → ElabRec C)
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (S : DecodeKnot C → List RawStmt → ElabM (SProg C)) (e folded : RawExpr)
    (hf : e.foldConst = .ok folded) (hs : structural folded = true)
    (st : ECtx × Nat) (memo : CallMemo)
    (child : ∀ a ∈ operands folded, ∀ st memo, Covered C k (fun K => H K a) sc st memo P)
    (output : ∀ a ∈ operands folded, Obs (H k a) (fun out => R a out.2))
    (block : ∀ ss, (∀ s ∈ ss, Generated R folded s) → ∀ st memo,
      Covered C k (fun K => S K ss) sc st memo P) :
    Covered C k (fun K => hoistWith C {Rec K with
      hoist := H K, elabStmtsP := S K
      hoistArgs := hoistArgsWith C (H K), hoistBinop := hoistBinopWith C (H K)} e)
      sc st memo P := by
  unfold hoistWith
  rw [show (liftM e.foldConst : ElabM RawExpr) = pure folded by rw [hf]; rfl]
  simp -zeta only [pure_bind]
  cases folded with
  | num | name | bool | env | tuple => exact .const _
  | call | named => cases hs
  | field a | unop _ a | incDec _ a | newArr _ a =>
    refine .bind (child a (by simp [operands]) st memo) fun v next nextMemo run => ?_
    exact .const _
  | opAssign op l r =>
    dsimp only
    split
    · exact .bind (F := fun _ => throw _) (.const _) fun _ _ _ h => nomatch h
    · refine .bind (block _ (fun s h => ?_) st memo) fun _ _ _ _ => .const _
      cases List.mem_singleton.mp h
      exact .opAssign ..
  | assign l r =>
    refine .bind (child r (by simp [operands]) st memo) fun v next nextMemo run => ?_
    have hv := output r (by simp [operands]) _ _ _ _ _ _ run
    refine .bind (.const _) fun Γ next nextMemo _ => ?_
    dsimp only
    split
    all_goals
      refine .bind (.const _) fun u next nextMemo run => ?_
      refine .bind (block _ (fun s h => ?_) _ _) fun _ _ _ _ => .const _
      cases List.mem_singleton.mp h
      first
        | exact .assign (forceArg_output hv _ _ _ _ _ _ _ run)
        | exact .assign (captureExpr_output hv _ _ _ _ _ _ run)
  | index a b =>
    have ha := child a (by simp [operands])
    have hb := child b (by simp [operands])
    walk_requests ha _ _, hb _ _
  | binop op a b =>
    have ha := child a (by simp [operands])
    have hb := child b (by simp [operands])
    have oa := output a (by simp [operands])
    have ob := output b (by simp [operands])
    refine .bind (.const _) fun scope next nextMemo _ => ?_
    dsimp only
    refine .ite (fun pow => .bind (.const _) fun Γ next nextMemo _ =>
      .ite (fun _ => ?_) fun _ => ?_) fun _ => ?_
    rotate_left
    iterate 2
      refine .ite (fun short => ?_) fun _ => ?_
      · refine .bind (ha _ _) fun v next nextMemo run => ?_
        have hv := oa _ _ _ _ _ _ run
        walk_requests block _ (fun s hs => .shortCircuit _ short hv hs) _ _
      · walk_requests binop_covered H op a b _ _ ha hb
    obtain rfl : op = .pow := by
      simp only [Bool.and_eq_true] at pow; exact eq_of_beq pow.1.1.1
    refine .bind (.const _) fun Γ next nextMemo _ => ?_
    refine .bind (eagerPair_covered H a b _ _ _ _ ha hb) fun v next nextMemo run => ?_
    obtain ⟨x, y, hv, hx, hy⟩ := eagerPair_output (H k) a b _ _ oa ob _ _ _ _ _ _ run
    obtain ⟨Q, values⟩ := v
    dsimp only at hv
    subst hv
    dsimp only
    cases hl : C.evalOrder.binaryLeftToRight
    all_goals
      simp only [hl, if_true, if_false, Bool.false_eq_true] at hx hy ⊢
      refine .bind (.const _) fun r _ _ _ => .bind (.const _) fun i _ _ _ => ?_
      exact .bind (block (powerBlock (.named (tyName .uint (widthIn C Γ a))) (toString r) (toString i) _ _)
        (fun s hs => .power _ _ _ hx hy hs) _ _) fun _ _ _ _ => .const _
  | ternary c a b =>
    have hc := child c (by simp [operands])
    have ha := child a (by simp [operands])
    have hb := child b (by simp [operands])
    refine .bind (hc _ _) fun v next nextMemo run => ?_
    have ho := output c (by simp [operands]) _ _ _ _ _ _ run
    obtain ⟨Q, c'⟩ := v
    have own (T x ss) (h : ∀ s ∈ ss, s ∈ [.declMemory T x none, .decl T x none,
        .ite c' [.assign (.name x) a] [.assign (.name x) b]]) (st memo) :=
      block ss (fun s hs => .ternary T x ho (h s hs)) st memo
    dsimp only
    refine .ite (fun _ => ?_) fun _ => ?_
    · refine .bind (.const _) fun x _ _ _ => ?_
      exact .bind (own (.named "string") (toString x) _ (by simp) _ _) fun _ _ _ _ => .const _
    · iterate 6 refine .bind (.const _) fun _ _ _ _ => ?_
      dsimp only
      refine .ite (fun _ => ?_) fun _ => .const _
      exact typed_covered H S Q c' a b _ _ ha hb (fun T x => own T x _ (by simp))
        (fun T x => own T x _ (by simp)) (fun x => own (.named "") x _ (by simp))
  | modular op a b m =>
    have hm := child m (by simp [operands])
    have h1 (st memo) := args_covered H [a, b, m] st memo child
    have h2 (st memo) := args_covered H [b, a] st memo fun e he => child e (by
      rcases List.mem_cons.mp he with rfl | he
      · simp [operands]
      · simp [operands, List.mem_singleton.mp he])
    dsimp only
    walk_requests hm _ _, h1 _ _, h2 _ _

omit [FreshNames] in
private theorem lit_requests {e i} (h : e.isLit = true) (r : Requests C R e i) : False := by
  induction r with
  | call | named => cases h
  | generated g => cases g <;> cases h
  | @operand e a i ha r ih =>
    cases e <;> simp only [RawExpr.isLit, Bool.false_eq_true] at h
    · cases ha
    · rename_i op b
      cases op <;> cases b <;> simp only [Bool.false_eq_true] at h
      cases List.mem_singleton.mp ha
      exact ih rfl

omit [FreshNames] in
private theorem operands_nodes {e a : RawExpr} (h : a ∈ operands e) : a.nodes < e.nodes := by
  cases e <;> simp only [operands, List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals first
    | (subst h; simp only [RawExpr.nodes]; omega)
    | (rcases h with rfl | rfl <;> simp only [RawExpr.nodes] <;> omega)
    | (rcases h with rfl | rfl | rfl <;> simp only [RawExpr.nodes] <;> omega)

omit [FreshNames] in
private theorem request_covered (e : RawExpr) (st : ECtx × Nat) (memo : CallMemo)
    (h : P ⟨.hoist e, sc, st, memo⟩) :
    Covered C k (fun K => K (.hoist e)) sc st memo P :=
  ⟨_, .call (.hoist e) sc st memo, fun _ hs => List.mem_singleton.mp hs ▸ h⟩

private theorem named_covered (Rec : DecodeKnot C → ElabRec C) (e : RawExpr)
    (hs : structural e = false) (st : ECtx × Nat) (memo : CallMemo)
    (h : ∀ i, Requests C R e i → ∀ st memo, P ⟨i, sc, st, memo⟩) :
    Covered C k (fun K => namedClosure C (Rec K) (fun a => K (.hoist a)) e) sc st memo P := by
  cases e <;> simp only [structural, Bool.true_eq_false] at hs
  · exact request_covered _ _ _ (h _ (.call _ _) _ _)
  · rename_i f ns args
    have request := h _ (.named f ns args)
    change Covered C k (fun K => hoistWith C {Rec K with hoist := fun a => K (.hoist a)}
      (.named f ns args)) sc st memo P
    have hfold : (liftM (RawExpr.named f ns args).foldConst : ElabM RawExpr) =
      pure (.named f ns args) := rfl
    unfold hoistWith
    rw [hfold]
    simp -zeta only [pure_bind]
    dsimp only
    repeat' first
      | exact .const _
      | exact request_covered _ _ _ (request _ _)
      | (refine .bind (.const _) fun _ _ _ run => ?_; first | nomatch run | skip)
      | split

omit [FreshNames] in
private theorem block_covered (ss : List RawStmt) (st : ECtx × Nat) (memo : CallMemo)
    (h : ∀ s ∈ ss, ∀ st memo, P ⟨.stmt s, sc, st, memo⟩) :
    Covered C k (fun K => elabStmtsPWith C (fun s => K (.stmt s)) ss) sc st memo P := by
  refine .stmts ss fun s st' memo' reached => h s ?_ st' memo'
  clear h
  induction ss generalizing st memo with
  | nil => exact reached.elim
  | cons t ss ih =>
    rcases reached with ⟨rfl, _⟩ | ⟨_, _, _, _, r⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ _ r)

private theorem fuel_covered (Rec : DecodeKnot C → (RawExpr → ElabM (SProg C × RawExpr)) → ElabRec C)
    (n : Nat) (e : RawExpr) (hn : e.nodes ≤ n)
    (outputs : ∀ m a, a.nodes ≤ m → Obs (hoistFuel C (Rec k)
      (elabStmtsPWith C fun s => k (.stmt s)) (namedClosure C (Rec k fun a => k (.hoist a))
        fun a => k (.hoist a)) m a) (fun out => R a out.2))
    (st : ECtx × Nat) (memo : CallMemo)
    (h : ∀ i, Requests C R e i → ∀ st memo, P ⟨i, sc, st, memo⟩) :
    Covered C k (fun K => hoistFuel C (Rec K) (elabStmtsPWith C fun s => K (.stmt s))
      (namedClosure C (Rec K fun a => K (.hoist a)) fun a => K (.hoist a)) n e) sc st memo P := by
  induction n generalizing e st memo with
  | zero => exact absurd (RawExpr.nodes_pos e) (by omega)
  | succ n ih =>
    by_cases hs : structural e = true
    · simp only [hoistFuel, if_pos hs]
      cases hf : e.foldConst with
      | error err => exact ⟨[], decodeHoistFoldError_trace C k _ e err hf sc st memo, fun _ h => nomatch h⟩
      | ok folded =>
        have fs : structural folded = true := by
          rcases foldConst_same_or_lit e folded hf with rfl | hl
          · exact hs
          · cases folded <;> simp_all only [structural, RawExpr.isLit, Bool.false_eq_true]
        have back (i) (r : Requests C R folded i) : Requests C R e i := by
          rcases foldConst_same_or_lit e folded hf with rfl | hl
          · exact r
          · exact (lit_requests hl r).elim
        have small (a) (ha : a ∈ operands folded) : a.nodes ≤ n := by
          have := operands_nodes ha; have := foldConst_nodes_le e folded hf; omega
        exact step (fun K => Rec K (hoistFuel C (Rec K) (elabStmtsPWith C fun s => K (.stmt s))
            (namedClosure C (Rec K fun a => K (.hoist a)) fun a => K (.hoist a)) n))
          (fun K => hoistFuel C (Rec K) (elabStmtsPWith C fun s => K (.stmt s))
            (namedClosure C (Rec K fun a => K (.hoist a)) fun a => K (.hoist a)) n)
          (fun K => elabStmtsPWith C fun s => K (.stmt s)) e folded hf fs st memo
          (fun a ha st memo => ih a (small a ha) st memo fun i r => h i (back i (.operand ha r)))
          (fun a ha => outputs n a (small a ha))
          (fun ss own st memo => block_covered ss st memo fun s hs => h _ (back _ (.generated (own s hs))))
    · simp only [hoistFuel, if_neg hs]
      exact named_covered _ e (by simpa using hs) st memo h
end Step

/-- **Hoisting requests only what the syntax lists**, at its own scope, for
every knot whose hoisted outputs respect `R`. -/
theorem hoist_covered {k : DecodeKnot C}
    (outputs : ∀ e, Obs ((callBodyRec C k).hoist e) (fun out => R e out.2))
    (e : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    Covered C k (fun K => (callBodyRec C K).hoist e) sc st memo
      (fun site => site.scope = sc ∧ Requests C R e site.entry) := by
  refine fuel_covered _ e.nodes e (Nat.le_refl _) (fun m a hm => ?_) st memo fun i r _ _ => ⟨rfl, r⟩
  rw [hoistFuel_stable C _ _ _ a m a.nodes hm (Nat.le_refl _)]
  exact outputs a
end Solidity.ElabAgree.HoistCallTailDecreases
