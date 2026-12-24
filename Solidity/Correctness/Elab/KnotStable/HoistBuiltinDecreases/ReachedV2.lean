import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.BoundsV2

/-!
# Reached sites in an arbitrary well-founded order

`hoist_agreeV2` is the traversal of `hoist_agree` over `MemberRequest`, in any
transitive order. It repeats that proof, because version 1's asks its bounds of every
call `Request.named` admits; once a traversal over arbitrary requests is available it
should be derived from it. Arrays, byte literals and hashes follow as in version 1.
The hoisted outputs of the knot must lie in `R` (`OutputsWithin`), a separate premise
that is trivial only where `R` is always true. This defines no `rankV3` and does not
prove `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabAgree.HoistBuiltinDecreases
open Semantics ElabCaptureProof HoistConditional

variable {C : Contract} {R : RawExpr → RawExpr → Prop}
  {α : Type} [WellFoundedRelation α] {p : ElabV2.Call → ElabScope → α} [FreshNames]

/-- Forced captures keep the value or replace it by an atom. -/
private theorem forceArg_held (e : RawExpr) :
    ElabControlProof.Obs (forceArg C e) (fun out => out.2 = e ∨ CaptureAtom out.2) := by
  unfold forceArg
  extract_lets tail
  have rest (u) : ElabControlProof.Obs (tail u) (fun out => out.2 = e ∨ CaptureAtom out.2) := by
    dsimp only [tail]
    apply ElabControlProof.obs_any
    intro ⟨Γ, t⟩
    cases t <;> try (rename_i T _; cases T)
    all_goals first
      | (intro sc st m out st' m' h
         exact (ElabCallArgsGood.captureExpr_shape C e sc st m out st' m' h).imp_right .inr)
      | (apply ElabControlProof.obs_any; intro x
         exact ElabControlProof.obs_pure (.inr (.inr ⟨_, rfl⟩)))
  simp only [pure_bind]
  split <;> split <;> first | exact ElabControlProof.obs_pure (.inl rfl) | exact rest ⟨⟩

/-- Leaves, tuples and refused constants request nothing. -/
private theorem leaf_agree (k K : DecodeKnot C) (sc : ElabScope) (e : RawExpr)
    (leaf : ∀ s, e.foldConst = .ok s → match (generalizing := false) s with
      | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True | _ => False) :
    Agree sc (hoistWith C (callBodyRec C k) e) (hoistWith C (callBodyRec C K) e) := by
  intro st memo
  cases h : e.foldConst with
  | error err =>
    exact UncheckedNegationEntryV2.trace_agree_sites
      (decodeHoistFoldError_trace C k (callBodyRec C) e err h sc st memo) (by simp)
  | ok s =>
    exact UncheckedNegationEntryV2.trace_agree_sites
      (decodeHoistTerminal_trace C k (callBodyRec C) e s h
      (by have := leaf s h; cases s <;> first | trivial | exact this.elim) sc st memo) (by simp)

omit [FreshNames] in
/-- An operand has fewer nodes. -/
private theorem operand_nodes {e a : RawExpr} (ha : a ∈ operands e) : a.nodes < e.nodes := by
  have := RawExpr.nodes_lt_of_mem ha
  cases e <;> simp only [operands, RawExpr.nodes, RawExpr.nodesList, List.not_mem_nil] at * <;>
    omega

/-- Knots alike below the call `e₀` run alike on a lower expression. -/
theorem hoist_agreeV2 (trans : Transitive α)
    (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p) {k K : DecodeKnot C}
    (out : OutputsWithin R k) {e₀ e : RawExpr} {sc : ElabScope}
    (low : WellFoundedRelation.rel (p (.hoist e) sc) (p (.hoist e₀) sc))
    (same : ∀ i sc', LowerV2 C p e₀ sc i sc' → ∀ st m, k i sc' st m = K i sc' st m) :
    Agree sc ((callBodyRec C k).hoist e) ((callBodyRec C K).hoist e) := by
  have call (f args)
      (h : WellFoundedRelation.rel (p (.hoist (.call f args)) sc) (p (.hoist e₀) sc)) :
      Agree sc ((callBodyRec C k).hoist (.call f args))
        ((callBodyRec C K).hoist (.call f args)) := by
    rw [HoistConditional.structural_entry, HoistConditional.structural_entry]
    exact same _ _ (lowerV2_hoist h)
  by_cases hc : ∃ f args, e = .call f args
  · obtain ⟨f, args, rfl⟩ := hc; exact call f args low
  have body (K : DecodeKnot C) (e) (hc : ¬∃ f args, e = .call f args) :
      (callBodyRec C K).hoist e = hoistWith C (callBodyRec C K) e := by
    rw [HoistConditional.structural_entry]
    cases e <;> first | rfl | exact (hc ⟨_, _, rfl⟩).elim
  rw [body _ e hc, body _ e hc]
  have child (a) (ha : a ∈ operands e) :
      Agree sc ((callBodyRec C k).hoist a) ((callBodyRec C K).hoist a) :=
    hoist_agreeV2 trans B out (trans (B.request sc _ _ (.operand ha)) low) same
  have block (ss) (h : ∀ s ∈ ss, Generated R e s) :=
    elabStmtsPWith_agree C (fun s => k (.stmt s)) (fun s => K (.stmt s)) sc ss fun s hs =>
      same _ _ (lowerV2_stmt (trans (B.statement sc _ _ (h s hs)) low))
  cases hf : e.foldConst with
  | error err => exact leaf_agree k K sc e (by simp [hf])
  | ok s =>
  by_cases hs : s = e
  case neg =>
    have lit := (ElabHoist.foldConst_same_or_lit e s hf).resolve_left hs
    unfold RawExpr.isLit at lit
    split at lit
    · exact leaf_agree k K sc e (by simp [hf])
    · refine hoistWith_unop_agree C _ _ sc e _ _ hf ?_
      rw [body _ _ (by simp), body _ _ (by simp)]
      rename_i n
      exact leaf_agree k K sc _ (by
        simp only [RawExpr.foldConst, RawExpr.constRat?]
        simp [show ¬((n : Int) < 0) by omega]
        rintro _ ⟨⟩; trivial)
    · cases lit
  subst s
  cases e with
  | call => exact (hc ⟨_, _, rfl⟩).elim
  | num | name | bool | env | tuple => exact leaf_agree k K sc _ (by simp [hf])
  | field a f => exact hoistWith_field_agree C _ _ sc a f (child a (by simp [operands]))
  | index a b =>
    exact hoistWith_index_agree C _ _ sc a b
      (child a (by simp [operands])) (child b (by simp [operands]))
  | unop op a => exact hoistWith_unop_agree C _ _ sc _ a op hf (child a (by simp [operands]))
  | incDec op a => exact hoistWith_incDec_agree C _ _ sc op a (child a (by simp [operands]))
  | newArr T a => exact hoistWith_newArr_agree C _ _ sc T a (child a (by simp [operands]))
  | named f ns args =>
    exact hoistWith_named_agree C _ _ sc f ns args
      (call _ _ (trans (B.request sc _ _ (.named f ns args)) low))
  | modular op a b c =>
    refine hoistWith_modular_agree C _ _ sc op a b c ?_ (child c (by simp [operands])) ?_ <;>
      exact hoistArgsWith_agree C _ _ sc _ fun x hx => child x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, operands] at hx ⊢; grind)
  | assign l r =>
    refine hoistWith_assign_agree C _ _ sc l r (child r (by simp [operands])) ?_
    rintro rhs ec v hr _ ⟨st, m, st', m', hv⟩
    refine block _ fun s hs => ?_
    cases List.mem_singleton.mp hs
    refine .assign l (out r sc rhs hr) ?_
    split at hv
    · exact forceArg_held rhs.2 sc st m v st' m' hv
    · exact (ElabCallArgsGood.captureExpr_shape C rhs.2 sc st m v st' m' hv).imp_right .inr
  | opAssign op l r =>
    refine hoistWith_opAssign_agree C _ _ sc op l r fun _ => block _ fun s hs => ?_
    cases List.mem_singleton.mp hs
    exact .opAssign op l r
  | ternary c a b =>
    exact hoistWith_conditional_agree C _ _ sc c a b (child c (by simp [operands]))
      (child a (by simp [operands])) (child b (by simp [operands]))
      fun v ss hv hb => block ss fun s hs => .conditional (out c sc v hv) hb hs
  | binop op a b =>
    have ha := child a (by simp [operands])
    have hb := child b (by simp [operands])
    refine hoistWith_binop_agree C _ _ sc _ a b op hf (fun _ => ha) (fun _ => hb)
      (fun _ => hoistBinopWith_agree C _ _ sc op a b ha hb) ?_ ?_
    · rintro rfl v x y ss ⟨st, m, st', m', hv⟩ hxy ordered hb
      have atoms : CaptureAtom x ∧ CaptureAtom y := by
        have h a b := eagerArgs_pair_captureAtoms C (callBodyRec C k).hoist a b .uint .uint
          sc st st' m m' v
        split at hv
        all_goals
          obtain ⟨_, _, e, hx, hy⟩ := h _ _ hv
          rw [hxy] at e; cases e; exact ⟨hx, hy⟩
      refine block ss fun s hs => .power ?_ ?_ hb hs <;> dsimp only [ordered] <;> split <;>
        first | exact atoms.1 | exact atoms.2
    · intro short v x hv _
      refine block _ fun s hs => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      exact hs.elim (· ▸ .shortLeft b _ short (out a sc v hv)) (· ▸ .shortRight a b _ short)
termination_by e.nodes
decreasing_by exact operand_nodes ha

/-- Every site reached while a lower expression is hoisted stays below the call. -/
theorem hoist_reachedV2 (trans : Transitive α)
    (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p) {k : DecodeKnot C}
    (out : OutputsWithin R k)
    {e a : RawExpr} {sc : ElabScope}
    (low : WellFoundedRelation.rel (p (.hoist a) sc) (p (.hoist e) sc))
    (st : ECtx × Nat) (memo : CallMemo) (site : DecodeSite)
    (reached : DecodeReached k (fun K => (callBodyRec C K).hoist a) sc st memo site) :
    LowerV2 C p e sc site.entry site.scope :=
  reached_of_agree (LowerV2 C p e sc) (fun _ same => hoist_agreeV2 trans B out low same st memo)
    site reached

/-- `array_below` in any order. -/
theorem array_belowV2 (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p)
    (k : DecodeKnot C) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) :
    ∀ T, inlineArrayTy C st.1 args = .ok T → ∀ s next store,
      HoistArrayStmtReached C k sc (inlineArrayBody T args (toString (Var.fresh "mv" st.2)))
        (st.1, st.2 + 1) memo s next store →
      LowerV2 C p (.call "#array" args) sc (.stmt s) sc := fun _ _ _ _ _ h =>
  lowerV2_stmt (B.statement _ _ _ (.array (hoistArrayStmtReached_mem C k sc _ _ _ _ _ _ h)))

/-- `bytesLiteral_below` in any order. -/
theorem bytesLiteral_belowV2 (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p)
    (k : DecodeKnot C) (f : String) (args : List RawExpr) (bs : List Nat)
    (literal : (RawExpr.call f args).bytesLit? = some bs) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) :
    ∀ s next store, HoistArrayStmtReached C k sc
        (bytesLiteralBody bs (toString (Var.fresh "mv" st.2))) (st.1, st.2 + 1) memo s next store →
      LowerV2 C p (.call f args) sc (.stmt s) sc := fun _ _ _ h =>
  lowerV2_stmt (B.statement _ _ _
    (.bytes literal (hoistArrayStmtReached_mem C k sc _ _ _ _ _ _ h)))

/-- `hash_below` in any order. -/
theorem hash_belowV2 (trans : Transitive α)
    (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p) {k : DecodeKnot C}
    (out : OutputsWithin R k) (kind : HashKind) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) :
    HashEntryBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call kind.toStr args)) sc) k kind args sc st memo := by
  unfold HashEntryBelow
  split
  · subst kind
    rintro a b c d rfl
    refine ⟨lowerV2_hoist (B.request _ _ _ (.ecrecover _)), fun v st' m' run _ => ?_,
      fun _ _ _ _ _ _ _ _ => lowerV2_stmt (B.statement _ _ _ (.hashWord .ecrecover _ _ _ _ _))⟩
    refine lowerV2_stmt (B.statement _ _ _ (.recoverBytes _ (out _ sc v ⟨st, memo, st', m', ?_⟩)))
    rw [structural_entry]; exact run
  · rintro a rfl
    exact ⟨fun site h => hoist_reachedV2 trans B out
        (B.request _ _ _ (.operand (by simp [operands]))) st memo site h,
      fun v st' m' run _ => lowerV2_stmt (B.statement _ _ _
        (.hashBytes kind _ (out a sc v ⟨st, memo, st', m', run⟩))),
      fun _ _ _ _ _ _ _ _ => lowerV2_stmt (B.statement _ _ _ (.hashWord kind _ _ _ _ _))⟩

end Solidity.ElabAgree.HoistBuiltinDecreases
