import Solidity.Correctness.Elab.KnotStable.ReceiverPushDecreases
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Data
import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Bounds
import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreases.Hoisting

/-! Statement decreases without a condition on the own expressions. `HoistBounds`
also bounds the statements that hoisting generates, for a relation `R` between an
expression and what its hoist returns. Besides the inequalities, `anyHoist` assumes
that the measured knot's hoists stay within `R` (`OutputsWithin`): free when `R` is
always true, and otherwise owed by whoever chooses `R`, a relation on syntax.

`S` selects statements because some choices are unsatisfiable. With `R` always true no
potential serves every conditional (`Examples/ElabTotal/StmtDecreases.lean`,
`no_bounds_for_all`). The `own` field conflicts with `CallTailBounds` when `S` selects
`revertRaw` of the panic bytes, preprocessing preserves that literal, and the scope
leaves `#bytes` undeclared (`RankPotential.dispatch_literal_conflict`). The fields
include potential inequalities for all prepared expressions, even when some are
skipped, such as a literal reason or the targets of `assignIncDec` and `send`.

This neither defines `rankV3` nor proves `Solidity.Goals.elabKernelTotal`. -/

namespace Solidity.ElabAgree.StmtDecreases

open Semantics ElabV2 StmtTraceExistence StmtArmConditional
open HoistCallTailDecreases (Requests)
open HoistBuiltinDecreases (OutputsWithin)

/-- The statement forms selected by `anyHoist` at reader `sc`, including
revert data and single-argument transfer. Push arithmetic is selected only
in a checked scope and compound assignment only for `hasCompoundAssign` operators. -/
def hoistOnly (sc : ElabScope) : RawStmt → Bool
  | .ite .. | .require _ | .assert _ | .incDec .. | .declPush .. | .declStoragePush .. | .delete _
  | .assignIncDec .. | .assignPush .. | .eval _ | .send _ _ _ _ false | .call (.field _ "transfer") [_]
  | .requireMsg .. | .requireReason .. | .revertReason _ | .revertRaw _ => true
  | .opAssign op .. => op.hasCompoundAssign
  | .pushIncDec .. | .pushOpAssign .. => !sc.unchecked
  | _ => false

/-- The `StmtBounds` fields on the statements entered at a branch reader. The theorems below take
these and not `StmtBounds`, whose `own` some choices of `R` refute beside the hoist arm's
bounds (`RankPotential.own_conflict`). -/
structure BranchBounds [FreshNames] (C : Contract) (p : Call → ElabScope → Nat) : Prop where
  branch : ∀ c t e sc, ∀ s, s ∈ t ∨ s ∈ e → p (.stmt s) {sc with top := false} < p (.stmt (.ite c t e)) sc
  body : ∀ a c ss sc, ∀ t ∈ ss, p (.stmt t) {sc with top := false} < p (.stmt (.loop a c ss)) sc
  message : ∀ c m sc, p (.stmt (.revertMsg m)) {sc with top := false} < p (.stmt (.requireMsg c m)) sc
  reason : ∀ c c' m m' Γ sc, Prepared C sc Γ (.requireReason c m) (.requireReason c' m') →
    m'.bytesLit?.isSome = true → p (.stmt (.revertReason m')) {sc with top := false} < p (.stmt (.requireReason c m)) sc

/-- Inequalities on the potential for the statements in `S`, after the pure
preprocessing at any typing context; `R e e'` ranges over what hoisting `e` returns. -/
structure HoistBounds [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop)
    (p : Call → ElabScope → Nat) (S : RawStmt → Prop) : Prop where
  /-- Whatever hoisting an own expression requests, at the same reader. -/
  own : ∀ s s' Γ sc, S s → hoistOnly sc s = true → Prepared C sc Γ s s' → ∀ e ∈ s'.exprs,
    ∀ i, Requests C R e i → p i sc < p (.stmt s) sc
  /-- The holder of computed revert data. -/
  data : ∀ w, w = RawStmt.revertReason ∨ w = RawStmt.revertRaw → ∀ m m' v x Γ sc, S (w m) →
    Prepared C sc Γ (w m) (w m') → R m' v → p (.stmt (holder "bytes" x v)) sc < p (.stmt (w m)) sc
  /-- The holder of a computed reason of `require`. -/
  held : ∀ c c' m m' v x Γ sc, S (.requireReason c m) →
    Prepared C sc Γ (.requireReason c m) (.requireReason c' m') → R m' v →
    p (.stmt (holder "string" x v)) sc < p (.stmt (.requireReason c m)) sc
  /-- The generated revert that reads the holder, at its branch reader. -/
  read : ∀ c m x sc, S (.requireReason c m) →
    p (.stmt (.revertReason (.name x))) {sc with top := false} < p (.stmt (.requireReason c m)) sc

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {p : Call → ElabScope → Nat} {S : RawStmt → Prop}

/-- A request keeps the reader and is no constructor call: the potential decides. -/
theorem under_request {i : Call} {e : RawExpr} {s : RawStmt} {sc : ElabScope} {st memo}
    (request : Requests C R e i) (h : p i sc < p (.stmt s) sc) : Under C p s sc ⟨i, sc, st, memo⟩ :=
  ReceiverPushDecreases.under_request request h

variable [FreshNames]

theorem StmtBounds.branches (b : StmtBounds C p) : BranchBounds C p := ⟨b.branch, b.body, b.message, b.reason⟩

/-- The pure preprocessing has one outcome. -/
theorem prepared_unique {sc : ElabScope} {Γ : ECtx} {s a b : RawStmt} (ha : Prepared C sc Γ s a)
    (hb : Prepared C sc Γ s b) : a = b := by
  obtain ⟨_, _, _, a₁, a₂, a₃, a₄⟩ := ha
  obtain ⟨_, _, _, b₁, b₂, b₃, b₄⟩ := hb
  cases a₁.symm.trans b₁; cases a₂.symm.trans b₂; cases a₃.symm.trans b₃; cases a₄.symm.trans b₄; rfl

/-- The premise on the measured knot: what hoisting returns stays within `R`. -/
abbrev Within (C : Contract) (R : RawExpr → RawExpr → Prop) (p : Call → ElabScope → Nat) : Prop :=
  OutputsWithin R (knotWith (ElabV3.weightedRank C p) C)

/-- Successful hoists of an input satisfy the chosen output relation. -/
theorem outputs_of (out : Within C R p) (e : RawExpr) :
    ElabControlProof.Obs ((callBodyRec C (knotWith (ElabV3.weightedRank C p) C)).hoist e) fun v => R e v.2 :=
  fun sc st m v st' m' run => out e sc v ⟨st, m, st', m', run⟩

/-- An expression whose requests are all below the statement. -/
theorem low_hoists (out : Within C R p) {s : RawStmt} {sc : ElabScope} {e : RawExpr}
    (low : ∀ i, Requests C R e i → p i sc < p (.stmt s) sc) :
    Hoists (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc) sc e := fun st memo =>
  let ⟨sites, trace, all⟩ := HoistCallTailDecreases.hoist_covered
    (outputs_of out) e sc st memo
  ⟨sites, .ofV1 trace, fun ⟨i, _, _, _⟩ m => by
    obtain ⟨same, request⟩ := all _ m
    cases same; exact under_request request (low i request)⟩

/-- An own expression of a covered statement. -/
theorem HoistBounds.hoists (h : HoistBounds C R p S) (out : Within C R p) {s s' : RawStmt} {sc : ElabScope}
    {Γ : ECtx} (chosen : S s) (one : hoistOnly sc s = true) (prep : Prepared C sc Γ s s') {e : RawExpr}
    (he : e ∈ s'.exprs) : Hoists (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc) sc e :=
  low_hoists out (h.own s s' Γ sc chosen one prep e he)

/-- `revert(s);` and raw revert data. -/
theorem anyData (h : HoistBounds C R p S) (out : Within C R p) {w : RawExpr → RawStmt}
    (form : w = .revertReason ∨ w = .revertRaw) (m : RawExpr) (sc st memo) (chosen : S (w m)) :
    StmtSelectedDecreasesAt C p (w m) sc st memo :=
  revertData_below form m sc st memo fun m' prep =>
    ⟨h.hoists out chosen (by rcases form with rfl | rfl <;> rfl) prep
        (by rcases form with rfl | rfl <;> simp [RawStmt.exprs]),
      fun v _ _ _ _ run x _ _ => Prod.Lex.right _
        (h.data w form m m' _ x _ sc chosen prep (out m' sc v ⟨_, _, _, _, run⟩))⟩

/-- `require(c, s);`, with a literal or a computed reason. -/
theorem anyReason (b : BranchBounds C p) (h : HoistBounds C R p S) (out : Within C R p) (c m : RawExpr)
    (sc st memo) (chosen : S (.requireReason c m)) :
    StmtSelectedDecreasesAt C p (.requireReason c m) sc st memo := by
  by_cases literal : ∃ c' m', Prepared C sc st.1 (.requireReason c m) (.requireReason c' m') ∧
      m'.bytesLit?.isSome = true
  · obtain ⟨c₀, m₀, prep₀, lit⟩ := literal
    refine requireReason_hoists c m sc st memo fun c' m' prep => ?_
    cases prepared_unique prep₀ prep
    exact ⟨lit, h.hoists out chosen rfl prep (by simp [RawStmt.exprs]), fun _ _ =>
      under_branch rfl rfl rfl (b.reason c _ m _ st.1 sc prep lit)⟩
  · exact requireHeld_below c m sc st memo (fun c' m' prep =>
      ⟨Option.not_isSome_iff_eq_none.mp fun lit => literal ⟨c', m', prep, lit⟩,
        h.hoists out chosen rfl prep (by simp [RawStmt.exprs]),
        h.hoists out chosen rfl prep (by simp [RawStmt.exprs]), fun v _ _ _ _ run x _ _ =>
          Prod.Lex.right _ (h.held c c' m m' _ x _ sc chosen prep (out m' sc v ⟨_, _, _, _, run⟩))⟩)
      fun x _ _ => under_branch rfl rfl rfl (h.read c m x sc chosen)

/-- `e.transfer(as);` for any argument list. If preprocessing preserves the member call
and hoisting succeeds, the final arm refuses arities other than one. -/
theorem anyTransferArgs (out : Within C R p) (e : RawExpr) (as : List RawExpr) (sc st memo)
    (low : ∀ Γ e' as', Prepared C sc Γ (.call (.field e "transfer") as) (.call (.field e' "transfer") as') →
      ∀ i, (Requests C R e' i ∨ ∃ a ∈ as', Requests C R a i) → p i sc < p (.stmt (.call (.field e "transfer") as)) sc) :
    StmtSelectedDecreasesAt C p (.call (.field e "transfer") as) sc st memo :=
  transferArgs_below e as sc st memo fun e' as' prep =>
    ⟨low_hoists out fun i m => low _ e' as' prep i (.inl m),
      fun a ha => low_hoists out fun i m => low _ e' as' prep i (.inr ⟨a, ha, m⟩)⟩

/-- `e.transfer(a);`. -/
theorem anyTransfer (h : HoistBounds C R p S) (out : Within C R p) (e a : RawExpr) (sc st memo)
    (chosen : S (.call (.field e "transfer") [a])) :
    StmtSelectedDecreasesAt C p (.call (.field e "transfer") [a]) sc st memo :=
  transfer_hoists e a sc st memo fun e' a' prep x hx => by
    rcases hx with rfl | rfl
    · exact low_hoists out fun i request => h.own _ _ _ sc chosen rfl prep (.field x "transfer")
        (by simp [RawStmt.exprs]) i (.operand (by simp [HoistCallTailDecreases.operands]) request)
    · exact h.hoists out chosen rfl prep (by simp [RawStmt.exprs])

/-- **A lowered loop** with any condition, invariants, variant and quantified clauses. -/
theorem anyLoop (b : BranchBounds C p) (out : Within C R p) (a : RawLoopSpec) (c : RawExpr) (ss : List RawStmt)
    (sc st memo) (low : ∀ Γ a' c', Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) → ∀ e ∈ loopHoists a' c',
      ∀ i, Requests C R e i → p i sc < p (.stmt (.loop a c ss)) sc) :
    StmtSelectedDecreasesAt C p (.loop a c ss) sc st memo :=
  loweredLoop_hoists a c ss sc st memo (fun a' c' prep e he => low_hoists out (low _ a' c' prep e he))
    fun t ht _ _ => under_branch rfl rfl rfl (b.body a c ss sc t ht)

omit [FreshNames] in
private theorem covered_call {sc : ElabScope} {f : RawExpr} {args : List RawExpr}
    (one : hoistOnly sc (.call f args) = true) : ∃ e a, f = .field e "transfer" ∧ args = [a] := by
  generalize eq : RawStmt.call f args = s at one
  unfold hoistOnly at one
  split at one <;> first
    | (cases eq; exact ⟨_, _, rfl, rfl⟩)
    | (cases one; done)
    | (cases eq; done)

/-- Decrease for each statement selected by `S` and `hoistOnly`, using the branch and
hoist bounds and the `Within` premise. -/
theorem anyHoist (b : BranchBounds C p) (h : HoistBounds C R p S) (out : Within C R p) (s : RawStmt)
    (sc st memo) (chosen : S s) (one : hoistOnly sc s = true) : StmtSelectedDecreasesAt C p s sc st memo := by
  have own {s'} (prep : Prepared C sc st.1 s s') {e} (he : e ∈ s'.exprs) := h.hoists out chosen one prep he
  cases s <;> try (cases one; done)
  case ite c t e =>
    exact ite_hoists c t e sc st memo (fun _ prep => own prep (by simp [RawStmt.exprs]))
      fun s hs _ _ => under_branch rfl rfl rfl (b.branch c t e sc s hs)
  case require c => exact require_hoists c sc st memo fun _ prep => own prep (by simp [RawStmt.exprs])
  case assert c => exact assert_hoists c sc st memo fun _ prep => own prep (by simp [RawStmt.exprs])
  case incDec op e => exact incDec_hoists op e sc st memo fun _ prep => own prep (by simp [RawStmt.exprs])
  case declPush T x e => exact declPush_hoists T x e sc st memo fun _ prep => own prep (by simp [RawStmt.exprs])
  case declStoragePush T x e =>
    exact declStoragePush_hoists T x e sc st memo fun _ prep => own prep (by simp [RawStmt.exprs])
  case delete e => exact delete_hoists e sc st memo fun _ prep => own prep (by simp [RawStmt.exprs])
  case assignIncDec x op e =>
    exact assignIncDec_hoists x op e sc st memo fun _ _ prep => own prep (by simp [RawStmt.exprs])
  case assignPush l e =>
    exact assignPush_hoists l e sc st memo fun _ _ prep _ ha => own prep (by simpa [RawStmt.exprs] using ha)
  case eval args => exact eval_hoists args sc st memo fun _ prep _ ha => own prep ha
  case opAssign op l r =>
    exact opAssign_hoists op l r sc st memo one fun _ _ prep =>
      ⟨own prep (by simp [RawStmt.exprs]), own prep (by simp [RawStmt.exprs])⟩
  case pushIncDec op e =>
    exact pushIncDec_hoists op e sc st memo (by simpa [hoistOnly] using one)
      fun _ prep => own prep (by simp [RawStmt.exprs])
  case pushOpAssign op e r =>
    exact pushOpAssign_hoists op e r sc st memo (by simpa [hoistOnly] using one)
      fun _ _ prep _ ha => own prep (by simpa [RawStmt.exprs] using ha)
  case send T x r a g =>
    cases g <;> try (cases one; done)
    exact send_hoists T x r a sc st memo fun _ _ _ prep _ he => own prep (by
      rcases he with rfl | rfl <;> cases T <;> simp [RawStmt.exprs])
  case requireMsg c m =>
    exact requireMsg_hoists c m sc st memo (fun _ prep => own prep (by simp [RawStmt.exprs]))
      fun _ _ => under_branch rfl rfl rfl (b.message c m sc)
  case revertReason m => exact anyData h out (.inl rfl) m sc st memo chosen
  case revertRaw m => exact anyData h out (.inr rfl) m sc st memo chosen
  case requireReason c m => exact anyReason b h out c m sc st memo chosen
  case call f args =>
    obtain ⟨e, a, rfl, rfl⟩ := covered_call one
    exact anyTransfer h out _ _ sc st memo chosen

end Solidity.ElabAgree.StmtDecreases
