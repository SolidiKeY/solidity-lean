import Solidity.Correctness.Elab.KnotStable.RankClosed.FreshCallValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.Loops
import Solidity.Correctness.Elab.KnotStable.RankClosed.NestedBuiltinLift
import Solidity.Correctness.Elab.KnotStable.RankClosed.ReceiverPush
import Solidity.Correctness.Elab.KnotStable.RankClosed.Tail
import Solidity.Correctness.Elab.KnotStable.RankClosed.Try
import Solidity.Correctness.Elab.KnotStable.RankClosed.TryPushFamilies

/-!
# The landed bounds at the refined potential, which pays at a clashing capture

`FreshCallValue.refined C` is four times `potential C`, less three times its `slack` (`refined_eq`):
one at the hoist of an undeclared `#callValue(as)`, two at a statement that makes this call. These
are the two `Exceptional` parents. At every contract, `FreshNames` and scope:

* **Transfer.** A drop of `potential C` is one of `refined C` below every other parent (`transfer`)
  and below every hoist (`transfer_hoist`). `self_pays_iff` is the exact condition below the two; a
  cost of at most their `callCost` pays (`self_pays`), and the scale falls from the statement to its
  hoist and on to the `callRet` (`stmt_to_hoist`, `hoist_to_callRet`).
* **Built-ins and call tail** hold in full: `refined_bounds`, `refined_early`, `refined_tailBoundsV2`.
* **Statement arm.** No parent in `StmtBounds`, `TryBounds` or `ReceiverPushBounds` is `Exceptional`.
  `refined_scopeBounds` holds in full, `own` and `clause` where the passes do not raise `refined C`
  (`refined_restricted`). `refined_descent` and `refined_callStatement` hold at exceptional
  statements too.
* **What is left** of `StmtBounds` is exactly `OwnResidual`, `ClauseResidual`, `ReasonResidual` and
  `LoopResidual` (`stmtBounds_iff`); each fails in every contract (`residuals_fail`). What is left of
  `TryBounds` is exactly `OperandResidual`, `AttemptRoom` and `CheckRoom` (`tryBounds_iff`), and of
  `ReceiverPushBounds` exactly `PushResiduals` (`pushBounds_iff`), for any output relation. Each part
  fails at some entry (`try_fails`, with `Try.attempt_fails_somewhere`, and `push_fails`): `operand`
  and `pushed` at `Within C`; `operand` and the push shown only where `#callValue` is declared.
* **As a last component**: `falls_plain` and `falls_self` give `StatementLexLift.Falls`;
  `nested_refined_bounds`, `nested_refined_early` and `tail_pair` are conditional on the components
  before `refined C`.

If `refined C` is the last component of the final rank, `et3r-rank-closed-builtin-routes`,
`et3r-rank-closed-stmt` and `et3r-rank-open-discharge` can use these results. No final rank is chosen
here, and the public goal `Solidity.Goals.elabKernelTotal` is not proved.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RefinedPotential
open Semantics ElabV2 ElabAgree RankPotential FreshCallValue
variable {C : Contract} {sc sc' : ElabScope} {i j : Call} {as : List RawExpr} {s : RawStmt}
/-! ## The scale -/
/-- What `refined C` takes off `potential C` before scaling, and adds after: one at the hoist of an
undeclared `#callValue(as)`, two at a statement that makes this call. -/
def slack : Call → ElabScope → Nat
  | .hoist (.call f _), sc => if f = callValueName ∧ Undeclared sc then 1 else 0
  | .stmt s, sc => if (selfCall? s).isSome = true ∧ Undeclared sc then 2 else 0
  | _, _ => 0

/-- **`#callValue(as)`** weighs, and so its hoist costs in `potential C`, one more than its `callRet`. -/
theorem self_weight (sc : ElabScope) (as : List RawExpr) :
    weight C (.call callValueName as) = callCost C sc callValueName as + 1 := by
  have := weight_pos (C := C) (.call callValueName as)
  rw [callCost, if_neg fun h => h.1 rfl]; omega

/-- **A statement that makes this call** is one above the hoist, at the landed potential. -/
theorem potential_stmt (h : Undeclared sc) (hs : selfCall? s = some as) :
    potential C (.stmt s) sc = callCost C sc callValueName as + 2 := by
  have undeclared : sc.funs.any (·.1 == callValueName) = false :=
    List.any_eq_false.mpr fun x hx => by have := List.all_eq_true.mp h x hx; simp_all
  have charged : charge C sc true (.call callValueName as) = callCost C sc callValueName as + 1 := by
    rw [← self_weight sc as]
    simp [charge, root, undeclared, show callValueName ≠ "address" by decide,
      show callValueName ≠ bytesLitName by decide]
  unfold selfCall? at hs
  split at hs <;> (try split at hs) <;> cases hs <;> subst_vars
  · have args : charges C sc true as ≤ callCost C sc callValueName as + 1 :=
      charges_le.mpr fun a ha => by
        have := charge_le (C := C) (sc := sc) (d := true) a
        have := weight_le_weights (C := C) ha
        have := self_weight (C := C) sc as
        rw [call_weight] at this; omega
    show 1 + max (max (charge C sc true (.call callValueName as)) (max 1 (charges C sc true as))) 0 = _
    omega
  · show 1 + max (max 1 (max (charge C sc true (.call callValueName as)) 0)) 0 = _; omega

/-- **`refined C` from the landed potential**, at every call and scope. -/
theorem refined_eq (i : Call) (sc : ElabScope) :
    refined C i sc = 4 * (potential C i sc - slack i sc) + slack i sc ∧
      slack i sc ≤ potential C i sc ∧ slack i sc ≤ 2 := by
  cases i with
  | hoist e =>
    cases e <;> try exact ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩
    rename_i f as
    simp only [refined, slack]
    split <;> try exact ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩
    obtain ⟨rfl, -⟩ := ‹_ ∧ _›
    rw [show potential C (.hoist (.call callValueName as)) sc = _ from self_weight sc as]; omega
  | stmt s =>
    simp only [refined, slack]
    cases hs : selfCall? s with
    | none => simp [potential]
    | some as =>
      by_cases h : Undeclared sc
      · rw [potential_stmt h hs, if_pos (c := _ = true ∧ _) ⟨Option.isSome_some, h⟩]
        simp only [if_pos h]; omega
      · simp [h, potential]
  | callRet => exact ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩

/-- A hoist has slack at most one. -/
theorem slack_hoist_le (e : RawExpr) (sc : ElabScope) : slack (.hoist e) sc ≤ 1 := by
  cases e <;> simp only [slack] <;> (try split) <;> omega

/-! ## The transfer -/
/-- **The two exceptional parents**: the hoist of an undeclared `#callValue(as)`, and a statement
that makes this call. -/
def Exceptional (j : Call) (sc : ElabScope) : Prop :=
  Undeclared sc ∧ ∃ as, j = .hoist (.call callValueName as) ∨ ∃ s, j = .stmt s ∧ selfCall? s = some as

/-- Off them `refined C` is `potential C` on the scale of four. -/
theorem slack_plain (h : ¬ Exceptional j sc) : slack j sc = 0 := by
  unfold slack
  split
  · refine if_neg fun ⟨f, u⟩ => h ⟨u, _, .inl (by rw [f])⟩
  · refine if_neg fun ⟨made, u⟩ => ?_
    obtain ⟨as, hs⟩ := Option.isSome_iff_exists.mp made
    exact h ⟨u, as, .inr ⟨_, rfl, hs⟩⟩
  · rfl

/-- What is needed at a parent that is not `Exceptional`, exactly: the landed inequality, eased by
the `slack` of the call below. -/
theorem plain_iff (plain : ¬ Exceptional j sc') :
    refined C i sc < refined C j sc' ↔ potential C i sc < potential C j sc' + slack i sc := by
  have := slack_plain plain
  have := refined_eq (C := C) i sc; have := refined_eq (C := C) j sc'; omega

/-- **The general transfer**: a drop of the landed potential is a drop of `refined C` below every
parent that is not `Exceptional`, at any two scopes. -/
theorem transfer (plain : ¬ Exceptional j sc') (low : potential C i sc < potential C j sc') :
    refined C i sc < refined C j sc' := (plain_iff plain).mpr (by omega)

/-- **The transfer at every hoist**, the exceptional ones included. -/
theorem transfer_hoist {e : RawExpr} (low : potential C i sc < potential C (.hoist e) sc') :
    refined C i sc < refined C (.hoist e) sc' := by
  have := refined_eq (C := C) i sc; have := refined_eq (C := C) (.hoist e) sc'
  have := slack_hoist_le e sc'; omega

/-- `plain_iff` at a statement that is not a captured `#callValue`. -/
theorem stmt_iff (other : selfCall? s = none) : refined C i sc < refined C (.stmt s) sc' ↔
    potential C i sc < potential C (.stmt s) sc' + slack i sc :=
  plain_iff fun ⟨_, _, h⟩ => h.elim nofun fun ⟨_, same, hs⟩ => by cases same; cases other.symm.trans hs

theorem transfer_stmt (other : selfCall? s = none)
    (low : potential C i sc < potential C (.stmt s) sc') : refined C i sc < refined C (.stmt s) sc' :=
  (stmt_iff other).mpr (by omega)

/-! ## The exceptional parents -/
private theorem refined_self (h : Undeclared sc) :
    refined C (.hoist (.call callValueName as)) sc = 4 * callCost C sc callValueName as + 1 ∧
      ∀ s, selfCall? s = some as → refined C (.stmt s) sc = 4 * callCost C sc callValueName as + 2 :=
  ⟨if_pos ⟨rfl, h⟩, fun s hs => by simp only [refined, hs, if_pos h]⟩

/-- **The exact condition below both**, in terms of the `callCost` of the parent's call: at most that
cost, or one more at the `slack` shown. -/
theorem self_pays_iff (h : Undeclared sc') :
    (refined C i sc < refined C (.hoist (.call callValueName as)) sc' ↔
      potential C i sc ≤ callCost C sc' callValueName as + slack i sc / 2) ∧
    ∀ s, selfCall? s = some as → (refined C i sc < refined C (.stmt s) sc' ↔
      potential C i sc ≤ callCost C sc' callValueName as + min 1 (slack i sc)) := by
  have := refined_eq (C := C) i sc
  have parent := refined_self (C := C) (as := as) h
  exact ⟨by rw [parent.1]; omega, fun s hs => by rw [parent.2 s hs]; omega⟩

/-- **What pays below both, whatever the call**: a cost of at most the `callCost` of the parent's. -/
theorem self_pays (h : Undeclared sc') (low : potential C i sc ≤ callCost C sc' callValueName as) :
    refined C i sc < refined C (.hoist (.call callValueName as)) sc' ∧
      ∀ s, selfCall? s = some as → refined C i sc < refined C (.stmt s) sc' :=
  ⟨(self_pays_iff h).1.mpr (by omega), fun s hs => ((self_pays_iff h).2 s hs).mpr (by omega)⟩

/-- **The step from the statement to its hoist.** -/
theorem stmt_to_hoist (h : Undeclared sc) (hs : selfCall? s = some as) :
    refined C (.hoist (.call callValueName as)) sc < refined C (.stmt s) sc := by
  rw [(refined_self h).1, (refined_self h).2 s hs]; omega

/-- **The step from the hoist to the `callRet`** of the same call. -/
theorem hoist_to_callRet (h : Undeclared sc) (res : Option (Var × PrimTy)) (w : Nat)
    (t c rn sf : Bool) : refined C (.callRet callValueName as res w t c rn sf) sc <
      refined C (.hoist (.call callValueName as)) sc := (self_pays h (Nat.le_refl _)).1

/-! ## The built-in bounds -/
open HoistBuiltinDecreases
/-- The built-in bounds pass to `refined C`: every parent there is a hoist. -/
theorem builtin_transfer {Q : RawExpr → RawExpr → Prop} {G : RawExpr → RawStmt → Prop}
    (B : BuiltinBoundsV2 Q G (potential C)) : BuiltinBoundsV2 Q G (refined C) :=
  ⟨fun _ _ _ h => transfer_hoist (B.request _ _ _ h), fun _ _ _ h => transfer_hoist (B.statement _ _ _ h)⟩

/-- **`potential_bounds` at `refined C`.** -/
theorem refined_bounds (C : Contract) :
    BuiltinBoundsV2 (MemberRequest C) (Generated (Within C)) (refined C) :=
  builtin_transfer (potential_bounds C)

/-- **`potential_early` at `refined C`.** -/
theorem refined_early (C : Contract) :
    BuiltinBoundsV2 EarlyRequest (EarlyGenerated (Within C)) (refined C) :=
  builtin_transfer (potential_early C)

/-! ## The call tail -/
section Tail
open HoistCallTailDecreases TailLexLift
/-- **All bounds of the call tail at `refined C`**, under the guards of its routes: each parent is a hoist. -/
theorem refined_tailBoundsV2 (C : Contract) : CallTailBoundsV2 C (Within C) (refined C) :=
  boundsV2_iff_requests.mpr fun _ _ _ _ r => transfer_hoist (boundsV2_iff_requests.mp (Tail.tail_boundsV2 C) _ _ _ _ r)
end Tail

/-! ## The statement arm -/
section Statement
open StmtDecreases
/-- The own expressions of a statement that makes this call: the call itself, and lighter ones. -/
private theorem self_exprs {e : RawExpr} (hs : selfCall? s = some as)
    (m : e ∈ ElabV3.statementCallExprs s) :
    e = .call callValueName as ∨ weight C e ≤ callCost C sc callValueName as := by
  have total := self_weight (C := C) sc as
  have room := unit_le_reserve (C := C) callValueName as.length
  have := sixteen_le_unit (C := C)
  rw [call_weight] at total
  unfold selfCall? at hs
  split at hs <;> (try split at hs) <;> cases hs <;> subst_vars <;>
    simp only [ElabV3.statementCallExprs, RawStmt.exprs, List.mem_cons, List.not_mem_nil, or_false] at m
  · rcases m with rfl | rfl | m
    · exact .inl rfl
    · right; simp only [weight]; omega
    · have := weight_le_weights (C := C) m; right; omega
  · rcases m with rfl | rfl
    · right; simp only [weight]; omega
    · exact .inl rfl

/-- A drop of the landed potential, for a call that costs at most an own expression of the statement. -/
private theorem below_own {e : RawExpr} (m : e ∈ ElabV3.statementCallExprs s)
    (cheap : potential C i sc ≤ weight C e) (low : potential C i sc < potential C (.stmt s) sc)
    (self : ∀ as, Undeclared sc → selfCall? s = some as → e = .call callValueName as →
      refined C i sc < refined C (.stmt s) sc) : refined C i sc < refined C (.stmt s) sc := by
  by_cases h : Exceptional (.stmt s) sc
  · obtain ⟨u, as, h | ⟨_, same, hs⟩⟩ := h
    · cases h
    cases same
    exact (self_exprs (C := C) (sc := sc) hs m).elim (self as u hs) fun light =>
      (self_pays u (Nat.le_trans cheap light)).2 s hs
  · exact transfer h low

/-- **`hoist_descent` at `refined C`**, at every statement, the exceptional ones included. -/
theorem refined_descent {e : RawExpr} (m : e ∈ ElabV3.statementCallExprs s)
    (whole : direct s = true → charge C sc true e = hoistCost C e) :
    refined C (.hoist e) sc < refined C (.stmt s) sc :=
  below_own m (hoistCost_le e) (hoist_descent m whole) fun _ u hs same => same ▸ stmt_to_hoist u hs

/-- **`potential_callStatement` at `refined C`**, at every statement as well. -/
theorem refined_callStatement (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (w : Nat) (t c rn sf : Bool) (other : f ≠ callValueName) (known : sc.funs.any (·.1 == f) = true)
    (dir : direct s = true) (own : .call f args ∈ ElabV3.statementCallExprs s) :
    refined C (.callRet f args res w t c rn sf) sc < refined C (.stmt s) sc :=
  below_own own (Nat.le_of_lt (ReceiverPush.callCost_lt_weight f args))
    (potential_callStatement C f args res w t c rn sf other known dir own)
    fun _ _ _ same => by cases same; exact absurd rfl other

/-- **`block`, `branch`, `unchecked`, `checked`, `body` and `message` of `StmtBounds`**, in full. -/
theorem refined_scopeBounds (C : Contract) : ScopeBounds (refined C) ∧
    (∀ a c ss sc, ∀ t ∈ ss, refined C (.stmt t) {sc with top := false} < refined C (.stmt (.loop a c ss)) sc) ∧
    ∀ c m sc, refined C (.stmt (.revertMsg m)) {sc with top := false} <
      refined C (.stmt (.requireMsg c m)) sc :=
  have b := potential_scopeBounds C
  ⟨⟨fun ss sc t ht => transfer_stmt rfl (b.block ss sc t ht),
      fun c t e sc s hs => transfer_stmt rfl (b.branch c t e sc s hs),
      fun ss body sc run t ht => transfer_stmt rfl (b.unchecked ss body sc run t ht),
      fun o ss sc mode t ht => transfer_stmt rfl (b.checked o ss sc mode t ht)⟩,
    fun a c ss sc t ht => transfer_stmt rfl (Loops.potential_body C a c ss sc t ht),
    fun c m sc => transfer_stmt rfl (potential_message C c m sc)⟩

/-- `refined C` does not reverse the landed order of two hoists. -/
private theorem hoist_le {a b : RawExpr} (h : refined C (.hoist a) sc ≤ refined C (.hoist b) sc) :
    potential C (.hoist a) sc ≤ potential C (.hoist b) sc := by
  have := refined_eq (C := C) (.hoist a) sc; have := refined_eq (C := C) (.hoist b) sc
  have := slack_hoist_le a sc; have := slack_hoist_le b sc; omega

private theorem own_plain (h : ownHoisted s = true ∨ sourceLoop s = true) : selfCall? s = none := by
  cases s <;> first | rfl | (rcases h with h | h <;> cases h)

variable [FreshNames]
/-- **`own` and `clause` where the passes raise no cost**, in the form landed for `potential C`. -/
theorem refined_restricted (C : Contract) : OwnBounds C (refined C) ∧ ClauseBounds C (refined C) :=
  ⟨fun s s' Γ sc one prep e he ⟨e₀, h₀, low⟩ hq r hr => transfer_stmt (own_plain (.inl one))
      (potential_ownBounds C s s' Γ sc one prep e he ⟨e₀, h₀, hoist_le low⟩ hq r hr),
    fun a a' c c' ss Γ sc prep e he hq r hr ⟨e₀, h₀, low⟩ => transfer_stmt rfl
      (potential_clauseBounds C a a' c c' ss Γ sc prep e he hq r hr ⟨e₀, h₀, hoist_le low⟩)⟩

/-- **The residual of `own`**: the landed inequality, eased by the `slack` of the request. -/
def OwnResidual (C : Contract) : Prop :=
  ∀ s s' Γ sc, ownHoisted s = true → Prepared C sc Γ s s' → ∀ e ∈ s'.exprs, quiet e = true →
    ∀ r ∈ requests C e, potential C (.hoist r) sc < potential C (.stmt s) sc + slack (.hoist r) sc
/-- **The residual of `clause`**, eased alike. -/
def ClauseResidual (C : Contract) : Prop :=
  ∀ a a' c c' ss Γ sc, Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) →
    ∀ e ∈ loopHoists a' c', quiet e = true → ∀ r ∈ requests C e, potential C (.hoist r) sc < potential C (.stmt (.loop a c ss)) sc + slack (.hoist r) sc
/-- **The residual of `reason`**: the landed inequality. -/
def ReasonResidual (C : Contract) : Prop :=
  ∀ c c' m m' Γ sc, Prepared C sc Γ (.requireReason c m) (.requireReason c' m') →
    m'.bytesLit?.isSome = true → potential C (.stmt (.revertReason m')) {sc with top := false} <
      potential C (.stmt (.requireReason c m)) sc
/-- **The residual of `loop`**, eased by the `slack` of the lowered statement. -/
def LoopResidual (C : Contract) : Prop :=
  ∀ s s' Γ sc ss, sourceLoop s = true → LoopPrepared C sc Γ s s' → Lowers sc s' ss →
    ∀ t ∈ ss, potential C (.stmt t) sc < potential C (.stmt s) sc + slack (.stmt t) sc

/-- **`StmtBounds` at `refined C` is exactly the four residuals**: the other fields hold in full. -/
theorem stmtBounds_iff : StmtBounds C (refined C) ↔
    OwnResidual C ∧ ClauseResidual C ∧ ReasonResidual C ∧ LoopResidual C where
  mp b := ⟨fun _ _ _ _ one p _ he q _ hr => (stmt_iff (own_plain (.inl one))).mp (b.own _ _ _ _ one p _ he q _ hr),
    fun _ _ _ _ _ _ _ p _ he q _ hr => (stmt_iff rfl).mp (b.clause _ _ _ _ _ _ _ p _ he q _ hr),
    fun _ _ _ _ _ _ p lit => (stmt_iff rfl).mp (b.reason _ _ _ _ _ _ p lit),
    fun _ _ _ _ _ src p low _ ht => (stmt_iff (own_plain (.inr src))).mp (b.loop _ _ _ _ _ src p low _ ht)⟩
  mpr := fun ⟨own, clause, reason, loop⟩ =>
    let ⟨scope, body, message⟩ := refined_scopeBounds C
    { scope with
      body, message
      own := fun _ _ _ _ one p _ he q _ hr =>
        (stmt_iff (own_plain (.inl one))).mpr (own _ _ _ _ one p _ he q _ hr)
      clause := fun _ _ _ _ _ _ _ p _ he q _ hr => (stmt_iff rfl).mpr (clause _ _ _ _ _ _ _ p _ he q _ hr)
      reason := fun _ _ _ _ _ _ p lit => (stmt_iff rfl).mpr (reason _ _ _ _ _ _ p lit)
      loop := fun _ _ _ _ _ src p low _ ht =>
        (stmt_iff (own_plain (.inr src))).mpr (loop _ _ _ _ _ src p low _ ht) }

/-- The passes keep the empty literal. -/
private theorem empty_kept (C : Contract) : Prepared C {funs := []} []
    (.requireReason (.name "y") (.bytesLit [])) (.requireReason (.name "y") (.bytesLit [])) := by
  have width : bytesTy? "#bytes" = none := by
    unfold bytesTy?
    rw [show "#bytes".startsWith "bytes" = false from
      (Correctness.Lowering.Total.FunctionTypeParserLaws.startsWith_lit "#bytes".data "bytes").trans
        (by decide)]; rfl
  have bytes : bytesPure C [] (.call bytesLitName []) = .ok (.call bytesLitName []) := by
    rw [bytesPure_call C [] _ _ (by decide)]
    simp [bytesLitName, width, show "#bytes".startsWith "#bytesPrefix" = false by decide, dynBytesTy,
      encodeBuiltin, pure, Except.pure, bind, Except.bind]
    cases lookupBy "#bytes" C.funs <;> rfl
  let m := RawStmt.requireReason (.name "y") (.call bytesLitName [])
  refine ⟨m, m, m, rfl, ?_, ?_, ?_⟩
  · simp only [m, RawStmt.mapExprsM, (fnPure_other C []).2.1, fnPure_call_nil]; rfl
  · simp only [m, bytesStmt, RawStmt.mapExprsM, (bytesPure_other C []).2.1, bytes]; rfl
  · simp only [m, RawStmt.mapExprsM, (narrowPure_other C _ []).2.1, narrowPure_call]; rfl

/-- **Each residual fails, in every contract**:
`own` at `if (x[y] == b) {}` and `clause` at `while (x[y] == b) {}`, lowered, with `x` a `bytes32`;
`reason` at the raw `requireReason` of `y` and `""`; `loop` at a loop of `Loops.loop_obstruction`. -/
theorem residuals_fail (C : Contract) :
    ¬ OwnResidual C ∧ ¬ ClauseResidual C ∧ ¬ ReasonResidual C ∧ ¬ LoopResidual C := by
  let sc : ElabScope := { funs := [] }
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have prep : Prepared C sc byteCtx (.ite (byteTest (.name "y")) [] []) _ :=
      byteTest_prepared (j := .name "y") (k := .name "y") [] [] rfl ((fnPure_other C byteCtx).2.1 "y")
        ((bytesPure_other C byteCtx).2.1 "y") (by simp only [RawExpr.hasIncDec, RawExpr.any]; rfl) rfl
        ((narrowPure_other C sc.unchecked byteCtx).2.1 "y")
    have := sixteen_le_unit (C := C)
    have : potential C (.hoist (byteAt (.name "y"))) sc = unit C * 1 + 0 + (unit C * 6 + 0 + 1) := rfl
    have := h _ _ byteCtx sc rfl prep _ List.mem_cons_self rfl (byteAt (.name "y")) List.mem_cons_self
    have := slack_hoist_le (byteAt (.name "y")) sc
    have : potential C (.stmt (.ite (byteTest (.name "y")) [] [])) sc = 7 := rfl
    omega
  · obtain ⟨a', c', prep, e, he, hq, r, hr, high⟩ := Loops.clause_obstruction C sc
    have := h _ _ _ _ _ _ _ prep e he hq r hr; have := slack_hoist_le r sc; omega
  · exact Nat.lt_irrefl 9 (h _ _ _ _ _ sc (empty_kept C) rfl)
  · obtain ⟨s, t, src, prep, low, high⟩ := Loops.loop_obstruction C sc [] 2
    have := h _ _ _ _ _ src prep low t List.mem_cons_self; have := (refined_eq (C := C) (.stmt t) sc).2.2
    omega
end Statement

/-! ## `try` and the receiver push -/
section Entries
open TryDecreases ReceiverPushDecreases Try
open HoistCallTailDecreases (Requests)
open StmtDecreases (Prepared)
open TryPushFamilies (PushRequest)
/-- Where `#callValue` is declared nothing has slack: `refined C` orders calls as `potential C` does. -/
theorem slack_declared (h : ¬ Undeclared sc) (i : Call) : slack i sc = 0 :=
  slack_plain fun x => h x.1
variable [FreshNames] {R : RawExpr → RawExpr → Prop} {e : RawExpr} {g : String} {args : List RawExpr}
  {rets : List (RawTy × String)} {ok err : List RawStmt} {code : Option String} {pnc other : List RawStmt}
/-- **The residual of `operand`**: the landed inequality, eased by the `slack` of the request. At
`Within C` it follows from `OperandRoom`, by `operand_field`. -/
def OperandResidual (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope) (s : RawStmt) :=
  ∀ s' Γ, Prepared C sc Γ s s' → ∀ a ∈ s'.exprs, ∀ i, Requests C R a i →
    potential C i sc < potential C (.stmt s) sc + slack i sc

/-- **`TryBounds` at `refined C` is exactly three inequalities on `potential C`**, for any output
relation; `own`, `clause` and `binder` hold in full. -/
theorem tryBounds_iff : let s := RawStmt.tryCall e g args rets ok err code pnc other
    TryBounds C R (refined C) e g args rets ok err code pnc other sc (refined C (.stmt s) sc) ↔
      OperandResidual C R sc s ∧ AttemptRoom C sc g args (potential C (.stmt s) sc) ∧
        CheckRoom C sc rets (potential C (.stmt s) sc) where
  mp b := ⟨fun s' Γ p a ha i hi => (stmt_iff rfl).mp (b.operand s' Γ p a ha i hi),
    attempt_field.mp fun d x raw t l h => (stmt_iff rfl).mp (b.attempt d x raw t l h),
    fun r hr => (stmt_iff rfl).mp (b.check _ (.width (T := r.1) .int 256 hr))⟩
  mpr := fun ⟨operand, attempt, check⟩ =>
    { operand := fun s' Γ p a ha i hi => (stmt_iff rfl).mpr (operand s' Γ p a ha i hi)
      attempt := fun d x raw t l h => transfer_stmt rfl (attempt_field.mpr attempt d x raw t l h)
      check := fun t ht => transfer_stmt rfl (check_field.mpr check t ht)
      own := (transfer_stmt rfl <| own_field · ·), clause := (transfer_stmt rfl <| clause_field · ·)
      binder := (transfer_stmt rfl <| binder_field · · · ·) }

/-- **The residuals of `first`, `getter` and `pushed`**, eased alike. At `Within C`, and at one entry,
they follow from `PushPaid`, by the landed `first_lt`, `getter_lt` and `pushed_lt`. -/
def PushResiduals (C : Contract) (R : RawExpr → RawExpr → Prop) : Prop :=
  ∀ f args a sc Γ r b, Prepared C sc Γ (pushOn (.call f args) a) (pushOn r b) → ∀ i,
    PushRequest C R r b i →
      potential C i sc < potential C (.stmt (pushOn (.call f args) a)) sc + slack i sc

/-- **`ReceiverPushBounds` at `refined C` is exactly these residuals**; `late` holds in full. -/
theorem pushBounds_iff : ReceiverPushBounds C R (refined C) ↔ PushResiduals C R where
  mp b _ _ _ _ _ _ _ p _
    | .first he hi => (stmt_iff rfl).mp (b.first _ _ _ _ _ _ _ p _ he _ hi)
    | .getter got => (stmt_iff rfl).mp (b.getter _ _ _ _ _ _ _ _ _ _ p got)
    | .pushed got hi => (stmt_iff rfl).mp (b.pushed _ _ _ _ _ _ _ _ _ _ p got _ hi)
  mpr h :=
    { first := fun _ _ _ _ _ _ _ p _ he _ hi => (stmt_iff rfl).mpr (h _ _ _ _ _ _ _ p _ (.first he hi))
      late := fun _ _ _ _ T y x => transfer_stmt rfl (ReceiverPush.late_lt T y x _ _)
      getter := fun _ _ _ _ _ _ _ _ _ _ p got => (stmt_iff rfl).mpr (h _ _ _ _ _ _ _ p _ (.getter got))
      pushed := fun _ _ _ _ _ _ _ _ _ _ p got _ hi => (stmt_iff rfl).mpr (h _ _ _ _ _ _ _ p _ (.pushed got hi)) }

/-- **`check` and `attempt` fail** at `try this.g() returns (T x) {} catch {}` and, with `g` declared
external, `try this.g(1) {} catch {}`. **`operand` fails**, at `Within C`, at `try r.g(x[y]) {} catch {}`, shown where
`#callValue` is declared and `g` is not. -/
theorem try_fails (C : Contract) (sc : ElabScope) (g x r : String) (T : RawTy) :
    ¬ CheckRoom C sc [(T, x)] (potential C (.stmt (bare (.env .selfAddress) g [] [(T, x)])) sc) ∧
    (sc.funs.any (·.1 == g) = true → fnExternalEntry C g = true →
      ¬ AttemptRoom C sc g [.num 1] (potential C (.stmt (bare (.env .selfAddress) g [.num 1] [])) sc)) ∧
    (¬ Undeclared sc → sc.funs.any (·.1 == g) = false →
      ¬ OperandResidual C (Within C) sc (bare (.name r) g [.index (.name "x") (.name "y")] [])) :=
  ⟨(check_fails g x T).2.1, attempt_fails, fun known absent h => (operand_fails r g).2
    { operand := fun s' Γ p a ha i hi => by simpa [slack_declared known] using h s' Γ p a ha i hi
      attempt := fun d => by rw [absent] at d; cases d
      check := check_field.mpr nofun, own := own_field, clause := clause_field, binder := binder_field }⟩

/-- **`first`, `getter` and `pushed` each fail in every contract**, at some `f(…).push(0);` and
some `f().push(…);`, shown where `#callValue` is declared; `pushed` at `Within C`, the others at any `R`. -/
theorem push_fails (C : Contract) (D : FunDecl) : let sc : ElabScope := { funs := [(callValueName, D)] }
    let high s i := potential C (.stmt s) sc + slack i sc ≤ potential C i sc
    (∃ args as, let s := pushOn (.call "f" args) (.num 0)
      Prepared C sc byteCtx s (pushOn (.call "f" as) (.num 0)) ∧ high s (getterCall "f" as) ∧
        ∃ e ∈ hoistedFirst (.num 0) (.call "f" as), ∃ i, (∀ R, Requests C R e i) ∧ high s i) ∧
    ∃ a b i, let s := pushOn (.call "f" []) a
      Prepared C sc byteCtx s (pushOn (.call "f" []) b) ∧ Requests C (Within C) b i ∧ high s i := by
  intro sc high
  have none := slack_declared (sc := sc) (by simp [Undeclared, sc])
  have ⟨args, as, prep, getter, first⟩ := ReceiverPush.getter_fails C sc (.inl rfl)
  have ⟨g, xs, own, heavy⟩ := first rfl
  have ⟨b, i, prep', asked, heavy'⟩ := ReceiverPush.pushed_fails C sc
  exact ⟨⟨args, as, prep, by simpa only [high, none] using getter, _, own, _, fun _ => .call g xs,
    by simpa only [high, none] using heavy⟩, _, b, i, prep', asked, by simpa only [high, none] using heavy'⟩

/-- So no `ReceiverPushBounds` holds at `refined C`, whatever hoisting may return. -/
theorem not_pushBounds (C : Contract) (R : RawExpr → RawExpr → Prop) :
    ¬ ReceiverPushBounds C R (refined C) := fun b =>
  let ⟨⟨args, as, prep, high, _⟩, _⟩ := push_fails C { params := [], body := [] }
  Nat.not_lt.mpr high (pushBounds_iff.mp b _ args _ _ _ _ _ prep _
    (.getter (as := as) (.getter rfl fun _ h => .inl h)))
end Entries

/-! ## `refined C` as the last component -/
section Last
open StatementLexLift NestedBuiltinLift LoopPayment HoistCallTailDecreases
variable {α : Type} [WellFoundedRelation α] {d : Call → ElabScope → α} {m : α}
  {c : Call → ElabScope → Nat} {R : RawExpr → RawExpr → Prop}

/-- **The transfer at `pair d (refined C)`**, below every hoist and every parent not `Exceptional`:
`d` stays and the landed potential drops. The lifts `StatementLexLift.Stmt` assume this `Falls`. -/
theorem falls_plain (parent : ¬ Exceptional j sc' ∨ ∃ e, j = .hoist e) (stays : Stays d i sc m)
    (low : potential C i sc < potential C j sc') : Falls d (refined C) i sc m (refined C j sc') :=
  .of_stays stays (parent.elim (transfer · low) fun ⟨_, h⟩ => by subst h; exact transfer_hoist low)

/-- The same below an exceptional statement, at the exact cost; its hoist meets it. -/
theorem falls_self (h : Undeclared sc') (hs : selfCall? s = some as) (stays : Stays d i sc m)
    (low : potential C i sc ≤ callCost C sc' callValueName as + min 1 (slack i sc)) :
    Falls d (refined C) i sc m (refined C (.stmt s) sc') :=
  .of_stays stays (((self_pays_iff h).2 s hs).mpr low)

variable (narrow : ∀ e a, R e a → Within C e a)
include narrow
/-- **The statement of `RankOpen.bounds` at `pair (pair c payment) (refined C)`**, conditional on
`c` and `payment`, as `NestedBuiltinLift.nested_potential_bounds` is. -/
theorem nested_refined_bounds
    (leading : LexLift.NoRise (MemberRequest C) (HoistBuiltinDecreases.Generated R) c)
    (paid : LexLift.NoRise (MemberRequest C) (HoistBuiltinDecreases.Generated R) payment) :
    BuiltinBoundsV2 (MemberRequest C) (HoistBuiltinDecreases.Generated R) (pair (pair c payment) (refined C)) :=
  nested_bounds leading paid (LexLift.bounds_narrow narrow (refined_bounds C))

/-- **The statement of `RankOpen.early` at `pair (pair c payment) (refined C)`**, likewise. -/
theorem nested_refined_early (leading : LexLift.NoRise EarlyRequest (EarlyGenerated R) c)
    (paid : LexLift.NoRise EarlyRequest (EarlyGenerated R) payment) :
    BuiltinBoundsV2 EarlyRequest (EarlyGenerated R) (pair (pair c payment) (refined C)) :=
  nested_bounds leading paid (LexLift.early_narrow narrow (refined_early C))

/-- **The bounds of the call tail at `pair d (refined C)`**, where `d` stays at each request. -/
theorem tail_pair (stays : ∀ sc f args i, TailLexLift.TailRequest C R sc f args i →
      Stays d i sc (d (.hoist (.call f args)) sc)) : CallTailBoundsV2 C R (pair d (refined C)) :=
  TailLexLift.boundsV2_of_steady (TailLexLift.boundsV2_mono narrow (refined_tailBoundsV2 C)) stays
end Last

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RefinedPotential.stmtBounds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms stmtBounds_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RefinedPotential.push_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms push_fails
end Solidity.ElabKnotLaws.RankClosed.RefinedPotential
