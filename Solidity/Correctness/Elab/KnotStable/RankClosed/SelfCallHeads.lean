import Solidity.Correctness.Elab.KnotStable.StmtDecreases.ValueCall
import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve

/-!
# The reserved components that also charge the self calls of a statement

`try this.g(…)` runs `g` by a `.callRet` (`trySelfBodyWith`), and a send of all the gas to the
contract itself runs `receive` by one (`receiveSelfBodyWith`). `DispatchReserve.value` charges the
statement for neither head, so at `raised` both requests can rise (`landed_rises`). `rootsV2`,
`weightV2` and `valueV2` are `roots`, `Scheme.weight` and `value` with these calls, `selfRoots`,
added, at any scheme, also where the guards of production fail and it requests nothing.

* `value_le`, `valueV2_eq`: at least `value`, and equal to it on a hoist, a `.callRet` and a
  statement without a self root at any depth. The names in `V2` are the landed lemmas at `valueV2`.
* `raised_try`, `raised_receive`: the two requests do not rise at `raised`, the second if the
  charges agree at `receiveReader` and the statement's reader and the value costs at most the amount.
  `final_receive` is the second at the two landed charges, for a hoisted value of the prepared
  amount; that hoisting raises no charge stays a hypothesis.
* `prepared_added`, `unchecked_added`: neither the four passes, under the conditions of
  `reserved_passes`, nor the rewrite of `unchecked` raise the added charge; `reserved_added` has
  both at the two landed charges, raised.
* A dispatch writes self roots only in an external call (`external_added`), alone or in a selector
  chain (`selector_added`); its other statements have none (`dispatch_none`). A parent that pays
  covers them: `callValue_noRiseV2`, `callValue_staysV2`, `dispatch_noRiseV2`.

All bounds are `≤`. Not treated: the call statements in a statement under the passes, the other
requests of the two arms, the lowering of a loop that holds a `try` or a send, and external calls
not written by a dispatch. `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.SelfCallHeads
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional CallArm
open ElabAgree.StmtDecreases (receiveReader Prepared)
open ElabAgree.TryDecreases (SimpleRaw)
open LoopCodings (most peak most_le)
open ElabLoopMeasure (stmtCount)
open DispatchReserve
/-- **The self call that production can request at a statement**: of the function of a `try`, and of
`receive` at a send that forwards all the gas. -/
def selfRoots : RawStmt → List RawExpr
  | .tryCall _ g args .. => [.call g args]
  | .send _ _ _ a true => [.call "receive" [a]]
  | _ => []
/-- The calls that a statement makes, its self call included. -/
def rootsV2 (s : RawStmt) : List RawExpr := roots s ++ selfRoots s
/-- The largest charge in a statement: of an expression, or of a call that a statement makes. -/
def weightV2 (R : Scheme) (s : RawStmt) : Nat :=
  max (peak (exprPotential R.w) s) (most R.root (s.flatMapDeep rootsV2))
/-- **The component of a scheme that also charges self calls.** -/
def valueV2 (R : ElabScope → Scheme) : Call → ElabScope → Nat
  | .stmt s, sc => weightV2 (R sc) s + (R sc).unit * stmtCount s
  | i, sc => value R i sc
/-- The added charge: the largest one of a self call in a statement, at any depth. -/
def added (R : Scheme) (s : RawStmt) : Nat := most R.root (s.flatMapDeep selfRoots)
variable {R : Scheme} {S : ElabScope → Scheme} {n : Nat} {sc sc' : ElabScope} {s : RawStmt}
/-- A maximum over a statement, read off its own list and its blocks. -/
private theorem deep_le {g : RawExpr → Nat} (f : RawStmt → List RawExpr) (s : RawStmt) :
    most g (s.flatMapDeep f) ≤ n ↔
      most g (f s) ≤ n ∧ ∀ b ∈ s.blocks, ∀ t ∈ b, most g (t.flatMapDeep f) ≤ n := by
  rw [RawStmt.flatMapDeep_eq]
  simp only [most_le, List.mem_append, List.mem_flatMap]
  grind
private theorem deep_split {g : RawExpr → Nat} (s : RawStmt) : most g (s.flatMapDeep rootsV2) ≤ n ↔
    most g (s.flatMapDeep roots) ≤ n ∧ most g (s.flatMapDeep selfRoots) ≤ n := by
  generalize hk : CalleeKernel.stmtWeight s = k
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    have step b (hb : b ∈ s.blocks) t (ht : t ∈ b) := ih _ (by
      have := (mem_le ht).2.2; have := (block_le hb).2.2; omega) t rfl
    rw [deep_le, deep_le roots, deep_le selfRoots]
    simp only [rootsV2, most_le, List.forall_mem_append] at step ⊢
    grind
/-- **The new weight is the landed one and the added charge.** -/
theorem weightV2_eq (R : Scheme) (s : RawStmt) : weightV2 R s = max (R.weight s) (added R s) := by
  have key (n) : weightV2 R s ≤ n ↔ max (R.weight s) (added R s) ≤ n := by
    simp only [weightV2, Scheme.weight, added, Nat.max_le, deep_split, and_assoc]
  exact Nat.le_antisymm ((key _).mpr (Nat.le_refl _)) ((key _).mp (Nat.le_refl _))
/-- **The new value is never smaller.** -/
theorem value_le (i : Call) (sc : ElabScope) : value S i sc ≤ valueV2 S i sc := by
  cases i with
  | stmt s =>
    rw [valueV2, weightV2_eq]; exact Nat.add_le_add_right (Nat.le_max_left _ _) _
  | _ => exact Nat.le_refl _
/-- **Hoist and `.callRet` entries, and statements without a self root, keep their value.** -/
theorem valueV2_eq (i : Call) (sc : ElabScope)
    (none : ∀ s, i = .stmt s → s.flatMapDeep selfRoots = []) : valueV2 S i sc = value S i sc := by
  cases i with
  | stmt s =>
    rw [valueV2, weightV2_eq, added, none s rfl, value]; simp only [most, Nat.max_zero]
  | _ => rfl
private theorem plain_eq (h : s.flatMapDeep selfRoots = []) :
    valueV2 S (.stmt s) sc = value S (.stmt s) sc :=
  valueV2_eq _ _ fun _ eq => by cases eq; exact h

/-! ## Steps between a statement, its call and its blocks -/
/-- **Reading off a statement**: `DispatchReserve.statement_le_iff` with the added charge. -/
theorem statement_le_iffV2 : valueV2 S (.stmt s) sc ≤ n ↔
    peak (exprPotential (S sc).w) s + (S sc).unit * stmtCount s ≤ n ∧
      most (S sc).root (s.flatMapDeep roots) + (S sc).unit * stmtCount s ≤ n ∧
      added (S sc) s + (S sc).unit * stmtCount s ≤ n := by
  simp only [valueV2, weightV2_eq, Scheme.weight]; omega
/-- **To a statement of a block**, where both scopes have the same scheme. -/
theorem nested_leV2 {s t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b)
    (same : S sc' = S sc) : valueV2 S (.stmt t) sc' ≤ valueV2 S (.stmt s) sc := by
  simp only [valueV2, same, weightV2_eq]
  refine Nat.add_le_add (Nat.max_le.mpr ⟨?_, ?_⟩)
    (Nat.mul_le_mul_left _ (Nat.le_trans (mem_le ht).1 (block_le hb).1))
  · exact Nat.le_trans ((weight_le.mp (Nat.le_refl _)).2.2 b hb t ht) (Nat.le_max_left _ _)
  · exact Nat.le_trans (((deep_le _ _).mp (Nat.le_refl _)).2 b hb t ht) (Nat.le_max_right _ _)
variable {f : String} {as : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat}
  {t c₀ rn sf : Bool}
private theorem call_none (e : RawExpr) (as : List RawExpr) :
    (RawStmt.call e as).flatMapDeep selfRoots = [] := by rw [RawStmt.flatMapDeep_eq]; rfl
/-- A call statement costs its call: head and arguments. -/
theorem call_statementV2 : valueV2 S (.stmt (.call (.name f) as)) sc =
    max (S sc).w.atom ((S sc).head f + exprPotentials (S sc).w as) :=
  (plain_eq (call_none _ _)).trans call_statement
/-- **From a call statement to its call**, at any scheme. -/
theorem statement_callRetV2 : valueV2 S (.callRet f as res w t c₀ rn sf) sc ≤
    valueV2 S (.stmt (.call (.name f) as)) sc :=
  Nat.le_trans (statement_callRet (res := res) (w := w) (t := t) (c₀ := c₀) (rn := rn) (sf := sf))
    (value_le _ _)
/-- A statement costs at least each call in its expressions. -/
theorem statement_callV2 (h : .call f as ∈ s.exprs) :
    (S sc).w.call f + exprPotentials (S sc).w as ≤ valueV2 S (.stmt s) sc :=
  Nat.le_trans (statement_call h) (value_le _ _)
/-- From a call statement to the hoist of its call, where the head costs what the call does. -/
theorem statement_hoistV2 (enter : (S sc).w.call f ≤ (S sc).head f) :
    valueV2 S (.hoist (.call f as)) sc ≤ valueV2 S (.stmt (.call (.name f) as)) sc :=
  Nat.le_trans (statement_hoist enter) (value_le _ _)
/-- **The rewriting of a callee that is not a name to `#callValue` changes nothing.** -/
theorem rewrite_eqV2 (L : Light (S sc)) {e : RawExpr} (name : ∀ x, e ≠ .name x)
    (kept : ∀ b m, e = .field b m → ["push", "pop", "transfer"].contains m = false)
    (member : ∀ n m, e = .field (.name n) m → builtinMember n m = false) :
    valueV2 S (.stmt (.call (.name callValueName) (e :: as))) sc =
      valueV2 S (.stmt (.call e as)) sc := by
  rw [plain_eq (call_none _ _), plain_eq (call_none _ _), rewrite_eq L name kept member]
/-- **A statement costs at least its self call**: head and arguments. -/
theorem self_le (h : .call f as ∈ selfRoots s) :
    (S sc).head f + exprPotentials (S sc).w as ≤ valueV2 S (.stmt s) sc := by
  rw [valueV2, weightV2_eq]
  exact Nat.le_trans (most_le.mp ((deep_le _ _).mp (Nat.le_refl (added (S sc) s))).1 _ h)
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ _))
/-- A pass that keeps the charge of an expression keeps that of the statement's own self call. -/
private theorem own_step {F : RawExpr → Except String RawExpr}
    (keep : ∀ a b, F a = .ok b → exprPotential R.w b ≤ exprPotential R.w a) {s out : RawStmt}
    (run : s.mapExprsM F = .ok out) : most R.root (selfRoots out) ≤ most R.root (selfRoots s) := by
  cases s <;> simp only [RawStmt.mapExprsM] at run
  all_goals
    repeat' (obtain ⟨_, _, next⟩ := RankPotential.bind_ok run; clear run
             have run := next; clear next)
    cases run
  case tryCall args _ _ _ _ _ _ _ _ args' hs =>
    have := mapM_potentials R.w F keep args args' hs
    simp only [selfRoots, most, Scheme.root]; omega
  case send gas _ _ _ _ a' ha =>
    have := keep _ a' ha
    cases gas <;> simp only [selfRoots, most, Scheme.root, exprPotentials] <;> omega
  all_goals exact Nat.zero_le _
private theorem added_step {s out : RawStmt} (blocks : out.blocks = s.blocks)
    (own : most R.root (selfRoots out) ≤ most R.root (selfRoots s)) : added R out ≤ added R s :=
  have low := (deep_le _ _).mp (Nat.le_refl (added R s))
  (deep_le _ _).mpr ⟨Nat.le_trans own low.1, blocks ▸ low.2⟩
variable {c k : String → Nat} {p : Part}
/-- What `reserved_passes` gives at a part: the landed conditions on the charges. -/
def Passes (c : String → Nat) : Part → Prop
  | .payment => PassPaymentCharges.FreeWrites c
  | .leading => TryPushCodings.Conditions (OutputCodings.count c)
section Passes
variable [FreshNames] {C : Contract} {Γ : ECtx}
private theorem passes_low (h : Passes c p) (funs : List (Name × FunDecl)) (unc : Bool)
    (a b : RawExpr) : (a.orderNamed funs = .ok b ∨ fnPure C Γ a = .ok b ∨
      bytesPure C Γ a = .ok b ∨ narrowPure C unc Γ a = .ok b) →
    exprPotential (scheme c k p).w b ≤ exprPotential (scheme c k p).w a := by
  open PassPaymentCharges LoopPreparationPeak in
  cases p with
  | payment => exact (·.elim (orderNamed_keep constructors orderTerms funs a b)
      (·.elim (fnPure_keep constructors (byteCasts h) (functionTerms h) a b)
        (·.elim (bytesPure_keep constructors (byteCasts h) (byteTerms h) a b)
          (narrowPure_keep h unc a b))))
  | leading => exact (·.elim (TryPushCodings.orderNamed_le h funs a b)
      (·.elim (TryPushCodings.fnPure_le h a b)
        (·.elim (TryPushCodings.bytesPure_le h a b) (TryPushCodings.narrowPure_le h a b))))
private theorem bytes_own (h : Passes c p) {s out : RawStmt} (run : bytesStmt C Γ s = .ok out) :
    most (scheme c k p).root (selfRoots out) ≤ most (scheme c k p).root (selfRoots s) := by
  unfold bytesStmt at run
  obtain ⟨mid, step, finish⟩ := RankPotential.bind_ok run
  refine Nat.le_trans ?_ (own_step (fun a b hb => passes_low (Γ := Γ) h [] false a b
    (.inr (.inr (.inl hb)))) step)
  split at finish
  case h_5 => cases finish; exact Nat.le_refl _
  all_goals obtain ⟨_, _, finish⟩ := RankPotential.bind_ok finish; cases finish; exact Nat.zero_le _
private theorem prepared_own (h : Passes c p) {s s' : RawStmt} (prep : Prepared C sc Γ s s') :
    most (scheme c k p).root (selfRoots s') ≤ most (scheme c k p).root (selfRoots s) := by
  obtain ⟨s₁, s₂, s₃, order, fn, bytes, narrow⟩ := prep
  have low := passes_low (C := C) (Γ := Γ) (k := k) h sc.funs sc.unchecked
  exact Nat.le_trans (own_step (fun a b hb => low a b (.inr (.inr (.inr hb)))) narrow) <|
    Nat.le_trans (bytes_own h bytes) <|
    Nat.le_trans (own_step (fun a b hb => low a b (.inr (.inl hb))) fn)
      (own_step (fun a b hb => low a b (.inl hb)) order)
/-- **The preprocessing passes do not raise the added charge**, narrowing included. -/
theorem prepared_added (h : Passes c p) {s s' : RawStmt} (prep : Prepared C sc Γ s s') :
    added (scheme c k p) s' ≤ added (scheme c k p) s := by
  refine added_step ?_ (prepared_own h prep)
  obtain ⟨s₁, s₂, s₃, order, fn, bytes, narrow⟩ := prep
  exact (RawStmt.mapExprsM_blocks _ _ _ narrow).trans <|
    (RawStmt.bytesStmt_blocks C Γ _ _ bytes).trans
      ((RawStmt.mapExprsM_blocks _ _ _ fn).trans (RawStmt.mapExprsM_blocks _ _ _ order))
end Passes
private theorem uncheck_low (e out : RawExpr) (h : e.uncheck = .ok out) :
    exprPotential (scheme c k p).w out ≤ exprPotential (scheme c k p).w e := by
  cases p with
  | payment => exact LoopPaymentCharges.uncheck_cost e out h
  | leading =>
    refine mapM_potential _ _ (fun a b hab => ?_) e out h
    obtain ⟨mid, hm, hab⟩ := RankPotential.bind_ok hab
    have := UncheckedNegationEntryV2.foldConst_output_potential
      (OutputCodings.callWeights c) rfl rfl a mid hm
    cases mid <;> simp only [] at hab <;> cases hab <;> exact this
section Uncheck
attribute [local irreducible] RawExpr.uncheck
private theorem uncheck_added
    (keep : ∀ a b, a.uncheck = .ok b → exprPotential R.w b ≤ exprPotential R.w a) (m : Nat) :
    ∀ ss, CalleeKernel.listWeight ss = m → ∀ out, uncheckStmts ss = .ok out →
      (∀ s ∈ ss, added R s ≤ n) → ∀ s ∈ out, added R s ≤ n := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rintro (_ | ⟨s, ss⟩) rfl out h low
    · rw [uncheckStmts.eq_def] at h; cases h; exact low
    obtain ⟨hs, htail⟩ := List.forall_mem_cons.mp low
    have rest {b out : List RawStmt} (h : uncheckStmts b = .ok out)
        (hb : CalleeKernel.listWeight b < CalleeKernel.stmtWeight s + CalleeKernel.listWeight ss) :
        (∀ t ∈ b, added R t ≤ n) → ∀ t ∈ out, added R t ≤ n := ih _ hb b rfl out h
    clear ih low
    have pos := CalleeKernel.stmtWeight_pos s
    obtain ⟨own, blocks⟩ := (deep_le _ _).mp hs
    rw [uncheckStmts.eq_def] at h
    cases s <;> try cases ‹OFMode›
    all_goals first
      | (cases h; done)
      | (obtain ⟨s', head, h⟩ := RankPotential.bind_ok h
         obtain ⟨ss', run, h⟩ := RankPotential.bind_ok h; cases h
         exact List.forall_mem_cons.mpr ⟨Nat.le_trans (added_step
           (RawStmt.mapExprsM_blocks _ _ s' head) (own_step keep head)) hs,
             rest run (by omega) htail⟩)
      | (simp only [pure_bind] at h
         repeat' (obtain ⟨_, _, next⟩ := RankPotential.bind_ok h; clear h
                  have h := next; clear next)
         cases h
         refine List.forall_mem_cons.mpr ⟨(deep_le _ _).mpr ?_,
           rest ‹uncheckStmts ss = .ok _› (by omega) htail⟩
         clear hs htail
         have args {es out} := mapM_potentials R.w RawExpr.uncheck keep es out
         simp only [CalleeKernel.stmtWeight, RawStmt.blocks, selfRoots, most, Scheme.root,
           List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at *
         grind [added])
end Uncheck
/-- **The rewrite of `unchecked` does not raise the added charge**, at any charges. -/
theorem unchecked_added (ss body : List RawStmt) (h : uncheckStmts ss = .ok body) :
    ∀ t ∈ body, added (scheme c k p) t ≤ added (scheme c k p) (.unchecked ss) :=
  uncheck_added uncheck_low _ ss rfl body h
    (((deep_le _ _).mp (Nat.le_refl (added (scheme c k p) (.unchecked ss)))).2 ss (.head _))

/-! ## At the raised form -/
variable {K : String → Prop} {r : Nat} {u : ElabScope → String → Nat}
private theorem simple_free {a : RawExpr} (h : SimpleRaw a) :
    exprPotential (scheme c k p).w a = 0 := by
  unfold SimpleRaw at h
  split at h <;> first | contradiction | (cases p <;> rfl)
/-- **The self call of a `try` does not rise at `raised`**: `≤` where the field `attempt` of
`TryBoundsV2` asks for a decrease, at the statement's reader and with its guards and arguments. -/
theorem raised_try (C : Contract) (e g args rets ok err code pnc other) :
    sc.funs.any (·.1 == g) = true → fnExternalEntry C g = true → ∀ raw targets,
      raw.length = args.length → (∀ a ∈ raw, SimpleRaw a) →
        valueV2 (raised K r u p) (.callRet g raw none 256 targets false false true) sc ≤
          valueV2 (raised K r u p) (.stmt (.tryCall e g args rets ok err code pnc other)) sc := by
  intro _ _ raw _ _ all
  have zero : exprPotentials (raised K r u p sc).w raw = 0 := Nat.le_zero.mp <|
    potentials_le _ _ _ fun a ha => Nat.le_of_eq (simple_free (all a ha))
  have := self_le (S := raised K r u p) (sc := sc) (f := g) (as := args)
    (s := .tryCall e g args rets ok err code pnc other) (.head _)
  simp only [valueV2, value, zero] at this ⊢; omega
/-- **The call of `receive` does not rise at `raised`**: `≤` where the premise `body` of
`anyValueSend` asks for a decrease, at the reader of the body of `receive` and with its guards, if
`u` charges both readers alike and the value `v` costs no more than the amount. -/
theorem raised_receive (d : FunDecl) (same : u (receiveReader d sc) = u sc) (T : Option RawTy)
    (x e a v : RawExpr)
    (low : exprPotential (raised K r u p sc).w v ≤ exprPotential (raised K r u p sc).w a) :
    sc.funs.find? (·.1 == "receive") = some ("receive", d) →
      (d.params.isEmpty && d.rets.isEmpty && d.mods.isEmpty) = true →
        valueV2 (raised K r u p) (.callRet "receive" [v] none 256 true false false true)
          (receiveReader d sc) ≤ valueV2 (raised K r u p) (.stmt (.send T x e a true)) sc := by
  intro _ _
  have same : raised K r u p (receiveReader d sc) = raised K r u p sc := by simp only [raised, same]
  have := self_le (S := raised K r u p) (sc := sc) (f := "receive") (as := [a])
    (s := .send T x e a true) (.head _)
  simp only [valueV2, value, same, exprPotentials] at this ⊢; omega
/-- The reader of `receive` declares the same names, so the leading charge does not change. -/
theorem lead_receive (d : FunDecl) (sc : ElabScope) :
    LeadingCount.lead (receiveReader d sc) = LeadingCount.lead sc := by
  have names (f : String) : (receiveReader d sc).funs.all (·.1 != f) = sc.funs.all (·.1 != f) := by
    simp only [receiveReader, List.all_map]; congr 1; funext q; dsimp only [Function.comp]
    split <;> rfl
  have code : CallCodings.coding (receiveReader d sc) = CallCodings.coding sc :=
    funext fun f => by simp only [CallCodings.coding, names]
  funext f; simp only [LeadingCount.lead, LeadingCount.counted, code]
/-- The landed charges with their reserves: three for the payment and one for the leading count. -/
def charges : Part → Nat × (ElabScope → String → Nat)
  | .payment => (3, fun _ => SlicePayment.sliced LoopPayment.hoistWeights.call)
  | .leading => (1, LeadingCount.lead)
/-- The two landed charges, raised. -/
noncomputable abbrev final (K : String → Prop) (p : Part) : ElabScope → Scheme :=
  raised K (charges p).1 (charges p).2 p
private theorem reserved (out : ∀ f, TryPushCodings.Written f → ¬ K f) (p : Part) (sc : ElabScope) :
    Passes (charge K (charges p).1 ((charges p).2 sc)) p := by
  cases p <;> first | exact (reserved_passes out sc).1 | exact (reserved_passes out sc).2
/-- **The conditions of `reserved_passes` give the passes and the rewrite** at the two raised
charges, where no pass writes a name in `K`. -/
theorem reserved_added [FreshNames] {C : Contract} {Γ : ECtx}
    (out : ∀ f, TryPushCodings.Written f → ¬ K f) (p : Part) (sc : ElabScope) :
    (∀ s s', Prepared C sc Γ s s' → added (final K p sc) s' ≤ added (final K p sc) s) ∧
    ∀ ss body, uncheckStmts ss = .ok body →
      ∀ t ∈ body, added (final K p sc) t ≤ added (final K p sc) (.unchecked ss) :=
  ⟨fun _ _ => prepared_added (reserved out p sc), unchecked_added⟩
/-- **The call of `receive` at the two raised charges**, from the source statement: production gives
it a value `v` that hoisting may return for the prepared amount `a'`. No pass writes a name in `K`,
and hoisting raises no charge (`outputs`). -/
theorem final_receive [FreshNames] {C : Contract} {Γ : ECtx} {H : RawExpr → RawExpr → Prop}
    (out : ∀ f, TryPushCodings.Written f → ¬ K f) (p : Part) (sc : ElabScope)
    (outputs : ∀ e v, H e v → exprPotential (final K p sc).w v ≤ exprPotential (final K p sc).w e)
    {T : Option RawTy} {x x' e e' a a' v : RawExpr}
    (prep : Prepared C sc Γ (.send T x e a true) (.send T x' e' a' true)) (hoisted : H a' v)
    (d : FunDecl) : sc.funs.find? (·.1 == "receive") = some ("receive", d) →
      (d.params.isEmpty && d.rets.isEmpty && d.mods.isEmpty) = true →
        valueV2 (final K p) (.callRet "receive" [v] none 256 true false false true)
          (receiveReader d sc) ≤ valueV2 (final K p) (.stmt (.send T x e a true)) sc := by
  have same : (charges p).2 (receiveReader d sc) = (charges p).2 sc := by
    cases p <;> first | rfl | exact lead_receive d sc
  refine raised_receive d same T x e a v (Nat.le_trans (outputs a' v hoisted) ?_)
  change _ ≤ exprPotential (final K p sc).w a
  have : most (final K p sc).root (selfRoots (.send T x' e' a' true)) ≤
    most (final K p sc).root (selfRoots (.send T x e a true)) :=
    prepared_own (reserved out p sc) prep
  simp only [selfRoots, most, Scheme.root, exprPotentials] at this; omega

/-! ## What a dispatch writes -/
/-- An external call adds the call of its function. -/
theorem external_added {e : RawExpr} {g : String} (h : GeneratedExtCall e g as s) :
    added R s = R.head g + exprPotentials R.w as := by
  cases h <;> simp [added, RawStmt.flatMapDeep, selfRoots, most, Scheme.root]
/-- A selector chain adds the calls of its functions, and of the unknown one on one more name. -/
theorem selector_added (L : Light R) {e sl : String} {m : Nat} (h : SelectorChain e sl as m s)
    (heads : ∀ g, R.head g + exprPotentials R.w as ≤ n) : added R s ≤ n := by
  induction h with
  | other x =>
    have := heads "#selector"
    rw [external_added x]; simp only [exprPotentials, exprPotential, L.atom]; omega
  | test g _ _ x ih =>
    refine (deep_le _ _).mpr ⟨Nat.zero_le _, ?_⟩
    have := external_added (R := R) x ▸ heads g
    simp [RawStmt.blocks, added] at this ih ⊢; exact ⟨this, ih⟩
private theorem chain_none {tag : RawExpr} {fail : RawStmt} {body : String → RawStmt}
    (hbody : ∀ g, (body g).flatMapDeep selfRoots = []) (hfail : fail = .revert ∨ fail = panicRevert)
    (cands : List (String × Nat)) : RawStmt.flatMapDeep selfRoots (cands.foldr (fun (g, t) rest =>
      .ite (.binop .eqB tag (.num t)) [body g] [rest]) fail) = [] := by
  induction cands with
  | nil => rcases hfail with rfl | rfl <;> simp [RawStmt.flatMapDeep, selfRoots, panicRevert]
  | cons q qs ih => simp [RawStmt.flatMapDeep, selfRoots, hbody, ih]
/-- **The other statements of a dispatch have no self root**: a capture, a destination, a candidate
call, and the chains of a memory and of a tuple dispatch. By `valueV2_eq` they keep their value. -/
theorem dispatch_none [FreshNames] :
    (∀ E s, Capture E s → s.flatMapDeep selfRoots = []) ∧
    (∀ T y, (RawStmt.declMemory T y none).flatMapDeep selfRoots = []) ∧
    (∀ res as g, (candidateCall res as g).flatMapDeep selfRoots = []) ∧
    (∀ tag dst as fail cands, fail = .revert ∨ fail = panicRevert →
      (CallArm.memoryChain tag dst as fail cands).flatMapDeep selfRoots = []) ∧
    ∀ tag ts as fail (cands : List (String × Nat)), fail = .revert ∨ fail = panicRevert →
      RawStmt.flatMapDeep selfRoots (cands.foldr (fun (g, t) rest => .ite (.binop .eqB tag (.num t))
        [.tupleAssign ts (.call g as)] [rest]) fail) = [] := by
  refine ⟨?_, ?_, ?_, fun tag dst as fail cands h => ?_, fun tag ts as fail cands h => ?_⟩
  · rintro _ _ ⟨_, _, _, _, rfl | rfl | rfl⟩ <;> simp [RawStmt.flatMapDeep, selfRoots]
  · intros; simp [RawStmt.flatMapDeep, selfRoots]
  · rintro (_ | _) as g <;> simp [candidateCall, RawStmt.flatMapDeep, selfRoots]
  · exact chain_none (body := fun g => .assign (.name dst) (.call g as))
      (fun g => by simp [RawStmt.flatMapDeep, selfRoots]) h cands
  · exact chain_none (body := fun g => .tupleAssign ts (.call g as))
      (fun g => by simp [RawStmt.flatMapDeep, selfRoots]) h cands
private theorem carry (none : s.flatMapDeep selfRoots = []) (low : value S (.stmt s) sc ≤ n) :
    valueV2 S (.stmt s) sc ≤ n := plain_eq none ▸ low
variable [FreshNames] {C : Contract} {h : RawExpr} {rest args : List RawExpr}
/-- **`DispatchReserve.callValue_noRise` with the self calls charged.** -/
theorem callValue_noRiseV2 (P : Pays (S sc) sc callValueName) {m : Nat}
    (parent : (S sc).head callValueName + exprPotentials (S sc).w (h :: rest) ≤ m) :
    RankPotential.LexLift.CallValueNoRise C (valueV2 S) sc h rest res w rn m := by
  obtain ⟨named, callee, captured, member, capture, destination, memoryChain⟩ :=
    callValue_noRise (C := C) (res := res) (w := w) (rn := rn) P parent
  obtain ⟨noCapture, noDestination, noCandidate, noChain, _⟩ := dispatch_none
  have keep {s} (none : s.flatMapDeep selfRoots = []) (low : value S (.stmt s) sc < m + 1) :
      valueV2 S (.stmt s) sc < m + 1 := Nat.lt_succ_of_le (carry none (Nat.le_of_lt_succ low))
  refine ⟨named, fun ty y => keep (noCapture (· = h) _ ⟨h, _, _, rfl, .inl rfl⟩) (callee ty y),
    fun j => keep (noCandidate ..) (captured j), fun e e' g s eq he hs => ?_,
    fun eq s hs => keep (noCapture _ _ hs) (capture eq s hs),
    fun eq T y => keep (noDestination ..) (destination eq T y),
    fun eq tag dst as cands fail ht hn len few scope hf => keep (noChain _ _ _ _ _ hf)
      (memoryChain eq tag dst as cands fail ht hn len few scope hf)⟩
  have low : value S (.stmt s) sc ≤ m := Nat.le_of_lt_succ (member e e' g s eq he hs)
  have count : stmtCount s = 0 := by cases hs <;> rfl
  refine Nat.lt_succ_of_le (show valueV2 S (.stmt s) sc ≤ m from ?_)
  have := P.head g
  simp only [valueV2, value, weightV2_eq, count, external_added hs, exprPotentials] at low parent ⊢
  omega
/-- **`DispatchReserve.callValue_stays` with the self calls charged.** -/
theorem callValue_staysV2 (P : Pays (S sc) sc callValueName) :
    RankPotential.LexLift.CallValueNoRise C (valueV2 S) sc h rest res w rn
      (valueV2 S (.callRet callValueName (h :: rest) res w false false rn sf) sc) :=
  callValue_noRiseV2 P (Nat.le_refl _)
/-- **`DispatchReserve.captured_stays` with the self calls charged.** -/
theorem captured_staysV2 (L : ∀ sc, Light (S sc))
    (enter : ∀ sc, (S sc).w.call callValueName ≤ (S sc).head callValueName) :
    FreshCallValuePayment.CaptureStays C (valueV2 S) := by
  intro sc e as res w rn sf h₁ h₂ h₃
  exact StatementLexLift.stays_nat_iff.mpr (carry (dispatch_none.2.2.1 res as _)
    (StatementLexLift.stays_nat_iff.mp (captured_stays (C := C) L enter sc e as res w rn sf
      h₁ h₂ h₃)))
/-- **`DispatchReserve.dispatch_noRise` with the self calls charged.** -/
theorem dispatch_noRiseV2 (P : Pays (S sc) sc f) : OutsideOrdinary.LeadingBounds C (valueV2 S) sc f
    args res (valueV2 S (.callRet f args res w t false rn sf) sc) := by
  have b := dispatch_noRise (C := C) (args := args) (res := res) (w := w) (t := t) (rn := rn)
    (sf := sf) P
  obtain ⟨noCapture, noDestination, noCandidate, noChain, _⟩ := dispatch_none
  have decl T y e : (RawStmt.decl T y (some e)).flatMapDeep selfRoots = [] :=
    noCapture (fun _ => True) _ ⟨e, T, y, trivial, .inl rfl⟩
  refine
    { capture := fun s hs => carry (noCapture _ _ hs) (b.capture s hs)
      destination := fun T y => carry (noDestination ..) (b.destination T y)
      memoryChain := fun tag dst as cands ht hn len hc =>
        carry (noChain _ _ _ _ _ (by unfold memoryFail; split <;> simp))
          (b.memoryChain tag dst as cands ht hn len hc)
      candidate := fun top g as hg hn len =>
        carry (noCandidate ..) (b.candidate top g as hg hn len)
      address := fun top T y => carry (decl ..) (b.address top T y)
      selector := fun top T y a => carry (decl ..) (b.selector top T y a)
      receiver := fun top T y a => carry (decl ..) (b.receiver top T y a)
      selectorChain := fun top e sl as m s ha len few chain => ?_ }
  have cost : exprPotentials (S sc).w as ≤ exprPotentials (S sc).w args :=
    potentials_le _ _ _ fun e he => (ha e he).elim (argument_le _) fun ⟨_, eq⟩ =>
      eq ▸ Nat.le_trans (Nat.le_of_eq P.light.atom) (Nat.zero_le _)
  obtain ⟨count, low⟩ := selectorChain_le P.light chain
    (Nat.le_trans cost (Nat.le_add_left _ ((S sc).head f)))
  have add := selector_added P.light chain fun g => Nat.add_le_add (P.head g) cost
  rw [valueV2, weightV2_eq, count]
  exact Nat.max_le.mpr ⟨low, add⟩
omit [FreshNames] in
/-- **At `raised` the landed value can rise to both requests**, for a reserve above zero: from
`try this.g()` with empty blocks, which meets the two guards of `raised_try` if `g` is in scope and
external, and from a send of all the gas and a literal amount to the contract itself. -/
theorem landed_rises (pos : 0 < r) :
    (∀ g rets t, value (raised K r u p)
        (.stmt (.tryCall (.env .selfAddress) g [] rets [] [] none [] [])) sc <
      value (raised K r u p) (.callRet g [] none 256 t false false true) sc) ∧
    ∀ d x v, value (raised K r u p)
        (.stmt (.send none (.name x) (.env .selfAddress) (.num v) true)) sc <
      value (raised K r u p) (.callRet "receive" [.num v] none 256 true false false true)
        (receiveReader d sc) := by
  constructor <;> intros <;> cases p <;>
    simp [value, raised, scheme, Scheme.weight, peak, LoopCodings.peaks, most, roots, RawStmt.exprs,
      RawStmt.flatMapDeep, stmtCount, ElabLoopMeasure.listCount, exprPotential, exprPotentials,
      SlicePayment.withCalls, OutputCodings.callWeights, LoopPayment.hoistWeights] <;> omega
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SelfCallHeads.nested_leV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nested_leV2
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SelfCallHeads.statement_le_iffV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms statement_le_iffV2
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SelfCallHeads.call_statementV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms call_statementV2
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SelfCallHeads.statement_callRetV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms statement_callRetV2
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SelfCallHeads.statement_callV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms statement_callV2
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SelfCallHeads.statement_hoistV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms statement_hoistV2
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SelfCallHeads.rewrite_eqV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rewrite_eqV2
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SelfCallHeads.raised_try' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_try
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SelfCallHeads.reserved_added' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reserved_added
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SelfCallHeads.final_receive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms final_receive
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SelfCallHeads.callValue_staysV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callValue_staysV2
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SelfCallHeads.captured_staysV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms captured_staysV2
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SelfCallHeads.dispatch_noRiseV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatch_noRiseV2
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SelfCallHeads.landed_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed_rises
end Solidity.ElabKnotLaws.RankClosed.SelfCallHeads
