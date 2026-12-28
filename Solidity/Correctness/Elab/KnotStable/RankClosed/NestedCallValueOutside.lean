import Solidity.Correctness.Elab.KnotStable.RankClosed.FreshCallValuePayment
import Solidity.Correctness.Elab.KnotStable.RankClosed.SlicePayment

/-!
# The undeclared `#callValue` at a rank whose first component is a pair

`FreshCallValue.callValue_agree` asks `Keeps C p`: whatever `potential C` puts below the parent, `p`
does too. With a leading count `c` and a payment `m` in front that is too much, because either may
rise at a call that the parent never makes: `keeps_fails` has a loop as such a call, for the landed
payment. `NestedCallLift.nested_reached` takes the clause `captured` at every fresh name, also at a
clash, whether or not some context captures `e` there (`captured_at_clash`).

* `ReachedClauses`: the calls that the parent `#callValue(e, as…)` reaches, with the landed guards:
  the memory dispatch only where `memoryCall` selects it, the scalar route without `named` only
  below the top, the captured callee only where a context `Selects` it, and `#callValue(as…)` only
  if a fresh name spells `#callValue`.
* `callValue_agree`: the cut agreement at any potential, in any well-founded order, at every knot,
  from the comparisons at those calls. It holds in every scope, so in every `Undeclared` one.
* `clauses_of_keeps`: `Keeps` and `CapturePays` imply them, so this asks no more than
  the landed form.
* `Drops`: `c` drops, or `c` does not rise and `m` drops, or neither rises and `q` drops. It is the
  order of `pair (pair c m) q` (`drops_iff`), asked call by call. `m` is a parameter, so it can be
  `SlicePayment.paymentAt u`. `nested_agree` is the cut agreement there.
* `refined_agree`: with `FreshCallValue.refined C` last it is enough that at each reached call `c`
  drops or neither `c` nor `m` rises.
* `landed_agree`: with `potential C` last, `c` or `m` must also drop at the clash. That potential
  does not pay there in general (`landed_short`), and `landed_needs_leading` shows that the drop is
  necessary at the callees named there.
* `callValue_outside`, `nested_outside`, `refined_outside`, `landed_outside`: the agreement at the
  measured knot, at all arguments. This is `OutsideAgree` at the callee `#callValue`
  (`outsideAgree_of_ordinary`), the case that `et3r-rank-closed-nested-ordinary-outside` leaves as a
  hypothesis.

The conditions on `c` and `m` are hypotheses. The plan step `et3r-rank-open-discharge` discharges
them from the leading count and payment steps. No leading count or charge is chosen, and nothing
here proves `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.NestedCallValueOutside
open Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional
open RankPotential RankCompose CallArm FreshCallValue
open StatementLexLift (pair Stays rel_iff falls_nat_iff)

variable {C : Contract} {sc : ElabScope} {e : RawExpr} {as args : List RawExpr}
  {res : Option (Var × PrimTy)} {w : Nat} {t rn sf : Bool}

/-! ## The calls that the parent reaches -/

/-- **The calls that the parent `#callValue(e, as…)` at `sc` reaches**, each satisfying `Below`. The
memory dispatch runs at `sc`; the captures and the external call clear `top`, so there the scope
component of the rank falls by itself unless `top` is false already. -/
structure ReachedClauses [FreshNames] (C : Contract) (sc : ElabScope) (e : RawExpr)
    (as : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat) (rn : Bool)
    (Below : Call → Prop) : Prop where
  /-- Memory dispatch: a captured operand. -/
  capture : (∃ Γ, memoryCall C Γ e res = true) →
    ∀ s, Capture (Operand (e :: as)) s → Below (.stmt s)
  /-- Memory dispatch: the destination. -/
  destination : (∃ Γ, memoryCall C Γ e res = true) → ∀ T y, Below (.stmt (.declMemory T y none))
  /-- Memory dispatch: the chain of tests. -/
  memoryChain : (∃ Γ, memoryCall C Γ e res = true) → ∀ tag dst xs cands,
    Operand (e :: as) tag → DispatchNames xs → xs.length = as.length → Candidates C sc cands →
    Below (.stmt (CallArm.memoryChain tag dst xs (memoryFail sc) cands))
  /-- A callee that is called directly, at `sc` itself. -/
  named : ∀ g, e = .name g → Below (.callRet g as res w false false rn false)
  /-- The declaration of the captured callee. -/
  callee : sc.top = false → ∀ Γ ty, Selects C sc e res rn Γ ty → memoryCall C Γ e res = false →
    ∀ n, Below (.stmt (.decl (.named ty) (seName n) (some e)))
  /-- The external call `r.g(…)`. -/
  member : sc.top = false → ∀ r r' g s, e = .field r g → (r' = r ∨ r' = .env .selfAddress) →
    GeneratedExtCall r' g as s → Below (.stmt s)
  /-- The captured call, at a fresh name other than `#callValue`. -/
  captured : sc.top = false → (∃ Γ ty, Selects C sc e res rn Γ ty ∧ memoryCall C Γ e res = false) →
    ∀ n, seName n ≠ callValueName → Below (.stmt (candidateCall res as (seName n)))
  /-- The captured call at a clash, where `CapturePays` asks for it. -/
  clash : (∃ n, seName n = callValueName) → sc.top = false →
    (∃ Γ ty, Selects C sc e res rn Γ ty ∧ memoryCall C Γ e res = false) →
    Below (.stmt (candidateCall res as callValueName))

variable [FreshNames] {P Q R : Call → Prop}

/-- Two predicates on the reached calls give any that follows from both. -/
theorem ReachedClauses.map₂ (x : ReachedClauses C sc e as res w rn P)
    (y : ReachedClauses C sc e as res w rn Q) (imp : ∀ i, P i → Q i → R i) :
    ReachedClauses C sc e as res w rn R where
  capture m s h := imp _ (x.capture m s h) (y.capture m s h)
  destination m T z := imp _ (x.destination m T z) (y.destination m T z)
  memoryChain m tag dst xs cands ht hn hl hc :=
    imp _ (x.memoryChain m tag dst xs cands ht hn hl hc)
      (y.memoryChain m tag dst xs cands ht hn hl hc)
  named g h := imp _ (x.named g h) (y.named g h)
  callee top Γ ty s m n := imp _ (x.callee top Γ ty s m n) (y.callee top Γ ty s m n)
  member top r r' g s h hr hs :=
    imp _ (x.member top r r' g s h hr hs) (y.member top r r' g s h hr hs)
  captured top s n h := imp _ (x.captured top s n h) (y.captured top s n h)
  clash h top s := imp _ (x.clash h top s) (y.clash h top s)

/-- A weaker predicate on the reached calls. -/
theorem ReachedClauses.mono (x : ReachedClauses C sc e as res w rn P) (imp : ∀ i, P i → Q i) :
    ReachedClauses C sc e as res w rn Q := x.map₂ x fun i p _ => imp i p

/-- The reached calls all cost less than the parent at the landed potential, but for the clash. -/
theorem clauses_of_landed (h : Undeclared sc)
    (stmt : ∀ s, stmtCost C sc s < callCost C sc callValueName (e :: as) → P (.stmt s))
    (call : ∀ g, callCost C sc g as < callCost C sc callValueName (e :: as) →
      P (.callRet g as res w false false rn false))
    (clash : (∃ n, seName n = callValueName) → sc.top = false →
      (∃ Γ ty, Selects C sc e res rn Γ ty ∧ memoryCall C Γ e res = false) →
      P (.stmt (candidateCall res as callValueName))) :
    ReachedClauses C sc e as res w rn P := by
  have out : Outside sc callValueName false := ⟨rfl, h⟩
  have room := room_outside (C := C) out (e :: as)
  exact {
    capture := fun _ s hs => stmt s (capture room hs)
    destination := fun _ T y => stmt _ (destination room T y)
    memoryChain := fun _ tag dst xs cands ht hn _ hc => stmt _ <|
      RankClosed.memoryChain room dst ht hn hc.1 hc.2 <| by
        unfold memoryFail; split <;> first | exact .inr rfl | exact .inl rfl
    named := by rintro g rfl; exact call g (named out g as)
    callee := fun _ _ _ _ _ _ => stmt _ (capture room ⟨e, _, _, .inl List.mem_cons_self, .inl rfl⟩)
    member := fun _ _ _ _ s he hr hs => stmt s (member room (by rw [he]) hr hs)
    captured := fun _ _ _ hn => stmt _ (captured out res e as hn)
    clash := clash }

/-! ## The cut agreement at any potential -/
section Agree
variable {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}

/-- **The landed hypotheses imply the reached comparisons.** -/
theorem clauses_of_keeps (keeps : Keeps C p)
    (pays : (∃ n, seName n = callValueName) → CapturePays C p) (h : Undeclared sc) :
    ReachedClauses C sc e as res w rn fun i => WellFoundedRelation.rel (p i sc)
      (p (.callRet callValueName (e :: as) res w false false rn sf) sc) :=
  clauses_of_landed h
    (fun s low => keeps callValueName (e :: as) res w false rn sf sc h (.stmt s) sc rfl low)
    (fun _ low => keeps callValueName (e :: as) res w false rn sf sc h (.callRet ..) sc rfl low)
    fun clash top sel => pays clash sc e as res w rn sf h top sel

omit [FreshNames] in
private theorem ctx_bind {γ : Type} (f : ECtx → ElabM γ) (st : ECtx × Nat) (memo : CallMemo) :
    (ctx >>= f) sc st memo = f st.1 sc st memo := rfl

/-- `FreshCallValue.entry_run`, which is private there. -/
private theorem entry_run (rc : ElabRec C) (st : ECtx × Nat) (memo : CallMemo) :
    callValueEntry C rc (e :: as) res w false rn sc st memo =
      (if memoryCall C st.1 e res then
        match fnTyOfExpr C st.1 e with
        | some ty => rc.fnMemoryDispatch e ty as >>= fun P => pure (P.1, none, [])
        | none => throw "missing memory function type"
      else rc.callValue e as res w rn >>= fun P => pure (P, none, [])) sc st memo := by
  unfold callValueEntry
  simp only [Bool.false_eq_true, if_false, pure_bind]
  rw [ctx_bind]
  change (ite (memoryCall C st.1 e res = true) _ _ : ElabM _) sc st memo = _
  split
  · rw [ctx_bind]; cases fnTyOfExpr C st.1 e <;> rfl
  · rfl

variable [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- **The cut agreement at a parent `#callValue(…)`**, at any knot, from comparisons at the
calls it reaches. Without arguments, and with `targets`, it refuses and nothing is asked. The scope
may declare the name: `Undeclared` is needed only to meet the comparisons. -/
theorem callValue_agree (k : DecodeKnot C) (args : List RawExpr)
    (low : ∀ e as, args = e :: as → t = false → ReachedClauses C sc e as res w rn fun i =>
      WellFoundedRelation.rel (p i sc) (p (.callRet callValueName args res w t false rn sf) sc)) :
    CutAgrees C p k (.callRet callValueName args res w t false rn sf) sc := by
  apply elabCallRetWith_agree
  intro st memo
  rcases args with _ | ⟨e, as⟩
  · exact elabCallRetCore_callValue_agree C _ _ sc [] res w t rn sf nofun nofun st memo
  cases t with
  | true =>
    exact elabCallRetCore_callValue_agree C _ _ sc (e :: as) res w true rn sf nofun nofun st memo
  | false =>
  have low := low e as rfl rfl
  refine (elabCallRetCore_callValue C _ sc (e :: as) res w false rn sf st memo).trans
    (.trans ?_ (elabCallRetCore_callValue C _ sc (e :: as) res w false rn sf st memo).symm)
  rw [entry_run, entry_run]
  by_cases mem : memoryCall C st.1 e res = true
  · rw [if_pos mem, if_pos mem]
    cases fnTyOfExpr C st.1 e with
    | none => rfl
    | some ty =>
      refine bind_at (memory_cut C _ _ k sc e ty as st memo fun d st₁ m₁ ho => ?_)
        fun _ _ _ _ => rfl
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := memoryPrefix_out C ⟨st, memo, st₁, m₁, ho⟩
        (Operand (e :: as)) (.inl (by simp)) (fun a ha => .inl (by simp [ha]))
        fun z => .inr ⟨z, rfl⟩
      refine ⟨statementsDecrease_of_mem (fun s hs => weighted_rel C (.inl rfl) (fun _ => rfl) ?_)
        _ _, fun _ _ _ _ => ⟨weighted_rel C (.inl rfl) (fun _ => rfl)
          (low.memoryChain ⟨_, mem⟩ _ d.dst _ _ h₂ h₃ h₄ h₅), fun _ _ _ _ => trivial⟩⟩
      rcases List.mem_append.mp hs with hs | hs
      · exact low.capture ⟨_, mem⟩ s (h₁ s hs)
      · cases List.mem_singleton.mp hs; exact low.destination ⟨_, mem⟩ _ _
  rw [if_neg mem, if_neg mem]
  have mem := Bool.eq_false_iff.mpr mem
  refine bind_at (value_cut C _ _ k sc e as res w rn st memo fun got st₁ m₁ ho => ?_)
    fun _ _ _ _ => rfl
  rcases got with g | ⟨ss, Γ⟩
  · exact weighted_rel C (.inl rfl) (fun _ => rfl)
      (low.named g (callValueSelect_out C ⟨_, _, _, _, ho⟩))
  refine statementsDecrease_of_mem (fun s hs => ?_) _ _
  cases top : sc.top with
  | true => exact .left _ _ (.left _ _ (by simp only [top]; exact Nat.zero_lt_one))
  | false =>
  refine weighted_rel C (.inr rfl) (fun _ => rfl) ?_
  rcases selection_run ho with ⟨ty, sel, -, rfl⟩ | ⟨r, r', g, s', he, hr, ext, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact low.callee top _ ty sel mem _
    · by_cases clash : seName st.2 = callValueName
      · rw [clash]; exact low.clash ⟨_, clash⟩ top ⟨_, _, sel, mem⟩
      · exact low.captured top ⟨_, _, sel, mem⟩ _ clash
  · cases List.mem_singleton.mp hs; exact low.member top r r' g _ he hr ext

/-- **`OutsideAgree` at the callee `#callValue`**, from the reached comparisons of every parent. -/
theorem callValue_outside
    (low : ∀ e as res w rn sf sc, Undeclared sc → ReachedClauses C sc e as res w rn fun i =>
      WellFoundedRelation.rel (p i sc)
        (p (.callRet callValueName (e :: as) res w false false rn sf) sc)) :
    ∀ args res w t rn sf sc, Undeclared sc →
      CutAgrees C p (knotWith (ElabV3.weightedRank C p) C)
        (.callRet callValueName args res w t false rn sf) sc :=
  fun args res w _ rn sf sc h => callValue_agree _ args fun e as he ht => by
    subst he ht; exact low e as res w rn sf sc h

/-- **How it is used**: with the same agreement at every other callee it is `OutsideAgree`. -/
theorem outsideAgree_of_ordinary
    (ordinary : ∀ f args res w t rn sf sc, f ≠ callValueName → sc.funs.all (·.1 != f) = true →
      CutAgrees C p (knotWith (ElabV3.weightedRank C p) C) (.callRet f args res w t false rn sf) sc)
    (callValue : ∀ args res w t rn sf sc, Undeclared sc →
      CutAgrees C p (knotWith (ElabV3.weightedRank C p) C)
        (.callRet callValueName args res w t false rn sf) sc) : OutsideAgree C p :=
  fun f args res w t rn sf sc h =>
    if hf : f = callValueName then by subst hf; exact callValue args res w t rn sf sc h
    else ordinary f args res w t rn sf sc hf h

end Agree

/-! ## The nested rank -/
section Nested
variable {c m q : Call → ElabScope → Nat}

/-- **The rule for one call**, below a parent with the values `a`, `b` and `n`: `c` drops, or `c`
does not rise and `m` drops, or neither rises and `q` drops. `NestedCallLift.Pays` is the case
`m = LoopPayment.payment`. -/
def Drops (c m q : Call → ElabScope → Nat) (sc : ElabScope) (a b n : Nat) (i : Call) : Prop :=
  c i sc < a ∨ (c i sc ≤ a ∧ m i sc < b) ∨ (c i sc ≤ a ∧ m i sc ≤ b ∧ q i sc < n)

/-- The call `i` against the leading values: `c` drops, or neither `c` nor `m` rises. -/
def Keep (c m : Call → ElabScope → Nat) (sc : ElabScope) (a b : Nat) (i : Call) : Prop :=
  c i sc < a ∨ c i sc ≤ a ∧ m i sc ≤ b

omit [FreshNames] in
/-- `Drops` is exactly the order of the nested rank. -/
theorem drops_iff {i : Call} {a b n : Nat} :
    WellFoundedRelation.rel (pair (pair c m) q i sc) ((a, b), n) ↔ Drops c m q sc a b n i := by
  rw [rel_iff, StatementLexLift.Falls, rel_iff, falls_nat_iff, Prod.mk.injEq]
  unfold Drops
  omega

/-- The parent `#callValue(e, as…)` without `targets`. -/
abbrev parent (e : RawExpr) (as : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (rn sf : Bool) : Call := .callRet callValueName (e :: as) res w false false rn sf

/-- **The reached comparisons at `pair (pair c m) q`**, call by call. -/
theorem nested_clauses_iff : (ReachedClauses C sc e as res w rn fun i => WellFoundedRelation.rel
      (pair (pair c m) q i sc) (pair (pair c m) q (parent e as res w rn sf) sc)) ↔
    ReachedClauses C sc e as res w rn (Drops c m q sc (c (parent e as res w rn sf) sc)
      (m (parent e as res w rn sf) sc) (q (parent e as res w rn sf) sc)) :=
  ⟨(·.mono fun _ => drops_iff.mp), (·.mono fun _ => drops_iff.mpr)⟩

/-- Neither component rises: the condition on `c` and the condition on `m` apart. -/
theorem keep_of_noRise {a b : Nat} (first : ReachedClauses C sc e as res w rn (c · sc ≤ a))
    (second : ReachedClauses C sc e as res w rn (m · sc ≤ b)) :
    ReachedClauses C sc e as res w rn (Keep c m sc a b) :=
  first.map₂ second fun _ h k => .inr ⟨h, k⟩

/-- **The cut agreement at `pair (pair c m) q`**, at any knot, conditional on the three
components. -/
theorem nested_agree (k : DecodeKnot C)
    (low : ReachedClauses C sc e as res w rn (Drops c m q sc (c (parent e as res w rn sf) sc)
      (m (parent e as res w rn sf) sc) (q (parent e as res w rn sf) sc))) :
    CutAgrees C (pair (pair c m) q) k (parent e as res w rn sf) sc :=
  callValue_agree k (e :: as) fun _ _ he _ => by cases he; exact nested_clauses_iff.mpr low

/-! ## A last component that keeps the landed comparisons -/

/-- With `refined C` last, the conditions on `c` and `m` are enough. -/
theorem refined_clauses (h : Undeclared sc) (keep : ReachedClauses C sc e as res w rn
      (Keep c m sc (c (parent e as res w rn sf) sc) (m (parent e as res w rn sf) sc))) :
    ReachedClauses C sc e as res w rn (Drops c m (refined C) sc (c (parent e as res w rn sf) sc)
      (m (parent e as res w rn sf) sc) (refined C (parent e as res w rn sf) sc)) :=
  keep.map₂ (clauses_of_keeps (sf := sf) (refined_keeps C) (fun _ => refined_pays C) h)
    fun _ front low => front.imp_right fun front => .inr ⟨front.1, front.2, low⟩

/-- **The cut agreement at `pair (pair c m) (refined C)`**, at any knot, for every `FreshNames`: at
each reached call `c` drops or neither `c` nor `m` rises. -/
theorem refined_agree (h : Undeclared sc) (k : DecodeKnot C)
    (keep : ReachedClauses C sc e as res w rn
      (Keep c m sc (c (parent e as res w rn sf) sc) (m (parent e as res w rn sf) sc))) :
    CutAgrees C (pair (pair c m) (refined C)) k (parent e as res w rn sf) sc :=
  nested_agree k (refined_clauses h keep)

/-- With `potential C` last, `c` or `m` must also drop at the clash. -/
theorem landed_clauses (h : Undeclared sc) (keep : ReachedClauses C sc e as res w rn
      (Keep c m sc (c (parent e as res w rn sf) sc) (m (parent e as res w rn sf) sc)))
    (drop : (∃ n, seName n = callValueName) → sc.top = false →
      (∃ Γ ty, Selects C sc e res rn Γ ty ∧ memoryCall C Γ e res = false) →
      let self := Call.stmt (candidateCall res as callValueName)
      c self sc < c (parent e as res w rn sf) sc ∨
        c self sc ≤ c (parent e as res w rn sf) sc ∧ m self sc < m (parent e as res w rn sf) sc) :
    ReachedClauses C sc e as res w rn (Drops c m (potential C) sc (c (parent e as res w rn sf) sc)
      (m (parent e as res w rn sf) sc) (potential C (parent e as res w rn sf) sc)) :=
  keep.map₂ (clauses_of_landed (P := fun i =>
      potential C i sc < callCost C sc callValueName (e :: as) ∨
      c i sc < c (parent e as res w rn sf) sc ∨
        c i sc ≤ c (parent e as res w rn sf) sc ∧ m i sc < m (parent e as res w rn sf) sc)
      h (fun _ => .inl) (fun _ => .inl) fun clash top sel => .inr (drop clash top sel))
    fun _ front low => low.elim
      (fun low => front.imp_right fun front => .inr ⟨front.1, front.2, low⟩) (Or.imp_right .inl)

/-- The cut agreement at `pair (pair c m) (potential C)`, at any knot, under these conditions. -/
theorem landed_agree (h : Undeclared sc) (k : DecodeKnot C)
    (keep : ReachedClauses C sc e as res w rn
      (Keep c m sc (c (parent e as res w rn sf) sc) (m (parent e as res w rn sf) sc)))
    (drop : (∃ n, seName n = callValueName) → sc.top = false →
      (∃ Γ ty, Selects C sc e res rn Γ ty ∧ memoryCall C Γ e res = false) →
      let self := Call.stmt (candidateCall res as callValueName)
      c self sc < c (parent e as res w rn sf) sc ∨
        c self sc ≤ c (parent e as res w rn sf) sc ∧ m self sc < m (parent e as res w rn sf) sc) :
    CutAgrees C (pair (pair c m) (potential C)) k (parent e as res w rn sf) sc :=
  nested_agree k (landed_clauses h keep drop)

/-- **That drop is necessary** for the clause `clash` where the callee costs no more than the
arguments: there `potential C` rises (`landed_short`). -/
theorem landed_needs_leading (h : Undeclared sc) (heavy : weight C e ≤ weights C as) {a b : Nat}
    (low : Drops c m (potential C) sc a b (potential C (parent e as res w rn sf) sc)
      (.stmt (candidateCall res as callValueName))) :
    let self := Call.stmt (candidateCall res as callValueName)
    c self sc < a ∨ c self sc ≤ a ∧ m self sc < b :=
  low.imp_right (·.resolve_right fun low =>
    Nat.lt_asymm low.2.2 (landed_short (C := C) h heavy res))

/-! ## The callee `#callValue` of `OutsideAgree` -/

/-- **`OutsideAgree` at the callee `#callValue`, at `pair (pair c m) q`.** -/
theorem nested_outside
    (low : ∀ e as res w rn sf sc, Undeclared sc → ReachedClauses C sc e as res w rn
      (Drops c m q sc (c (parent e as res w rn sf) sc) (m (parent e as res w rn sf) sc)
        (q (parent e as res w rn sf) sc))) :
    ∀ args res w t rn sf sc, Undeclared sc →
      CutAgrees C (pair (pair c m) q) (knotWith (ElabV3.weightedRank C (pair (pair c m) q)) C)
        (.callRet callValueName args res w t false rn sf) sc :=
  callValue_outside fun e as res w rn sf sc h => nested_clauses_iff.mpr (low e as res w rn sf sc h)

/-- **The same with `refined C` last**: only the conditions on `c` and `m` remain. -/
theorem refined_outside
    (keep : ∀ e as res w rn sf sc, Undeclared sc → ReachedClauses C sc e as res w rn
      (Keep c m sc (c (parent e as res w rn sf) sc) (m (parent e as res w rn sf) sc))) :
    ∀ args res w t rn sf sc, Undeclared sc →
      CutAgrees C (pair (pair c m) (refined C))
        (knotWith (ElabV3.weightedRank C (pair (pair c m) (refined C))) C)
        (.callRet callValueName args res w t false rn sf) sc :=
  nested_outside fun e as res w rn sf sc h => refined_clauses h (keep e as res w rn sf sc h)

/-- **The same with `potential C` last**, where `c` or `m` pays at the clash. -/
theorem landed_outside
    (keep : ∀ e as res w rn sf sc, Undeclared sc → ReachedClauses C sc e as res w rn
      (Keep c m sc (c (parent e as res w rn sf) sc) (m (parent e as res w rn sf) sc)))
    (drop : (∃ n, seName n = callValueName) → ∀ e as res w rn sf sc, Undeclared sc →
      sc.top = false → (∃ Γ ty, Selects C sc e res rn Γ ty ∧ memoryCall C Γ e res = false) →
      let self := Call.stmt (candidateCall res as callValueName)
      c self sc < c (parent e as res w rn sf) sc ∨
        c self sc ≤ c (parent e as res w rn sf) sc ∧ m self sc < m (parent e as res w rn sf) sc) :
    ∀ args res w t rn sf sc, Undeclared sc →
      CutAgrees C (pair (pair c m) (potential C))
        (knotWith (ElabV3.weightedRank C (pair (pair c m) (potential C))) C)
        (.callRet callValueName args res w t false rn sf) sc :=
  nested_outside fun e as res w rn sf sc h =>
    landed_clauses h (keep e as res w rn sf sc h) (drop · e as res w rn sf sc h)

-- The payment at any charges `u` of calls is an instance of `m`.
example (u : String → Nat)
    (keep : ∀ e as res w rn sf sc, Undeclared sc → ReachedClauses C sc e as res w rn
      (Keep c (SlicePayment.paymentAt u) sc (c (parent e as res w rn sf) sc)
        (SlicePayment.paymentAt u (parent e as res w rn sf) sc)))
    (ordinary : ∀ f args res w t rn sf sc, f ≠ callValueName → sc.funs.all (·.1 != f) = true →
      let p := pair (pair c (SlicePayment.paymentAt u)) (refined C)
      CutAgrees C p (knotWith (ElabV3.weightedRank C p) C)
        (.callRet f args res w t false rn sf) sc) :
    OutsideAgree C (pair (pair c (SlicePayment.paymentAt u)) (refined C)) :=
  outsideAgree_of_ordinary ordinary (refined_outside keep)

-- The conditions can be met: two components that are constant meet them.
example : ∀ args res w t rn sf sc, Undeclared sc →
    let p := pair (pair (fun _ _ => 0) fun _ _ => 0) (refined C)
    CutAgrees C p (knotWith (ElabV3.weightedRank C p) C)
      (.callRet callValueName args res w t false rn sf) sc :=
  refined_outside fun _ _ _ _ _ _ _ h =>
    have low {i} : Keep (fun _ _ => 0) (fun _ _ => 0) _ 0 0 i := .inr ⟨Nat.le_refl _, Nat.le_refl _⟩
    clauses_of_landed h (fun _ _ => low) (fun _ _ => low) fun _ _ _ => low

/-! ## The landed forms ask too much -/

omit [FreshNames] in
/-- **`Keeps` fails behind the landed payment**, for any `c` that does not drop from `#callValue()`
to an empty loop, and any `q`. The loop is cheap at `potential C` but pays one more, and the parent
does not reach it. -/
theorem keeps_fails
    (level : c (.callRet callValueName [] none 0 false false false false) { funs := [] } ≤
      c (.stmt (.whileLoop {} (.bool true) [])) { funs := [] }) :
    ¬ Keeps C (pair (pair c LoopPayment.payment) q) := fun keeps => by
  have room := room_outside (C := C) (sc := { funs := [] }) (f := callValueName) (c := false)
    ⟨rfl, rfl⟩ []
  have low := keeps callValueName [] none 0 false false false { funs := [] } rfl
    (.stmt (.whileLoop {} (.bool true) [])) { funs := [] } rfl (by
      refine Nat.lt_of_lt_of_le ?_ room
      simp [potential, stmtCost, own, nested, nestedList, direct, ElabV3.statementCallExprs,
        RawStmt.exprs, RawLoopSpec.exprs, charges, charge, hoistCost, weight]
      omega)
  have rises : LoopPayment.payment (.stmt (.whileLoop {} (.bool true) []))
    { funs := [] } = 1 := by decide
  have free : LoopPayment.payment (.callRet callValueName [] none 0 false false false false)
    { funs := [] } = 0 := rfl
  have := drops_iff.mp low
  unfold Drops at this
  omega

-- The landed count of encoder and decoder calls is such a `c`.
example : ¬ Keeps C (pair (pair (CallCodings.count CallCodings.coding) LoopPayment.payment) q) :=
  keeps_fails (Nat.zero_le _)

/-- `CallLexLift.CallClauses`, which `NestedCallLift.nested_reached` takes, asks for the clashing
call below the top also where no context captures `e` or the memory dispatch runs. -/
theorem captured_at_clash (low : CallLexLift.CallClauses C sc callValueName (e :: as) res w rn P)
    (top : sc.top = false) {n : Nat} (clash : seName n = callValueName) :
    P (.stmt (candidateCall res as callValueName)) := clash ▸ low.captured top e as n rfl

end Nested

/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedCallValueOutside.callValue_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callValue_agree
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedCallValueOutside.clauses_of_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms clauses_of_keeps
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedCallValueOutside.nested_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nested_agree
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedCallValueOutside.refined_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms refined_agree
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedCallValueOutside.landed_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed_agree
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedCallValueOutside.callValue_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callValue_outside
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedCallValueOutside.nested_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nested_outside
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedCallValueOutside.refined_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms refined_outside
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedCallValueOutside.landed_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed_outside
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedCallValueOutside.outsideAgree_of_ordinary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outsideAgree_of_ordinary
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedCallValueOutside.keeps_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms keeps_fails

end Solidity.ElabKnotLaws.RankClosed.NestedCallValueOutside
