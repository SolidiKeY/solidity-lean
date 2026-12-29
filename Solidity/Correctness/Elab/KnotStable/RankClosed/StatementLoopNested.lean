import Solidity.Correctness.Elab.KnotStable.RankClosed.BuiltinCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPaymentV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.PassCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementOwnCharges

/-!
# Loop comparisons at a scoped nested rank

`loop_field` compares the actual statements emitted by source-loop lowering at the
source reader. `preparedOwn` compares requests of a source loop's prepared own
expressions, and `emittedOwn` compares requests of an emitted statement such as
an update. `clause` and `clauseRequests` cover the prepared condition, invariant,
variant and quantified clauses of a lowered loop at its reader.

The source loop uses the scoped coding count and a strict drop of the payment.
For hoisting, the last component must fall if both earlier components tie.
The payment preservation for source-loop preparation and the output bounds
are inputs to these comparisons.
-/

namespace Solidity.ElabKnotLaws.RankClosed.StatementLoopNested

open Semantics ElabV2 ElabAgree StmtDecreases
open HoistCallTailDecreases (Requests)
open LoopCodings (most peak)
open OutputCodings (count)
open PassCodings (codingIn)
open SlicePayment (cost paymentAt)
open StatementLexLift (pair Stays stays_nat_iff rel_iff)
open TryPushCodings (asked)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}
  {q : Call → ElabScope → Nat} {s s' : RawStmt} {Γ : ECtx}

/-- The scope's coding count at the request. -/
abbrev leadingAt (w : ElabScope → String → Nat) (i : Call) (sc : ElabScope) : Nat :=
  asked (count (w sc)) i

abbrev leading := leadingAt codingIn

/-- The reserved sliced charges give the landed payment. Both names that the
reservation can change are free, as are all names that contribute to it. -/
theorem reserve_sliced : BuiltinCodings.reserve LoopPaymentV2.charges = LoopPaymentV2.charges := by
  funext f
  by_cases recover : f = "ecrecover"
  · subst f
    rfl
  by_cases slot : f = "erc7201"
  · subst f
    rfl
  simp [BuiltinCodings.reserve, recover, slot]

/-- The nested rank for the loop comparisons, with a last component supplied by the caller. -/
abbrev rankAt (w : ElabScope → String → Nat) (q : Call → ElabScope → Nat) :=
  pair (pair (leadingAt w) (paymentAt (BuiltinCodings.reserve LoopPaymentV2.charges))) q

abbrev rank := rankAt codingIn

/-- Reserving the two built-in spellings preserves support on the coding names. -/
theorem reserved_support {u : String → Nat} (support : ∀ f, f ∉ CallCodings.coders → u f = 0)
    (f : String) (hf : f ∉ CallCodings.coders) : BuiltinCodings.reserve u f = 0 := by
  have recover : f ≠ "ecrecover" := by rintro rfl; exact hf (by decide)
  have slot : f ≠ "erc7201" := by rintro rfl; exact hf (by decide)
  simp only [BuiltinCodings.reserve, recover, slot, if_false, support f hf]

section Source
variable [FreshNames] {ss : List RawStmt}

/-- Project the scoped coding non-rise from the lexicographic lowering comparison. -/
theorem loop_leading (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s')
    (low : Lowers sc s' ss) : ∀ t ∈ ss, Stays leading (.stmt t) sc (leading (.stmt s) sc) := by
  intro t ht
  apply stays_nat_iff.mpr
  change peak (count (codingIn sc)) t ≤ peak (count (codingIn sc)) s
  rcases Prod.lex_def.mp (PassCodings.codingIn_loop_step source prep low t ht) with less | ⟨eq, _⟩
  · exact Nat.le_of_lt less
  · exact Nat.le_of_eq eq

/-- The same leading bound at any supported charge, including a reservation
transported by `reserved_support`. -/
theorem loop_leading_at {w : ElabScope → String → Nat}
    (h : TryPushCodings.Conditions (count (w sc))) (source : sourceLoop s = true)
    (prep : LoopPrepared C sc Γ s s') (low : Lowers sc s' ss) :
    ∀ t ∈ ss, Stays (leadingAt w) (.stmt t) sc (leadingAt w (.stmt s) sc) := by
  intro t ht
  apply stays_nat_iff.mpr
  change peak (count (w sc)) t ≤ peak (count (w sc)) s
  rcases Prod.lex_def.mp (PassCodings.count_loop_step h source prep low t ht) with less | ⟨eq, _⟩
  · exact Nat.le_of_lt less
  · exact Nat.le_of_eq eq

/-- The strict middle comparison at the reserved sliced charges. -/
theorem loop_payment (source : sourceLoop s = true) (keep : LoopPaymentV2.PassesKeep C sc Γ s)
    (prep : LoopPrepared C sc Γ s s') (low : Lowers sc s' ss) :
    ∀ t ∈ ss, paymentAt (BuiltinCodings.reserve LoopPaymentV2.charges) (.stmt t) sc <
      paymentAt (BuiltinCodings.reserve LoopPaymentV2.charges) (.stmt s) sc := by
  rw [reserve_sliced]
  exact LoopPaymentCharges.loop_drops source keep prep low

/-- The source-loop field of `StmtBoundsV2` at the nested rank. -/
theorem loop_field (q : Call → ElabScope → Nat) (s s' : RawStmt) (Γ : ECtx) (sc : ElabScope)
    (ss : List RawStmt) (keep : LoopPaymentV2.PassesKeep C sc Γ s) :
    sourceLoop s = true → LoopPrepared C sc Γ s s' → Lowers sc s' ss → ∀ t ∈ ss,
      WellFoundedRelation.rel (rank q (.stmt t) sc) (rank q (.stmt s) sc) := by
  intro source
  simpa only [rank, rankAt, reserve_sliced] using
    (LoopPaymentV2.loop_field (c := leading) q s s' Γ sc ss keep (loop_leading source) source)

/-- The source-loop field with the caller's scoped coding charges. -/
theorem loop_field_at {w : ElabScope → String → Nat} (q : Call → ElabScope → Nat)
    (s s' : RawStmt) (Γ : ECtx) (sc : ElabScope) (ss : List RawStmt)
    (h : TryPushCodings.Conditions (count (w sc))) (keep : LoopPaymentV2.PassesKeep C sc Γ s) :
    sourceLoop s = true → LoopPrepared C sc Γ s s' → Lowers sc s' ss → ∀ t ∈ ss,
      WellFoundedRelation.rel (rankAt w q (.stmt t) sc) (rankAt w q (.stmt s) sc) := by
  intro source
  simpa only [rankAt, reserve_sliced] using
    (LoopPaymentV2.loop_field (c := leadingAt w) q s s' Γ sc ss keep
      (loop_leading_at h source) source)

end Source

/-- The places where loop lowering puts an update underneath a statement.
Each edge enters the non-top reader of the corresponding block. -/
inductive EmittedAt (ss : List RawStmt) (root : ElabScope) : RawStmt → ElabScope → Prop where
  | entry (mem : t ∈ ss) : EmittedAt ss root t root
  | block {reader : ElabScope} (parent : EmittedAt ss root (.block body) reader) (mem : t ∈ body) :
      EmittedAt ss root t {reader with top := false}
  | branch {reader : ElabScope} (parent : EmittedAt ss root (.ite c yes no) reader) (mem : t ∈ yes ∨ t ∈ no) :
      EmittedAt ss root t {reader with top := false}
  | body {reader : ElabScope} (parent : EmittedAt ss root (.loop a c body) reader) (mem : t ∈ body) :
      EmittedAt ss root t {reader with top := false}

private theorem EmittedAt.bounded {w : ElabScope → String → Nat}
    (read : ∀ sc, w {sc with top := false} = w sc)
    {ss : List RawStmt} {t : RawStmt} {child : ElabScope} (path : EmittedAt ss sc t child) :
    ∃ top ∈ ss, leadingAt w (.stmt t) child ≤ leadingAt w (.stmt top) sc ∧
      LoopPaymentV2.paymentV2 (.stmt t) child ≤ LoopPaymentV2.paymentV2 (.stmt top) sc := by
  have step {p t : RawStmt} {reader : ElabScope} {body : List RawStmt} {top : RawStmt}
      (hb : body ∈ p.blocks) (ht : t ∈ body)
      (first : leadingAt w (.stmt p) reader ≤ leadingAt w (.stmt top) sc)
      (second : LoopPaymentV2.paymentV2 (.stmt p) reader ≤ LoopPaymentV2.paymentV2 (.stmt top) sc) :
      leadingAt w (.stmt t) {reader with top := false} ≤ leadingAt w (.stmt top) sc ∧
      LoopPaymentV2.paymentV2 (.stmt t) {reader with top := false} ≤
        LoopPaymentV2.paymentV2 (.stmt top) sc := by
    have paid := LoopPaymentV2.nested_stays (sc := reader) (sc' := {reader with top := false}) hb ht
    refine ⟨?_, Nat.le_trans (stays_nat_iff.mp paid) second⟩
    change peak (count (w {reader with top := false})) t ≤ leadingAt w (.stmt top) sc
    rw [read reader]
    exact Nat.le_trans (TryPushCodings.peak_child hb ht) first
  induction path with
  | entry mem => exact ⟨_, mem, Nat.le_refl _, Nat.le_refl _⟩
  | block _ mem ih =>
    obtain ⟨top, htop, first, second⟩ := ih
    exact ⟨top, htop, step (.head _) mem first second⟩
  | branch _ mem ih =>
    obtain ⟨top, htop, first, second⟩ := ih
    rcases mem with mem | mem
    · exact ⟨top, htop, step (.head _) mem first second⟩
    · exact ⟨top, htop, step (.tail _ (.head _)) mem first second⟩
  | body _ mem ih =>
    obtain ⟨top, htop, first, second⟩ := ih
    exact ⟨top, htop, step (.head _) mem first second⟩

section Hoists

variable {w : ElabScope → String → Nat}

/-- With both components bounded, a strict drop of the last component is
required at a tie of the first two. -/
private theorem request_lt {i j : Call}
    (first : leadingAt w i sc ≤ leadingAt w j sc)
    (paid : Stays LoopPaymentV2.paymentV2 i sc (LoopPaymentV2.paymentV2 j sc))
    (last : leadingAt w i sc = leadingAt w j sc →
      LoopPaymentV2.paymentV2 i sc = LoopPaymentV2.paymentV2 j sc → q i sc < q j sc) :
    WellFoundedRelation.rel (rankAt w q i sc) (rankAt w q j sc) := by
  simp only [rankAt, reserve_sliced]
  apply rel_iff.mpr
  rcases Nat.lt_or_eq_of_le first with first | first
  · exact .first (rel_iff.mpr (.first first))
  rcases paid with paid | paid
  · exact .first (rel_iff.mpr (.of_stays (.inr first) paid))
  · exact .inr ⟨Prod.ext first paid, last first paid⟩

private theorem leading_request
    (h : TryPushCodings.Conditions (count (w sc)))
    (out : ∀ e a, R e a → count (w sc) a ≤ count (w sc) e)
    {e : RawExpr} {i : Call} (req : Requests C R e i) :
    leadingAt w i sc ≤ count (w sc) e :=
  TryPushCodings.requests_le h out req

variable [FreshNames]

/-- Requests bounded by the peak of an own expression after source-loop preparation.
The expression and its requests are read in the very scope of the preparation. -/
theorem preparedOwn (keep : LoopPaymentV2.PassesKeep C sc Γ s)
    (h : TryPushCodings.Conditions (count (w sc)))
    (out : ∀ e a, R e a → count (w sc) a ≤ count (w sc) e)
    (paid : LoopPaymentV2.OutputsKeep R) (prep : LoopPrepared C sc Γ s s')
    {e : RawExpr} (he : e ∈ s'.exprs) {i : Call} (req : Requests C R e i)
    (last : leadingAt w i sc = leadingAt w (.stmt s) sc →
      LoopPaymentV2.paymentV2 i sc = LoopPaymentV2.paymentV2 (.stmt s) sc → q i sc < q (.stmt s) sc) :
    WellFoundedRelation.rel (rankAt w q i sc) (rankAt w q (.stmt s) sc) :=
  request_lt (Nat.le_trans (leading_request h out req) (Nat.le_trans (StatementCodings.expr_le he)
    (PassCodings.loopPrepared_kept h prep).peak))
    (LoopPaymentV2.own_stays paid (keep s' prep) he req) last

/-- A request of an emitted statement, including an update in the body of the
lowered loop or its guarding branch. The strict source payment also pays for
a request whose local components tie. -/
theorem emittedOwn {emitted s'' : RawStmt} {ss : List RawStmt} {Δ : ECtx} {child : ElabScope}
    (read : ∀ sc, w {sc with top := false} = w sc)
    (conditions : ∀ sc, TryPushCodings.Conditions (count (w sc)))
    (source : sourceLoop s = true) (keep : LoopPaymentV2.PassesKeep C sc Γ s)
    (prep : LoopPrepared C sc Γ s s') (low : Lowers sc s' ss) (path : EmittedAt ss sc emitted child)
    (prepared : Prepared C child Δ emitted s'')
    (passes : peak (cost LoopPaymentV2.charges) s'' ≤ peak (cost LoopPaymentV2.charges) emitted)
    (out : ∀ e a, R e a → count (w child) a ≤ count (w child) e)
    (paid : LoopPaymentV2.OutputsKeep R) {e : RawExpr} (he : e ∈ s''.exprs)
    {i : Call} (req : Requests C R e i) :
    WellFoundedRelation.rel (rankAt w q i child) (rankAt w q (.stmt s) sc) := by
  obtain ⟨top, mem, bounded, payBounded⟩ := path.bounded read
  have first : leadingAt w i child ≤ leadingAt w (.stmt emitted) child :=
    Nat.le_trans (leading_request (conditions child) out req) (Nat.le_trans (StatementCodings.expr_le he)
      (PassCodings.prepared_peak (conditions child) prepared))
  have before : leadingAt w (.stmt top) sc ≤ leadingAt w (.stmt s) sc :=
    stays_nat_iff.mp (loop_leading_at (w := w) (conditions sc) source prep low top mem)
  have pay : LoopPaymentV2.paymentV2 i child ≤ LoopPaymentV2.paymentV2 (.stmt emitted) child :=
    stays_nat_iff.mp (LoopPaymentV2.own_stays (sc := child) (sc' := child) paid passes he req)
  have drop : LoopPaymentV2.paymentV2 (.stmt top) sc < LoopPaymentV2.paymentV2 (.stmt s) sc := by
    simpa only [reserve_sliced] using loop_payment source keep prep low top mem
  simp only [rankAt, reserve_sliced]
  exact rel_iff.mpr (.first (LoopPaymentV2.middle_drops
    (stays_nat_iff.mpr (Nat.le_trans first (Nat.le_trans bounded before))) (Nat.lt_of_le_of_lt (Nat.le_trans pay payBounded) drop)))

omit [FreshNames] in
/-- At the scoped count, the loop condition and all normalized specification
expressions are bounded by the prepared loop's own expressions. -/
private theorem loopHoists_count (h : TryPushCodings.Conditions (count (w sc))) (a : RawLoopSpec) (c : RawExpr) :
    ∀ e ∈ loopHoists a c, count (w sc) e ≤ most (count (w sc)) (a.exprs ++ [c]) := by
  let g := count (w sc)
  let n := most g (a.exprs ++ [c])
  have own {e : RawExpr} (he : e ∈ a.exprs ++ [c]) : g e ≤ n := TryPushCodings.le_most he
  have conjunction (es : List RawExpr) (e : RawExpr) (hs : ∀ x ∈ es, g x ≤ n) (he : g e ≤ n) :
      g (RawExpr.andAll es e) ≤ n := by
    induction es with
    | nil => exact he
    | cons x xs ih =>
      simpa only [g, RawExpr.andAll, List.foldr_cons, count, OutputCodings.callWeights,
        ElabV3.exprPotential, Nat.zero_add] using
        (Nat.max_le.mpr ⟨hs x (.head _), ih (fun y hy => hs y (.tail _ hy))⟩ :
          max (g x) (g (RawExpr.andAll xs e)) ≤ n)
  have clauses (inv : List RawExpr) (hi : ∀ x ∈ inv, x ∈ a.inv ∨ x = .bool true) :
      ∀ e ∈ clauseHoists { a with inv }, g e ≤ n := by
    intro e he
    simp only [clauseHoists, List.mem_append] at he
    rcases he with he | he | he
    · cases inv with
      | nil => cases he
      | cons x xs =>
        cases List.mem_singleton.mp he
        have bound (y : RawExpr) (hy : y ∈ x :: xs) : g y ≤ n := by
          rcases hi y hy with h | rfl
          · exact own (by simp [RawLoopSpec.exprs, h])
          · exact Nat.zero_le _
        refine conjunction _ _ (fun y hy => bound y (List.dropLast_subset _ hy)) (bound _ ?_)
        rw [List.getLast?_eq_getLast (List.cons_ne_nil x xs)]
        exact List.getLast_mem _
    · split at he
      · rename_i ds dec
        exact Nat.le_trans (h.mem (e := .tuple ds) he)
          (own (by simp [RawLoopSpec.exprs, dec]))
      · exact own (by simp only [RawLoopSpec.exprs, List.mem_append]; exact .inl (.inr he))
    · exact own (by simp only [RawLoopSpec.exprs, List.mem_append]; exact .inl (.inl (.inr he)))
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact own (by simp)
  · unfold loopNormal at he
    split at he <;> exact clauses _ (by simp +contextual) e he

/-- All hoist requests of a lowered loop at the reader used by its condition and
clauses. The output relation supplies both expression bounds used by hoisting. -/
theorem clauseRequests {a a' : RawLoopSpec} {c c' : RawExpr} {body : List RawStmt}
    (h : TryPushCodings.Conditions (count (w sc)))
    (prep : Prepared C sc Γ (.loop a c body) (.loop a' c' body))
    (out : ∀ e v, R e v → count (w sc) v ≤ count (w sc) e)
    (paid : LoopPaymentV2.OutputsKeep R) {e : RawExpr} (he : e ∈ loopHoists a' c')
    {i : Call} (req : Requests C R e i)
    (last : leadingAt w i sc = leadingAt w (.stmt (.loop a c body)) sc →
      LoopPaymentV2.paymentV2 i sc = LoopPaymentV2.paymentV2 (.stmt (.loop a c body)) sc →
      q i sc < q (.stmt (.loop a c body)) sc) :
    WellFoundedRelation.rel (rankAt w q i sc) (rankAt w q (.stmt (.loop a c body)) sc) := by
  have first : leadingAt w i sc ≤ leadingAt w (.stmt (.loop a c body)) sc :=
    Nat.le_trans (leading_request h out req) (Nat.le_trans (loopHoists_count h a' c' e he)
      (Nat.le_trans (PassCodings.prepared_kept h prep).2 (Nat.le_max_left _ _)))
  have second := (StatementOwnCharges.hoistStays (S := fun _ => True)
    LoopPaymentCharges.charges_sliced.literal paid
    (fun _ _ _ => StatementOwnCharges.passes_of_peak fun _ => PassPaymentCharges.sliced_peak)).loop
      a a' c c' body Γ sc trivial prep e he i req
  exact request_lt first second last

/-- The quiet clause field of `StmtBoundsV2` at the nested rank. -/
theorem clause (a a' : RawLoopSpec) (c c' : RawExpr) (body : List RawStmt) (Γ : ECtx) (sc : ElabScope)
    (h : TryPushCodings.Conditions (count (w sc)))
    (last : Prepared C sc Γ (.loop a c body) (.loop a' c' body) →
      ∀ e ∈ loopHoists a' c', quiet e = true → ∀ r ∈ requests C e,
        leadingAt w (.hoist r) sc = leadingAt w (.stmt (.loop a c body)) sc →
        LoopPaymentV2.paymentV2 (.hoist r) sc = LoopPaymentV2.paymentV2 (.stmt (.loop a c body)) sc →
        q (.hoist r) sc < q (.stmt (.loop a c body)) sc) :
    Prepared C sc Γ (.loop a c body) (.loop a' c' body) →
    ∀ e ∈ loopHoists a' c', quiet e = true → ∀ r ∈ requests C e,
      WellFoundedRelation.rel (rankAt w q (.hoist r) sc) (rankAt w q (.stmt (.loop a c body)) sc) := by
  intro prep e he calm r hr
  exact clauseRequests (R := Eq) h prep (fun _ _ h => h ▸ Nat.le_refl _)
    (fun _ _ h => h ▸ Nat.le_refl _) he (ReceiverPushDecreases.requests_mem e r hr)
    (last prep e he calm r hr)

end Hoists

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLoopNested.reserve_sliced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reserve_sliced
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLoopNested.reserved_support' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms reserved_support
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLoopNested.loop_leading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_leading
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLoopNested.loop_leading_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_leading_at
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLoopNested.loop_payment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_payment
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLoopNested.loop_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_field
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLoopNested.loop_field_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_field_at
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLoopNested.preparedOwn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms preparedOwn
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLoopNested.emittedOwn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms emittedOwn
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLoopNested.clauseRequests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms clauseRequests
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLoopNested.clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms clause

end Solidity.ElabKnotLaws.RankClosed.StatementLoopNested
