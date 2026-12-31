import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.DecoderReservedComparisons
import Solidity.Correctness.Elab.KnotStable.RankClosed.SelfCallHeads
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAbiDecodeTuples
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementSliceTuplesGeneralOrder

/-!
# Tuple statements that decode, at the raised rank

The rank is `triple F G q`. The results named `raised_…` take any `F` and `G` that read flat statements
as the raised count at a charge `u` and the raised payment do (`RaisedReads`), and `q = refined C`.
`reads_rank` gives the components of `rank`; `reads_rankV2` gives those of `rankV2`, which also charge
self calls. Of the parameters `K` and `u`, only `Names` and `Charges` are used.

* **`T a, … = abi.decode(d, (…))`.** `raised_tupleDecl` compares the capture of the data and every
  declaration with the original statement. It assumes `DataBelow`, on what `refined C` charges after
  the two passes, which may raise these costs. `DataBelow` is not proved in general;
  `dataBelow_of_kept` reduces it to a bound on the decoding, and `recovered_data` is an instance.
* **`l, … = abi.decode(d, (…))`.** `raised_tupleAssign` does the same with the writes, and also assumes
  `TargetsBelow`: where the count and the payment tie, a target costs less than the statement.
  `raised_write_iff` is the exact comparison of one write. `assign_ties` is a statement with a write
  that ties all three components, so `TargetsBelow` fails there (`not_targetsBelow`).
* **`#sliceDecode`.** `raised_tupleDeclSlice` and `raised_tupleAssignSlice` give the two fields under
  two hypotheses on the elaboration, stated for every scope. `prelude` compares the statements of the
  opening; `prelude_empty` proves it for a `#sliceDesc` view, and it is open for `#sliceRaw`.
  `otherResume` is the resumed request at scopes that declare `abi.decode`, or at arguments other than
  one tuple of types.
* **Scopes that declare `#sliceDecode`** are not excluded. `LeadingCount.lead` leaves the decoder free
  there (`lead_charged_iff`), so `DataBelow` has to pay for the capture. `DeclaredSliceCharge` is the
  condition on `u` that charges it; `charged_tupleDecl` and `charged_tupleAssign` use it.
  `DecodeDeclaredSlice.leadV2` meets it (`leadV2_declared`), `LeadingCount.lead` does not.

The emitted statements come from the two pure passes, not from an elaborated output, so no output
relation occurs. Only `flat_roots`, `value_reads` and `value_readsV2` look at the calls that a statement
makes. `Solidity.Goals.elabKernelTotal` is not proved here.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode
open Semantics ElabV2 ElabV3 ElabAgree RankPotential
open ElabAgree.StmtArmConditional (StmtSelectedDecreasesAt)
open ElabAgree.StmtDecreases (Below Under)
open DispatchReserve (Scheme value roots raised)
open LoopCodings (most most_le)
open OutputCodings (count callWeights)
open SlicePayment (sliced withCalls cost)
open LoopPayment (hoistWeights)
open StatementLexLift (rel_iff falls_nat_iff)
open StatementAbiDecodeTuples (decodeDecls decodeAssigns)
open StatementSliceTuplesGeneralOrder (PreludeDecrease ResumeDecrease resumed)
open StatementCasesV2 (Always)
open DecodeLexLift (Undeclared)
open FreshCallValue (refined selfCall?)
open TryPushCodings (Written)

/-! ## Reading a component at the statements of these arms -/

/-- The forms compared here: a declaration or assignment, or a tuple of them. -/
def flat : RawStmt → Bool
  | .decl .. | .declMemory .. | .assign .. | .tupleDecl .. | .tupleAssign .. => true
  | _ => false

/-- `F` charges a flat statement for its costliest expression, by the weights `w`. -/
def Reads (F : Call → ElabScope → Nat) (w : ElabScope → ExprWeights) : Prop :=
  ∀ s sc, flat s = true → F (.stmt s) sc = most (exprPotential (w sc)) s.exprs

/-- A flat statement makes no call of its own. -/
theorem flat_roots {s : RawStmt} (h : flat s = true) : s.flatMapDeep roots = [] := by
  cases s <;> first
    | (cases h; done)
    | rw [RawStmt.flatMapDeep_eq] <;> rfl

/-- **The component of any scheme reads flat statements.** -/
theorem value_reads (S : ElabScope → Scheme) : Reads (value S) fun sc => (S sc).w := fun s sc h => by
  rw [value, Scheme.weight, flat_roots h]
  cases s <;> first
    | (cases h; done)
    | simp only [LoopCodings.peak, ElabLoopMeasure.stmtCount, most, Nat.max_zero, Nat.mul_zero,
        Nat.add_zero]

/-- **A flat statement makes no self call either**, so the second version of a component agrees with it. -/
theorem value_flatV2 (S : ElabScope → Scheme) (s : RawStmt) (sc : ElabScope) (h : flat s = true) :
    SelfCallHeads.valueV2 S (.stmt s) sc = value S (.stmt s) sc :=
  SelfCallHeads.valueV2_eq _ _ fun t eq => by
    cases eq
    cases s <;> first
      | (cases h; done)
      | rw [RawStmt.flatMapDeep_eq] <;> rfl

/-- **The second version of a component reads flat statements as the first one does.** -/
theorem value_readsV2 (S : ElabScope → Scheme) : Reads (SelfCallHeads.valueV2 S) fun sc => (S sc).w :=
  fun s sc h => (value_flatV2 S s sc h).trans (value_reads S s sc h)

/-! ## The emitted statements -/

variable {C : Contract} {x : String} {d : RawExpr} {ts ls : List RawExpr} {t : RawStmt} {w : ExprWeights}

/-- The request for component `i`. -/
abbrev component (C : Contract) (x : String) (d : RawExpr) (ts : List RawExpr) (i : Nat) : RawExpr :=
  (abiDecodeHeads C x ts (if d.isSliceView then d else .name x)).2 i

/-- A family with every statement that the arm emits (`emitted_decl`, `emitted_assign`),
with the targets `ls` after both passes. -/
inductive Emitted (C : Contract) (x : String) (d : RawExpr) (ts ls : List RawExpr) : RawStmt → Prop
  | capture : d.isSliceView = false → Emitted C x d ts ls (.declMemory (.named "bytes") x (some d))
  | decl (T y i) : Emitted C x d ts ls (.decl T y (some (component C x d ts i)))
  | memory (T y i) : Emitted C x d ts ls (.declMemory T y (some (component C x d ts i)))
  | write (l i) : l ∈ ls → Emitted C x d ts ls (.assign l (component C x d ts i))

private theorem emitted_append {rest : List RawStmt} (h : t ∈ (if d.isSliceView then []
    else [RawStmt.declMemory (.named "bytes") x (some d)]) ++ rest) :
    Emitted C x d ts ls t ∨ t ∈ rest := by
  refine (List.mem_append.mp h).imp_left fun h => ?_
  split at h
  · cases h
  · cases List.mem_singleton.mp h; exact .capture (by simp_all)

theorem emitted_decl {vs : List (Option (RawTy × String))} (h : t ∈ decodeDecls C x vs d ts) :
    Emitted C x d ts [] t := by
  refine (emitted_append h).elim id fun h => ?_
  obtain ⟨⟨v, i⟩, _, eq⟩ := List.mem_filterMap.mp h
  cases v with
  | none => cases eq
  | some v =>
    obtain ⟨T, y⟩ := v
    simp only [Option.map] at eq
    split at eq
    · split at eq <;> cases eq
      · exact .memory _ _ _
      · exact .decl _ _ _
    · cases eq; exact .memory _ _ _

theorem emitted_assign {ls : List (Option RawExpr)} (h : t ∈ decodeAssigns C x ls d ts) :
    Emitted C x d ts (ls.filterMap id) t := by
  refine (emitted_append h).elim id fun h => ?_
  obtain ⟨⟨l, i⟩, mem, eq⟩ := List.mem_filterMap.mp h
  cases l with
  | none => cases eq
  | some l =>
    cases eq
    exact .write _ _ (List.mem_filterMap.mpr ⟨some l, List.fst_mem_of_mem_zipIdx mem, rfl⟩)

theorem Emitted.isFlat (h : Emitted C x d ts ls t) : flat t = true := by cases h <;> rfl

/-- What the weights have to meet at the component requests. -/
structure Decodes (w : ExprWeights) : Prop where
  atom : w.atom = 0
  component : w.call abiDecodeName ≤ w.call "abi.decode"

private theorem args_most (w : ExprWeights) (es : List RawExpr) :
    exprPotentials w es = most (exprPotential w) es := by
  induction es <;> simp_all [exprPotentials, most]

private theorem index_le (atom : w.atom = 0) (ts : List RawExpr) (i : Nat) :
    exprPotential w ts[i]! ≤ exprPotentials w ts := by
  by_cases h : i < ts.length
  · rw [getElem!_pos ts i h]; exact argument_le w (List.getElem_mem h)
  · rw [getElem!_neg ts i h]; exact Nat.le_trans (Nat.le_of_eq atom) (Nat.zero_le _)

/-- A component request costs no more than the decoding. -/
theorem component_le (D : Decodes w) (i : Nat) :
    exprPotential w (component C x d ts i) ≤ exprPotential w (.call "abi.decode" [d, .tuple ts]) := by
  have type := index_le D.atom ts i
  have charge := D.component
  have atom := D.atom
  simp only [component, abiDecodeHeads]
  split <;> simp only [exprPotential, exprPotentials] <;> omega

theorem Emitted.le (D : Decodes w) (h : Emitted C x d ts ls t) : most (exprPotential w) t.exprs ≤
    most (exprPotential w) (ls ++ [.call "abi.decode" [d, .tuple ts]]) := by
  have low := most_le.mp (Nat.le_refl
    (most (exprPotential w) (ls ++ [.call "abi.decode" [d, .tuple ts]])))
  have decode := low _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  refine most_le.mpr fun e he => ?_
  cases h with
  | capture =>
    cases List.mem_singleton.mp he
    exact Nat.le_trans (Nat.le_trans (argument_le w List.mem_cons_self) (Nat.le_add_left _ _)) decode
  | decl T y i | memory T y i =>
    cases List.mem_singleton.mp he; exact Nat.le_trans (component_le D i) decode
  | write l i mem =>
    simp only [RawStmt.exprs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact low _ (List.mem_append_left _ mem)
    · exact Nat.le_trans (component_le D i) decode

/-- The capture drops where the decoder is charged. -/
theorem capture_lt (pos : 0 < w.call "abi.decode") : most (exprPotential w)
      (RawStmt.declMemory (.named "bytes") x (some d)).exprs <
    most (exprPotential w) (ls ++ [.call "abi.decode" [d, .tuple ts]]) := by
  have decode := most_le.mp (Nat.le_refl
    (most (exprPotential w) (ls ++ [.call "abi.decode" [d, .tuple ts]]))) _
    (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  simp only [RawStmt.exprs, Option.toList, most, exprPotential, exprPotentials] at decode ⊢
  omega

/-! ## The comparison at the rank, up to its last component -/

variable {F G q : Call → ElabScope → Nat} {A B : ElabScope → ExprWeights} {s : RawStmt} {sc : ElabScope}

/-- The rank with the components `F`, `G` and `q`, compared in this order. -/
abbrev triple (F G q : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair F G) q

/-- **The residual at `t`**: where the first two components tie, the last one drops. -/
def Tail (F G q : Call → ElabScope → Nat) (s : RawStmt) (sc : ElabScope) (t : RawStmt) : Prop :=
  F (.stmt t) sc = F (.stmt s) sc → G (.stmt t) sc = G (.stmt s) sc → q (.stmt t) sc < q (.stmt s) sc

/-- **`Tail` is exact** where neither of the first two components rises. -/
theorem rel_iff_tail (first : F (.stmt t) sc ≤ F (.stmt s) sc) (second : G (.stmt t) sc ≤ G (.stmt s) sc) :
    WellFoundedRelation.rel (triple F G q (.stmt t) sc) (triple F G q (.stmt s) sc) ↔
      Tail F G q s sc t := by
  rw [rel_iff, StatementLexLift.Falls, rel_iff, falls_nat_iff, Prod.mk.injEq, Tail]
  omega

/-- The two passes before the decoder arm do not raise the costliest expression of `s`. -/
def Kept [FreshNames] (C : Contract) (w : ExprWeights) (sc : ElabScope) (s : RawStmt) : Prop :=
  ∀ Γ s₁ s₂, s.mapExprsM (·.orderNamed sc.funs) = .ok s₁ → s₁.mapExprsM (fnPure C Γ) = .ok s₂ →
    most (exprPotential w) s₂.exprs ≤ most (exprPotential w) s.exprs

section Selected
variable [FreshNames] {Γ : ECtx} {s₁ s₂ : RawStmt}

/-- **No emitted statement raises a component** that reads `w` and that the passes keep. -/
theorem emitted_stays (read : Reads F A) (D : Decodes (A sc)) (keep : Kept C (A sc) sc s)
    (hs : flat s = true) (one : s.mapExprsM (·.orderNamed sc.funs) = .ok s₁)
    (two : s₁.mapExprsM (fnPure C Γ) = .ok s₂)
    (rhs : s₂.exprs = ls ++ [.call "abi.decode" [d, .tuple ts]]) (h : Emitted C x d ts ls t) :
    F (.stmt t) sc ≤ F (.stmt s) sc := by
  rw [read _ _ h.isFlat, read _ _ hs]
  exact Nat.le_trans (h.le D) (rhs ▸ keep _ _ _ one two)

/-- **The capture drops** at a component that charges the decoder. -/
theorem capture_drops (read : Reads F A) (pos : 0 < (A sc).call "abi.decode")
    (keep : Kept C (A sc) sc s) (hs : flat s = true)
    (one : s.mapExprsM (·.orderNamed sc.funs) = .ok s₁) (two : s₁.mapExprsM (fnPure C Γ) = .ok s₂)
    (rhs : s₂.exprs = ls ++ [.call "abi.decode" [d, .tuple ts]]) :
    F (.stmt (.declMemory (.named "bytes") x (some d))) sc < F (.stmt s) sc := by
  rw [read _ _ rfl, read _ _ hs]
  exact Nat.lt_of_lt_of_le (capture_lt pos) (rhs ▸ keep _ _ _ one two)

/-- What the first two components need at the scope `sc` and the statement `s`. -/
structure Fits (C : Contract) (F G : Call → ElabScope → Nat) (A B : ElabScope → ExprWeights)
    (sc : ElabScope) (s : RawStmt) : Prop where
  readF : Reads F A
  readG : Reads G B
  decodeF : Decodes (A sc)
  decodeG : Decodes (B sc)
  keepF : Kept C (A sc) sc s
  keepG : Kept C (B sc) sc s

/-- **The exact comparison at each emitted statement.** -/
theorem emitted_iff (fits : Fits C F G A B sc s)
    (hs : flat s = true) (one : s.mapExprsM (·.orderNamed sc.funs) = .ok s₁)
    (two : s₁.mapExprsM (fnPure C Γ) = .ok s₂)
    (rhs : s₂.exprs = ls ++ [.call "abi.decode" [d, .tuple ts]]) (h : Emitted C x d ts ls t) :
    WellFoundedRelation.rel (triple F G q (.stmt t) sc) (triple F G q (.stmt s) sc) ↔
      Tail F G q s sc t :=
  rel_iff_tail (emitted_stays fits.readF fits.decodeF fits.keepF hs one two rhs h)
    (emitted_stays fits.readG fits.decodeG fits.keepG hs one two rhs h)

/-- **A tuple declaration that decodes**, at an undeclared `abi.decode`, from `Tail` at the
statements that production emits. -/
theorem tupleDecl (vs : List (Option (RawTy × String))) (r : RawExpr) (st : ECtx × Nat) (memo : CallMemo)
    (fits : Fits C F G A B sc (.tupleDecl vs r))
    (noSlice : ∀ view rest, r ≠ .call "#sliceDecode" (view :: rest))
    (free : sc.funs.all (·.1 != "abi.decode") = true)
    (decode : ∀ r₁ r₂, r.orderNamed sc.funs = .ok r₁ → fnPure C st.1 r₁ = .ok r₂ →
      ∃ d ts, r₂ = .call "abi.decode" [d, .tuple ts])
    (tail : ∀ Γ s₁ d ts, (RawStmt.tupleDecl vs r).mapExprsM (·.orderNamed sc.funs) = .ok s₁ →
      s₁.mapExprsM (fnPure C Γ) = .ok (.tupleDecl vs (.call "abi.decode" [d, .tuple ts])) →
      vs.length = ts.length → ∀ x, ∀ t ∈ decodeDecls C x vs d ts, Tail F G q (.tupleDecl vs r) sc t) :
    StmtSelectedDecreasesAt C (triple F G q) (.tupleDecl vs r) sc st memo := by
  refine StatementAbiDecodeTuples.tupleDecl vs r sc st memo noSlice free decode
    fun Γ r₁ d ts one two arity x t ht => ?_
  have one' : (RawStmt.tupleDecl vs r).mapExprsM (·.orderNamed sc.funs) = .ok (.tupleDecl vs r₁) := by
    simp only [RawStmt.mapExprsM, one]; rfl
  have two' : (RawStmt.tupleDecl vs r₁).mapExprsM (fnPure C Γ) =
      .ok (.tupleDecl vs (.call "abi.decode" [d, .tuple ts])) := by
    simp only [RawStmt.mapExprsM, two]; rfl
  exact (emitted_iff fits rfl one' two' rfl (emitted_decl ht)).mpr (tail _ _ _ _ one' two' arity x t ht)

/-- **A tuple assignment that decodes**, with the targets after both passes. -/
theorem tupleAssign (ls : List (Option RawExpr)) (r : RawExpr) (st : ECtx × Nat) (memo : CallMemo)
    (fits : Fits C F G A B sc (.tupleAssign ls r))
    (noSlice : ∀ view rest, r ≠ .call "#sliceDecode" (view :: rest))
    (free : sc.funs.all (·.1 != "abi.decode") = true)
    (decode : ∀ r₁ r₂, r.orderNamed sc.funs = .ok r₁ → fnPure C st.1 r₁ = .ok r₂ →
      ∃ d ts, r₂ = .call "abi.decode" [d, .tuple ts])
    (tail : ∀ Γ s₁ ls₂ d ts, (RawStmt.tupleAssign ls r).mapExprsM (·.orderNamed sc.funs) = .ok s₁ →
      s₁.mapExprsM (fnPure C Γ) = .ok (.tupleAssign ls₂ (.call "abi.decode" [d, .tuple ts])) →
      ls₂.length = ts.length →
      ∀ x, ∀ t ∈ decodeAssigns C x ls₂ d ts, Tail F G q (.tupleAssign ls r) sc t) :
    StmtSelectedDecreasesAt C (triple F G q) (.tupleAssign ls r) sc st memo :=
  StatementAbiDecodeTuples.tupleAssign ls r sc st memo noSlice free decode
    fun _ _ _ _ _ _ one two arity x t ht =>
      (emitted_iff fits rfl one two rfl (emitted_assign ht)).mpr (tail _ _ _ _ _ one two arity x t ht)

end Selected

/-! ## The passes keep the shape of the request -/

/-- The callback of `RawExpr.orderNamed` at the forms used here. -/
private theorem order_call {funs : List (Name × FunDecl)} {f : String} (mod : ModOp.ofName? f = none)
    {as : List RawExpr} {e : RawExpr} (run : (RawExpr.call f as).orderNamed funs = .ok e) :
    ∃ (g : RawExpr → Except String RawExpr) (as' : List RawExpr), as.mapM g = .ok as' ∧
      e = .call f as' ∧ (∀ us e, g (.tuple us) = .ok e → ∃ us', e = .tuple us') ∧
      (∀ h b bs e, ModOp.ofName? h = none → g (.call h (b :: bs)) = .ok e →
        ∃ b' bs', e = .call h (b' :: bs')) := by
  obtain ⟨n, fuel⟩ : ∃ n, RawExpr.mapMSlack + (RawExpr.call f as).fuel = n + 1 + 1 :=
    ⟨_, (Nat.sub_add_cancel (m := 2) (by unfold RawExpr.mapMSlack; omega)).symm⟩
  unfold RawExpr.orderNamed RawExpr.mapM at run
  rw [fuel, RawExpr.mapMFuel_succ] at run
  obtain ⟨c, step, run⟩ := bind_ok run
  have shape : c = .call f as := by
    simp only [mod, ite_self] at step; cases step; rfl
  subst shape
  obtain ⟨as', args, eq⟩ := bind_ok run
  cases eq
  refine ⟨_, as', args, rfl, fun us e h => ?_, fun h b bs e none run => ?_⟩
  · rw [RawExpr.mapMFuel_succ] at h
    obtain ⟨_, step, h⟩ := bind_ok h
    cases step
    obtain ⟨us', _, eq⟩ := bind_ok h
    cases eq; exact ⟨_, rfl⟩
  · rw [RawExpr.mapMFuel_succ] at run
    obtain ⟨c, step, run⟩ := bind_ok run
    have shape : c = .call h (b :: bs) := by
      simp only [none, ite_self] at step; cases step; rfl
    subst shape
    obtain ⟨_, args, eq⟩ := bind_ok run
    cases eq
    rw [List.mapM_cons] at args
    obtain ⟨b', _, args⟩ := bind_ok args
    obtain ⟨bs', _, args⟩ := bind_ok args
    cases args; exact ⟨b', bs', rfl⟩

/-- **Both passes keep `abi.decode(d, (…))`**, and a slice view as its data. -/
theorem decode_shape [FreshNames] {Γ : ECtx} {funs : List (Name × FunDecl)} {d₀ r₁ r₂ : RawExpr}
    {ts₀ : List RawExpr} (one : (RawExpr.call "abi.decode" [d₀, .tuple ts₀]).orderNamed funs = .ok r₁)
    (two : fnPure C Γ r₁ = .ok r₂) : ∃ d ts, r₂ = .call "abi.decode" [d, .tuple ts] ∧
      ((∃ a as, d₀ = .call sliceViewName (a :: as)) → d.isSliceView = true) := by
  obtain ⟨g, as', args, rfl, tuples, views⟩ := order_call (by decide) one
  simp only [List.mapM_cons, List.mapM_nil, pure_bind] at args
  obtain ⟨d₁, hd, args⟩ := bind_ok args
  obtain ⟨_, args, eq⟩ := bind_ok args
  obtain ⟨T, ht, args⟩ := bind_ok args
  cases args; cases eq
  obtain ⟨ts₁, rfl⟩ := tuples _ _ ht
  rw [fnPure_call_cons C Γ _ _ _ (by decide)
    (by rw [show encodeBuiltin "abi.decode" = false by decide]; simp) (by decide)] at two
  obtain ⟨d₂, hd₂, two⟩ := bind_ok two
  simp only [List.mapM_cons, List.mapM_nil, pure_bind] at two
  obtain ⟨_, args, eq⟩ := bind_ok two
  obtain ⟨T, ht₂, args⟩ := bind_ok args
  cases args; cases eq
  rw [fnPure_tuple] at ht₂
  obtain ⟨ts₂, _, eq⟩ := bind_ok ht₂
  cases eq
  refine ⟨_, _, rfl, ?_⟩
  rintro ⟨a, as, rfl⟩
  obtain ⟨a₁, as₁, rfl⟩ := views _ _ _ _ (by decide) hd
  rw [fnPure_call_cons C Γ _ _ _ (by decide)
    (by rw [show encodeBuiltin sliceViewName = false by decide]; simp) (by decide)] at hd₂
  obtain ⟨_, _, hd₂⟩ := bind_ok hd₂
  obtain ⟨_, _, hd₂⟩ := bind_ok hd₂
  cases hd₂; rfl

/-! ## The last component: `refined C` -/

section Potential

private theorem type_weight (C : Contract) (ts : List RawExpr) (i : Nat) :
    weight C ts[i]! ≤ max 1 (weights C ts) := by
  by_cases h : i < ts.length
  · rw [getElem!_pos ts i h]
    exact Nat.le_trans (weight_le_weights (List.getElem_mem h)) (Nat.le_max_right _ _)
  · rw [getElem!_neg ts i h]; exact Nat.le_max_left _ _

/-- A component request weighs less than the decoding. -/
theorem component_weight (C : Contract) (x : String) (d : RawExpr) (ts : List RawExpr) (i : Nat) :
    hoistCost C (component C x d ts i) < hoistCost C (.call "abi.decode" [d, .tuple ts]) := by
  have type := type_weight C ts i
  have := weight_pos (C := C) d
  simp only [component, abiDecodeHeads]
  rw [SliceDecodeCosts.call_cost (k := 1) rfl (by decide) (by decide) (by decide),
    SliceDecodeCosts.call_cost (k := 2) rfl (by decide) (by decide) (by decide)]
  split <;> simp only [weights, weight, unit] <;> omega

/-- Where the data is held, only the types weigh on a component request. -/
theorem held_component (ts : List RawExpr) (i : Nat) (view : d.isSliceView = false) :
    hoistCost C (component C x d ts i) ≤ unit C + max 1 (weights C ts) := by
  have type := type_weight C ts i
  simp only [component, abiDecodeHeads, view, Bool.false_eq_true, if_false]
  rw [SliceDecodeCosts.call_cost (k := 1) rfl (by decide) (by decide) (by decide)]
  simp only [weights, weight]; omega

/-- **The exact drop of `refined C`** at a statement `t` that is not a captured `#callValue` and holds
no block, below a statement `s` of that kind. -/
private theorem refined_iff (ht : selfCall? t = none) (hs : selfCall? s = none)
    (flatT : flat t = true) (flatS : flat s = true) :
    refined C (.stmt t) sc < refined C (.stmt s) sc ↔ own C sc t < own C sc s := by
  have none (s : RawStmt) (h : flat s = true) : nested C sc s = 0 := by
    cases s <;> first | (cases h; done) | simp only [nested]
  simp only [refined, ht, hs, stmtCost, none _ flatT, none _ flatS]
  omega

/-- An assignment's target costs less than `n`. Nothing is asked of a declaration. -/
def TargetBelow (C : Contract) (sc : ElabScope) (n : Nat) (t : RawStmt) : Prop :=
  ∀ l e, t = .assign l e → RankPotential.charge C sc true l < n

/-- **`refined C` at an emitted statement**: once the data and the component requests cost less than
`s`, it drops exactly when an assignment's target costs less as well. -/
theorem emitted_refined_iff (hs : selfCall? s = none) (flatS : flat s = true)
    (data : d.isSliceView = false → t = .declMemory (.named "bytes") x (some d) →
      hoistCost C d < own C sc s)
    (request : ∀ i, hoistCost C (component C x d ts i) < own C sc s) (h : Emitted C x d ts ls t) :
    refined C (.stmt t) sc < refined C (.stmt s) sc ↔ TargetBelow C sc (own C sc s) t := by
  have call (i : Nat) : ∃ as, component C x d ts i = .call abiDecodeName as := ⟨_, rfl⟩
  have none : selfCall? t = none := by
    cases h with
    | write l i mem =>
      obtain ⟨as, eq⟩ := call i
      rw [eq]; cases l <;> simp [selfCall?, show abiDecodeName ≠ callValueName by decide]
    | _ => rfl
  rw [refined_iff none hs h.isFlat flatS]
  cases h with
  | capture view =>
    refine iff_of_true ?_ fun _ _ eq => nomatch eq
    have := data view rfl
    simpa [own, direct, charges, RankPotential.charge, statementCallExprs, RawStmt.exprs] using this
  | decl T y i | memory T y i =>
    refine iff_of_true ?_ fun _ _ eq => nomatch eq
    have := request i
    simpa [own, direct, charges, RankPotential.charge, statementCallExprs, RawStmt.exprs] using this
  | write l i mem =>
    have low : RankPotential.charge C sc true (component C x d ts i) < own C sc s := by
      refine Nat.lt_of_le_of_lt ?_ (request i)
      obtain ⟨as, eq⟩ := call i
      rw [eq]
      refine Nat.le_trans (charge_le _) (Nat.le_of_eq ?_)
      rw [SliceDecodeCosts.call_cost (k := 1) rfl (by decide) (by decide) (by decide),
        call_weight_of_cost (n := 1) rfl (by decide)]
    have eq : own C sc (.assign l (component C x d ts i)) =
        max (RankPotential.charge C sc true l) (RankPotential.charge C sc true (component C x d ts i)) := by
      simp only [own, direct, charges, statementCallExprs, RawStmt.exprs, Nat.max_zero]
    rw [eq, Nat.max_lt]
    exact ⟨fun h _ _ eq => by cases eq; exact h.1, fun h => ⟨h _ _ rfl, low⟩⟩

end Potential

/-! ## The resumed slice form -/

section Slice
variable {view : RawExpr} {rest : List RawExpr} {v : SliceView} {tuple : RawExpr → RawStmt}

/-- The two tuple forms, with their targets as expressions. -/
inductive Form : (RawExpr → RawStmt) → List RawExpr → Prop
  | decl (vs) : Form (.tupleDecl vs) []
  | assign (ls : List (Option RawExpr)) : Form (.tupleAssign ls) (ls.filterMap id)

theorem Form.exprs (h : Form tuple ls) (e : RawExpr) : (tuple e).exprs = ls ++ [e] ∧
    flat (tuple e) = true ∧ selfCall? (tuple e) = none := by cases h <;> exact ⟨rfl, rfl, rfl⟩

/-- **The opened view costs no more than the view**, at the weights `w`. -/
def Opened (w : ExprWeights) (view : RawExpr) (v : SliceView) : Prop :=
  exprPotential w v.off ≤ exprPotential w view ∧ exprPotential w v.len ≤ exprPotential w view

/-- The resumed decoding costs no more than the original `#sliceDecode`. -/
theorem resumed_le (read : Reads F A) (atom : (A sc).atom = 0)
    (calls : (A sc).call "abi.decode" + (A sc).call sliceViewName ≤ (A sc).call "#sliceDecode")
    (opened : Opened (A sc) view v) (form : Form tuple ls) :
    F (.stmt (resumed tuple rest v)) sc ≤
      F (.stmt (tuple (.call "#sliceDecode" (view :: rest)))) sc := by
  obtain ⟨child, flatC, _⟩ :=
    form.exprs (.call "abi.decode" (.call sliceViewName [.name v.base, v.off, v.len] :: rest))
  obtain ⟨parent, flatP, _⟩ := form.exprs (.call "#sliceDecode" (view :: rest))
  rw [read _ _ flatC, read _ _ flatP, child, parent]
  have low := most_le.mp (Nat.le_refl
    (most (exprPotential (A sc)) (ls ++ [.call "#sliceDecode" (view :: rest)])))
  refine most_le.mpr fun e he => ?_
  rcases List.mem_append.mp he with he | he
  · exact low e (List.mem_append_left _ he)
  · cases List.mem_singleton.mp he
    refine Nat.le_trans ?_ (low _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
    obtain ⟨off, len⟩ := opened
    simp only [exprPotential, exprPotentials, atom]
    omega

/-- The potential does not rise at the resumed decoding either. -/
theorem resumed_refined {t : String} {pre : List RawStmt} (form : Form tuple ls)
    (h : inlineSliceOpen t view = .ok (v, pre)) :
    refined C (.stmt (resumed tuple rest v)) sc ≤
      refined C (.stmt (tuple (.call "#sliceDecode" (view :: rest)))) sc := by
  have low := SliceDecodeCosts.sliceDecode_decode (C := C) rest h
  cases form <;>
    simp only [refined, selfCall?, stmtCost, nested, own, direct, statementCallExprs, RawStmt.exprs,
      charges_append, charges, RankPotential.charge] <;> omega

variable [FreshNames]

private theorem open_run {opened : SliceView × List RawStmt} {st mid : ECtx × Nat} {memo mm : CallMemo}
    (h : sliceDecodeOpen view sc st memo = .ok ((opened, mid), mm)) :
    ∃ t, inlineSliceOpen t view = .ok opened := by
  refine ⟨toString (Var.fresh "mv" st.2), ?_⟩
  change (ElabM.lift (inlineSliceOpen (toString (Var.fresh "mv" st.2)) view) : ElabM _) sc
    (st.1, st.2 + 1) memo = _ at h
  cases run : inlineSliceOpen (toString (Var.fresh "mv" st.2)) view with
  | error => rw [run] at h; cases h
  | ok => rw [run] at h; cases h; rfl

/-- **From the resumed request to the original statement**: a certificate of the resumed tuple is one
of the original, if none of the three components rises at the resumed tuple. -/
theorem resume (selected : ∀ t v pre, inlineSliceOpen t view = .ok (v, pre) → ∀ st memo,
      StmtSelectedDecreasesAt C (triple F G q) (resumed tuple rest v) sc st memo)
    (first : ∀ t v pre, inlineSliceOpen t view = .ok (v, pre) →
      F (.stmt (resumed tuple rest v)) sc ≤ F (.stmt (tuple (.call "#sliceDecode" (view :: rest)))) sc ∧
      G (.stmt (resumed tuple rest v)) sc ≤ G (.stmt (tuple (.call "#sliceDecode" (view :: rest)))) sc ∧
      q (.stmt (resumed tuple rest v)) sc ≤ q (.stmt (tuple (.call "#sliceDecode" (view :: rest)))) sc)
    (st : ECtx × Nat) (memo : CallMemo) :
    ResumeDecrease C (triple F G q) tuple view rest sc st memo := by
  intro opened mid mm run _ next nm _
  obtain ⟨t, eq⟩ := open_run run
  obtain ⟨sites, traced, low⟩ := selected t _ _ eq next nm
  refine ⟨sites, traced, fun site hs => ?_⟩
  obtain ⟨f, g, h⟩ := first t _ _ eq
  have := low site hs
  unfold Under at this ⊢
  rcases Prod.lex_def.mp this with scope | ⟨scope, below⟩
  · exact Prod.lex_def.mpr (.inl scope)
  · refine Prod.lex_def.mpr (.inr ⟨scope, ?_⟩)
    have below := rel_iff.mp below
    refine rel_iff.mpr ?_
    rw [StatementLexLift.Falls, rel_iff, falls_nat_iff, Prod.mk.injEq] at below ⊢
    omega

/-- **The empty prelude**: a descriptor opens without a statement, so nothing has to be compared. -/
theorem prelude_empty {p : Call → ElabScope → (Nat × Nat) × Nat} (base : String) (off fin : RawExpr)
    (s : RawStmt) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    PreludeDecrease C p s (.call "#sliceDesc" [.name base, off, fin]) sc st memo := by
  intro opened mid mm run t _ _ reached
  obtain ⟨_, eq⟩ := open_run run
  rw [ElabCallHeight.inlineSliceOpen_desc] at eq
  cases eq
  exact absurd reached (by simp [DecodeStmtReached])

end Slice

/-! ## The raised rank -/

section Raised

/-- `F` and `G` read flat statements by the weights of the raised count at the charge `u` and of the
raised payment. The results below use nothing else of the two components. -/
structure RaisedReads (K : String → Prop) (u : ElabScope → String → Nat)
    (F G : Call → ElabScope → Nat) : Prop where
  lead : Reads F fun sc => (raised K 1 u .leading sc).w
  payment : Reads G fun sc => (raised K 3 (fun _ => sliced hoistWeights.call) .payment sc).w

/-- **The common rank**: the raised count at the charge `u`, the raised payment, and `q`. -/
noncomputable abbrev rank (K : String → Prop) (u : ElabScope → String → Nat)
    (q : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  triple (value (raised K 1 u .leading))
    (value (raised K 3 (fun _ => sliced hoistWeights.call) .payment)) q

/-- **The common rank that also charges self calls** (`SelfCallHeads.valueV2`). -/
noncomputable abbrev rankV2 (K : String → Prop) (u : ElabScope → String → Nat)
    (q : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  triple (SelfCallHeads.valueV2 (raised K 1 u .leading))
    (SelfCallHeads.valueV2 (raised K 3 (fun _ => sliced hoistWeights.call) .payment)) q

/-- What is used of the raised names. That `#callValue` is among them is not used here. -/
structure Names (K : String → Prop) : Prop where
  written : ∀ f, Written f → ¬ K f
  component : K abiDecodeName → K "abi.decode"
  resumed : K "abi.decode" → K "#sliceDecode"
  view : ¬ K sliceViewName

private theorem not_callable (f : String) (h : f ∈ [abiDecodeName, "abi.decode", sliceViewName]) :
    ¬ DispatchReserve.Callable f := by
  have : f ≠ callValueName ∧ (f.get 0 = '#' ∨ byteBuiltin f = true) := by revert f; decide
  rintro (eq | ⟨hash, plain, _⟩) <;> simp_all

/-- The working instance: no name of a decoder is raised. -/
theorem callable_names : Names DispatchReserve.Callable :=
  ⟨DispatchReserve.callable_written, fun h => absurd h (not_callable _ (by simp)),
    fun h => absurd h (not_callable _ (by simp)), not_callable _ (by simp)⟩

/-- **The conditions on the leading charge `c` of a scope.** -/
structure Charges (K : String → Prop) (c : String → Nat) : Prop where
  free : ∀ f, Written f → c f = 0
  component : DispatchReserve.charge K 1 c abiDecodeName ≤ DispatchReserve.charge K 1 c "abi.decode"
  resumed : DispatchReserve.charge K 1 c "abi.decode" + DispatchReserve.charge K 1 c sliceViewName ≤
    DispatchReserve.charge K 1 c "#sliceDecode"

variable {K : String → Prop} {u : ElabScope → String → Nat}

/-- The components of `rank`. -/
theorem reads_rank : RaisedReads K u (value (raised K 1 u .leading))
    (value (raised K 3 (fun _ => sliced hoistWeights.call) .payment)) :=
  ⟨value_reads _, value_reads _⟩

/-- **The transfer to version 2**: the components of `rankV2`. -/
theorem reads_rankV2 : RaisedReads K u (SelfCallHeads.valueV2 (raised K 1 u .leading))
    (SelfCallHeads.valueV2 (raised K 3 (fun _ => sliced hoistWeights.call) .payment)) :=
  ⟨value_readsV2 _, value_readsV2 _⟩

private theorem charges_of (N : Names K) {c : String → Nat} (free : ∀ f, Written f → c f = 0)
    (component : c abiDecodeName ≤ c "abi.decode") (view : c sliceViewName = 0)
    (same : c "#sliceDecode" = c "abi.decode") : Charges K c := by
  have := N.component
  have := N.resumed
  refine ⟨free, ?_, ?_⟩ <;> simp only [DispatchReserve.charge, if_neg N.view, view, same] <;>
    split <;> split <;> first | omega | (exfalso; simp_all)

/-- **`LeadingCount.lead` meets them in every scope**, also where `#sliceDecode` is declared. -/
theorem lead_charges (N : Names K) (free : Undeclared sc "abi.decode") :
    Charges K (LeadingCount.lead sc) :=
  charges_of N (fun _ h => LeadingCount.lead_other (PassCodings.coding_unwritten h))
    (DecoderReservedComparisons.request_noRise (l := fun _ _ => 0) (C := default) free
      (.internal (.name "b") (.name "uint") rfl))
    (LeadingCount.lead_other (by decide)) (LeadingCount.decode_same sc)

/-- **The decoder is charged** exactly if it is raised, or if `sc` declares neither it nor
`#sliceDecode`. So `LeadingCount.lead` leaves it free where `#sliceDecode` is declared. -/
theorem lead_charged_iff : 0 < DispatchReserve.charge K 1 (LeadingCount.lead sc) "abi.decode" ↔
    K "abi.decode" ∨ Undeclared sc "abi.decode" ∧ Undeclared sc "#sliceDecode" := by
  have lead : 0 < LeadingCount.lead sc "abi.decode" ↔
      Undeclared sc "abi.decode" ∧ Undeclared sc "#sliceDecode" := by
    simp only [LeadingCount.lead, LeadingCount.counted,
      show LeadingCount.shares "abi.decode" = ["#sliceDecode"] from rfl, List.all_cons, List.all_nil,
      Bool.and_true, CallCodings.coding,
      show CallCodings.coders.contains "abi.decode" = true from rfl,
      show CallCodings.coders.contains "#sliceDecode" = true from rfl, Bool.true_and]
    unfold Undeclared
    cases sc.funs.all (·.1 != "abi.decode") <;> cases sc.funs.all (·.1 != "#sliceDecode") <;> decide
  rw [← lead]
  by_cases h : K "abi.decode" <;>
    simp only [DispatchReserve.charge, h, if_true, if_false, true_or, false_or, iff_true]
  omega

/-- **The named condition at the scopes that declare `#sliceDecode`**: there `u` meets `Charges` and
charges `abi.decode`. `LeadingCount.lead` does not, unless `K` raises `abi.decode`
(`lead_not_declared`). `Charges.resumed` then makes `#sliceDecode` cost something although it is
declared, so unless `K` raises names `u` is not free on declared names (`LeadingCount.decode_free`). -/
def DeclaredSliceCharge (K : String → Prop) (u : ElabScope → String → Nat) : Prop :=
  ∀ sc, ¬ Undeclared sc "#sliceDecode" → Undeclared sc "abi.decode" →
    Charges K (u sc) ∧ 0 < DispatchReserve.charge K 1 (u sc) "abi.decode"

theorem lead_not_declared (h : ¬ K "abi.decode") : ¬ DeclaredSliceCharge K LeadingCount.lead := by
  intro all
  have := (all (LeadingCount.declares "#sliceDecode") (by decide) (by decide)).2
  exact (lead_charged_iff.mp this).elim h fun h => absurd h.2 (by decide)

/-- **A charge that is `LeadingCount.lead` off those scopes** and meets the condition on them serves at
every scope where the arm runs. -/
theorem charges_everywhere (N : Names K)
    (same : ∀ sc, Undeclared sc "#sliceDecode" → u sc = LeadingCount.lead sc)
    (declared : DeclaredSliceCharge K u) (free : Undeclared sc "abi.decode") :
    Charges K (u sc) ∧ 0 < DispatchReserve.charge K 1 (u sc) "abi.decode" := by
  by_cases h : Undeclared sc "#sliceDecode"
  · rw [same sc h]; exact ⟨lead_charges N free, lead_charged_iff.mpr (.inr ⟨free, h⟩)⟩
  · exact declared sc h free

/-- **The second leading charge meets the conditions** at every scope where the arm runs, also one that
declares `#sliceDecode`. -/
theorem leadV2_charges (N : Names K) (free : Undeclared sc "abi.decode") :
    Charges K (DecodeDeclaredSlice.leadV2 sc) ∧
      0 < DispatchReserve.charge K 1 (DecodeDeclaredSlice.leadV2 sc) "abi.decode" := by
  have zero {f : String} (h : f ∉ CallCodings.coders) : DecodeDeclaredSlice.leadV2 sc f = 0 := by
    rw [DecodeDeclaredSlice.leadV2, SliceCodings.settled,
      if_neg fun e => h (by rw [e]; decide), PassCodings.codingIn, CallCodings.coding,
      Bool.eq_false_iff.mpr (h <| List.contains_iff_mem.mp ·), Bool.false_and, Bool.toNat_false]
  have one : DecodeDeclaredSlice.leadV2 sc "abi.decode" = 1 := by
    rw [DecodeDeclaredSlice.leadV2, SliceCodings.settled, if_neg (by decide), PassCodings.codingIn,
      CallCodings.coding, show sc.funs.all (·.1 != "abi.decode") = true from free]
    decide
  refine ⟨charges_of N (fun f h => zero (PassCodings.coding_unwritten h))
    (one ▸ DecodeDeclaredSlice.leadV2_le_one sc _) (zero (by decide)) rfl, ?_⟩
  unfold DispatchReserve.charge; split <;> omega

theorem leadV2_declared (N : Names K) : DeclaredSliceCharge K DecodeDeclaredSlice.leadV2 :=
  fun _ _ free => leadV2_charges N free

variable [FreshNames]

private theorem kept_of {w : ExprWeights}
    (order : ∀ e out, e.orderNamed sc.funs = .ok out → exprPotential w out ≤ exprPotential w e)
    (fn : ∀ Γ e out, fnPure C Γ e = .ok out → exprPotential w out ≤ exprPotential w e) :
    Kept C w sc s := fun Γ _ _ one two =>
  Nat.le_trans (PassCodings.mapExprsM_kept (fn Γ) two).2 (PassCodings.mapExprsM_kept order one).2

/-- **The two components of the raised rank fit** at every statement. -/
theorem raised_fits (reads : RaisedReads K u F G) (N : Names K) (H : Charges K (u sc)) (s : RawStmt) :
    Fits C F G
      (fun sc => (raised K 1 u .leading sc).w)
      (fun sc => (raised K 3 (fun _ => sliced hoistWeights.call) .payment sc).w) sc s where
  readF := reads.lead
  readG := reads.payment
  decodeF := ⟨rfl, H.component⟩
  decodeG := ⟨rfl, by
    have := N.component
    have zero : sliced hoistWeights.call abiDecodeName = 0 ∧
      sliced hoistWeights.call "abi.decode" = 0 := by decide
    change DispatchReserve.charge K 3 _ _ ≤ DispatchReserve.charge K 3 _ _
    simp only [DispatchReserve.charge, zero]; split <;> split <;> first | omega | (exfalso; simp_all)⟩
  keepF := by
    have c := TryPushCodings.count_conditions (c := DispatchReserve.charge K 1 (u sc)) fun f h =>
      (if_neg (N.written f h)).trans (H.free f h)
    exact kept_of (fun e => TryPushCodings.orderNamed_le c _ e) fun Γ e => TryPushCodings.fnPure_le c e
  keepG := by
    have free := (DispatchReserve.reserved_passes N.written sc).1
    exact kept_of (LoopPreparationPeak.orderNamed_keep PassPaymentCharges.constructors
      PassPaymentCharges.orderTerms _) fun Γ => LoopPreparationPeak.fnPure_keep
        PassPaymentCharges.constructors (PassPaymentCharges.byteCasts free)
        (PassPaymentCharges.functionTerms free)

/-- **The costs that `refined C` compares**, at the statement after both passes: the data drops unless
the decoder is charged, and so does each component request. -/
def DataBelow (C : Contract) (K : String → Prop) (u : ElabScope → String → Nat) (sc : ElabScope)
    (s : RawStmt) : Prop :=
  ∀ Γ s₁ s₂ ls d ts, s.mapExprsM (·.orderNamed sc.funs) = .ok s₁ →
    s₁.mapExprsM (fnPure C Γ) = .ok s₂ → s₂.exprs = ls ++ [.call "abi.decode" [d, .tuple ts]] →
    (d.isSliceView = false → 0 < DispatchReserve.charge K 1 (u sc) "abi.decode" ∨
        hoistCost C d < own C sc s) ∧
      ∀ x i, hoistCost C (component C x d ts i) < own C sc s

/-- **A sufficient condition at the targets of an assignment**: where the count and the
payment tie, the target costs less than the statement. -/
def TargetsBelow (C : Contract) (F G : Call → ElabScope → Nat) (sc : ElabScope) (s : RawStmt) : Prop :=
  ∀ Γ s₁ s₂ ls d ts, s.mapExprsM (·.orderNamed sc.funs) = .ok s₁ →
    s₁.mapExprsM (fnPure C Γ) = .ok s₂ → s₂.exprs = ls ++ [.call "abi.decode" [d, .tuple ts]] →
    ∀ l ∈ ls, ∀ x i, let t := RawStmt.assign l (component C x d ts i)
      F (.stmt t) sc = F (.stmt s) sc → G (.stmt t) sc = G (.stmt s) sc →
      RankPotential.charge C sc true l < own C sc s

/-- `DataBelow` holds if the passes do not raise what the decoding costs. -/
theorem dataBelow_of_kept (keep : ∀ Γ s₁ s₂ ls d ts, s.mapExprsM (·.orderNamed sc.funs) = .ok s₁ →
      s₁.mapExprsM (fnPure C Γ) = .ok s₂ → s₂.exprs = ls ++ [.call "abi.decode" [d, .tuple ts]] →
      hoistCost C (.call "abi.decode" [d, .tuple ts]) ≤ own C sc s) : DataBelow C K u sc s :=
  fun Γ s₁ s₂ ls d ts one two rhs =>
    have low := keep Γ s₁ s₂ ls d ts one two rhs
    ⟨fun _ => .inr (Nat.lt_of_lt_of_le (SliceDecodeCosts.operand_cost List.mem_cons_self) low),
      fun x i => Nat.lt_of_lt_of_le (component_weight C x d ts i) low⟩

/-- What a charged decoder leaves of `DataBelow`: a bound on the types if the data is captured, and on the
whole decoding if it is a slice view. -/
def TypesBelow (C : Contract) (sc : ElabScope) (s : RawStmt) : Prop :=
  ∀ Γ s₁ s₂ ls d ts, s.mapExprsM (·.orderNamed sc.funs) = .ok s₁ →
    s₁.mapExprsM (fnPure C Γ) = .ok s₂ → s₂.exprs = ls ++ [.call "abi.decode" [d, .tuple ts]] →
    (d.isSliceView = false → unit C + max 1 (weights C ts) < own C sc s) ∧
      (d.isSliceView = true → hoistCost C (.call "abi.decode" [d, .tuple ts]) ≤ own C sc s)

theorem dataBelow_of_charged (pos : 0 < DispatchReserve.charge K 1 (u sc) "abi.decode")
    (types : TypesBelow C sc s) : DataBelow C K u sc s := fun Γ s₁ s₂ ls d ts one two rhs => by
  obtain ⟨held, view⟩ := types Γ s₁ s₂ ls d ts one two rhs
  refine ⟨fun _ => .inl pos, fun x i => ?_⟩
  cases h : d.isSliceView
  · exact Nat.lt_of_le_of_lt (held_component ts i h) (held h)
  · exact Nat.lt_of_lt_of_le (component_weight C x d ts i) (view h)

variable {Γ : ECtx} {s₁ s₂ : RawStmt}

/-- **`Tail` at the refined potential**, for every emitted statement. -/
theorem raised_tail (reads : RaisedReads K u F G) (N : Names K) (H : Charges K (u sc)) (hs : flat s = true) (self : selfCall? s = none)
    (data : DataBelow C K u sc s) (targets : TargetsBelow C F G sc s)
    (one : s.mapExprsM (·.orderNamed sc.funs) = .ok s₁) (two : s₁.mapExprsM (fnPure C Γ) = .ok s₂)
    (rhs : s₂.exprs = ls ++ [.call "abi.decode" [d, .tuple ts]]) (h : Emitted C x d ts ls t) :
    Tail F G (refined C) s sc t := by
  intro tie tie'
  obtain ⟨held, request⟩ := data _ _ _ _ _ _ one two rhs
  refine (emitted_refined_iff self hs (fun view eq => ?_) (request x) h).mpr fun l e eq => ?_
  · refine (held view).elim (fun pos => ?_) id
    subst eq
    have fits := raised_fits (C := C) reads N H s
    exact absurd tie (Nat.ne_of_lt (capture_drops fits.readF pos fits.keepF hs one two rhs))
  · subst eq
    cases h with
    | write _ i mem => exact targets _ _ _ _ _ _ one two rhs l mem x i tie tie'

/-- **A tuple declaration `(T a, …) = abi.decode(d, (…))` at the raised rank.** -/
theorem raised_tupleDecl (reads : RaisedReads K u F G) (N : Names K) (H : Charges K (u sc)) (free : Undeclared sc "abi.decode")
    (vs : List (Option (RawTy × String))) (d₀ : RawExpr) (ts₀ : List RawExpr)
    (data : DataBelow C K u sc (.tupleDecl vs (.call "abi.decode" [d₀, .tuple ts₀])))
    (st : ECtx × Nat) (memo : CallMemo) :
    StmtSelectedDecreasesAt C (triple F G (refined C))
      (.tupleDecl vs (.call "abi.decode" [d₀, .tuple ts₀])) sc st memo :=
  tupleDecl vs _ st memo (raised_fits reads N H _) (by simp) free
    (fun _ _ one two => have ⟨d, ts, eq, _⟩ := decode_shape one two; ⟨d, ts, eq⟩)
    fun _ _ _ _ one two _ _ _ ht => raised_tail reads N H rfl rfl data
      (fun _ _ _ ls d ts one two rhs l mem => by
        obtain ⟨_, _, eq⟩ := bind_ok one
        cases eq
        obtain ⟨_, _, eq⟩ := bind_ok two
        cases eq
        cases ls with
        | nil => cases mem
        | cons a ls => simp [RawStmt.exprs] at rhs) one two (ls := []) rfl (emitted_decl ht)

/-- **A tuple assignment `(l, …) = abi.decode(d, (…))` at the raised rank**, up to `TargetsBelow`. -/
theorem raised_tupleAssign (reads : RaisedReads K u F G) (N : Names K) (H : Charges K (u sc)) (free : Undeclared sc "abi.decode")
    (ls : List (Option RawExpr)) (d₀ : RawExpr) (ts₀ : List RawExpr)
    (data : DataBelow C K u sc (.tupleAssign ls (.call "abi.decode" [d₀, .tuple ts₀])))
    (targets : TargetsBelow C F G sc (.tupleAssign ls (.call "abi.decode" [d₀, .tuple ts₀])))
    (st : ECtx × Nat) (memo : CallMemo) :
    StmtSelectedDecreasesAt C (triple F G (refined C))
      (.tupleAssign ls (.call "abi.decode" [d₀, .tuple ts₀])) sc st memo :=
  tupleAssign ls _ st memo (raised_fits reads N H _) (by simp) free
    (fun _ _ one two => have ⟨d, ts, eq, _⟩ := decode_shape one two; ⟨d, ts, eq⟩)
    fun _ _ _ _ _ one two _ _ _ ht => raised_tail reads N H rfl rfl data targets one two rfl (emitted_assign ht)

/-- **The exact comparison of a write**: given `DataBelow`, it drops exactly when its target costs less
than the statement or one of the first two components drops. -/
theorem raised_write_iff (reads : RaisedReads K u F G) (N : Names K) (H : Charges K (u sc)) (hs : flat s = true)
    (self : selfCall? s = none) (data : DataBelow C K u sc s)
    (one : s.mapExprsM (·.orderNamed sc.funs) = .ok s₁) (two : s₁.mapExprsM (fnPure C Γ) = .ok s₂)
    (rhs : s₂.exprs = ls ++ [.call "abi.decode" [d, .tuple ts]]) {l : RawExpr} (mem : l ∈ ls)
    (x : String) (i : Nat) :
    let t := RawStmt.assign l (component C x d ts i)
    WellFoundedRelation.rel (triple F G (refined C) (.stmt t) sc) (triple F G (refined C) (.stmt s) sc) ↔
      (F (.stmt t) sc = F (.stmt s) sc → G (.stmt t) sc = G (.stmt s) sc →
        RankPotential.charge C sc true l < own C sc s) := by
  dsimp only
  have h : Emitted C x d ts ls (.assign l (component C x d ts i)) := .write l i mem
  refine (emitted_iff (raised_fits reads N H s) hs one two rhs h).trans
    (forall_congr' fun _ => forall_congr' fun _ => ?_)
  refine (emitted_refined_iff (t := .assign l (component C x d ts i)) self hs
    (fun _ eq => nomatch eq) ((data _ _ _ _ _ _ one two rhs).2 x)
    h).trans ⟨fun low => low _ _ rfl, fun low _ _ eq => ?_⟩
  cases eq; exact low

/-! ### At a charge that meets `DeclaredSliceCharge`, and at `LeadingCount.lead` -/

section Everywhere
variable (reads : RaisedReads K u F G) (N : Names K) (same : ∀ sc, Undeclared sc "#sliceDecode" → u sc = LeadingCount.lead sc)
  (declared : DeclaredSliceCharge K u) (free : Undeclared sc "abi.decode")
include reads N same declared free

/-- The declaration at every scope where the decoder is a builtin, `#sliceDecode` declared or not. -/
theorem charged_tupleDecl (vs : List (Option (RawTy × String))) (d₀ : RawExpr) (ts₀ : List RawExpr)
    (types : TypesBelow C sc (.tupleDecl vs (.call "abi.decode" [d₀, .tuple ts₀])))
    (st : ECtx × Nat) (memo : CallMemo) :
    StmtSelectedDecreasesAt C (triple F G (refined C))
      (.tupleDecl vs (.call "abi.decode" [d₀, .tuple ts₀])) sc st memo :=
  have ⟨H, pos⟩ := charges_everywhere N same declared free
  raised_tupleDecl reads N H free vs d₀ ts₀ (dataBelow_of_charged pos types) st memo

/-- The assignment at the same scopes. -/
theorem charged_tupleAssign (ls : List (Option RawExpr)) (d₀ : RawExpr) (ts₀ : List RawExpr)
    (types : TypesBelow C sc (.tupleAssign ls (.call "abi.decode" [d₀, .tuple ts₀])))
    (targets : TargetsBelow C F G sc (.tupleAssign ls (.call "abi.decode" [d₀, .tuple ts₀])))
    (st : ECtx × Nat) (memo : CallMemo) :
    StmtSelectedDecreasesAt C (triple F G (refined C))
      (.tupleAssign ls (.call "abi.decode" [d₀, .tuple ts₀])) sc st memo :=
  have ⟨H, pos⟩ := charges_everywhere N same declared free
  raised_tupleAssign reads N H free ls d₀ ts₀ (dataBelow_of_charged pos types) targets st memo

end Everywhere

/-- The declaration at the working names and `LeadingCount.lead`. -/
theorem lead_tupleDecl (free : Undeclared sc "abi.decode") (vs : List (Option (RawTy × String)))
    (d₀ : RawExpr) (ts₀ : List RawExpr) (data : DataBelow C DispatchReserve.Callable LeadingCount.lead sc
      (.tupleDecl vs (.call "abi.decode" [d₀, .tuple ts₀]))) (st : ECtx × Nat) (memo : CallMemo) :
    StmtSelectedDecreasesAt C (rank DispatchReserve.Callable LeadingCount.lead (refined C))
      (.tupleDecl vs (.call "abi.decode" [d₀, .tuple ts₀])) sc st memo :=
  raised_tupleDecl reads_rank callable_names (lead_charges callable_names free) free vs d₀ ts₀ data st memo

/-- The assignment at the same instance. -/
theorem lead_tupleAssign (free : Undeclared sc "abi.decode") (ls : List (Option RawExpr))
    (d₀ : RawExpr) (ts₀ : List RawExpr) (data : DataBelow C DispatchReserve.Callable LeadingCount.lead sc
      (.tupleAssign ls (.call "abi.decode" [d₀, .tuple ts₀])))
    (targets : TargetsBelow C (value (raised DispatchReserve.Callable 1 LeadingCount.lead .leading))
      (value (raised DispatchReserve.Callable 3 (fun _ => sliced hoistWeights.call) .payment)) sc
      (.tupleAssign ls (.call "abi.decode" [d₀, .tuple ts₀]))) (st : ECtx × Nat) (memo : CallMemo) :
    StmtSelectedDecreasesAt C (rank DispatchReserve.Callable LeadingCount.lead (refined C))
      (.tupleAssign ls (.call "abi.decode" [d₀, .tuple ts₀])) sc st memo :=
  raised_tupleAssign reads_rank callable_names (lead_charges callable_names free) free ls d₀ ts₀ data targets st memo

section Slice
variable {view : RawExpr} {rest : List RawExpr} {tuple : RawExpr → RawStmt}

/-- **The recursive tuple request at the raised rank**, below the original `#sliceDecode`. -/
theorem raised_resume (reads : RaisedReads K u F G) (N : Names K) (H : Charges K (u sc)) (form : Form tuple ls)
    (selected : ∀ t v pre, inlineSliceOpen t view = .ok (v, pre) → ∀ st memo,
      StmtSelectedDecreasesAt C (triple F G (refined C)) (resumed tuple rest v) sc st memo)
    (st : ECtx × Nat) (memo : CallMemo) :
    ResumeDecrease C (triple F G (refined C)) tuple view rest sc st memo :=
  resume selected (fun _ _ _ h =>
    ⟨resumed_le reads.lead rfl H.resumed (SliceCodings.open_count h) form,
      resumed_le reads.payment rfl (by
        have := N.resumed
        have zero : sliced hoistWeights.call sliceViewName = 0 ∧
          sliced hoistWeights.call "abi.decode" = 0 := by decide
        change DispatchReserve.charge K 3 _ _ + DispatchReserve.charge K 3 _ _ ≤
          DispatchReserve.charge K 3 _ _
        simp only [DispatchReserve.charge, if_neg N.view, zero]
        split <;> split <;> first | omega | (exfalso; simp_all)) (SlicePayment.open_cost h) form,
      resumed_refined form h⟩) st memo

/-- The scopes and arguments at which the resumed request does not reach the decoder arm. -/
abbrev Elsewhere (sc : ElabScope) (rest : List RawExpr) : Prop :=
  ¬ (Undeclared sc "abi.decode" ∧ ∃ ts, rest = [.tuple ts])

/-- **The field `tupleDeclSlice` at the raised rank.** `prelude` compares the statements of the actual
opening. `otherResume` is the resumed request where it is not a builtin decoding of a list of types. -/
theorem raised_tupleDeclSlice (reads : RaisedReads K u F G) (N : Names K)
    (H : ∀ sc, Undeclared sc "abi.decode" → Charges K (u sc)) (vs : List (Option (RawTy × String)))
    (prelude : ∀ sc st memo, PreludeDecrease C (triple F G (refined C))
      (.tupleDecl vs (.call "#sliceDecode" (view :: rest))) view sc st memo)
    (data : ∀ sc t v pre, Undeclared sc "abi.decode" → inlineSliceOpen t view = .ok (v, pre) →
      DataBelow C K u sc (resumed (.tupleDecl vs) rest v))
    (otherResume : ∀ sc, Elsewhere sc rest → ∀ st memo,
      ResumeDecrease C (triple F G (refined C)) (.tupleDecl vs) view rest sc st memo) :
    Always C (triple F G (refined C)) (.tupleDecl vs (.call "#sliceDecode" (view :: rest))) :=
  StatementSliceTuplesGeneralOrder.tupleDeclSlice vs view rest prelude fun sc => by
    by_cases h : Undeclared sc "abi.decode" ∧ ∃ ts, rest = [.tuple ts]
    · obtain ⟨free, ts, rfl⟩ := h
      exact raised_resume reads N (H sc free) (.decl vs) fun t v pre run =>
        raised_tupleDecl reads N (H sc free) free vs _ ts (data sc t v pre free run)
    · exact otherResume sc h

/-- **The field `tupleAssignSlice` at the raised rank**, up to `TargetsBelow` at the resumed request. -/
theorem raised_tupleAssignSlice (reads : RaisedReads K u F G) (N : Names K)
    (H : ∀ sc, Undeclared sc "abi.decode" → Charges K (u sc)) (ls : List (Option RawExpr))
    (prelude : ∀ sc st memo, PreludeDecrease C (triple F G (refined C))
      (.tupleAssign ls (.call "#sliceDecode" (view :: rest))) view sc st memo)
    (data : ∀ sc t v pre, Undeclared sc "abi.decode" → inlineSliceOpen t view = .ok (v, pre) →
      DataBelow C K u sc (resumed (.tupleAssign ls) rest v) ∧
        TargetsBelow C F G sc (resumed (.tupleAssign ls) rest v))
    (otherResume : ∀ sc, Elsewhere sc rest → ∀ st memo,
      ResumeDecrease C (triple F G (refined C)) (.tupleAssign ls) view rest sc st memo) :
    Always C (triple F G (refined C)) (.tupleAssign ls (.call "#sliceDecode" (view :: rest))) :=
  StatementSliceTuplesGeneralOrder.tupleAssignSlice ls view rest prelude fun sc => by
    by_cases h : Undeclared sc "abi.decode" ∧ ∃ ts, rest = [.tuple ts]
    · obtain ⟨free, ts, rfl⟩ := h
      exact raised_resume reads N (H sc free) (.assign ls) fun t v pre run =>
        have ⟨data, targets⟩ := data sc t v pre free run
        raised_tupleAssign reads N (H sc free) free ls _ ts data targets
    · exact otherResume sc h

end Slice

/-! ## An assignment that does not drop -/

/-- `a[ecrecover(h, v, r, b[0])]` -/
private def target : RawExpr := .index (.name "a")
  (.call "ecrecover" [.name "h", .name "v", .name "r", .index (.name "b") (.num 0)])

/-- `(a[ecrecover(h, v, r, b[0])],) = abi.decode(d, (uint, uint));` -/
private def recovered : RawStmt :=
  .tupleAssign [some target, none] (.call "abi.decode" [.name "d", .tuple [.name "uint", .name "uint"]])

/-- Both passes keep the statement. -/
private theorem recovered_kept (C : Contract) (Γ : ECtx) :
    recovered.mapExprsM (·.orderNamed []) = .ok recovered ∧
      recovered.mapExprsM (fnPure C Γ) = .ok recovered := by
  refine ⟨rfl, ?_⟩
  have name (n : String) : fnPure C Γ (.name n) = pure (.name n) := by rw [fnPure] <;> nofun
  have num (n) : fnPure C Γ (.num n) = pure (.num n) := by rw [fnPure] <;> nofun
  have call (f : String) (h : RawExpr) (as : List RawExpr) (hf : f = "ecrecover" ∨ f = "abi.decode") :=
    fnPure_call_cons C Γ f h as (by rcases hf with rfl | rfl <;> decide)
      (by rcases hf with rfl | rfl <;> simp [show encodeBuiltin "ecrecover" = false by decide,
        show encodeBuiltin "abi.decode" = false by decide])
      (by rcases hf with rfl | rfl <;> decide)
  simp [recovered, target, RawStmt.mapExprsM, call, name, num, fnPure_index, fnPure_tuple]
  rfl

omit [FreshNames] in
private theorem recovered_own (C : Contract) :
    own C { funs := [] } recovered = RankPotential.charge C { funs := [] } true target ∧
      hoistCost C (.call "abi.decode" [.name "d", .tuple [.name "uint", .name "uint"]]) ≤
        own C { funs := [] } recovered := by
  have two : callReserve C "ecrecover" 4 = unit C * 2 := reserve_eq rfl (by decide) _
  have decode : callReserve C "abi.decode" 2 = unit C * 2 := reserve_eq rfl (by decide) _
  have names : "abi.decode" ≠ bytesLitName := by decide
  simp [own, direct, charges, statementCallExprs, RawStmt.exprs, recovered, target,
    RankPotential.charge, names, decode, hoistCost, weight, weights, two, RawExpr.bytesLit?]
  omega

/-- `DataBelow` holds at this statement, for every `K` and `u`. -/
theorem recovered_data (C : Contract) : DataBelow C K u { funs := [] } recovered := by
  refine dataBelow_of_kept fun Γ s₁ s₂ ls d ts one two rhs => ?_
  obtain ⟨order, fn⟩ := recovered_kept C Γ
  cases order.symm.trans one
  cases fn.symm.trans two
  have last := congrArg List.getLast? rhs
  simp only [recovered, RawStmt.exprs, List.getLast?_concat, Option.some.injEq, RawExpr.call.injEq,
    List.cons.injEq, RawExpr.tuple.injEq, true_and, and_true] at last
  obtain ⟨rfl, rfl⟩ := last
  exact (recovered_own C).2

omit [FreshNames] in
/-- The first two components tie at the write. -/
private theorem recovered_ties (C : Contract) (x : String) :
    value (raised DispatchReserve.Callable 1 LeadingCount.lead .leading)
        (.stmt (.assign target (component C x (.name "d") [.name "uint", .name "uint"] 0))) { funs := [] } =
      value (raised DispatchReserve.Callable 1 LeadingCount.lead .leading) (.stmt recovered)
        { funs := [] } ∧
    value (raised DispatchReserve.Callable 3 (fun _ => sliced hoistWeights.call) .payment)
        (.stmt (.assign target (component C x (.name "d") [.name "uint", .name "uint"] 0))) { funs := [] } =
      value (raised DispatchReserve.Callable 3 (fun _ => sliced hoistWeights.call) .payment)
        (.stmt recovered) { funs := [] } := by
  have same : LeadingCount.lead { funs := [] } abiDecodeName =
      LeadingCount.lead { funs := [] } "abi.decode" := by decide
  have zero : sliced hoistWeights.call abiDecodeName = 0 ∧
      sliced hoistWeights.call "abi.decode" = 0 := by decide
  constructor
  · rw [value_reads _ _ _ rfl, value_reads _ _ _ rfl]
    simp [recovered, target, component, abiDecodeHeads, RawExpr.isSliceView, RawStmt.exprs, most,
      raised, DispatchReserve.scheme, callWeights, exprPotential, exprPotentials,
      DispatchReserve.charge, not_callable, same]
  · rw [value_reads _ _ _ rfl, value_reads _ _ _ rfl]
    simp [recovered, target, component, abiDecodeHeads, RawExpr.isSliceView, RawStmt.exprs, most,
      raised, DispatchReserve.scheme, exprPotential, exprPotentials,
      DispatchReserve.charge, not_callable, zero, withCalls,
      show hoistWeights.unary = 0 ∧ hoistWeights.atom = 0 ∧ hoistWeights.tuple = 0 from
        ⟨rfl, rfl, rfl⟩]

/-- **The emitted write of the target ties all three components**, in the scope without functions, for
the working names, `LeadingCount.lead` and `refined C`, in every contract. Both passes keep the
statement, its decoder is undeclared and the arities agree. That a run reaches the write is not shown. -/
theorem assign_ties (C : Contract) (Γ : ECtx) (x : String) :
    let sc : ElabScope := { funs := [] }
    let r := rank DispatchReserve.Callable LeadingCount.lead (refined C)
    ∃ ls d ts, recovered = .tupleAssign ls (.call "abi.decode" [d, .tuple ts]) ∧
      Undeclared sc "abi.decode" ∧ ls.length = ts.length ∧
      recovered.mapExprsM (·.orderNamed sc.funs) = .ok recovered ∧
      recovered.mapExprsM (fnPure C Γ) = .ok recovered ∧
      ∃ t ∈ decodeAssigns C x ls d ts, r (.stmt t) sc = r (.stmt recovered) sc ∧
        ¬ WellFoundedRelation.rel (r (.stmt t) sc) (r (.stmt recovered) sc) := by
  refine ⟨[some target, none], .name "d", [.name "uint", .name "uint"], rfl, by decide, rfl, ?_, ?_,
    .assign target (component C x (.name "d") [.name "uint", .name "uint"] 0), ?_, ?_⟩
  · rfl
  · exact (recovered_kept C Γ).2
  · exact List.mem_append_right _ (List.mem_cons_self ..)
  · obtain ⟨F, G⟩ := recovered_ties C x
    have q : refined C (.stmt (.assign target (component C x (.name "d") [.name "uint", .name "uint"] 0)))
        { funs := [] } = refined C (.stmt recovered) { funs := [] } := by
      have one : callReserve C abiDecodeName 4 = unit C * 1 := reserve_eq rfl (by decide) _
      have two : callReserve C "ecrecover" 4 = unit C * 2 := reserve_eq rfl (by decide) _
      have decode : callReserve C "abi.decode" 2 = unit C * 2 := reserve_eq rfl (by decide) _
      have names : abiDecodeName ≠ "address" ∧ abiDecodeName ≠ bytesLitName ∧
        "abi.decode" ≠ bytesLitName := by decide
      simp [refined, selfCall?, stmtCost, nested, own, direct, charges, statementCallExprs,
        RawStmt.exprs, recovered, target, component, abiDecodeHeads, RawExpr.isSliceView,
        RankPotential.charge, root, names, decode, one, hoistCost, weight, weights, two,
        RawExpr.bytesLit?]
      omega
    exact ⟨Prod.ext (Prod.ext F G) q, fun h => absurd ((rel_iff_tail (Nat.le_of_eq F)
      (Nat.le_of_eq G)).mp h F G) (Nat.not_lt.mpr (Nat.le_of_eq q.symm))⟩

/-- So `TargetsBelow` does not hold there, although `DataBelow` does (`recovered_data`). -/
theorem not_targetsBelow (C : Contract) :
    ¬ TargetsBelow C (value (raised DispatchReserve.Callable 1 LeadingCount.lead .leading))
      (value (raised DispatchReserve.Callable 3 (fun _ => sliced hoistWeights.call) .payment)) { funs := [] } recovered := by
  intro all
  have low := all [] _ _ [target] _ _ (recovered_kept C []).1 (recovered_kept C []).2 rfl target
    (List.mem_cons_self ..) "x" 0
  obtain ⟨F, G⟩ := recovered_ties C "x"
  exact absurd (low F G) (Nat.not_lt.mpr (Nat.le_of_eq (recovered_own C).1))

end Raised

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.raised_tupleDecl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_tupleDecl

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.raised_tupleAssign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_tupleAssign

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.raised_tupleDeclSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_tupleDeclSlice

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.raised_tupleAssignSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_tupleAssignSlice

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.assign_ties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms assign_ties

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.raised_write_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_write_iff

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.charged_tupleDecl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms charged_tupleDecl

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.charged_tupleAssign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms charged_tupleAssign

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.not_targetsBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_targetsBelow

end Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode
