import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.DecoderReservedComparisons
import Solidity.Correctness.Elab.KnotStable.RankClosed.SelfCallHeads
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAbiDecodeTuples

/-!
# Tuple statements that decode, at the raised rank

The statements are `T a, … = abi.decode(d, (…))` and `l, … = abi.decode(d, (…))`. The rank is
`triple F G q`. The first part is for any `F` and `G` that read flat statements by weights (`Reads`).

* `emitted_iff`: at each emitted statement, `F` and `G` do not rise, so the rank drops there exactly
  if `q` drops where both tie (`Tail`). `Fits` assumes that the two passes before the arm do not raise
  the costliest expression (`Kept`).
* `tupleDecl` and `tupleAssign` give the field of the arm for any `q`, from `Fits` and `Tail`, where
  `abi.decode` is undeclared, the right side is no `#sliceDecode` call and it passes to
  `abi.decode(d, (…))` (`decode`); `decode_shape` proves the last for data and a list of types.
* `emitted_refined_iff` is the exact drop of `refined C` at an emitted statement, once the data and the
  component requests cost less than the statement's own charge (`own`): the target of a write has to
  cost less as well.

The results named `raised_…` take `F` and `G` that read flat statements as the raised count at a charge
`u` and the raised payment do (`RaisedReads`), and `q = refined C`. `reads_rank` gives the components of
`rank`, `reads_rankV2` those of `rankV2`, which also charge self calls. `raised_fits` proves `Fits` from
`Names`, on `K`, and `Charges`, on `K` and `u`. Unlike for `EntryStatementTupleDecode.Raises`, `K` need
not raise `abi.decode`.

* `raised_tupleDecl` compares the capture of the data and every declaration with the statement. It
  assumes `DataBelow`, on what `refined C` charges after the two passes, which may raise these costs.
  `DataBelow` is not proved in general; `dataBelow_of_kept` reduces it to a bound on the decoding.
* `raised_tupleAssign` does the same with the writes, and also assumes `TargetsBelow`: where the count
  and the payment tie, a target costs less than the statement. `raised_write_iff` is the exact
  comparison of one write.
* **Scopes that declare `#sliceDecode`** are not excluded. `LeadingCount.lead` leaves the decoder free
  there unless `K` raises it (`lead_charged_iff`), so `DataBelow` has to pay for the capture.
  `DeclaredSliceCharge` is a condition on `u` that charges it; `charged_tupleDecl` and
  `charged_tupleAssign` use it, for a `u` that is `LeadingCount.lead` in the other scopes.
  `DecodeDeclaredSlice.leadV2` meets it (`leadV2_declared`), `LeadingCount.lead` only if `K` raises
  `abi.decode` (`lead_not_declared`).

The emitted statements come from the two pure passes, not from an elaborated output, so no output
relation occurs. Only `flat_roots`, `value_reads` and `value_flatV2` look at `roots` and `selfRoots`.
`value_readsV2` is the transfer to `SelfCallHeads.valueV2`: that component meets the same `Reads`.

Not here: the `#sliceDecode` forms, scopes that declare `abi.decode`, and a statement where
`TargetsBelow` fails.
`Solidity.Goals.elabKernelTotal` is not proved here.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode
open Semantics ElabV2 ElabV3 ElabAgree RankPotential
open ElabAgree.StmtArmConditional (StmtSelectedDecreasesAt)
open ElabAgree.StmtDecreases (Below Under)
open DispatchReserve (Scheme value roots raised)
open LoopCodings (most most_le)
open StatementLexLift (rel_iff falls_nat_iff)
open StatementAbiDecodeTuples (decodeDecls decodeAssigns)
open SlicePayment (sliced)
open LoopPayment (hoistWeights)
open DecodeLexLift (Undeclared)
open TryPushCodings (Written)
open FreshCallValue (refined selfCall?)

/-! ## Reading a component at the statements of these arms -/

/-- The forms compared here: a declaration or assignment, or a tuple of them. -/
def flat : RawStmt → Bool
  | .decl .. | .declMemory .. | .assign .. | .tupleDecl .. | .tupleAssign .. => true
  | _ => false

/-- `F` charges a flat statement for its costliest expression, by the weights `w`. -/
def Reads (F : Call → ElabScope → Nat) (w : ElabScope → ExprWeights) : Prop :=
  ∀ s sc, flat s = true → F (.stmt s) sc = most (exprPotential (w sc)) s.exprs

/-- A flat statement makes no call of its own. -/
private theorem flat_roots {s : RawStmt} (h : flat s = true) : s.flatMapDeep roots = [] := by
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
statements that production emits. `tail` asks for it at every context of the second pass and at every
name `x` of the holder, as `StatementAbiDecodeTuples.tupleDecl` does. -/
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

/-- Where the data is held, a component request costs at most one `unit` and its types. -/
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
  simp only [refined, ht, hs, stmtCost, none _ flatT, none _ flatS, Nat.max_zero,
    Nat.mul_lt_mul_left (by decide : 0 < 4), Nat.add_lt_add_iff_left]

/-- An assignment's target costs less than `n`. Nothing is asked of a declaration. -/
def TargetBelow (C : Contract) (sc : ElabScope) (n : Nat) (t : RawStmt) : Prop :=
  ∀ l e, t = .assign l e → RankPotential.charge C sc true l < n

/-- **`refined C` at an emitted statement**: once the data and the component requests cost less than
the own charge of `s`, it drops exactly when an assignment's target costs less as well. -/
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
      have different : abiDecodeName ≠ callValueName := by decide
      rw [eq]
      cases l <;> first | rfl | exact if_neg different
    | _ => rfl
  rw [refined_iff none hs h.isFlat flatS]
  cases h with
  | capture view =>
    refine iff_of_true ?_ fun _ _ eq => nomatch eq
    change max (hoistCost C d) 0 < own C sc s
    rw [Nat.max_zero]
    exact data view rfl
  | decl T y i | memory T y i =>
    refine iff_of_true ?_ fun _ _ eq => nomatch eq
    change max (hoistCost C (component C x d ts i)) 0 < own C sc s
    rw [Nat.max_zero]
    exact request i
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

/-! ## The raised rank -/

section Raised

/-- `F` and `G` read flat statements by the weights of the raised count at the charge `u` and of the
raised payment. The results below use nothing else of the two components. -/
structure RaisedReads (K : String → Prop) (u : ElabScope → String → Nat)
    (F G : Call → ElabScope → Nat) : Prop where
  lead : Reads F fun sc => (raised K 1 u .leading sc).w
  payment : Reads G fun sc => (raised K 3 (fun _ => sliced hoistWeights.call) .payment sc).w

/-- The raised count at the charge `u` and the raised payment, both read by `val`, before `q`. -/
noncomputable abbrev rankBy (val : (ElabScope → Scheme) → Call → ElabScope → Nat) (K : String → Prop)
    (u : ElabScope → String → Nat) (q : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  triple (val (raised K 1 u .leading)) (val (raised K 3 (fun _ => sliced hoistWeights.call) .payment)) q

/-- **The common rank.** -/
noncomputable abbrev rank := rankBy value

/-- **The common rank that also charges self calls.** `DecodeDeclaredSlice.rankV2` is another rank: it
has the second leading charge, `leadV2`. -/
noncomputable abbrev rankV2 := rankBy SelfCallHeads.valueV2

/-- What `raised_fits` uses of the raised names. That `#callValue` is among them is not used. -/
structure Names (K : String → Prop) : Prop where
  written : ∀ f, Written f → ¬ K f
  component : K abiDecodeName → K "abi.decode"

private theorem not_callable (f : String) (h : f ∈ [abiDecodeName, "abi.decode"]) :
    ¬ DispatchReserve.Callable f := by
  have : f ≠ callValueName ∧ (f.get 0 = '#' ∨ byteBuiltin f = true) := by revert f; decide
  rintro (eq | ⟨hash, plain, _⟩) <;> simp_all

/-- The working instance, which does not raise `#abiDecode`. -/
theorem callable_names : Names DispatchReserve.Callable :=
  ⟨DispatchReserve.callable_written, fun h => absurd h (not_callable _ (by simp))⟩

/-- **The conditions of `raised_fits` on the leading charge `c` of a scope.** -/
structure Charges (K : String → Prop) (c : String → Nat) : Prop where
  free : ∀ f, Written f → c f = 0
  component : DispatchReserve.charge K 1 c abiDecodeName ≤ DispatchReserve.charge K 1 c "abi.decode"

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
    (component : c abiDecodeName ≤ c "abi.decode") : Charges K c := by
  have := N.component
  refine ⟨free, ?_⟩
  simp only [DispatchReserve.charge]
  split <;> split <;> first | omega | (exfalso; simp_all)

/-- **`LeadingCount.lead` meets them in every scope that does not declare `abi.decode`**, also where
`#sliceDecode` is declared. -/
theorem lead_charges (N : Names K) (free : Undeclared sc "abi.decode") :
    Charges K (LeadingCount.lead sc) :=
  charges_of N (fun _ h => LeadingCount.lead_other (PassCodings.coding_unwritten h))
    (DecoderReservedComparisons.request_noRise (l := fun _ _ => 0) (C := default) free
      (.internal (.name "b") (.name "uint") rfl))

/-- **The decoder is charged** exactly if it is raised, or if `sc` declares neither it nor
`#sliceDecode`. So where `#sliceDecode` is declared, it is free unless `K` raises it. -/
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
(`lead_not_declared`). -/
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
    (one ▸ DecodeDeclaredSlice.leadV2_le_one sc _), ?_⟩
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

/-- **The costs that `refined C` compares**, at the statement after both passes: each component request
costs less than `s`, and so does captured data, unless the decoder is charged. -/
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

/-- Enough for `DataBelow` where the decoder is charged (`dataBelow_of_charged`): a bound on the types if
the data is captured, and on the whole decoding if it is a slice view. -/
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
theorem raised_tail (reads : RaisedReads K u F G) (N : Names K) (H : Charges K (u sc))
    (hs : flat s = true) (self : selfCall? s = none)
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

/-- **A tuple declaration `(T a, …) = abi.decode(d, (…))` at the raised rank**, under `DataBelow`, where
the scope does not declare `abi.decode`. -/
theorem raised_tupleDecl (reads : RaisedReads K u F G) (N : Names K) (H : Charges K (u sc))
    (free : Undeclared sc "abi.decode")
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

/-- **A tuple assignment `(l, …) = abi.decode(d, (…))` at the raised rank**, under `DataBelow` and
`TargetsBelow`, in the same scopes. -/
theorem raised_tupleAssign (reads : RaisedReads K u F G) (N : Names K) (H : Charges K (u sc))
    (free : Undeclared sc "abi.decode")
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
theorem raised_write_iff (reads : RaisedReads K u F G) (N : Names K) (H : Charges K (u sc))
    (hs : flat s = true) (self : selfCall? s = none) (data : DataBelow C K u sc s)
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
variable (reads : RaisedReads K u F G) (N : Names K)
  (same : ∀ sc, Undeclared sc "#sliceDecode" → u sc = LeadingCount.lead sc)
  (declared : DeclaredSliceCharge K u) (free : Undeclared sc "abi.decode")
include reads N same declared free

/-- The declaration under `TypesBelow`, where the scope does not declare `abi.decode`, whether or not it
declares `#sliceDecode`. -/
theorem charged_tupleDecl (vs : List (Option (RawTy × String))) (d₀ : RawExpr) (ts₀ : List RawExpr)
    (types : TypesBelow C sc (.tupleDecl vs (.call "abi.decode" [d₀, .tuple ts₀])))
    (st : ECtx × Nat) (memo : CallMemo) :
    StmtSelectedDecreasesAt C (triple F G (refined C))
      (.tupleDecl vs (.call "abi.decode" [d₀, .tuple ts₀])) sc st memo :=
  have ⟨H, pos⟩ := charges_everywhere N same declared free
  raised_tupleDecl reads N H free vs d₀ ts₀ (dataBelow_of_charged pos types) st memo

/-- The assignment at the same scopes, under `TypesBelow` and `TargetsBelow`. -/
theorem charged_tupleAssign (ls : List (Option RawExpr)) (d₀ : RawExpr) (ts₀ : List RawExpr)
    (types : TypesBelow C sc (.tupleAssign ls (.call "abi.decode" [d₀, .tuple ts₀])))
    (targets : TargetsBelow C F G sc (.tupleAssign ls (.call "abi.decode" [d₀, .tuple ts₀])))
    (st : ECtx × Nat) (memo : CallMemo) :
    StmtSelectedDecreasesAt C (triple F G (refined C))
      (.tupleAssign ls (.call "abi.decode" [d₀, .tuple ts₀])) sc st memo :=
  have ⟨H, pos⟩ := charges_everywhere N same declared free
  raised_tupleAssign reads N H free ls d₀ ts₀ (dataBelow_of_charged pos types) targets st memo

end Everywhere

/-- An instance of `charged_tupleDecl` at `rankV2`, the working names and `DecodeDeclaredSlice.leadV2`,
under `TypesBelow`. -/
theorem leadV2_tupleDecl (free : Undeclared sc "abi.decode") (vs : List (Option (RawTy × String)))
    (d₀ : RawExpr) (ts₀ : List RawExpr)
    (types : TypesBelow C sc (.tupleDecl vs (.call "abi.decode" [d₀, .tuple ts₀]))) (st : ECtx × Nat)
    (memo : CallMemo) :
    StmtSelectedDecreasesAt C (rankV2 DispatchReserve.Callable DecodeDeclaredSlice.leadV2 (refined C))
      (.tupleDecl vs (.call "abi.decode" [d₀, .tuple ts₀])) sc st memo :=
  charged_tupleDecl reads_rankV2 callable_names
    (fun _ h => DecodeDeclaredSlice.leadV2_outside fun d => by
      obtain ⟨g, mem, eq⟩ := List.any_eq_true.mp d
      exact absurd (List.all_eq_true.mp h g mem) (by simp [eq_of_beq eq]))
    (leadV2_declared callable_names) free vs d₀ ts₀ types st memo

/-- The declaration at the working names and `LeadingCount.lead`, under `DataBelow`. -/
theorem lead_tupleDecl (free : Undeclared sc "abi.decode") (vs : List (Option (RawTy × String)))
    (d₀ : RawExpr) (ts₀ : List RawExpr) (data : DataBelow C DispatchReserve.Callable LeadingCount.lead sc
      (.tupleDecl vs (.call "abi.decode" [d₀, .tuple ts₀]))) (st : ECtx × Nat) (memo : CallMemo) :
    StmtSelectedDecreasesAt C (rank DispatchReserve.Callable LeadingCount.lead (refined C))
      (.tupleDecl vs (.call "abi.decode" [d₀, .tuple ts₀])) sc st memo :=
  raised_tupleDecl reads_rank callable_names (lead_charges callable_names free) free vs d₀ ts₀ data st memo

/-- The assignment at the same instance, under `DataBelow` and `TargetsBelow`. -/
theorem lead_tupleAssign (free : Undeclared sc "abi.decode") (ls : List (Option RawExpr))
    (d₀ : RawExpr) (ts₀ : List RawExpr) (data : DataBelow C DispatchReserve.Callable LeadingCount.lead sc
      (.tupleAssign ls (.call "abi.decode" [d₀, .tuple ts₀])))
    (targets : TargetsBelow C (value (raised DispatchReserve.Callable 1 LeadingCount.lead .leading))
      (value (raised DispatchReserve.Callable 3 (fun _ => sliced hoistWeights.call) .payment)) sc
      (.tupleAssign ls (.call "abi.decode" [d₀, .tuple ts₀]))) (st : ECtx × Nat) (memo : CallMemo) :
    StmtSelectedDecreasesAt C (rank DispatchReserve.Callable LeadingCount.lead (refined C))
      (.tupleAssign ls (.call "abi.decode" [d₀, .tuple ts₀])) sc st memo :=
  raised_tupleAssign reads_rank callable_names (lead_charges callable_names free) free ls d₀ ts₀ data targets st memo

end Raised

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.emitted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms emitted_iff

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.tupleDecl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tupleDecl

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.tupleAssign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tupleAssign

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.emitted_refined_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms emitted_refined_iff

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.value_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms value_reads

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.value_readsV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms value_readsV2

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.decode_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decode_shape

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.raised_tupleDecl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_tupleDecl

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.raised_tupleAssign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_tupleAssign

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.raised_write_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_write_iff

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.charged_tupleDecl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms charged_tupleDecl

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.charged_tupleAssign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms charged_tupleAssign

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.lead_tupleDecl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lead_tupleDecl

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.lead_tupleAssign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lead_tupleAssign

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.leadV2_tupleDecl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms leadV2_tupleDecl

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.lead_charged_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lead_charged_iff

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.lead_not_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lead_not_declared

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode.dataBelow_of_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dataBelow_of_kept

end Solidity.ElabKnotLaws.RankClosed.RaisedStatementTupleDecode
