import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPaymentV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.ReservedOutputCharges
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailAlignedRoute
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailDispatchAssembly

/-!
# The call tail where a head costs what its call costs

`rank A B q` is `pair (pair (value A) (value B)) q`, where `A` and `B` are schemes of `DispatchReserve`
that may read the scope and `q` meets the bounds of the call tail, such as `FreshCallValue.refined C`
(`RefinedPotential.refined_tailBoundsV2`, by `transfer_hoist`). `request` proves the comparison of each
constructor of `TailLexLift.TailRequest` at it, if `A` and `B` satisfy `Meets` at the scope of the call
and `OpenDispatch` holds there. In each component (`component`):

| constructors | why the component does not rise |
|---|---|
| `conversion`, `argument`, `base` | hoisting asks for nothing dearer than its expression (`asks`) |
| `lateCopy`, `structCapture`, `dispatchCapture` | only operands are charged |
| `structWrite`, `push` | the same, with free unary operators and with `keeps` |
| `declaredResult`, `valueResult` | the head of `f` costs no more than its call; the first uses `keeps` |
| `redirect` | `declared_hoist`: `#callValue` costs at least each declared function |
| `dispatchTree` | the call of `f` costs at least each candidate, unless `f` is `Unpaid` |

`declaredResult` holds for any prepared arguments, so also at the `Aligned` request.

`Unpaid` has the names of `TryPushCodings.Written` and `#sliceV`. There the comparison of the chain of
tests, in the first two components, is the hypothesis `OpenDispatch`, and it is needed: given `Meets` in
every scope and the bounds for `q`, the bounds of the call tail, aligned or not, hold at the rank exactly
where it does (`bounds_iff`). It holds where the functions in scope cost no more than those names
(`open_calm`, `open_source`). **It can fail** (`dispatchTree_fails`): at `bool8()` or `#sliceV()`, for
one function `#callValue` in scope that the first scheme charges and a name that it does not. The
request meets the guards of `TailRequest`; that production makes it is not proved, and no source can
write `#callValue`. So the bounds fail for some contract at `leading K`, `payment K` (`not_aligned`,
through `bool8`), and `et3r-rank-closed-entry-residual` is to treat these dispatches.

`entryAt K r u` charges the names of `K sc` at least `r`, for a call and for a head alike. It satisfies
`Meets` if `Raises K` and `Low r u` hold and outputs are not charged more (`entry_meets`). `leading K`
takes `DecodeDeclaredSlice.leadV2` and reserve one, `payment K` the sliced payment and reserve three.
`LeadingCount.lead`, which differs at the three decoders only, is `Low` as well (`low_landed`).
`closed_iff` is `bounds_iff` at these two and `refined C`, for each relation within `Kept K C`; the
outputs of a measured knot are in `Kept K C` (`outputs`). `tailCount_iff` says in which scopes
`TailCodings.TailCount`, which the assembly files take and nothing here uses, holds at `leadV2`.

`Solidity.Goals.elabKernelTotal` is not proved here.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryTail
open Semantics ElabV2 ElabV3 ElabV3.StructLiterals ElabAgree HoistCallTailDecreases CallArm
open ElabAgree.CallDispatchConditional DispatchReserve
open ElabLoopMeasure (stmtCount)
open LoopCodings (most peak_le)
open LoopPayment (hoistWeights)
open OutputCodings (count Silent)
open RankPotential (Within)
open SlicePayment (sliced)
open StatementLexLift (Stays stays_nat_iff)
open TailAlignedRoute (AlignedTailBounds)
open TailCodings (Declared)
open TailDispatchAssembly (tree)
open TailLexLift (TailRequest pays_iff)
open TryPushCodings (Written)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {S A B : ElabScope → Scheme}
  {sc : ElabScope} {f : String} {args : List RawExpr} {i : Call}

/-! ## One component -/

/-- The names of function type whose dispatch may not be paid. -/
def Unpaid (f : String) : Prop := Written f ∨ f = sliceViewName

/-- **What the comparisons use of a scheme**, at the scope of the call. -/
structure Meets (C : Contract) (R : RawExpr → RawExpr → Prop) (S : ElabScope → Scheme)
    (sc : ElabScope) : Prop where
  light : Light (S sc)
  unary : (S sc).w.unary = 0
  /-- The marker of the bytes of a panic. -/
  literal : (S sc).w.call bytesLitName = 0
  /-- The head of a call costs no more than the call. -/
  enter : ∀ f, (S sc).head f ≤ (S sc).w.call f
  /-- `#callValue`, and each undeclared name but those of `Unpaid`, pays for every candidate. -/
  pays : ∀ f, f = callValueName ∨ sc.funs.all (·.1 != f) = true → ¬ Unpaid f →
    ∀ g, Declared sc g → (S sc).w.call g ≤ (S sc).w.call f
  /-- A hoisted value costs no more than its source. -/
  keeps : ∀ e a, R e a → exprPotential (S sc).w a ≤ exprPotential (S sc).w e
  /-- Hoisting an expression asks for nothing that costs more. -/
  asks : ∀ {a i}, Requests C R a i → value S i sc ≤ exprPotential (S sc).w a

/-- The request `i` of `f(args…)` is the chain of tests of a dispatch through a name of `Unpaid`,
under the guards of `TailRequest.dispatchTree`. -/
def OpenTree (C : Contract) (sc : ElabScope) (f : String) (args : List RawExpr) (i : Call) : Prop :=
  Unpaid f ∧ ∃ (h : RawExpr) (rest : List RawExpr) (tag : RawExpr) (dst : String)
    (ys : List String) (cands : List (String × Nat)), ValueCall C sc f args h rest ∧
    (tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t) ∧ ys.length = rest.length ∧
    cands.length ≤ C.funs.length ∧ (∀ c ∈ cands, Declared sc c.1) ∧ i = tree sc tag dst ys cands

theorem callValue_paid : ¬ Unpaid callValueName :=
  fun h => h.elim (callable_written _ · (.inl rfl)) (by decide)

private theorem callee_operand {h e : RawExpr} {rest : List RawExpr}
    (v : ValueCall C sc f args h rest) (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) :
    Operand args e := by
  rcases v.callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases he with rfl | he | he <;>
    simp_all [Operand]

section Component
variable (F : Meets C R S sc)
include F

private theorem operand_le {e : RawExpr} (h : Operand args e) :
    exprPotential (S sc).w e ≤ value S (.hoist (.call f args)) sc := by
  refine Nat.le_trans ?_ (Nat.le_add_left _ _)
  rcases h with h | ⟨z, rfl⟩
  · exact argument_le _ h
  · rw [exprPotential, F.light.atom]; exact Nat.zero_le _

private theorem result_le {args' : List RawExpr} {res w t c₀ rn sf} (prepared : Prepared R args args') :
    value S (.callRet f args' res w t c₀ rn sf) sc ≤ value S (.hoist (.call f args)) sc := by
  refine Nat.add_le_add (F.enter f) (potentials_le _ _ _ fun b hb => ?_)
  rcases prepared b hb with hb | ⟨a, ha, ⟨x, rfl⟩ | h⟩
  · exact argument_le _ hb
  · rw [exprPotential, F.light.atom]; exact Nat.zero_le _
  · exact Nat.le_trans (F.keeps _ _ h) (argument_le _ ha)

/-- **A chain of tests** costs no more than the call where each candidate costs no more. -/
theorem tree_le {h tag : RawExpr} {rest : List RawExpr} (dst : String) {ys : List String}
    {cands : List (String × Nat)} (v : ValueCall C sc f args h rest)
    (ht : tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t)
    (low : ∀ c ∈ cands, (S sc).w.call c.1 ≤ value S (.hoist (.call f args)) sc) :
    value S (tree sc tag dst ys cands) sc ≤ value S (.hoist (.call f args)) sc := by
  refine chain_le F.light (body := fun g => .assign (.name dst) (.call g (ys.map .name)))
    (operand_le F (callee_operand v ht)) cands
    (fun c hc => ⟨rfl, weight_le.mpr ⟨?_, Nat.zero_le _, nofun⟩⟩)
    (fail_le F.light (F.literal ▸ Nat.zero_le _) (by split <;> simp))
  have names : exprPotentials (S sc).w (ys.map .name) ≤ 0 := potentials_le _ _ _ fun e he => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp he; exact Nat.le_of_eq F.light.atom
  have := low c hc
  simp only [RawStmt.exprs, List.forall_mem_cons, exprPotential, F.light.atom]
  exact ⟨Nat.zero_le _, by omega, nofun⟩

/-- **No request of the call tail costs more than the call**, but for the chains of `OpenTree`. -/
theorem component (r : TailRequest C R sc f args i) (closed : ¬ OpenTree C sc f args i) :
    value S i sc ≤ value S (.hoist (.call f args)) sc := by
  have captured {f args s} (h : Capture (Operand args) s) :
      value S (.stmt s) sc ≤ value S (.hoist (.call f args)) sc :=
    Nat.le_trans (capture_le F.light h) (Nat.le_add_left _ _)
  have leaf {s : RawStmt} {n : Nat} (h : stmtCount s = 0 ∧ roots s = [] ∧ s.blocks = [])
      (all : ∀ e ∈ s.exprs, exprPotential (S sc).w e ≤ n) : value S (.stmt s) sc ≤ n :=
    Fits.value ⟨h.1, weight_le.mpr ⟨all, by rw [h.2.1]; exact Nat.zero_le _, by rw [h.2.2]; nofun⟩⟩
  have base {b : RawExpr} : exprPotential (S sc).w b ≤
      value S (.hoist (.call callValueName [.field b "push"])) sc :=
    Nat.le_trans (part_potential_le _ (.field b "push") b (.head _)) (operand_le F (.inl (.head _)))
  cases r with
  | conversion _ _ r => exact Nat.le_trans (F.asks r) (operand_le F (.inl (.head _)))
  | argument _ _ ha r => exact Nat.le_trans (F.asks r) (operand_le F (.inl ha))
  | lateCopy T y x => exact captured ⟨_, T, y, .inr ⟨x, rfl⟩, .inr (.inl rfl)⟩
  | declaredResult _ _ _ prepared => exact result_le F prepared
  | valueResult => exact result_le F fun _ hb => .inl hb
  | structCapture y _ _ _ hm =>
    have own := (List.of_mem_zip hm).2
    unfold StructLiterals.capture
    split
    · exact captured ⟨_, _, y, .inl own, .inl rfl⟩
    · exact captured ⟨_, _, y, .inl own, .inr (.inl rfl)⟩
  | structWrite _ order hs =>
    simp only [writes, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨m, a⟩, hm, rfl⟩
    · exact leaf ⟨rfl, rfl, rfl⟩ nofun
    have own : Operand args a := by
      have ha := (List.of_mem_zip hm).2
      rcases order with ⟨_, rfl⟩ | ⟨_, ys, rfl⟩
      · exact .inl ha
      · obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha; exact .inr ⟨y, rfl⟩
    refine leaf ⟨rfl, rfl, rfl⟩ (List.forall_mem_cons.mpr
      ⟨?_, List.forall_mem_singleton.mpr (operand_le F own)⟩)
    simp [exprPotential, F.light.atom, F.unary]
  | base _ r => exact Nat.le_trans (F.asks r) base
  | push T x _ out =>
    exact leaf ⟨rfl, rfl, rfl⟩ (List.forall_mem_singleton.mpr (Nat.le_trans (F.keeps _ _ out) base))
  | redirect _ known => exact declared_hoist (F.pays _ (.inl rfl) callValue_paid _ known)
  | dispatchCapture v he hs =>
    have held := callee_operand v he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact captured ⟨_, _, _, held, .inl rfl⟩
    · exact captured ⟨_, _, _, held, .inr (.inl rfl)⟩
    · exact captured ⟨_, _, _, held, .inr (.inr rfl)⟩
    exact leaf ⟨rfl, rfl, rfl⟩ nofun
  | dispatchTree dst v ht length size known =>
    refine tree_le F dst v ht fun c hc => Nat.le_trans (F.pays _ (v.callee.imp And.left And.left)
      (fun u => closed ⟨u, _, _, _, dst, _, _, v, ht, length, size, known, rfl⟩) _ (known c hc))
      (Nat.le_add_right _ _)

end Component

/-! ## The rank -/

/-- **The nested rank**: the values of two schemes, then a last component. -/
noncomputable abbrev rank {β : Type} (A B : ElabScope → Scheme) (q : Call → ElabScope → β) :
    Call → ElabScope → (Nat × Nat) × β := TailLexLift.pair (TailLexLift.pair (value A) (value B)) q

/-- **The comparison that is left**, as one hypothesis: at a dispatch through a name of `Unpaid`, the
two values of the chain of tests are lexicographically at most those of the call. -/
def OpenDispatch (C : Contract) (A B : ElabScope → Scheme) (sc : ElabScope) : Prop :=
  ∀ f args i, OpenTree C sc f args i → Stays (TailLexLift.pair (value A) (value B)) i sc
    (TailLexLift.pair (value A) (value B) (.hoist (.call f args)) sc)

private theorem stays_of_le {j : Call} (a : value A i sc ≤ value A j sc)
    (b : value B i sc ≤ value B j sc) : Stays (TailLexLift.pair (value A) (value B)) i sc
      (TailLexLift.pair (value A) (value B) j sc) := by
  rcases Nat.lt_or_eq_of_le a with a | a
  · exact .inl (Prod.Lex.left _ _ a)
  rcases Nat.lt_or_eq_of_le b with b | b
  · exact .inl (Prod.lex_def.mpr (.inr ⟨a, b⟩))
  · exact .inr (Prod.ext a b)

section Rank
variable {β : Type} [WellFoundedRelation β] {q : Call → ElabScope → β}

/-- **The twelve comparisons of the call tail**, one for each constructor of `TailRequest`. -/
theorem request (FA : Meets C R A sc) (FB : Meets C R B sc) (last : CallTailBoundsV2 C R q)
    (left : OpenDispatch C A B sc) (r : TailRequest C R sc f args i) :
    Lowers (rank A B q) sc f args i := by
  have drop := TailLexLift.boundsV2_iff_requests.mp last _ _ _ _ r
  have stays : Stays (TailLexLift.pair (value A) (value B)) i sc
      (TailLexLift.pair (value A) (value B) (.hoist (.call f args)) sc) := by
    by_cases o : OpenTree C sc f args i
    · exact left _ _ _ o
    · exact stays_of_le (component FA r o) (component FB r o)
  exact pays_iff.mp (stays.imp_right (⟨·, drop⟩))

/-- **The bounds of the call tail hold at the rank exactly where the comparison that is left does**,
for arguments prepared position by position as for any others. -/
theorem bounds_iff (FA : ∀ sc, Meets C R A sc) (FB : ∀ sc, Meets C R B sc)
    (last : CallTailBoundsV2 C R q) :
    (CallTailBoundsV2 C R (rank A B q) ↔ ∀ sc, OpenDispatch C A B sc) ∧
    (AlignedTailBounds C R (rank A B q) ↔ ∀ sc, OpenDispatch C A B sc) := by
  have all (left : ∀ sc, OpenDispatch C A B sc) : CallTailBoundsV2 C R (rank A B q) :=
    TailLexLift.boundsV2_iff_requests.mpr fun sc _ _ _ => request (FA sc) (FB sc) last (left sc)
  have back (b : AlignedTailBounds C R (rank A B q)) (sc) : OpenDispatch C A B sc := by
    rintro f args _ ⟨_, _, _, _, dst, _, _, v, ht, length, size, known, rfl⟩
    exact (pays_iff.mpr (b _ _ _ _ (.dispatchTree dst v ht length size known) trivial)).imp_right
      And.left
  exact ⟨⟨fun b => back (.of_boundsV2 b), all⟩, back, fun left => .of_boundsV2 (all left)⟩

end Rank

/-- **The comparison that is left holds** in a scope whose functions cost no more than the call of
each name of `Unpaid`, so where they are free. -/
theorem open_calm (FA : Meets C R A sc) (FB : Meets C R B sc) (calm : ∀ f g, Unpaid f → Declared sc g →
      (A sc).w.call g ≤ (A sc).w.call f ∧ (B sc).w.call g ≤ (B sc).w.call f) :
    OpenDispatch C A B sc := by
  rintro f args _ ⟨u, _, _, _, dst, _, _, v, ht, _, _, known, rfl⟩
  exact stays_of_le
    (tree_le FA dst v ht fun c hc => Nat.le_trans (calm f _ u (known c hc)).1 (Nat.le_add_right _ _))
    (tree_le FB dst v ht fun c hc => Nat.le_trans (calm f _ u (known c hc)).2 (Nat.le_add_right _ _))

/-! ## The scheme with equal heads and calls -/

variable {K : ElabScope → String → Prop} {r : Nat} {u v : ElabScope → String → Nat} {p : Part}

/-- **The scheme**: a name of `K sc` costs at least `r`, any other what `u sc` says, for a call and for
a head alike. -/
noncomputable def entryAt (K : ElabScope → String → Prop) (r : Nat) (u : ElabScope → String → Nat)
    (p : Part) (sc : ElabScope) : Scheme :=
  scheme (charge (K sc) r (u sc)) (charge (K sc) r (u sc)) p

/-- What is asked of the raised names: `#callValue` and each undeclared name but those of `Unpaid`,
and none of `Written`. -/
structure Raises (K : ElabScope → String → Prop) : Prop where
  callValue : ∀ sc, K sc callValueName
  undeclared : ∀ sc f, sc.funs.all (·.1 != f) = true → ¬ Unpaid f → K sc f
  unwritten : ∀ sc f, Written f → ¬ K sc f

/-- Raising every name outside `Written` is one choice. -/
example : Raises fun _ f => ¬ Written f :=
  ⟨fun _ h => callValue_paid (.inl h), fun _ _ _ paid h => paid (.inl h), fun _ _ h no => no h⟩

/-- What is asked of the charge below the reserve. -/
structure Low (r : Nat) (u : ElabScope → String → Nat) : Prop where
  low : ∀ sc f, u sc f ≤ r
  free : ∀ sc f, Written f → u sc f = 0

/-- The landed leading charge. -/
theorem low_landed : Low 1 LeadingCount.lead :=
  ⟨fun _ f => (charges_low f).1, fun _ _ h => LeadingCount.lead_other (PassCodings.coding_unwritten h)⟩

/-- **The second leading charge**, in every scope. -/
theorem low_lead : Low 1 DecodeDeclaredSlice.leadV2 where
  low := DecodeDeclaredSlice.leadV2_le_one
  free sc f h := (DecodeDeclaredSlice.leadV2_other fun hf => PassCodings.coding_unwritten h ((by decide :
    ∀ g ∈ ["abi.decode", abiDecodeName, "#sliceDecode"], g ∈ CallCodings.coders) f hf)).trans
    (low_landed.free sc f h)

/-- The charge of the payment. -/
theorem low_payment : Low 3 fun _ => sliced hoistWeights.call where
  low sc f := (charges_low (sc := sc) f).2
  free _ f h := by
    by_cases e : f = bytesLitName
    · subst e; decide
    · exact PassPaymentCharges.sliced_free.free f h e

private theorem written_zero (H : Raises K) (L : Low r u) (h : Written f) :
    charge (K sc) r (u sc) f = 0 := (if_neg (H.unwritten sc f h)).trans (L.free sc f h)

/-- Hoisting an expression asks for no call statement. -/
private theorem requests_roots {a : RawExpr} {s : RawStmt} (q : Requests C R a (.stmt s)) :
    s.flatMapDeep roots = [] := by
  generalize e : Call.stmt s = i at q
  induction q with
  | call | named => cases e
  | operand _ _ ih => exact ih e
  | generated g =>
    cases e
    cases g with
    | power T r i _ _ hs | shortCircuit x _ _ hs | ternary T x _ hs =>
      simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots]
    | assign | opAssign => simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots]

/-- **The scheme meets what the comparisons use**, for outputs that it does not charge more. -/
theorem entry_meets (H : Raises K) (L : Low r u)
    (keeps : ∀ e a, R e a → exprPotential (entryAt K r u p sc).w a ≤
      exprPotential (entryAt K r u p sc).w e) : Meets C R (entryAt K r u p) sc where
  light := scheme_light ..
  unary := by cases p <;> rfl
  literal := by rw [entryAt, (scheme_call _).1]; exact written_zero H L (.fixed (by decide))
  enter f := by simp only [entryAt, scheme_call]; exact Nat.le_refl _
  pays f hf paid g _ := by
    have mem : K sc f := hf.elim (· ▸ H.callValue sc) (H.undeclared sc f · paid)
    have := (charge_le (K := K sc) (r := r) (u sc) g).2
    have := L.low sc g
    simp only [entryAt, scheme_call]
    rw [charge.eq_def _ _ _ f, if_pos mem]; omega
  keeps := keeps
  asks {a i} q := by
    have written (f) (h : Written f) : charge (K sc) r (u sc) f = 0 := written_zero H L h
    have plain : value (entryAt K r u p) i sc =
        value (fun _ => scheme (charge (K sc) r (u sc)) (fun _ => 0) p) i sc := by
      cases i with
      | hoist => cases p <;> rfl
      | callRet => exact (TailAlignedRoute.requests_no_result q).elim
      | stmt s =>
        simp only [value, Scheme.weight, requests_roots q, most]
        cases p <;> rfl
    rw [plain]
    cases p with
    | leading =>
      exact Nat.le_trans (Nat.le_of_eq (value_count (fun _ => charge (K sc) r (u sc)) i sc))
        (TryPushCodings.requests_le (TryPushCodings.count_conditions written) keeps q)
    | payment =>
      rw [value_payment]
      exact stays_nat_iff.mp (LoopPaymentCharges.requests_stays (sc := sc)
        (written _ (.fixed (by decide))) keeps q)

/-- The leading and the payment scheme at `K`, with the reserves one and three. -/
noncomputable abbrev leading (K : ElabScope → String → Prop) : ElabScope → Scheme :=
  entryAt K 1 DecodeDeclaredSlice.leadV2 .leading
noncomputable abbrev payment (K : ElabScope → String → Prop) : ElabScope → Scheme :=
  entryAt K 3 (fun _ => sliced hoistWeights.call) .payment

/-- A hoisted value has no more weight than its source, and costs no more at either scheme. -/
def Kept (K : ElabScope → String → Prop) (C : Contract) (e a : RawExpr) : Prop :=
  Within C e a ∧ ∀ sc, exprPotential (leading K sc).w a ≤ exprPotential (leading K sc).w e ∧
    exprPotential (payment K sc).w a ≤ exprPotential (payment K sc).w e

/-- **What the hoisting of a measured knot returns is kept.** -/
theorem outputs [FreshNames] {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : Call → ElabScope → α) (C : Contract)
    (H : Raises K) : HoistBuiltinDecreases.OutputsWithin (Kept K C) (knotWith μ C) := by
  have written {f} (h : Silent f) : Written f :=
    h.elim (.primitive <| .inr <| .inl ·) (·.elim (.fixed <| · ▸ by decide) (.primitive <| .inl ·))
  have paid (sc) := (ReservedOutputCharges.raised_charges (K sc) fun f h => H.unwritten sc f (written h)).2
  exact OutputRelation.outputsWithin_scoped μ C
    (fun sc => charge (K sc) 1 (DecodeDeclaredSlice.leadV2 sc))
    (fun sc => charge (K sc) 3 (sliced hoistWeights.call))
    (fun sc f h => written_zero H low_lead (written h)) (fun sc => (paid sc).1 sc)
    fun sc => (paid sc).2 sc

/-- **The call tail at the two schemes before `FreshCallValue.refined C`**: for kept outputs its bounds
hold exactly where the comparison that is left does. -/
theorem closed_iff (H : Raises K) (kept : ∀ e a, R e a → Kept K C e a) :
    (CallTailBoundsV2 C R (rank (leading K) (payment K) (FreshCallValue.refined C)) ↔
      ∀ sc, OpenDispatch C (leading K) (payment K) sc) ∧
    (AlignedTailBounds C R (rank (leading K) (payment K) (FreshCallValue.refined C)) ↔
      ∀ sc, OpenDispatch C (leading K) (payment K) sc) :=
  bounds_iff (fun sc => entry_meets H low_lead fun _ _ h => ((kept _ _ h).2 sc).1)
    (fun sc => entry_meets H low_payment fun _ _ h => ((kept _ _ h).2 sc).2)
    (TailLexLift.boundsV2_mono (fun _ _ h => (kept _ _ h).1) (RefinedPotential.refined_tailBoundsV2 C))

/-- **The comparison that is left holds at two such schemes** in a scope whose functions are neither
raised nor charged. -/
theorem open_source {r' : Nat} {p' : Part} (HA : Meets C R (entryAt K r u p) sc)
    (HB : Meets C R (entryAt K r' v p') sc)
    (calm : ∀ g, Declared sc g → ¬ K sc g ∧ u sc g = 0 ∧ v sc g = 0) :
    OpenDispatch C (entryAt K r u p) (entryAt K r' v p') sc :=
  open_calm HA HB fun f g _ hg => by
    obtain ⟨out, a, b⟩ := calm g hg
    simp only [entryAt, scheme_call, charge.eq_def _ _ _ g, if_neg out, a, b]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-! ## The comparison that is left can fail -/

/-- **`dispatchTree` fails** at `f()` for `f` one of `bool8` and `#sliceV`, with one function `#callValue`
in scope, where the first scheme charges `#callValue` but not `f`. The request meets every guard of
`TailRequest`, and no last component helps. -/
theorem dispatchTree_fails {β : Type} [WellFoundedRelation β] {q : Call → ElabScope → β}
    (hf : f ∈ ["bool8", sliceViewName]) (free : (A (LeadingCount.declares callValueName)).w.call f = 0)
    (pos : 0 < (A (LeadingCount.declares callValueName)).w.call callValueName) : ∃ (C : Contract) (sc : ElabScope) (i : Call),
      TailRequest C R sc f [] i ∧ OpenTree C sc f [] i ∧ ¬ Lowers (rank A B q) sc f [] i := by
  have shape : Unpaid f ∧ castTy? f = none ∧ Conversion.earlierBuiltin f = false := by
    have first {s : String} (hs : 0 < s.endPos.byteIdx) (ne : f.get 0 ≠ s.get 0) :=
      HoistConditional.prefix_first_ne_export f s hs ne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨.inl (.type .bool 8), ?_, ?_⟩
      · unfold castTy? narrowTy?
        rw [first (by decide) (by decide), first (by decide) (by decide)]; rfl
      · unfold Conversion.earlierBuiltin; rw [first (by decide) (by decide)]; decide
    · refine ⟨.inr rfl, ?_, by decide⟩
      unfold castTy? narrowTy?
      rw [first (by decide) (by decide), first (by decide) (by decide)]; rfl
  let sc := LeadingCount.declares callValueName
  let C : Contract := { vars := [], funs := sc.funs }
  have v : ValueCall C sc f [] (.name f) [] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    refine ⟨⟨⟨?_, ?_, by rw [shape.2.2, Bool.and_false]⟩, ?_, ?_⟩, .inr ⟨?_, rfl, rfl⟩, ?_⟩
    case refine_3 => simp only [Conversion.select, shape.2.2, shape.2.1]; rcases hf with rfl | rfl <;> decide
    case refine_6 => rintro _ ⟨⟩; rcases hf with rfl | rfl <;> decide
    all_goals rcases hf with rfl | rfl <;> first | rfl | decide
  have known : ∀ c ∈ [(callValueName, 1)], Declared sc c.1 := by decide
  refine ⟨C, sc, tree sc (.name f) "x" [] [(callValueName, 1)],
    .dispatchTree "x" (ys := []) v (.inl rfl) rfl (Nat.le_refl _) known,
    ⟨shape.1, _, _, _, "x", [], _, v, .inl rfl, rfl, Nat.le_refl _, known, rfl⟩, fun low => ?_⟩
  have high : (A sc).w.call callValueName + 0 ≤
      value A (tree sc (.name f) "x" [] [(callValueName, 1)]) sc :=
    Nat.le_trans (statement_call (f := callValueName) (as := []) (.tail _ (.head _)))
      (nested_le (t := .assign (.name "x") (.call callValueName [])) (.head _) (.head _) rfl)
  have none : value A (.hoist (.call f [])) sc = 0 := free
  have : 0 < (A sc).w.call callValueName := pos
  have tie : value A (tree sc (.name f) "x" [] [(callValueName, 1)]) sc ≤
      value A (.hoist (.call f [])) sc := by
    rcases pays_iff.mpr low with low | ⟨tie, _⟩
    · exact (pays_iff.mpr low).elim Nat.le_of_lt fun h => Nat.le_of_eq h.1
    · exact Nat.le_of_eq (congrArg Prod.fst tie)
  omega

/-- **So the bounds of the call tail fail at these two schemes for some contract**, whatever hoisting
returns and whatever the last component is. -/
theorem not_aligned {β : Type} [WellFoundedRelation β] (H : Raises K) (q : Call → ElabScope → β)
    (R : RawExpr → RawExpr → Prop) :
    ∃ C, ¬ AlignedTailBounds C R (rank (leading K) (payment K) q) := by
  have w : Written "bool8" := .type .bool 8
  obtain ⟨C, sc, i, request, ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩, high⟩ :=
    dispatchTree_fails (A := leading K) (B := payment K) (q := q) (R := R) (.head _)
      (written_zero H low_lead w)
      (by
        change 0 < charge (K _) 1 (DecodeDeclaredSlice.leadV2 _) callValueName
        rw [charge, if_pos (H.callValue _)]; omega)
  exact ⟨C, fun b => high (b _ _ _ _ request trivial)⟩

/-- **The premise `TailCount` of the assembly files at the second leading charge** holds exactly in a
scope that does not declare `#sliceDecode` without `abi.decode`. The comparisons above do not use it. -/
theorem tailCount_iff : TailCodings.TailCount (Declared sc)
      (TailCodings.count (DecodeDeclaredSlice.leadV2 sc)) ↔
    (Declared sc "#sliceDecode" → Declared sc "abi.decode") := by
  rw [TailCodings.count_tail_iff]
  have undeclared {f} : ¬ Declared sc f ↔ sc.funs.all (·.1 != f) = true := by
    rw [Bool.not_eq_true, List.any_eq_false, List.all_eq_true]; simp
  have coding_zero {f} (h : Declared sc f) : PassCodings.codingIn sc f = 0 := by
    rw [PassCodings.codingIn, CallCodings.coding,
      Bool.eq_false_iff.mpr fun all => undeclared.mpr all h, Bool.and_false]; rfl
  refine ⟨fun h slice => Classical.byContradiction fun free => ?_, fun h =>
    ⟨low_lead.free sc _ (.fixed (by decide)), fun d hd => ?_⟩⟩
  · have := h.2 _ slice
    rw [DecodeDeclaredSlice.leadV2, SliceCodings.settled, if_pos rfl, PassCodings.codingIn,
      CallCodings.coding, undeclared.mp free] at this
    exact absurd this (by decide)
  · by_cases e : d = "#sliceDecode"
    · subst e; exact coding_zero (h hd)
    · exact (if_neg e).trans (coding_zero hd)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTail.bounds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bounds_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTail.closed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms closed_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTail.not_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_aligned

end Solidity.ElabKnotLaws.RankClosed.EntryTail
