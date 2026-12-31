import Solidity.Correctness.Elab.KnotStable.RankClosed.BuiltinDecodeClosed
import Solidity.Correctness.Elab.KnotStable.RankClosed.DecoderReservedComparisons
import Solidity.Correctness.Elab.KnotStable.RankClosed.EncodingRoute
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRawPrelude
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntrySchemeLaws
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryScoped
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTail
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutsideClosed
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailPreparationReserve

/-!
# The opened-slice component at the other hoist routes

`EntryRawPrelude.depth` counts the opened slices ahead of a rank. For each request whose parent is a
hoist or a call-return request, outside the slice route, this file says whether it rises.

**The charge** is `paid`: `nesting`, with a reserve of one at `Held`, for calls and heads alike. `Held` has
the names of `RaisedEntry.Raised` but for the six of `sliceFree`. The charge depends on the scope, so an
ordinary function that is declared stays free. It meets `Opens`, `SliceCodings.Charges` and
`TryPushCodings.Conditions` in every scope (`conditions`). Without the reserve, a dispatch through any
name but `#slice` and `#sliceRaw` rises at those two functions (`nesting_rises`).

| Route | `level`, the component at `paid` | Theorem |
|---|---|---|
| scoped member and early requests | level | `member`, `early` |
| inputs and statements of an undeclared encoder | drops | `encoding` |
| decode | level | `decode` |
| call tail, but for the trees of `OpenTree` | level | `tail` |
| call tail, a tree of `OpenTree` | open; rises where the arguments are free | `tail_iff` |
| Outside at `#callValue`, and the declared call-value route | level | `outside_callValue`, `callValue` |
| Outside at a name not in `Bare`, or in a scope that is `Calm` | level | `outside` |
| Outside at a name in `Bare`, in another scope | open; can rise | `outside_fails` |
| outputs of a measured knot | level | `outputs` |

Here "level" is "does not rise". `member`, `early`, `decode` and `tail` ask that `R` does not raise the
count (`Keeps`), which `outputs` gives for the outputs of a measured knot; `encoding` asks it too.

**What is open cannot be repaired by another charge.** `Opens` and `SliceCodings.Charges` force the names
of `sliceFree` to be free (`slice_free`), and `TryPushCodings.Conditions` those of `Written`, as `bool8`.
Yet a local of function type can have such a name and dispatch to a function named `#slice` or
`#sliceRaw`, which `Opens` charges. So the component rises at `f()` in the call tail of `world g`, for all
charges and heads, and no rank behind it meets `CallTailBoundsV2` (`tail_fails`); a result that is a value
has the same obstruction in the Outside agreement (`outside_fails`). The `#guard` runs production at
these names: it asks for the tests of the tree, for the `.callRet`, and there for the call of `g`.
`tail_fails` and `outside_fails` take one name of `Written`, `bool8`; the others are not treated.

`Solidity.Goals.elabKernelTotal` is not proved here.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryDepthHoist
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistBuiltinDecreases ElabAgree.HoistConditional
  ElabAgree.CallDispatchConditional ElabAgree.HoistCallTailDecreases CallArm
open DispatchReserve
open EntryRawPrelude (Opens ahead ahead_iff depth nesting nesting_opens nesting_routes)
open RankPotential.LexLift (CallValueNoRise)
open OutputCodings (Silent callWeights count)
open RaisedEntry (Raised Undeclared raised_undeclared raised_written)
open TailCodings (Declared)
open TailDispatchAssembly (tree)
open TailLexLift (TailRequest)
open TryPushCodings (Written)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope} {f g : String}
  {args : List RawExpr} {i : Call} {e a : RawExpr} {s : RawStmt} {d h : ElabScope → String → Nat}

/-! ## The charge -/

/-- The names that the conditions of the slice route leave free (`slice_free`). -/
def sliceFree : List String :=
  [sliceRefusedName, "#sliceCopy", "#sliceAt", "#sliceLength", "#sliceIndex", sliceViewName]

/-- **`Opens` and `SliceCodings.Charges` force these names to be free**, at every charge. -/
theorem slice_free {d : String → Nat} (o : Opens d) (c : SliceCodings.Charges d) :
    ∀ f ∈ sliceFree, d f = 0 := by
  obtain ⟨⟨refused, _, element, _, decode⟩, ⟨copy, length⟩, _⟩ := o
  obtain ⟨index, view⟩ := c
  simp only [sliceFree, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨refused, copy, element, length, by omega, by omega⟩

/-- The names whose call stays free: those that the passes write and those of `sliceFree`. -/
def Bare (f : String) : Prop := Written f ∨ f ∈ sliceFree

/-- The names with a reserve: those of `RaisedEntry.Raised` outside `sliceFree`. -/
def Held (sc : ElabScope) (f : String) : Prop := Raised sc f ∧ f ∉ sliceFree

/-- **The charge**: `nesting`, with a reserve of one at `Held sc`. -/
noncomputable def paid (sc : ElabScope) : String → Nat := charge (Held sc) 1 nesting

/-- **The component** at this charge, for a call and for a head alike. -/
noncomputable abbrev level : Call → ElabScope → Nat := depth paid paid

/-- The scheme of `level`. -/
private noncomputable abbrev S (sc : ElabScope) : Scheme := scheme (paid sc) (paid sc) .leading

theorem paid_low (sc : ElabScope) (f : String) : paid sc f ≤ 1 :=
  Nat.le_trans (charge_le _ f).2 (Nat.max_le.mpr ⟨nesting_routes.2.2.2 f, Nat.le_refl _⟩)

theorem paid_bare (h : Bare f) : paid sc f = 0 := by
  have free : nesting f = 0 := h.elim (nesting_routes.2.1 f) ((by decide : ∀ f ∈ sliceFree, nesting f = 0) f)
  exact (if_neg fun k => h.elim (raised_written · k.1) k.2).trans free

private theorem paid_held (h : Held sc f) : paid sc f = 1 :=
  Nat.le_antisymm (paid_low ..) (by rw [paid, charge, if_pos h]; exact Nat.le_max_right _ _)

private theorem held_callValue : Held sc callValueName := ⟨.inl rfl, by decide⟩

/-- **Every name that can dispatch is charged**, but for those of `Bare`. -/
theorem paid_dispatch (h : f = callValueName ∨ Undeclared sc f) (out : ¬ Bare f) : paid sc f = 1 :=
  paid_held <| h.elim (· ▸ held_callValue) fun free =>
    ⟨(raised_undeclared free).resolve_right fun k => out (k.imp_right fun e => by rw [e]; decide), out ∘ .inr⟩

private theorem unwritten_coders : ¬ Bare "abi.decode" ∧ ¬ Bare "#sliceDecode" :=
  ⟨not_or.mpr ⟨RaisedEntry.unwritten rfl (by decide), by decide⟩,
    not_or.mpr ⟨RaisedEntry.unwritten rfl (by decide), by decide⟩⟩

/-- **The conditions of the slice route and of the passes** hold at the charge, in every scope. -/
theorem conditions (sc : ElabScope) : Opens (paid sc) ∧ SliceCodings.Charges (paid sc) ∧
    TryPushCodings.Conditions (count (paid sc)) ∧ ∀ f, Silent f → paid sc f = 0 := by
  have free {f} (h : f ∈ sliceFree) : paid sc f = 0 := paid_bare (.inr h)
  have one {f} (h : nesting f = 1) : paid sc f = 1 :=
    Nat.le_antisymm (paid_low ..) (h ▸ (charge_le _ f).1)
  have tied : paid sc "abi.decode" = paid sc "#sliceDecode" := by
    have : Held sc "abi.decode" ↔ Held sc "#sliceDecode" := by
      have := unwritten_coders
      simp only [Bare, not_or] at this
      simp [Held, Raised, RaisedEntry.partners, this, show "abi.decode" ≠ callValueName by decide,
        show "#sliceDecode" ≠ callValueName by decide, show "abi.decode" ≠ sliceViewName by decide,
        show "#sliceDecode" ≠ sliceViewName by decide, or_comm]
    unfold paid charge
    rw [show nesting "abi.decode" = nesting "#sliceDecode" by decide]
    by_cases h : Held sc "#sliceDecode"
    · rw [if_pos (this.mpr h), if_pos h]
    · rw [if_neg (mt this.mp h), if_neg h]
  refine ⟨⟨⟨free (by decide), ?_, free (by decide), ?_, Nat.le_of_eq tied.symm⟩,
    ⟨free (by decide), free (by decide)⟩, ?_⟩, ⟨?_, ?_⟩,
    TryPushCodings.count_conditions fun _ h => paid_bare (.inl h), fun f h =>
      paid_bare (.inl (EntrySchemeLaws.silent_written h))⟩
  · rw [free (by decide), one (f := "#sliceRaw") (by decide), one (f := "#slice") (by decide)]
    exact Nat.le_refl _
  · rw [free (by decide), one (f := "#sliceRaw") (by decide), one (f := "#slice") (by decide)]
    exact Nat.le_refl _
  · rw [one (f := "#sliceRaw") (by decide)]; exact Nat.one_pos
  · rw [free (by decide)]; exact Nat.zero_le _
  · rw [free (f := sliceViewName) (by decide), tied]; exact Nat.le_refl _

/-- What the routes ask of the output relation. -/
abbrev Keeps (R : RawExpr → RawExpr → Prop) : Prop :=
  ∀ sc e a, R e a → count (paid sc) a ≤ count (paid sc) e

/-- **The output relation**: hoisting at a measured knot raises the count in no scope. -/
theorem outputs [FreshNames] {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : Call → ElabScope → α) (C : Contract) :
    OutputsWithin (fun e a => (∀ sc, count (paid sc) a ≤ count (paid sc) e) ∧
      RankPotential.Within C e a) (knotWith μ C) :=
  SliceCodings.outputsWithin_count μ C fun sc => (conditions sc).2.2.2

/-! ## The scoped member and early requests -/

private theorem names : EntryScoped.Names Held where
  written _ _ h w := raised_written w h.1
  recover sc free h := ⟨EntryScoped.raised_names.recover sc free h.1, by decide⟩
  slot sc free h := ⟨EntryScoped.raised_names.slot sc free h.1, by decide⟩

private theorem meets (sc : ElabScope) : EntryScoped.Meets (S sc) sc :=
  names.meets (u := fun _ => nesting) nesting_routes.2.1
    (fun _ => (by decide : nesting _ ≤ nesting _)) (fun _ => (by decide : nesting _ ≤ nesting _))

/-- **`MemberScoped` carries over** to the repaired rank, for every rank `p`. -/
theorem member {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α} (keep : Keeps R)
    (b : ScopedEntryRoute.MemberScoped C R p) : ScopedEntryRoute.MemberScoped C R (ahead level p) where
  request sc e a h := (ahead_iff (b.request sc e a h)).mpr
    (EntryScoped.member_le (S := S) (meets sc).light (meets sc).recover h)
  statement sc e s h := (ahead_iff (b.statement sc e s h)).mpr
    (EntryScoped.statement_le (S := S) (meets sc) (keep sc) (.inl h))

/-- **`EarlyScoped` carries over**, likewise. -/
theorem early {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α} (keep : Keeps R)
    (b : ScopedEntryRoute.EarlyScoped R p) : ScopedEntryRoute.EarlyScoped R (ahead level p) where
  request sc e a h := (ahead_iff (b.request sc e a h)).mpr
    (EntryScoped.early_le (S := S) (meets sc) h.1 h.2)
  statement sc e s h := (ahead_iff (b.statement sc e s h)).mpr
    (EntryScoped.statement_le (S := S) (meets sc) (keep sc) (.inr h.2))

/-! ## The encoders and the decoder -/

open ElabAgree.HoistBuiltinDecreases.Encodings in
/-- **Every input and every statement of an undeclared encoder drops.** -/
theorem encoding (keep : Keeps R) (selected : isEncoder f = true) (free : Undeclared sc f) :
    (∀ a, EncodeInput (.call f args) a →
      level (.hoist a) sc < level (.hoist (.call f args)) sc) ∧
    ∀ s, EncodeGenerated R (.call f args) s →
      level (.stmt s) sc < level (.hoist (.call f args)) sc := by
  have bare : ¬ Bare f := by
    simp only [isEncoder, Bool.or_eq_true, beq_iff_eq] at selected
    rcases selected with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;>
      exact not_or.mpr ⟨fun w => absurd (PassCodings.coding_unwritten w)
        (by decide), by decide⟩
  have one := paid_dispatch (.inr free) bare
  have c : EncoderCodings.Charges (paid sc) f :=
    ⟨paid_bare (.inl (.fixed (by decide))), paid_bare (.inl (.fixed (by decide))), by omega⟩
  refine ⟨fun a ha => EncodingRoute.input_count c ha, fun s hs => ?_⟩
  cases hs with
  | intro _ enc =>
    have none : s.flatMapDeep roots = [] :=
      DecoderReservedComparisons.decoded_roots (V := fun _ => True) <| by
        clear c one keep
        induction enc with
        | word T x => exact .decl _ _ (.input trivial)
        | memory T x => exact .memory _ _ (.input trivial)
        | assign | byte => exact .assign (.input trivial) (.input trivial)
        | loop _ _ ih => exact .loop (.input trivial) ih
    have low : EncoderCodings.stmtCount (paid sc) s ≤ exprPotentials (callWeights (paid sc)) args := by
      refine EncoderCodings.encoded_le c.byte (fun v hv => ?_) enc
      have input {a} (ha : EncodeInput (.call f args) a) :
          count (paid sc) a ≤ exprPotentials (callWeights (paid sc)) args := by
        have := EncodingRoute.input_count c ha
        change _ < paid sc f + _ at this; omega
      cases hv with
      | literal ha => exact input ha
      | hoisted ha r => exact Nat.le_trans (keep sc _ _ r) (input ha)
      | name => exact Nat.zero_le _
    rw [level, depth, SliceGeneratedReserve.leading_eq none]
    exact c.lt (Nat.le_trans (LeadingCount.peak_le_stmtCount _ s) low)

/-- **`DecodeBounds` carries over**, at enums of any name. -/
theorem decode [FreshNames] {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}
    (keep : Keeps R) (b : DecodeLexLift.DecodeBounds C R p) :
    DecodeLexLift.DecodeBounds C R (ahead level p) where
  request sc e a free r := (ahead_iff (b.request sc e a free r)).mpr <|
    (BuiltinDecodeClosed.request_value (A := S) (scheme_light ..) r).mpr <|
      Nat.le_trans (paid_low sc _) (Nat.le_of_eq (paid_dispatch (.inr free) unwritten_coders.1).symm)
  statement sc e s free r := (ahead_iff (b.statement sc e s free r)).mpr <| by
    have one : paid sc abiDecodeName = 1 := paid_dispatch (.inr free)
      (not_or.mpr ⟨fun w => absurd (PassCodings.coding_unwritten w)
        (by decide), by decide⟩)
    obtain ⟨args, rfl⟩ : ∃ args, e = .call abiDecodeName args := by cases r <;> exact ⟨_, rfl⟩
    rw [level, depth, SliceGeneratedReserve.leading_eq (DecoderReservedComparisons.generated_roots r)]
    refine Nat.le_trans (LeadingCount.peak_le_stmtCount _ s) ?_
    change _ ≤ paid sc abiDecodeName + exprPotentials (callWeights (paid sc)) args
    exact DecodeCodings.generated_le (fun f _ => by have := paid_low sc f; omega) (keep sc) (by omega) r

/-! ## The call-return requests -/

/-- No function in scope is charged. -/
def Calm (sc : ElabScope) : Prop := ∀ g, Declared sc g → paid sc g = 0

section Dispatch
variable [FreshNames] {res : Option (Var × PrimTy)} {w : Nat} {t c₀ rn sf : Bool}

/-- **Every name that can dispatch pays**, but for those of `Bare`. -/
theorem pays (h : f = callValueName ∨ Undeclared sc f) (out : ¬ Bare f) :
    Pays (scheme (paid sc) (paid sc) .leading) sc f :=
  have all g : paid sc g ≤ paid sc f := paid_dispatch h out ▸ paid_low sc g
  ⟨scheme_light .., fun g _ => all g, all⟩

theorem callValue_pays (sc : ElabScope) :
    Pays (scheme (paid sc) (paid sc) .leading) sc callValueName :=
  pays (.inl rfl) (not_or.mpr ⟨fun w => callable_written _ w (.inl rfl), by decide⟩)

/-- **The declared call-value route**, and the same requests where `#callValue` is not declared. -/
theorem callValue {e : RawExpr} {rest : List RawExpr} : CallValueNoRise C level sc e rest res w rn
    (level (.callRet callValueName (e :: rest) res w false false rn sf) sc) :=
  callValue_stays (S := S) (callValue_pays sc)

/-- **The Outside agreement at `#callValue`**: every request that production reaches there. -/
theorem outside_callValue {e : RawExpr} {rest : List RawExpr} :
    NestedCallValueOutside.ReachedClauses C sc e rest res w rn fun i =>
      level i sc ≤ level (NestedCallValueOutside.parent e rest res w rn sf) sc :=
  OutsideClosed.reached (S := S) (callValue_pays sc)

/-- **The Outside agreement at any other undeclared name**: a dispatch through `f` does not rise if `f`
is not in `Bare`, or no function in scope is charged. -/
theorem outside (free : Undeclared sc f) (h : ¬ Bare f ∨ Calm sc) :
    OutsideOrdinary.LeadingBounds C level sc f args res
      (level (.callRet f args res w t false rn sf) sc) := by
  rcases h with h | calm
  · exact dispatch_noRise (S := S) (pays (.inr free) h)
  · have zero {g} (h : paid sc g = 0) : paid sc g ≤ paid sc f := h ▸ Nat.zero_le _
    exact RaisedEntry.free_dispatch (S := S) (scheme_light ..)
      (fun g hg => ⟨zero (calm g hg), zero (calm g hg)⟩)
      (zero (paid_bare (.inl (.fixed (by decide)))))
      (zero (paid_bare (.inl (.primitive (.inr (.inr (.inr rfl)))))))

end Dispatch

/-! ## The call tail -/

/-- **What is left open**: the chain of tests of a dispatch through a name of `Bare`, with a function
in scope that is charged among its candidates. -/
def OpenTree (sc : ElabScope) (f : String) (i : Call) : Prop :=
  Bare f ∧ ∃ tag dst ys cands, i = tree sc tag dst ys cands ∧ ∃ c ∈ cands, 0 < paid sc c.1

/-- **No other request of the call tail rises.** `EntryTail.component` does not apply: it asks every
undeclared name outside `EntryTail.Unpaid` to pay, so also `#sliceAt`, which `slice_free` leaves free. -/
theorem tail (keep : Keeps R) (r : TailRequest C R sc f args i) (closed : ¬ OpenTree sc f i) :
    level i sc ≤ level (.hoist (.call f args)) sc := by
  have L : Light (S sc) := scheme_light ..
  have operand {e} (h : Operand args e) :
      exprPotential (S sc).w e ≤ exprPotentials (S sc).w args := by
    rcases h with h | ⟨z, rfl⟩
    · exact argument_le _ h
    · exact Nat.zero_le _
  have low {n} (h : n ≤ exprPotentials (S sc).w args) : n ≤ level (.hoist (.call f args)) sc :=
    Nat.le_trans h (Nat.le_add_left _ _)
  have captured {s} (h : Capture (Operand args) s) :
      level (.stmt s) sc ≤ level (.hoist (.call f args)) sc := low (capture_le (S := S) L h)
  have asks {a i} (ha : exprPotential (S sc).w a ≤ exprPotentials (S sc).w args)
      (q : Requests C R a i) : level i sc ≤ level (.hoist (.call f args)) sc := by
    refine low (Nat.le_trans ?_ ha)
    have := TryPushCodings.requests_le (conditions sc).2.2.1 (keep sc) q
    rcases TailPreparationReserve.requests_plain q with ⟨e, rfl⟩ | ⟨s, rfl, none⟩
    · exact this
    · rw [level, depth, SliceGeneratedReserve.leading_eq none]; exact this
  have leaf {s : RawStmt} (none : ElabLoopMeasure.stmtCount s = 0 ∧ roots s = [] ∧ s.blocks = [])
      (all : ∀ e ∈ s.exprs, exprPotential (S sc).w e ≤ exprPotentials (S sc).w args) :
      level (.stmt s) sc ≤ level (.hoist (.call f args)) sc :=
    low <| Fits.value (S := S) ⟨none.1, weight_le.mpr ⟨all, by rw [none.2.1]; exact Nat.zero_le _,
      by rw [none.2.2]; nofun⟩⟩
  have callee {h rest e} (v : ValueCall C sc f args h rest)
      (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) : Operand args e := by
    rcases v.callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases he with rfl | he | he <;>
      simp_all [Operand]
  cases r with
  | conversion _ _ q => exact asks (argument_le _ (.head _)) q
  | base _ q => exact asks (Nat.le_trans (part_potential_le _ (.field _ _) _ (.head _))
      (argument_le _ (.head _))) q
  | argument _ _ ha q => exact asks (argument_le _ ha) q
  | lateCopy T y x => exact captured ⟨_, T, y, .inr ⟨x, rfl⟩, .inr (.inl rfl)⟩
  | declaredResult _ _ _ prepared =>
    refine Nat.add_le_add_left (potentials_le _ _ _ fun b hb => ?_) _
    rcases prepared b hb with hb | ⟨a, ha, ⟨x, rfl⟩ | h⟩
    · exact argument_le _ hb
    · exact Nat.zero_le _
    · exact Nat.le_trans (keep sc _ _ h) (argument_le _ ha)
  | valueResult => exact Nat.le_refl _
  | structCapture y _ _ _ hm =>
    have own := (List.of_mem_zip hm).2
    unfold StructLiterals.capture
    split
    · exact captured ⟨_, _, y, .inl own, .inl rfl⟩
    · exact captured ⟨_, _, y, .inl own, .inr (.inl rfl)⟩
  | structWrite _ order hs =>
    simp only [StructLiterals.writes, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨m, a⟩, hm, rfl⟩
    · exact leaf ⟨rfl, rfl, rfl⟩ nofun
    refine leaf ⟨rfl, rfl, rfl⟩ (List.forall_mem_cons.mpr
      ⟨Nat.zero_le _, List.forall_mem_singleton.mpr (operand ?_)⟩)
    have ha := (List.of_mem_zip hm).2
    rcases order with ⟨_, rfl⟩ | ⟨_, ys, rfl⟩
    · exact .inl ha
    · obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha; exact .inr ⟨y, rfl⟩
  | push T x _ out =>
    exact leaf ⟨rfl, rfl, rfl⟩ (List.forall_mem_singleton.mpr (Nat.le_trans (keep sc _ _ out)
      (Nat.le_trans (part_potential_le _ (.field _ _) _ (.head _)) (argument_le _ (.head _)))))
  | redirect _ known =>
    exact declared_hoist (S := S) (Nat.le_trans (paid_low sc _) (Nat.le_of_eq (paid_held held_callValue).symm))
  | dispatchCapture v he hs =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact captured ⟨_, _, _, callee v he, .inl rfl⟩
    · exact captured ⟨_, _, _, callee v he, .inr (.inl rfl)⟩
    · exact captured ⟨_, _, _, callee v he, .inr (.inr rfl)⟩
    · exact leaf ⟨rfl, rfl, rfl⟩ nofun
  | @dispatchTree _ _ h rest tag dst ys cands v ht length size known =>
    have pay (c) (hc : c ∈ cands) : paid sc c.1 ≤ paid sc f := by
      by_cases bare : Bare f
      · exact Nat.le_trans (Nat.le_of_not_lt fun pos =>
          closed ⟨bare, _, _, _, _, rfl, c, hc, pos⟩) (Nat.zero_le _)
      · exact paid_dispatch (v.callee.imp And.left And.left) bare ▸ paid_low sc _
    refine chain_le (S := S) (body := fun g => .assign (.name dst) (.call g (ys.map .name))) L
      (low (operand (callee v ht))) cands (fun c hc => ⟨rfl, weight_le.mpr
        ⟨List.forall_mem_cons.mpr ⟨Nat.zero_le _, List.forall_mem_singleton.mpr ?_⟩,
          Nat.zero_le _, nofun⟩⟩)
      (fail_le (S := S) L (Nat.le_trans (Nat.le_of_eq (paid_bare (.inl (.fixed (by decide)))))
        (Nat.zero_le _)) (by split <;> simp))
    exact Nat.add_le_add (pay c hc) (potentials_le _ _ _ fun e he => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp he; exact Nat.zero_le _)

/-- A chain of tests costs at least each candidate, at every scheme. -/
theorem tree_low {T : ElabScope → Scheme} {tag : RawExpr} {dst : String} {ys : List String}
    {cands : List (String × Nat)} {c : String × Nat} (hc : c ∈ cands) :
    (T sc).w.call c.1 ≤ value T (tree sc tag dst ys cands) sc := by
  unfold tree
  generalize (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) = fail
  induction cands with
  | nil => cases hc
  | cons b bs ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _)
        (statement_call (f := c.1) (as := ys.map .name) (.tail _ (.head _))))
        (nested_le (t := .assign (.name dst) (.call c.1 (ys.map .name))) (.head _) (.head _) rfl)
    · exact Nat.le_trans (ih hc) (nested_le (.tail _ (.head _)) (.head _) rfl)

/-- **Exactly those chains rise** where the arguments of the call are free. -/
theorem tail_iff (keep : Keeps R) (r : TailRequest C R sc f args i)
    (free : exprPotentials (callWeights (paid sc)) args = 0) :
    level i sc ≤ level (.hoist (.call f args)) sc ↔ ¬ OpenTree sc f i := by
  refine ⟨?_, tail keep r⟩
  rintro low ⟨bare, tag, dst, ys, cands, rfl, c, hc, pos⟩
  have high := Nat.le_trans (tree_low (T := S) hc) low
  have : level (.hoist (.call f args)) sc = paid sc f + 0 := congrArg (paid sc f + ·) free
  rw [this, paid_bare bare] at high
  exact absurd pos (Nat.not_lt.mpr high)

/-! ## The dispatch that cannot be paid -/

/-- One function named `g`, which returns `bytes memory`. -/
def world (g : String) : Contract :=
  { vars := [], funs := [(g, { params := [], rets := [("bytes", .ref bytesR)], retMem := true, body := [] })] }

/-- The scope of a later function of `world g`. -/
def later (g : String) : ElabScope := { funs := (world g).funs, top := false }

/-- The request: at `f()` for a local `f` of function type, the chain that tests for `g` alone. -/
def request (f g : String) : Call := tree (later g) (.name f) "x" [] [(g, 1)]

/-- **It is a request of the call tail** at each name of `sliceFree`, and at `bool8`, which is in `Written`. -/
theorem request_tail (hf : f ∈ "bool8" :: sliceFree) (hg : g ∈ ["#slice", "#sliceRaw"]) :
    TailRequest (world g) R (later g) f [] (request f g) := by
  have starts (p : String) : f.startsWith p = decide (f.data.take p.data.length = p.data) :=
    Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk f.data p.data
  simp only [sliceFree, List.mem_cons, List.not_mem_nil, or_false] at hf hg
  have cast : castTy? f = none := by
    unfold castTy? narrowTy?; rw [starts, starts]
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have early : Conversion.earlierBuiltin f = false := by
    unfold Conversion.earlierBuiltin; rw [starts]
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine .dispatchTree "x" (ys := []) (h := .name f) (rest := [])
    ⟨⟨⟨?_, ?_, by rw [early, Bool.and_false]⟩, ?_, ?_⟩, .inr ⟨?_, rfl, rfl⟩, ?_⟩
    (.inl rfl) rfl (Nat.le_refl _) fun c hc => ?_
  case refine_3 =>
    simp only [Conversion.select, early, cast]
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hg with rfl | rfl <;> decide
  case refine_6 =>
    rintro _ ⟨⟩
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hg with rfl | rfl <;> decide
  case refine_7 => cases List.mem_singleton.mp hc; simp [later, world]
  all_goals
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hg with rfl | rfl <;> decide

/-- What the conditions leave of the charges: the names are free, the two functions are not. -/
private theorem forced {d : String → Nat} (o : Opens d) (c : SliceCodings.Charges d)
    (hf : f ∈ "bool8" :: sliceFree) (free : f = "bool8" → d f = 0)
    (hg : g ∈ ["#slice", "#sliceRaw"]) : d f = 0 ∧ 0 < d g := by
  refine ⟨(List.mem_cons.mp hf).elim free (slice_free o c f), ?_⟩
  have := o.positive; have := o.nodes.copy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> omega

/-- **The obstruction in the call tail**, for all charges `d` that meet `Opens` and
`SliceCodings.Charges` and all heads `h`: at each name of `sliceFree` the component rises, and no rank
`p` behind it meets the bounds of the call tail. So it does at `bool8` where that name is free, which
`TryPushCodings.Conditions` asks. -/
theorem tail_fails {α : Type} [WellFoundedRelation α] (p : Call → ElabScope → α)
    (o : Opens (d (later g))) (c : SliceCodings.Charges (d (later g)))
    (hf : f ∈ "bool8" :: sliceFree) (free : f = "bool8" → d (later g) f = 0)
    (hg : g ∈ ["#slice", "#sliceRaw"]) :
    depth d h (.hoist (.call f [])) (later g) < depth d h (request f g) (later g) ∧
      ¬ CallTailBoundsV2 (world g) R (ahead (depth d h) p) := by
  obtain ⟨zero, pos⟩ := forced o c hf free hg
  have none : depth d h (.hoist (.call f [])) (later g) = 0 := zero
  have rise : depth d h (.hoist (.call f [])) (later g) < depth d h (request f g) (later g) :=
    none ▸ Nat.lt_of_lt_of_le pos
      (tree_low (T := fun sc => scheme (d sc) (h sc) .leading) (c := (g, 1)) (List.mem_singleton.mpr rfl))
  refine ⟨rise, fun b => ?_⟩
  have low := TailLexLift.boundsV2_iff_requests.mp b _ _ _ _ (request_tail hf hg)
  rcases Prod.lex_def.mp low with low | ⟨same, _⟩
  · exact absurd rise (Nat.lt_asymm low)
  · exact absurd rise (Nat.not_lt.mpr (Nat.le_of_eq same))

/-- **The obstruction in the Outside agreement**, at the same charges and names, in any scope below the
top level that declares `g`: the assignment `x = g()` costs more than the entry `f()`. So the entry
rises to its `.callRet`, or `LeadingBounds` fails there. -/
theorem outside_fails [FreshNames] {w : Nat} {t c₀ rn sf : Bool} (x : Var × PrimTy)
    (o : Opens (d sc)) (c : SliceCodings.Charges (d sc))
    (hf : f ∈ "bool8" :: sliceFree) (free : f = "bool8" → d sc f = 0)
    (hg : g ∈ ["#slice", "#sliceRaw"]) (known : Declared sc g) (top : sc.top = false) :
    depth d h (.hoist (.call f [])) sc < depth d h (.stmt (candidateCall (some x) [] g)) sc ∧
      (depth d h (.callRet f [] (some x) w t c₀ rn sf) sc ≤ depth d h (.hoist (.call f [])) sc →
        ¬ OutsideOrdinary.LeadingBounds C (depth d h) sc f [] (some x)
          (depth d h (.callRet f [] (some x) w t c₀ rn sf) sc)) := by
  obtain ⟨zero, pos⟩ := forced o c hf free hg
  have none : depth d h (.hoist (.call f [])) sc = 0 := zero
  have rise : depth d h (.hoist (.call f [])) sc <
      depth d h (.stmt (candidateCall (some x) [] g)) sc :=
    none ▸ Nat.lt_of_lt_of_le pos (Nat.le_trans (Nat.le_add_right _ _)
      (statement_call (S := fun sc => scheme (d sc) (h sc) .leading) (f := g) (as := [])
        (.tail _ (.head _))))
  exact ⟨rise, fun enters b => absurd rise (Nat.not_lt.mpr
    (Nat.le_trans (b.candidate top g [] known (fun _ h => nomatch h) rfl) enters))⟩

/-- **Why there is a reserve**: at `nesting` alone, a dispatch through a name that is not one of the two
functions rises at each of them. -/
theorem nesting_rises [FreshNames] {w : Nat} {t c₀ rn sf : Bool} (x : Var × PrimTy)
    (hf : f ∉ ["#slice", "#sliceRaw"]) (hg : g ∈ ["#slice", "#sliceRaw"]) :
    ¬ depth (fun _ => nesting) (fun _ => nesting) (.stmt (candidateCall (some x) [] g)) sc ≤
      depth (fun _ => nesting) (fun _ => nesting) (.callRet f [] (some x) w t c₀ rn sf) sc := by
  have none : DispatchNames [] := fun _ h => nomatch h
  intro low
  have := (dispatch_iff (S := fun _ => scheme nesting nesting .leading) (scheme_light ..)
    none none x g).mp low
  have zero : nesting f = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hf
    simp [nesting, hf]
  have one := (by decide : ∀ g ∈ ["#slice", "#sliceRaw"], nesting g = 1) g hg
  change nesting g ≤ nesting f at this
  omega

/-! ## Production makes these requests -/

/-- Callbacks that stop at the first call they are asked for. -/
private def spy (C : Contract) : DecodeKnot C
  | .hoist _ => pure ([], .num 0)
  | .stmt (.ite _ [.assign _ (.call g _)] _) => throw s!"tests for {g}"
  | .stmt (.assign _ (.call g _)) => throw s!"calls {g}"
  | .stmt _ => pure []
  | .callRet g .. => throw s!"callRet {g}"

/-- What the entry `i` asks for, at a local `f` with the type of the function `g`. -/
private def asks (C : Contract) (f g : String) (i : Call) : String :=
  let ty := ((lookupBy g C.funs).bind (FunDecl.sigTy? C)).getD ""
  match knotF C (spy C) i (later g) ([(f, .val .uint 256 [("#" ++ ty, 1)])], 0) {} with
  | .ok _ => ""
  | .error e => e

/-- `world g` with a result that is a value. -/
private def scalar (g : String) : Contract :=
  { vars := [], funs := [(g, { params := [], rets := [("uint", .prim .uint)], body := [] })] }

#guard ("bool8" :: sliceFree).all fun f => ["#slice", "#sliceRaw"].all fun g =>
  asks (world g) f g (.hoist (.call f [])) == s!"tests for {g}" &&
  asks (scalar g) f g (.hoist (.call f [])) == s!"callRet {f}" &&
  asks (scalar g) f g (.callRet f [] (some (.fresh "x" 0, .uint)) 256 false false false false) ==
    s!"calls {g}"

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthHoist.conditions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms conditions
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthHoist.outputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outputs
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthHoist.member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms member
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthHoist.early' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms early
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthHoist.encoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms encoding
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthHoist.decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decode
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthHoist.callValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callValue
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthHoist.outside_callValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outside_callValue
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthHoist.outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outside
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthHoist.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tail
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthHoist.tail_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tail_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthHoist.tail_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tail_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthHoist.outside_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outside_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthHoist.nesting_rises' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nesting_rises

end Solidity.ElabKnotLaws.RankClosed.EntryDepthHoist
