import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailLexLift

/-!
# Dispatches through names that the passes write: a repaired pair of charges

A local of function type can have any name, so also one that the passes write, such as `bytes` or `uint8`,
or `#sliceV`. The landed conditions make the calls of `Written` names free, so a scheme whose charges read
the name only cannot make such a parent pay for a candidate that is charged. This file settles
the payment and all but one case of the leading count. **`Solidity.Goals.elabKernelTotal` is not proved
here** and stays open.

## What is reached

The lookup of `f` is `fnTyOf?` in the context of locals, and an arm of `elabCallRetCore` for an undeclared
`f`. The candidates are the internal functions in scope of that type, on fresh names; no name is excluded, so
one can be `#sliceCopy` or `#callValue`. The parent is entered in two ways.

| `f`, undeclared and of function type | from the hoist of `f(…)` | from `#callValue(f, …)` |
|---|---|---|
| a cast, an enum, `#array`, `address`, a struct, a name of `Conversion.earlierBuiltin` such as `keccak256` | not in the call tail: `tail_enters` | yes |
| any other, such as `bool8`, `bytes`, `#abiBytes8`, `#sliceV`, `#slice` | yes | yes |

`tail_enters` is about the requests of the call tail, `TailRequest`; the runs at the end show entries of both rows.
Since every name is reached in one way or the other, the bounds below are for all `f`.

## The repair

A component `comp g k m` is read off a measure `g` of expressions, which may read the scope, less a floor
`k`. Only `#callValue` pays for its head at a `.callRet`; a call statement pays what its call does. These hold
for any `g` that is `Calm`:

* `hoist_enters`, `statement_hoists`: no rise from a hoist to its `.callRet`, nor to it from a call statement;
* `dispatch_stays`: no rise at any clause of `LeadingBounds`, **through any name `f`**;
* `callValue_stays`: nor at any clause of `CallValueBounds`, where `#callValue` covers the captured call.

**The payment** `due D u` reads the arguments: a call of a name in `D` costs `u f` only if something is due in its
arguments, that is a power or a call that the passes do not write. A candidate has fresh names for arguments,
so it is free, and no reserve is needed at its parent. For every `D` and `u`:

* `passes_keep`, `narrowPure_keep`, `prepared_peak`, `lowered_peak`: the bounds that
  `DispatchReserve.reserved_passes` gives for the charges by name, here proved directly. As there, they are about
  the expressions in a statement, not about its call statements;
* `due_le`, `due_eq`: it is at most `cost u`, and equal to it where no call is spared. So a landed comparison
  of `cost u` holds for it whenever the parent has no spared call;
* `copy_pays`: a `#sliceCopy` that can be opened is never spared; `copy_refuses`: on a name it opens nothing.

**The leading count** `counted` is `LeadingCount.lead` with a reserve at `#callValue` only in scopes that do not
declare it. It meets `TryPushCodings.Conditions` (`counted_conditions`).

At the landed charges, `final_dispatch` has the dispatches for both, and `final_callValue` the calls of
`#callValue`: always for the payment, and for the count unless `#callValue` is declared and a fresh name spells a
counted coder. The default spelling has no such name (`default_quiet`). `final_agree` gives the cut agreement
at all Outside parents but `#callValue`.

## Landed comparisons that change

* Against `cost (sliced hoistWeights.call)`: a parent with a spared call. Of the two charged names, `#sliceCopy` is
  spared only on arguments that it refuses. `#slice` is spared where it or `#callValue` is declared; there
  a raw slice with a call `#slice(…)` in it that owes nothing can cost less than the `#sliceCopy` it is opened to, so
  `RawOpens` is not transferred to those scopes.
* Against `DispatchReserve.held`: the count has no reserve at a declared `#callValue`; both charge the head
  of every call statement, so a comparison with a call statement in the child is to be checked again.

## What is left

In a scope that declares `#callValue`, a function value can be captured in a fresh name that spells an undeclared
encoder, such as `abi.encode`; `FreshNames` allows it. `captured_conflict` shows that then **no first component**
that reads hoists off a measure with the landed `Conditions`, and charges that encoder, keeps the dispatch
through a written name and the call of `#callValue`. The arms are the candidate of `fnDispatch` and the
capture of `callValueSelect`; a run has the four steps at `bytes`. A repair has to change the conditions, add a
component in front, or change how the captured call is read; none is tried here.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryResidual
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional CallArm
open ElabAgree.StmtDecreases
open ElabAgree.HoistCallTailDecreases (Dispatched Requests)
open LoopCodings (most peak peaks most_le peaks_le peak_le PassesKeep)
open ElabLoopMeasure (stmtCount listCount)
open LoopPreparationPeak
open RankPotential.LexLift (CallValueNoRise)
open LoopPayment (hoistWeights)
open SlicePayment (withCalls cost paymentAt stmtCost sliced)
open OutputCodings (callWeights count)
open TryPushCodings (Written Conditions)
open DispatchReserve (roots Scheme value scheme charge)
open ElabNarrowBounds (Obs obs_pure obs_any)

variable {g : RawExpr → Nat} {k m n : Nat} {sc : ElabScope} {f : String}
  {args as : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat} {t c₀ rn sf : Bool}

/-- The function `f` is in scope. -/
abbrev Declared (sc : ElabScope) (f : String) : Prop := sc.funs.any (·.1 == f) = true

/-! ## A component read off a measure of expressions -/

/-- The most that `g` gives an expression of `s`, or a call that a statement in `s` makes. -/
def weigh (g : RawExpr → Nat) (s : RawStmt) : Nat := max (peak g s) (most g (s.flatMapDeep roots))

/-- The call that a `.callRet` is measured at: only `#callValue` pays for its head. -/
def entry (f : String) (as : List RawExpr) : RawExpr := if f = callValueName then .call f as else .tuple as

/-- **The component of a measure `g`**, which may read the scope, less a floor `k`; a source loop
costs `m`. -/
def comp (g : ElabScope → RawExpr → Nat) (k m : Nat) : Call → ElabScope → Nat
  | .hoist e, sc => g sc e - k
  | .callRet f as .., sc => g sc (entry f as) - k
  | .stmt s, sc => weigh (g sc) s - k + m * stmtCount s

/-- **A dispatch is free for `g` in `sc`**: operators other than `**` cost no more than their operands,
nor do calls that the passes write, and a function in scope costs at most `k` on names. -/
structure Calm (g : RawExpr → Nat) (k : Nat) (sc : ElabScope) : Prop where
  plain : ∀ e, TryPushCodings.plain e = true → (∀ a b, e ≠ .binop .pow a b) → g e ≤ most g e.parts
  part : ∀ e, most g e.parts ≤ g e
  call : ∀ f as bs, most g bs ≤ most g as → g (.call f bs) ≤ g (.call f as)
  written : ∀ f as, Written f → g (.call f as) ≤ most g as
  scope : ∀ f as, Declared sc f → DispatchNames as → g (.call f as) ≤ k

theorem weigh_le {s : RawStmt} : weigh g s ≤ n ↔ (∀ e ∈ s.exprs, g e ≤ n) ∧
    (∀ e ∈ roots s, g e ≤ n) ∧ ∀ b ∈ s.blocks, ∀ t ∈ b, weigh g t ≤ n := by
  rw [weigh, Nat.max_le, peak_le, RawStmt.flatMapDeep_eq]
  simp only [weigh, Nat.max_le, peaks_le, most_le, List.mem_append, List.mem_flatMap]
  constructor
  · rintro ⟨⟨own, blocks⟩, deep⟩
    exact ⟨own, fun e he => deep e (.inl he),
      fun b hb t ht => ⟨blocks b hb t ht, fun e he => deep e (.inr ⟨b, hb, t, ht, he⟩)⟩⟩
  · rintro ⟨own, root, all⟩
    exact ⟨⟨own, fun b hb t ht => (all b hb t ht).1⟩, fun e he => he.elim (root e)
      fun ⟨b, hb, t, ht, he⟩ => (all b hb t ht).2 e he⟩

/-- A statement without a source loop, measured at most `n`. -/
def Low (g : RawExpr → Nat) (n : Nat) (s : RawStmt) : Prop := stmtCount s = 0 ∧ weigh g s ≤ n

theorem Low.comp {G : ElabScope → RawExpr → Nat} {s : RawStmt} (h : Low (G sc) (max k n) s) :
    comp G k m (.stmt s) sc ≤ n - k := by
  have := h.2; simp only [EntryResidual.comp, h.1]; omega

namespace Calm
variable (L : Calm g k sc)
include L

theorem node {e : RawExpr} (p : TryPushCodings.plain e = true) (q : ∀ a b, e ≠ .binop .pow a b)
    (all : ∀ a ∈ e.parts, g a ≤ n) : g e ≤ n := Nat.le_trans (L.plain e p q) (most_le.mpr all)

theorem name (z : String) : g (.name z) ≤ n := L.node rfl nofun nofun

theorem operand {e : RawExpr} (h : Operand args e) : g e ≤ g (entry f args) := by
  rcases h with h | ⟨z, rfl⟩
  · refine Nat.le_trans (most_le.mp (Nat.le_refl _) e h) ?_
    unfold entry; split
    · exact L.part (.call f args)
    · exact L.part (.tuple args)
  · exact L.name z

/-- A `.callRet` costs no more than the call, on arguments that cost no more. -/
theorem entry_le {as' : List RawExpr} (le : most g as' ≤ most g as) :
    g (entry f as') ≤ g (.call f as) := by
  unfold entry; split
  · exact L.call _ _ _ le
  · exact Nat.le_trans (L.plain _ rfl nofun) (Nat.le_trans le (L.part (.call f as)))

theorem external {r : RawExpr} {h : String} {s : RawStmt} (gen : GeneratedExtCall r h as s)
    (hr : g r ≤ n) (ha : ∀ a ∈ as, g a ≤ n) : Low g n s := by
  have own : ∀ e ∈ r :: as, g e ≤ n := List.forall_mem_cons.mpr ⟨hr, ha⟩
  have stop : weigh g .revert ≤ n := weigh_le.mpr ⟨nofun, nofun, nofun⟩
  cases gen <;> refine ⟨rfl, weigh_le.mpr ⟨own, nofun, ?_⟩⟩ <;>
    simp only [RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, stop]
  exact weigh_le.mpr ⟨by simp [RawStmt.exprs, L.name], nofun, nofun⟩

theorem selectorChain {r sl : String} {j : Nat} {s : RawStmt} (h : SelectorChain r sl as j s)
    (ha : ∀ a ∈ as, g a ≤ n) : Low g n s := by
  induction h with
  | other e => exact L.external e (L.name _) (List.forall_mem_cons.mpr ⟨L.name _, ha⟩)
  | test h sel _ e ih =>
    obtain ⟨count, low⟩ := L.external e (L.name _) ha
    refine ⟨by simp only [stmtCount, listCount, count, ih.1], weigh_le.mpr ⟨?_, nofun, ?_⟩⟩
    · intro e he; cases List.mem_singleton.mp he
      exact L.node rfl nofun (by simp [RawExpr.parts, L.name, L.node (e := .num _) rfl nofun nofun])
    · simpa [RawStmt.blocks] using ⟨low, ih.2⟩

/-- A call in a statement that a dispatch writes, with a result or without. -/
theorem candidate [FreshNames] (low : g (.call f as) ≤ n) : Low g n (candidateCall res as f) := by
  have all : ∀ a ∈ as, g a ≤ n := fun a ha =>
    Nat.le_trans (most_le.mp (Nat.le_refl _) a ha) (Nat.le_trans (L.part (.call f as)) low)
  rcases res with _ | ⟨x, p⟩ <;> refine ⟨rfl, weigh_le.mpr ⟨?_, ?_, nofun⟩⟩ <;>
    simp_all [candidateCall, RawStmt.exprs, roots, L.name]

theorem memoryChain {tag : RawExpr} {dst : String} {fail : RawStmt} {cands : List (String × Nat)}
    (htag : g tag ≤ n) (names : DispatchNames as) (floor : k ≤ n)
    (scope : ∀ c ∈ cands, Declared sc c.1) (hf : fail = .revert ∨ fail = panicRevert) :
    Low g n (CallArm.memoryChain tag dst as fail cands) := by
  have num (v) : g (.num v) ≤ n := L.node rfl nofun nofun
  induction cands with
  | nil =>
    rcases hf with rfl | rfl
    · exact ⟨rfl, weigh_le.mpr ⟨nofun, nofun, nofun⟩⟩
    · refine ⟨rfl, weigh_le.mpr ⟨fun e he => ?_, nofun, nofun⟩⟩
      cases List.mem_singleton.mp he
      refine Nat.le_trans (L.written _ _ (.fixed (by decide))) (most_le.mpr fun a ha => ?_)
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha; exact num v
  | cons c cs ih =>
    obtain ⟨count, low⟩ := ih fun c hc => scope c (.tail _ hc)
    have call := Nat.le_trans (L.scope c.1 as (scope c (.head _)) names) floor
    refine ⟨by simp only [CallArm.memoryChain, List.foldr_cons, stmtCount, listCount] at count ⊢; omega,
      weigh_le.mpr ⟨?_, nofun, ?_⟩⟩
    · intro e he; cases List.mem_singleton.mp he
      exact L.node rfl nofun (by simp [RawExpr.parts, htag, num])
    · have : weigh g (.assign (.name dst) (.call c.1 as)) ≤ n :=
        weigh_le.mpr ⟨by simp [RawStmt.exprs, L.name, call], nofun, nofun⟩
      simpa [CallArm.memoryChain, RawStmt.blocks, this] using low

omit L in
theorem flat {s : RawStmt} (count : stmtCount s = 0) (none : roots s = []) (blocks : s.blocks = [])
    (all : ∀ e ∈ s.exprs, g e ≤ n) : Low g n s :=
  ⟨count, weigh_le.mpr ⟨all, none ▸ nofun, blocks ▸ nofun⟩⟩

omit L in
theorem capture {s : RawStmt} (h : Capture (Operand args) s) (all : ∀ {e}, Operand args e → g e ≤ n) :
    Low g n s := by
  obtain ⟨e, T, y, he, rfl | rfl | rfl⟩ := h <;>
    exact flat rfl rfl rfl (by simpa [RawStmt.exprs] using all he)

end Calm

/-! ## Which names enter -/

/-- **The call tail asks for a `.callRet` of the callee only**, and not where an earlier arm of `hoistWith`
takes the name: a type to cast to, an enum or `#array` in every scope; a built-in of
`Conversion.earlierBuiltin`, `address` or a struct in a scope that does not declare it. -/
theorem tail_enters {C : Contract} {R : RawExpr → RawExpr → Prop} {e : String}
    (h : TailLexLift.TailRequest C R sc f args (.callRet e as res w t c₀ rn sf)) :
    e = f ∧ (lookupBy f C.enums = none ∧ castTy? f = none ∧ f ≠ "#array") ∧
      (¬ Declared sc f → Conversion.earlierBuiltin f = false ∧ f ≠ "address" ∧
        (C.structFields f).isEmpty = true) := by
  have none {a : RawExpr} : ¬ Requests C R a (.callRet e as res w t c₀ rn sf) := fun r => by
    generalize eq : Call.callRet e as res w t c₀ rn sf = i at r
    induction r <;> simp_all
  obtain ⟨rfl, ⟨⟨generic, literal, later⟩, unselected, plain⟩⟩ : e = f ∧ Dispatched C sc f args := by
    cases h with
    | conversion _ _ r | argument _ _ _ r | base _ r => exact (none r).elim
    | declaredResult d => exact ⟨rfl, d⟩
    | valueResult _ _ v => exact ⟨rfl, v.dispatched⟩
  have free (n : ¬ Declared sc e) : sc.funs.all (·.1 != e) = true :=
    List.all_eq_true.mpr fun d hd => by simpa using fun k => n (List.any_eq_true.mpr ⟨d, hd, by simpa using k⟩)
  simp only [Conversion.select, generic, literal, later, Option.isSome_none, Bool.or_false,
    Bool.false_eq_true, if_false] at unselected
  split at unselected; · cases unselected
  next ne =>
  refine ⟨rfl, ⟨?_, ?_, ?_⟩, fun n => ⟨?_, ?_, ?_⟩⟩
  · cases h : lookupBy e C.enums <;> simp_all
  · cases h : lookupBy e C.enums <;> cases h' : castTy? e <;> simp_all
  · rintro rfl; exact absurd generic (by simp [Conversion.dedicated])
  · simpa [free n] using later
  · simpa [free n] using ne
  · simpa [free n] using plain

section Steps
variable {G : ElabScope → RawExpr → Nat}

/-- **The hoist of a call does not rise to its `.callRet`**, at any name `f`. -/
theorem hoist_enters (L : Calm (G sc) k sc) {as' : List RawExpr}
    (le : most (G sc) as' ≤ most (G sc) as) :
    comp G k m (.callRet f as' res w t c₀ rn sf) sc ≤ comp G k m (.hoist (.call f as)) sc :=
  Nat.sub_le_sub_right (L.entry_le le) k

/-- **Nor does a call statement to the hoist of its call.** -/
theorem statement_hoists : comp G k m (.hoist (.call f as)) sc ≤
    comp G k m (.stmt (.call (.name f) as)) sc :=
  Nat.le_trans (Nat.sub_le_sub_right ((weigh_le.mp (Nat.le_refl _)).2.1 _ (.head _)) k)
    (Nat.le_add_right _ _)

end Steps

section Sites
variable {G : ElabScope → RawExpr → Nat} [FreshNames] {C : Contract} {h : RawExpr} {rest : List RawExpr}

/-- **No dispatch rises, through any name `f`**: `f` may be undeclared, written by the passes, or a
coding built-in, and `args` and the result are arbitrary. -/
theorem dispatch_stays (L : Calm (G sc) k sc) :
    OutsideOrdinary.LeadingBounds C (comp G k m) sc f args res
      (comp G k m (.callRet f args res w t false rn sf) sc) := by
  have up {e} (h : Operand args e) : G sc e ≤ max k (G sc (entry f args)) :=
    Nat.le_trans (L.operand h) (Nat.le_max_right _ _)
  have num {n} (v) : G sc (.num v) ≤ n := L.node rfl nofun nofun
  have lower {s} (h : Low (G sc) (max k (G sc (entry f args))) s) :
      comp G k m (.stmt s) sc ≤ comp G k m (.callRet f args res w t false rn sf) sc := h.comp
  have one {T y} {e : RawExpr} (h : ∀ {n}, G sc e ≤ n) :
      comp G k m (.stmt (.decl T y (some e))) sc ≤ comp G k m (.callRet f args res w t false rn sf) sc :=
    lower (Calm.flat rfl rfl rfl fun _ he => List.mem_singleton.mp he ▸ h)
  have op (o a b) (h : o ≠ .pow) (ha : ∀ {n}, G sc a ≤ n) (hb : ∀ {n}, G sc b ≤ n) {n} :
      G sc (.binop o a b) ≤ n :=
    L.node rfl (fun _ _ e => h (RawExpr.binop.inj e).1) (by simp [RawExpr.parts, ha, hb])
  constructor
  case capture => exact fun s hs => lower (Calm.capture hs up)
  case destination => exact fun T y => lower (Calm.flat rfl rfl rfl nofun)
  case memoryChain =>
    exact fun tag dst as cands ht hn _ hc =>
      lower (L.memoryChain (up ht) hn (Nat.le_max_left _ _) hc.2 (by unfold memoryFail; split <;> simp))
  case candidate =>
    exact fun _ g as hg hn _ =>
      lower (L.candidate (Nat.le_trans (L.scope g as hg hn) (Nat.le_max_left _ _)))
  case selectorChain =>
    exact fun _ r sl as n s ha _ _ chain =>
      lower (L.selectorChain chain fun a h => up (ha a h))
  case receiver =>
    exact fun _ T y a => one (Nat.le_trans
      (L.written _ _ (.primitive (.inr (.inr (.inr rfl))))) (most_le.mpr (by simp [L.name])))
  case address => exact fun _ T y => one (op .div _ _ (by decide) (L.name _) (num _))
  case selector =>
    exact fun _ T y a =>
      one (op .sub _ _ (by decide) (L.name _) (op .mul _ _ (by decide) (L.name _) (num _)))

/-- **Nor does the call of `#callValue`**, where it covers the call of the fresh name on the
remaining arguments. -/
theorem callValue_stays (L : Calm (G sc) k sc)
    (covers : ∀ i, G sc (.call (seName i) rest) ≤ max k (G sc (.call callValueName (h :: rest)))) :
    CallValueNoRise C (comp G k m) sc h rest res w rn
      (comp G k m (.callRet callValueName (h :: rest) res w false false rn sf) sc) := by
  have up {e} (o : Operand (h :: rest) e) :
      G sc e ≤ max k (G sc (.call callValueName (h :: rest))) :=
    Nat.le_trans (L.operand (f := callValueName) o) (Nat.le_max_right _ _)
  have lt {a b : Nat} (h : a ≤ b) : WellFoundedRelation.rel a (b + 1) := Nat.lt_succ_of_le h
  have lower {s} (low : Low (G sc) (max k (G sc (.call callValueName (h :: rest)))) s) :
      WellFoundedRelation.rel (comp G k m (.stmt s) sc)
        (comp G k m (.callRet callValueName (h :: rest) res w false false rn sf) sc + 1) := lt low.comp
  constructor
  case named =>
    refine fun f _ => lt (Nat.sub_le_sub_right ?_ k)
    have wide : most (G sc) rest ≤ most (G sc) (h :: rest) := Nat.le_max_right _ _
    unfold entry; split
    · next e => subst e; exact L.call _ _ _ wide
    · exact Nat.le_trans (L.plain _ rfl nofun) (Nat.le_trans wide (L.part (.call callValueName _)))
  case callee => exact fun ty y => lower (Calm.capture ⟨h, .named ty, y, .inl (.head _), .inl rfl⟩ up)
  case captured => exact fun i => lower (L.candidate (covers i))
  case member =>
    rintro r r' f s rfl hr hs
    refine lower (L.external hs ?_ fun a ha => up (.inl (.tail _ ha)))
    rcases hr with rfl | rfl
    · refine Nat.le_trans ?_ (up (.inl (.head _)))
      exact most_le.mp (L.part (.field r' f)) _ (.head _)
    · exact L.node rfl nofun nofun
  case capture => exact fun _ s hs => lower (Calm.capture hs up)
  case destination => exact fun _ T y => lower (Calm.flat rfl rfl rfl nofun)
  case memoryChain =>
    exact fun _ tag dst as cands fail ht hn _ _ hc hf =>
      lower (L.memoryChain (up ht) hn (Nat.le_max_left _ _) hc hf)

end Sites
/-! ## The repaired charge -/

open Classical in
/-- **What a call of `f` is due** above arguments that are due `n`: a name that the passes write adds
nothing, a name in `D` one if nothing in its arguments is due, and any other call `u f`. A due of one
stands for a cost of nothing: it only says that the call is not free to be spared around. -/
noncomputable def owed (D : String → Prop) (u : String → Nat) (f : String) (n : Nat) : Nat :=
  if Written f then n else if n = 0 ∧ D f then 1 else u f + max n 1

mutual
/-- The due of an expression, along its costliest path. `**` costs one, as in `hoistWeights`. -/
noncomputable def due (D : String → Prop) (u : String → Nat) : RawExpr → Nat
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => due D u a
  | .index a b | .assign a b | .opAssign _ a b => max (due D u a) (due D u b)
  | .binop op a b =>
    if op = .pow then 1 + max (max (due D u a) (due D u b)) 1 else max (due D u a) (due D u b)
  | .ternary c a b | .modular _ c a b => max (due D u c) (max (due D u a) (due D u b))
  | .call f as | .named f _ as => owed D u f (dues D u as)
  | .tuple as => dues D u as
  | .num _ | .name _ | .bool _ | .env _ => 0
/-- The largest due in a list. -/
noncomputable def dues (D : String → Prop) (u : String → Nat) : List RawExpr → Nat
  | [] => 0
  | a :: as => max (due D u a) (dues D u as)
end

variable {D : String → Prop} {u : String → Nat}

theorem owed_bounds {i j : Nat} (h : i ≤ j) : i ≤ owed D u f i ∧ owed D u f i ≤ owed D u f j := by
  unfold owed; repeat' split
  all_goals first | omega | simp_all

theorem owed_written (h : Written f) : owed D u f n = n := if_pos h

theorem dues_most (as : List RawExpr) : dues D u as = most (due D u) as := by
  induction as <;> simp_all [dues, most]

/-- Reduce dues to those of the variables, with the monotonicity of every charge at hand. -/
local macro "reckon" : tactic => `(tactic| (
  simp only [due, dues, owed_written (.type _ _), owed_written (.mark _), owed_written (.bytePrefix _),
    owed_written (.fixed (f := "bytes") (by decide)), owed_written (.fixed (f := "bytes24") (by decide)),
    owed_written (.fixed (f := "uint8") (by decide)), owed_written (.fixed (f := "uint") (by decide)),
    owed_written (.fixed (f := "int") (by decide)), owed_written (.fixed (f := "keccak256") (by decide)),
    owed_written (.fixed (f := bytesIndexName) (by decide)), reduceCtorEq, if_false] at *
  try first | omega | (split <;> omega)))

theorem constructors : Constructors (due D u) := by
  have list {as bs} (h : ArgsLE (due D u) bs as) : dues D u bs ≤ dues D u as := by
    induction h <;> simp only [dues] at * <;> omega
  constructor
  case call | named => intros; exact (owed_bounds (list ‹_›)).2
  case tuple => intros; exact list ‹_›
  case binop => intros; simp only [due]; split <;> omega
  all_goals intros; reckon

theorem part (e : RawExpr) : most (due D u) e.parts ≤ due D u e := by
  cases e <;> simp only [RawExpr.parts, ← dues_most, due, dues, Nat.le_refl]
  case call | named => exact (owed_bounds (Nat.le_refl _)).1
  case binop => split <;> omega
  all_goals omega

theorem orderTerms : OrderTerms (due D u) where
  modular f op a b k _ := by
    have := (owed_bounds (D := D) (u := u) (f := f) (Nat.le_refl (dues D u [a, b, k]))).1
    reckon
  select f ns args ps := (owed_bounds (by
    rw [dues_most, dues_most, most_le]
    intro a ha
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
    cases hl : lookupBy p (ns.zip args) with
    | none => exact Nat.zero_le _
    | some e =>
      exact most_le.mp (Nat.le_refl _) e (List.of_mem_zip (lookupBy_eq_some_mem hl)).2)).2

section Passes
variable [FreshNames] {C : Contract} {Γ : ECtx}

theorem functionTerms : FunctionTerms C Γ (due D u) where
  receiver e r f hm := by
    unfold extMember? extRecv? at hm
    repeat' split at hm
    all_goals simp only [Option.map_some, Option.map_none, Option.some.injEq, Prod.mk.injEq,
      reduceCtorEq] at hm
    all_goals obtain ⟨rfl, rfl⟩ := hm; reckon
  projectAddress _ _ := by reckon
  project m e _ := by dsimp only; split <;> reckon
  member _ _ _ := by reckon
  bytes24 _ := by reckon
  cast T a b run := by
    rcases ElabV3.FreshBounds.encodeCallArg_primitive run with rfl | ⟨rfl, hT⟩
    · exact Nat.le_refl _
    · rw [due, owed_written (.primitive hT)]; reckon
  singleton _ := by reckon

omit [FreshNames] in
theorem byteCasts : ByteCasts (due D u) where
  literal _ _ := Nat.zero_le _
  widen m n e _ := by unfold widenBytes; reckon

theorem byteTerms : ByteTerms C Γ (due D u) where
  wrap _ := by reckon
  erase f a _ := Nat.le_trans (Nat.le_max_left _ _) (owed_bounds (Nat.le_refl _)).1
  fixed f n o a out hf run := by
    refine Nat.le_trans (m := due D u a) ?_
      (Nat.le_trans (Nat.le_max_left _ _) (owed_bounds (Nat.le_refl _)).1)
    cases lit : o.bytesLit? with
    | some bs =>
      simp only [lit] at run
      obtain ⟨_, _, run⟩ := bind_ok run
      cases run; exact Nat.zero_le _
    | none =>
      simp only [lit, pure_bind] at run
      split at run <;> cases run
      · reckon
      · repeat' split
        all_goals first | exact Nat.le_refl _ | exact byteCasts.widen _ _ _ ‹_› | reckon
  mark _ _ := by reckon
  byteIndex n b i y run := by
    unfold bytesAt at run
    repeat' split at run
    all_goals cases run <;> reckon
  hash _ := by reckon
  complement _ _ := by reckon

/-- **The passes before loop lowering raise no due**, at any charge `u` and any `D`. -/
theorem passes_keep (sc : ElabScope) (s : RawStmt) : PassesKeep C (due D u) sc Γ s :=
  passesKeep constructors orderTerms functionTerms byteCasts byteTerms sc s

/-- What a loop is lowered to is due no more than its source form. -/
theorem lowered_peak {s s' : RawStmt} {ss : List RawStmt} (prep : LoopPrepared C sc Γ s s')
    (low : Lowers sc s' ss) : ∀ t ∈ ss, peak (due D u) t ≤ peak (due D u) s := fun t ht =>
  have terms : LoopCodings.LoweringTerms (due D u) := by constructor <;> intros <;> reckon
  Nat.le_trans (LoopCodings.lowers_peak terms low t ht) (passes_keep sc s s' prep)

private theorem narrowNode_keep (unc : Bool) (e : RawExpr) :
    Obs (narrowWrapNode C unc Γ e) (due D u · ≤ due D u e) := by
  have ite {α : Type} {c : Prop} [Decidable c] {x y : Except String α} {Q : α → Prop}
      (yes : Obs x Q) (no : Obs y Q) : Obs (if c then x else y) Q := by split <;> assumption
  unfold narrowWrapNode
  dsimp only
  repeat' first
    | cases ‹RawExpr.binop _ _ _ = .binop .shl _ _›
    | with_reducible exact obs_pure (Nat.le_refl _)
    | (with_reducible refine obs_pure ?_; (repeat' split) <;> reckon; done)
    | (intro _ run; cases run; done)
    | rw [pure_bind]
    | with_reducible refine ite ?_ ?_
    | with_reducible refine obs_any fun _ => ?_
    | split

/-- **Nor does narrowing.** -/
theorem narrowPure_keep (unc : Bool) (e out : RawExpr) (run : narrowPure C unc Γ e = .ok out) :
    due D u out ≤ due D u e := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) (b : RawExpr) (hb : narrowPure C unc Γ a = .ok b) :=
    narrowPure_keep unc a b hb
  have many (n : Nat) (hn : n < e.nodes) {as bs : List RawExpr} (small : RawExpr.nodesList as ≤ n)
      (hs : as.mapM (narrowPure C unc Γ) = .ok bs) : ArgsLE (due D u) bs as := by
    induction as generalizing bs with
    | nil => cases hs; exact .nil
    | cons a as step =>
      simp only [RawExpr.nodesList] at small
      rw [List.mapM_cons] at hs
      obtain ⟨b, hb, rest⟩ := bind_ok hs
      obtain ⟨cs, tail, eq⟩ := bind_ok rest
      cases eq; exact .cons (ih a (by omega) b hb) (step (by omega) tail)
  obtain ⟨num, name, bool, env, tuple, assign, opAssign⟩ := narrowPure_other C unc Γ
  cases e <;> simp only [RawExpr.nodes] at ih many
  all_goals simp only [num, name, bool, env, tuple, assign, opAssign, narrowPure_binop,
    narrowPure_unop, narrowPure_field, narrowPure_index, narrowPure_ternary, narrowPure_incDec,
    narrowPure_newArr, narrowPure_call, narrowPure_modular, narrowPure_named] at run
  case' index a k =>
    replace run : (do pure (RawExpr.index (← narrowPure C unc Γ a) (← narrowPure C unc Γ k))) =
        Except.ok out := by
      repeat' split at run
      · exact (bind_ok run).choose_spec.2
      all_goals simpa only [pure_bind] using run
  have L := constructors (D := D) (u := u)
  all_goals
    have L := constructors (D := D) (u := u)
    repeat' first
      | (obtain ⟨b, hb, run⟩ := bind_ok run; have := ih _ (by omega) b hb)
      | (obtain ⟨bs, hs, run⟩ := bind_ok run; have := many _ (by omega) (Nat.le_refl _) hs)
    first
      | (cases run; exact Nat.le_refl _)
      | (refine Nat.le_trans (narrowNode_keep unc _ _ run) ?_
         solve_by_elim only [*, L.binop, L.unop, L.index, L.field', L.ternary, L.incDec, L.newArr, L.call,
           L.modular, L.named, L.tuple])
      | (cases run; solve_by_elim only [*, L.binop, L.unop, L.index, L.field', L.ternary, L.incDec,
          L.newArr, L.call, L.modular, L.named, L.tuple, L.assign, L.opAssign])
termination_by e.nodes
decreasing_by assumption

/-- **Preparing a statement, narrowing included, raises no due**: `PassPaymentCharges.prepared_peak`. -/
theorem prepared_peak {s s' : RawStmt} (prep : Prepared C sc Γ s s') :
    peak (due D u) s' ≤ peak (due D u) s := by
  obtain ⟨s₁, s₂, s₃, h₁, h₂, h₃, run⟩ := prep
  refine Nat.le_trans ?_ (passes_keep sc s s₃ ⟨s₁, s₂, h₁, h₂, h₃⟩)
  have low := peak_le.mp (Nat.le_refl (peak (due D u) s₃))
  refine peak_le.mpr ⟨fun e he => ?_, RawStmt.mapExprsM_blocks _ _ s' run ▸ low.2⟩
  simpa only [Nat.one_mul, Nat.add_zero] using
    RawStmt.mapExprsM_own_bound _ s₃ s' run e he (due D u) 1 0 _ (by decide) low.1
      (fun a b hb => by simpa only [Nat.one_mul, Nat.add_zero] using narrowPure_keep _ a b hb)

end Passes

/-! ## Which comparisons it changes -/

/-- `P` holds of no call that is spared a charge: `f` in `D` with `u f` positive, and nothing due in
the arguments. It passes to the parts. -/
structure Unspared (D : String → Prop) (u : String → Nat) (P : RawExpr → Prop) : Prop where
  part : ∀ e, P e → ∀ a ∈ e.parts, P a
  call : ∀ f as, P (.call f as) → D f → u f = 0 ∨ dues D u as ≠ 0
  named : ∀ f ns as, P (.named f ns as) → D f → u f = 0 ∨ dues D u as ≠ 0

private theorem cost_most (as : List RawExpr) : exprPotentials (withCalls u) as = most (cost u) as := by
  induction as <;> simp_all [exprPotentials, most]

private theorem most_sub {g' : RawExpr → Nat} {as : List RawExpr} (h : ∀ a ∈ as, g a - 1 ≤ g' a) :
    most g as - 1 ≤ most g' as := by
  have := most_le.mpr fun a ha => Nat.sub_le_iff_le_add.mp (Nat.le_trans (h a ha)
    (most_le.mp (Nat.le_refl _) a ha))
  omega

/-- **The repair is no dearer than `cost u`**, at any `D` and any charge `u`. -/
theorem due_le (e : RawExpr) : due D u e - 1 ≤ cost u e := by
  have ih := most_sub fun a (_ : a ∈ e.parts) => due_le a
  cases e <;> simp only [due, cost, exprPotential, cost_most, dues_most, RawExpr.parts, most, owed] at ih ⊢
  case binop op a b => cases op <;> simp [withCalls, hoistWeights] at ih ⊢ <;> omega
  all_goals simp only [withCalls, hoistWeights] at ih ⊢; repeat' split
  all_goals omega
termination_by e.nodes
decreasing_by exact RawExpr.measure_nodes.part _ _ ‹_›

/-- **It is `cost u` where no call is spared.** So a landed comparison of `cost u` holds for the repair
at every parent of this kind, whatever the child is. -/
theorem due_eq {P : RawExpr → Prop} (H : Unspared D u P) (free : ∀ f, Written f → u f = 0)
    (e : RawExpr) (p : P e) : due D u e - 1 = cost u e := by
  refine Nat.le_antisymm (due_le e) ?_
  have ih : most (cost u) e.parts ≤ most (due D u) e.parts - 1 := most_le.mpr fun a ha => by
    rw [← due_eq H free a (H.part e p a ha)]
    exact Nat.sub_le_sub_right (most_le.mp (Nat.le_refl _) a ha) 1
  cases e <;> simp only [due, cost, exprPotential, cost_most, dues_most, RawExpr.parts, most, owed] at ih ⊢
  case binop op a b => cases op <;> simp [withCalls, hoistWeights] at ih ⊢ <;> omega
  case call f as | named f _ as =>
    have low := free f
    have paid := by first | exact H.call _ _ p | exact H.named _ _ _ p
    simp only [withCalls, hoistWeights, dues_most] at ih paid ⊢
    split
    · next h => rw [low h]; omega
    · split
      · next h => have z := (dues_most _).symm.trans h.1; have := (paid h.2).resolve_right (absurd z); omega
      · omega
  all_goals simp only [withCalls, hoistWeights] at ih ⊢; omega
termination_by e.nodes
decreasing_by exact RawExpr.measure_nodes.part _ _ ha

/-- No pass writes the names of the slice views and of their copy. -/
theorem slice_unwritten (h : Written f) : f ∉ ["#sliceCopy", "#sliceDesc", "#sliceRaw"] := fun mem => by
  have get := (by decide : ∀ f ∈ ["#sliceCopy", "#sliceDesc", "#sliceRaw"], f.get 0 = '#') f mem
  have ne (p : String) (hp : 0 < p.endPos.byteIdx) (n : '#' ≠ p.get 0) : f.startsWith p = false :=
    HoistConditional.prefix_first_ne_export f p hp (get ▸ n)
  cases h with
  | primitive h =>
    have narrow : narrowTy? f = none := by
      unfold narrowTy?; rw [ne "uint" (by decide) (by decide), ne "int" (by decide) (by decide)]; rfl
    have cast : castTy? f = none := by
      unfold castTy?; rw [narrow]; dsimp only
      split <;> first | rfl | exact absurd get (by decide)
    have bytes : bytesTy? f = none := by
      unfold bytesTy?; rw [ne "bytes" (by decide) (by decide)]; rfl
    rw [cast, bytes] at h
    rcases h with h | h | rfl | rfl <;> first | cases h | exact absurd get (by decide)
  | fixed h => exact (by decide : ∀ f ∈ ["#sliceCopy", "#sliceDesc", "#sliceRaw"],
      f ∉ TryPushCodings.fixedNames) f mem h
  | type p n => unfold tyName at mem; split at mem <;> cases p <;>
      simp [String.ext_iff, PrimTy.toStr, toString] at mem
  | _ => simp [String.ext_iff, abiBytesMark, toString] at mem

/-- **A copy of a view that can be opened pays in full**, spared or not: a call of `#sliceCopy` asks for
statements only where `inlineSliceOpen` succeeds. -/
theorem copy_pays {x : String} {view : RawExpr} {v : SliceView} {pre : List RawStmt}
    (h : inlineSliceOpen x view = .ok (v, pre)) :
    due D u (.call "#sliceCopy" [view]) - 1 = u "#sliceCopy" + (due D u view - 1) := by
  have out (f) (mem : f ∈ ["#sliceCopy", "#sliceDesc", "#sliceRaw"]) : ¬ Written f :=
    fun w => slice_unwritten w mem
  have pos : 1 ≤ due D u view := by
    rcases ElabCallHeight.inlineSliceOpen_cases _ _ _ _ h with ⟨rfl, _⟩ | ⟨b, i, j, rfl⟩ <;>
      simp only [due, owed, if_neg (out _ (.tail _ (.head _))),
        if_neg (out _ (.tail _ (.tail _ (.head _))))] <;> split <;> omega
  simp only [due, dues, Nat.max_zero]
  rw [owed, if_neg (out _ (.head _)), if_neg (by omega)]; omega

/-- On a name `#sliceCopy` opens nothing: what a dispatch writes for a candidate of that name asks for
no statement of a copy. -/
theorem copy_refuses (x z : String) (r) : inlineSliceOpen x (.name z) ≠ .ok r := fun h => by
  rcases ElabCallHeight.inlineSliceOpen_cases _ _ r.1 r.2 h with ⟨e, _⟩ | ⟨_, _, _, e⟩ <;> cases e

/-! ## The payment: no residual -/

/-- **The names spared a charge on arguments that owe nothing**: the functions in scope and every other name but
`#callValue` and `#slice`; those two only where one of them or `#callValue` is in scope. -/
def Spared (sc : ElabScope) (f : String) : Prop :=
  Declared sc callValueName ∨ Declared sc f ∨ f ≠ callValueName ∧ f ≠ "#slice"

/-- **The repaired payment** at charges `u` with a reserve `r` at `#callValue`. -/
noncomputable def paid (r : Nat) (u : String → Nat) (sc : ElabScope) : RawExpr → Nat :=
  due (Spared sc) (charge (· = callValueName) r u)

variable {r : Nat}

private theorem names_due (h : DispatchNames as) : dues D u as = 0 := by
  rw [dues_most]
  exact Nat.le_zero.mp (most_le.mpr fun a ha => by obtain ⟨z, rfl⟩ := h a ha; exact Nat.le_refl _)

theorem paid_calm : Calm (paid r u sc) 1 sc where
  plain e p q := by
    cases e <;> simp only [TryPushCodings.plain] at p <;> try cases p
    case binop op a b =>
      have : op ≠ .pow := fun e => q a b (e ▸ rfl)
      simp only [paid, due, if_neg this, RawExpr.parts, most]; omega
    all_goals simp only [paid, due, RawExpr.parts, most, dues_most]; omega
  part := part
  call f as bs h := (owed_bounds (by simpa only [paid, dues_most] using h)).2
  written f as h := by rw [paid, due, owed_written h, dues_most]; exact Nat.le_refl _
  scope f as h names := by
    rw [paid, due, names_due names, owed]
    split
    · exact Nat.zero_le _
    · rw [if_pos ⟨rfl, .inr (.inl h)⟩]; exact Nat.le_refl _

/-- `#callValue` covers every call on the remaining arguments, where `r` bounds the charges. -/
theorem paid_covers (low : ∀ f, u f ≤ r) (h : RawExpr) (f : String) :
    paid r u sc (.call f as) ≤ max 1 (paid r u sc (.call callValueName (h :: as))) := by
  have cv : ¬ Written callValueName := (DispatchReserve.callable_written _ · (.inl rfl))
  have top : charge (· = callValueName) r u f ≤ charge (· = callValueName) r u callValueName := by
    have := low f; simp only [charge, if_true]; split <;> omega
  simp only [paid, due, dues, owed, if_neg cv]
  by_cases d : Declared sc callValueName
  · have all (f) : Spared sc f := .inl d
    simp only [all, and_true]; repeat' split
    all_goals omega
  · have not : ¬ Spared sc callValueName := by simp [Spared, d]
    simp only [not, and_false, if_false]; repeat' split
    all_goals omega

/-! ## The leading count: one residual -/

/-- **The repaired count** at charges `c`: a reserve `r` at `#callValue` only where it is undeclared. -/
noncomputable def counted (r : Nat) (c : ElabScope → String → Nat) (sc : ElabScope) : RawExpr → Nat :=
  count (charge (fun f => f = callValueName ∧ ¬ Declared sc callValueName) r (c sc))

variable {c : ElabScope → String → Nat}

/-- It keeps the conditions of `TryPushCodings`, so its bounds for the passes, narrowing, `try` and
the receiver push. -/
theorem counted_conditions (free : ∀ f, Written f → c sc f = 0) : Conditions (counted r c sc) :=
  TryPushCodings.count_conditions fun f h => (if_neg fun k =>
    DispatchReserve.callable_written f h (.inl k.1)).trans (free f h)

theorem counted_calm (free : ∀ f, Written f → c sc f = 0) (scope : ∀ f, Declared sc f → c sc f = 0) :
    Calm (counted r c sc) 0 sc where
  plain e p _ := (counted_conditions free).plain e p
  part := (counted_conditions free).part
  call := (counted_conditions free).call
  written := (counted_conditions free).written
  scope f as h names := by
    have none : exprPotentials (callWeights (charge
        (fun f => f = callValueName ∧ ¬ Declared sc callValueName) r (c sc))) as = 0 :=
      Nat.le_zero.mp <| potentials_le _ _ _ fun e he => by
        obtain ⟨_, rfl⟩ := names e he; exact Nat.le_refl _
    simp only [counted, count, exprPotential, none]
    exact Nat.le_of_eq ((if_neg fun k => k.2 (k.1 ▸ h)).trans (scope f h))

/-- `#callValue` covers a call of `f`, unless it is declared and `f` is charged. -/
theorem counted_covers (low : ∀ f, c sc f ≤ r) (h : RawExpr)
    (quiet : Declared sc callValueName → c sc f = 0) :
    counted r c sc (.call f as) ≤ max 0 (counted r c sc (.call callValueName (h :: as))) := by
  have := low f
  simp only [counted, count, exprPotential, exprPotentials, callWeights]
  by_cases d : Declared sc callValueName
  · have := quiet d; unfold charge; rw [if_neg fun k => k.2 d]; omega
  · have := (DispatchReserve.charge_le (K := fun f => f = callValueName ∧ ¬ Declared sc callValueName)
      (r := r) (c sc) f).2
    simp only [charge, d, not_false_eq_true, and_true, if_true] at *; omega

/-- The leading count and the payment, repaired. -/
noncomputable abbrev leading : Call → ElabScope → Nat := comp (counted 1 LeadingCount.lead) 0 0
noncomputable abbrev payment : Call → ElabScope → Nat := comp (paid 3 (sliced hoistWeights.call)) 1 1

/-- **Every dispatch, at both components**: through any name `f`, on any arguments, no step rises. -/
theorem final_dispatch [FreshNames] {C : Contract} :
    OutsideOrdinary.LeadingBounds C leading sc f args res
      (leading (.callRet f args res w t false rn sf) sc) ∧
    OutsideOrdinary.LeadingBounds C payment sc f args res
      (payment (.callRet f args res w t false rn sf) sc) :=
  ⟨dispatch_stays (counted_calm (fun _ h => LeadingCount.lead_other (PassCodings.coding_unwritten h))
    fun _ => LeadingCount.lead_declared), dispatch_stays paid_calm⟩

/-- **The call of `#callValue`**: the payment never rises, and the count does not where `#callValue`
is undeclared or no fresh name spells a coder that the scope counts. -/
theorem final_callValue [FreshNames] {C : Contract} {h : RawExpr} {rest : List RawExpr} :
    ((Declared sc callValueName → ∀ i, LeadingCount.lead sc (seName i) = 0) →
      CallValueNoRise C leading sc h rest res w rn
        (leading (.callRet callValueName (h :: rest) res w false false rn sf) sc)) ∧
    CallValueNoRise C payment sc h rest res w rn
      (payment (.callRet callValueName (h :: rest) res w false false rn sf) sc) :=
  ⟨fun quiet => callValue_stays
    (counted_calm (fun _ h => LeadingCount.lead_other (PassCodings.coding_unwritten h))
      fun _ => LeadingCount.lead_declared)
    fun i => counted_covers (fun f => (DispatchReserve.charges_low f).1) h (quiet · i),
  callValue_stays paid_calm fun _ =>
    paid_covers (fun f => (DispatchReserve.charges_low (sc := sc) f).2) h _⟩

/-- **The cut agreement at every Outside parent but `#callValue`** follows for the two repaired
components in front of the landed potential, for every `FreshNames` and with no residual at the other names;
that at an undeclared `#callValue` is the hypothesis. -/
theorem final_agree (callValue : ∀ [FreshNames] (C : Contract), NestedOrdinaryOutside.UndeclaredCallValue C
      (StatementLexLift.pair (StatementLexLift.pair leading payment) (RankPotential.potential C))) :
    ∀ [FreshNames] (C : Contract), OutsideAgree C
      (StatementLexLift.pair (StatementLexLift.pair leading payment) (RankPotential.potential C)) :=
  NestedOrdinaryOutside.outsideAgree_of_leading (c := fun _ => leading) (m := fun _ => payment)
    (fun _ _ _ _ _ _ _ _ _ _ _ => final_dispatch.1) (fun _ _ _ _ _ _ _ _ _ _ _ => final_dispatch.2) callValue

/-- **With the default spelling of fresh names nothing is left**: none of them is a coder. -/
theorem default_quiet (i : Nat) :
    LeadingCount.lead sc (@seName (.ofPrefixes "se" "sp" "ie" "mv") i) = 0 := by
  refine LeadingCount.lead_other fun h => ?_
  have eq : (@seName (.ofPrefixes "se" "sp" "ie" "mv") i).data.take 2 = ['s', 'e'] := rfl
  have none : ∀ s ∈ CallCodings.coders, s.data.take 2 ≠ ['s', 'e'] := by decide
  exact none _ h eq

/-! ## The residual that no such count removes -/

/-- **The obstruction at a declared `#callValue`.** Let `d` read hoists off a measure `g` that meets the
landed conditions, and value an assignment at least as its right side; it may read the scope. Let the
passes write `f`, `g` find the callee `h` and the arguments `as` free, and the `i`-th fresh name cost
something on `as`. Then the two entries, the dispatch through `f` and the call of `#callValue(h, as…)`
cannot all keep `d`. -/
theorem captured_conflict [FreshNames] {C : Contract} (K : Conditions g) {d : Call → ElabScope → Nat}
    {h : RawExpr} {names : List RawExpr} {x : Var × PrimTy} {i w' : Nat} {rn' sf' : Bool}
    (hoists : ∀ e, d (.hoist e) sc = g e) (writes : ∀ l e, g e ≤ d (.stmt (.assign l e)) sc)
    (hf : Written f) (hn : DispatchNames names) (hh : g h = 0) (ha : most g as = 0)
    (coder : 0 < g (.call (seName i) as)) (top : sc.top = false) (declared : Declared sc callValueName)
    (enter : d (.callRet f names (some x) w t false rn sf) sc ≤ d (.hoist (.call f names)) sc)
    (enter' : d (.callRet callValueName (h :: as) (some x) w' false false rn' sf') sc ≤
      d (.hoist (.call callValueName (h :: as))) sc)
    (dispatch : OutsideOrdinary.LeadingBounds C d sc f names (some x)
      (d (.callRet f names (some x) w t false rn sf) sc)) :
    ¬ CallValueNoRise C d sc h as (some x) w' rn'
      (d (.callRet callValueName (h :: as) (some x) w' false false rn' sf') sc) := fun value => by
  obtain ⟨x, q⟩ := x
  have zero : most g names = 0 := Nat.le_zero.mp (most_le.mpr fun a ha => by
    obtain ⟨z, rfl⟩ := hn a ha; exact K.plain _ rfl)
  have same := K.call callValueName names (h :: as) (by simp only [most, hh, ha, zero]; omega)
  have free := K.written f names hf
  have candidate := dispatch.candidate top callValueName names declared hn rfl
  have captured : d (.stmt (candidateCall (some (x, q)) as (seName i))) sc ≤
      d (.callRet callValueName (h :: as) (some (x, q)) w' false false rn' sf') sc :=
    Nat.le_of_lt_succ (value.captured i)
  have := writes (.name (toString x)) (.call callValueName names)
  have := writes (.name (toString x)) (.call (seName i) as)
  simp only [candidateCall, hoists] at *
  omega

/-! ## Runs -/

/-- One function `name`, from a `uint` to a `uint`. -/
private def world (name : String) : Contract :=
  { vars := [], funs := [(name, { params := [("uint", .prim .uint)], rets := [("uint", .prim .uint)], body := [] })] }
private def later (name : String) : ElabScope := { funs := (world name).funs, top := false }

/-- Callbacks that stop at the first call asked for. -/
private def spy (C : Contract) : DecodeKnot C
  | .hoist _ => pure ([], .num 0)
  | .stmt (.assign _ (.call g _)) => throw s!"calls {g}"
  | .stmt _ => pure []
  | .callRet g .. => throw s!"callRet {g}"

/-- What the entry `i` asks for in a later function of `world name`, where `f` is a local of the type of
that function and `h` one of type `function() returns (uint)`. -/
private def asks [FreshNames] (name f : String) (i : Call) : String :=
  let C := world name
  let ty (d : FunDecl) := (FunDecl.sigTy? C d).getD ""
  let row (f : String) (d : FunDecl) : String × LocalTy := (f, .val .uint 256 [("#" ++ ty d, 1)])
  match knotF C (spy C) i (later name)
    ([row f { params := [("uint", .prim .uint)], rets := [("uint", .prim .uint)], body := [] },
      row "h" { params := [], rets := [("uint", .prim .uint)], body := [] }], 0) {} with
  | .ok _ => ""
  | .error e => e
private def res₀ : Option (Var × PrimTy) := some (.fresh "x" 0, .uint)
private def pointer : RawExpr := .ternary (.bool true) (.name "h") (.name "h")

/-- Under `F`, what a dispatch through `f` and then a call of `#callValue` on the value `h` ask for. -/
private def route (F : FreshNames) (name f : String) : List String :=
  let get := @asks F name f
  [get (.hoist (.call f [.num 0])), get (.callRet f [.num 0] res₀ 256 false false false false),
    get (.hoist (.call callValueName [pointer])),
    get (.callRet callValueName [pointer] res₀ 256 false false false false)]

-- The four steps of `captured_conflict` at the names `bytes` and `#callValue`, for fresh names that spell
-- an encoder, and with the default spelling, where the capture costs nothing.
#guard route (.ofTable [("abi.encode", "se0")]) callValueName "bytes" ==
  ["callRet bytes", "calls #callValue", "callRet #callValue", "calls abi.encode"]
#guard route (.ofPrefixes "se" "sp" "ie" "mv") callValueName "bytes" ==
  ["callRet bytes", "calls #callValue", "callRet #callValue", "calls se0"]
-- A name of the first row reaches its dispatch from its own hoist, one of the second only from
-- `#callValue(f, …)`. The candidate is `#sliceCopy` for both.
#guard ["bool8", "bytes", "#abiBytes8", "#sliceV", "#slice", "#sliceAt"].all fun f =>
  (route (.ofPrefixes "se" "sp" "ie" "mv") "#sliceCopy" f).take 2 == [s!"callRet {f}", "calls #sliceCopy"]
#guard ["uint8", "address", "keccak256", "abi.encode", "#array"].all fun f =>
  (route (.ofPrefixes "se" "sp" "ie" "mv") "#sliceCopy" f).take 2 == ["", "calls #sliceCopy"]

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.dispatch_stays' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatch_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.prepared_peak' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prepared_peak
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.due_eq' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms due_eq
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.copy_pays' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms copy_pays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.final_dispatch' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms final_dispatch
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.final_callValue' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms final_callValue
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.captured_conflict' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms captured_conflict

end Solidity.ElabKnotLaws.RankClosed.EntryResidual
