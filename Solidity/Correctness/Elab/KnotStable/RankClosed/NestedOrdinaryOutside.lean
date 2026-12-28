import Solidity.Correctness.Elab.KnotStable.RankClosed.OutsideOrdinary
import Solidity.Correctness.Elab.KnotStable.RankClosed.FreshCallValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.SlicePayment

/-!
# The ordinary Outside call at a rank whose first component is any well-founded order

`OutsideOrdinary.call_cut_agree` is about a first component in `Nat`. Here the rank is
`StatementLexLift.pair d (potential C)` with `d` in any type, in particular `pair c m`.

* `Shapes`: the eight shapes of `OutsideOrdinary.LeadingBounds` with their guards, each asked to
  satisfy a predicate. `leadingBounds_iff`: for a bound in `Nat` it is that structure.
* `call_cut_agree`: the cut agreement at any knot, for a callee other than `#callValue`, if `d`
  `Stays` on `Shapes`. It is the landed theorem at the count that is zero where `d` stays and one
  elsewhere: what falls at that count falls at `d`.
* `NestedLow`: `c` drops, or neither `c` nor `m` rises. It is `Stays` of `pair c m`
  (`stays_pair_iff`), asked call by call, so `m` may rise at each call where `c` drops.
  `nested_of_leading` has it from `LeadingBounds` of `c` and of `m`; `nested_of_drops` from a drop of
  `c` alone at `memoryChain`, `candidate` and `receiver`, which can write an expression `g(…)` with `g`
  a declared function or `address`, and from both bounds at the other five shapes.
* Three clauses of `LeadingBounds` fail for `SlicePayment.paymentAt u`, each at a parent without
  arguments: `memoryChain_charged_fails` if `u` charges a declared function and `C` has one (the arm
  `fnMemoryDispatchWith`), `candidate_charged_fails` if it charges a declared function, with a result
  and below the top (the internal arm of `fnDispatchWith`), and `receiver_charged_fails` if it charges
  `address`, below the top (its external arm). `candidate_needs_drop`: in the second case the bounds on
  the shapes need `c` to drop. That a run reaches these statements is not claimed.
* `outsideAgree_of_low`, `outsideAgree_of_leading`: `OutsideAgree` at `pair (pair c m) (potential C)`,
  for every `FreshNames`, from the bounds and the hypothesis `UndeclaredCallValue`, which is the same
  agreement at the callee `#callValue`.

Neither the bounds on `c` and `m` nor `UndeclaredCallValue` is proved here, no final component or
charge is chosen, and nothing here proves `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.NestedOrdinaryOutside
open Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional
open RankPotential RankCompose CallArm
open StatementLexLift (pair Stays Falls rel_iff)
open OutsideOrdinary (LeadingBounds)
open SlicePayment (paymentAt)

variable {C : Contract} {sc : ElabScope} {f : String} {args : List RawExpr}
  {res : Option (Var × PrimTy)} {w : Nat} {t rn sf : Bool}

/-! ## The shapes -/

/-- **The calls that `OutsideOrdinary.LeadingBounds` bounds**, with its guards, each satisfying
`Low`. -/
structure Shapes [FreshNames] (C : Contract) (sc : ElabScope) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (Low : Call → Prop) : Prop where
  capture : ∀ s, Capture (Operand args) s → Low (.stmt s)
  destination : ∀ T y, Low (.stmt (.declMemory T y none))
  memoryChain : ∀ tag dst as cands, Operand args tag → DispatchNames as →
    as.length ≤ args.length → Candidates C sc cands →
    Low (.stmt (CallArm.memoryChain tag dst as (memoryFail sc) cands))
  candidate : sc.top = false → ∀ g as, sc.funs.any (·.1 == g) = true → DispatchNames as →
    as.length = args.length → Low (.stmt (candidateCall res as g))
  address : sc.top = false → ∀ T y,
    Low (.stmt (.decl T y (some (.binop .div (.name f) (.num selShift)))))
  selector : sc.top = false → ∀ T y a,
    Low (.stmt (.decl T y (some (.binop .sub (.name f) (.binop .mul (.name a) (.num selShift))))))
  receiver : sc.top = false → ∀ T y a,
    Low (.stmt (.decl T y (some (.call "address" [.name a]))))
  selectorChain : sc.top = false → ∀ r sl as n s, (∀ a ∈ as, Operand args a) →
    as.length ≤ args.length → n ≤ C.funs.length → SelectorChain r sl as n s → Low (.stmt s)

section Shapes
variable [FreshNames] {P Q : Call → Prop}

/-- For a bound in `Nat`, `Shapes` is `LeadingBounds`. -/
theorem leadingBounds_iff {d : Call → ElabScope → Nat} {m : Nat} :
    LeadingBounds C d sc f args res m ↔ Shapes C sc f args res fun i => d i sc ≤ m :=
  ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩,
    fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩⟩

/-- Two predicates on the shapes give any that follows from both. -/
theorem Shapes.map₂ {R : Call → Prop} (h : Shapes C sc f args res P) (k : Shapes C sc f args res Q)
    (imp : ∀ i, P i → Q i → R i) : Shapes C sc f args res R where
  capture s hs := imp _ (h.capture s hs) (k.capture s hs)
  destination T y := imp _ (h.destination T y) (k.destination T y)
  memoryChain tag dst as cands ht hn hl hc :=
    imp _ (h.memoryChain tag dst as cands ht hn hl hc) (k.memoryChain tag dst as cands ht hn hl hc)
  candidate top g as hg hn hl := imp _ (h.candidate top g as hg hn hl) (k.candidate top g as hg hn hl)
  address top T y := imp _ (h.address top T y) (k.address top T y)
  selector top T y a := imp _ (h.selector top T y a) (k.selector top T y a)
  receiver top T y a := imp _ (h.receiver top T y a) (k.receiver top T y a)
  selectorChain top r sl as n s ha hl hn hs :=
    imp _ (h.selectorChain top r sl as n s ha hl hn hs) (k.selectorChain top r sl as n s ha hl hn hs)

/-- A weaker predicate on the shapes. -/
theorem Shapes.map (h : Shapes C sc f args res P) (imp : ∀ i, P i → Q i) :
    Shapes C sc f args res Q := h.map₂ h fun i p _ => imp i p

end Shapes

/-! ## Any first component -/
section Leading
variable {α : Type} [WellFoundedRelation α]

open Classical in
/-- Zero where `d` stays at `m`, and one where it does not. -/
private noncomputable def rises (d : Call → ElabScope → α) (m : α) (i : Call) (sc : ElabScope) : Nat :=
  if Stays d i sc m then 0 else 1

private theorem rises_le {d : Call → ElabScope → α} {m : α} {i : Call} {sc' : ElabScope} :
    rises d m i sc' ≤ rises d (d i sc) i sc ↔ rises d m i sc' = 0 := by
  rw [show rises d (d i sc) i sc = 0 from if_pos (.inr rfl), Nat.le_zero]

variable [DecidableRel (WellFoundedRelation.rel (α := α × Nat))] [FreshNames]

/-- **The cut agreement of an ordinary Outside call at `pair d (potential C)`**, at any knot, for `d`
in any well-founded order that stays on the shapes. The `#callValue` parent is excluded. The order of
`α × Nat` is assumed decidable; a decidable order and decidable equality on `α` give that. -/
theorem call_cut_agree {d : Call → ElabScope → α} (k : DecodeKnot C) (h : Outside sc f false)
    (hf : f ≠ callValueName)
    (keep : Shapes C sc f args res fun i => Stays d i sc (d (.callRet f args res w t false rn sf) sc)) :
    let μ := ElabV3.weightedRank C (pair d (potential C))
    Agree sc (knotF C k (.callRet f args res w t false rn sf))
      (knotF C (cut μ (μ (.callRet f args res w t false rn sf) sc) k)
        (.callRet f args res w t false rn sf)) := by
  intro μ st memo
  let e := rises d (d (.callRet f args res w t false rn sf) sc)
  have here : e (.callRet f args res w t false rn sf) sc = 0 := if_pos (.inr rfl)
  have landed (k : DecodeKnot C) := OutsideOrdinary.call_cut_agree (d := e) (w := w) (t := t)
    (rn := rn) (sf := sf) k h hf
    (leadingBounds_iff.mpr (keep.map fun i hi => Nat.le_trans (Nat.le_of_eq (if_pos hi)) (Nat.zero_le _)))
    st memo
  refine (landed k).trans (.trans ?_ (landed _).symm)
  refine congrArg (fun k => knotF C k (.callRet f args res w t false rn sf) sc st memo) ?_
  refine cut_congr fun i sc' low => (if_pos (Prod.lex_def.mpr ?_)).symm
  refine (Prod.lex_def.mp low).imp_right fun low => ⟨low.1, rel_iff.mpr ?_⟩
  obtain low | ⟨le, low⟩ := CallLexLift.falls_iff.mp low.2
  · exact absurd (here ▸ low) (Nat.not_lt_zero _)
  · refine .of_stays (Classical.byContradiction fun high => ?_) low
    rw [here, show e i sc' = 1 from if_neg high] at le
    exact absurd le (by decide)

end Leading

/-! ## A nested first component -/
section Nested
variable {c m : Call → ElabScope → Nat}

/-- The call `i` at `sc` against the leading values `a` of `c` and `b` of `m`: `c` drops, whatever
`m` does, or neither rises. -/
def NestedLow (c m : Call → ElabScope → Nat) (sc : ElabScope) (a b : Nat) (i : Call) : Prop :=
  c i sc < a ∨ c i sc ≤ a ∧ m i sc ≤ b

/-- It is exactly what `call_cut_agree` asks of `pair c m`. -/
theorem stays_pair_iff {i : Call} {a b : Nat} :
    Stays (pair c m) i sc (a, b) ↔ NestedLow c m sc a b i := by
  rw [Stays, rel_iff, StatementLexLift.falls_nat_iff, Prod.mk.injEq]
  unfold NestedLow
  omega

variable [FreshNames]

/-- The bounds on the shapes from those of `c` and those of `m`. -/
theorem nested_of_leading {a b : Nat} (hc : LeadingBounds C c sc f args res a)
    (hm : LeadingBounds C m sc f args res b) : Shapes C sc f args res (NestedLow c m sc a b) :=
  (leadingBounds_iff.mp hc).map₂ (leadingBounds_iff.mp hm) fun _ h k => .inr ⟨h, k⟩

/-- The bounds on the shapes where only `c` is known at the three that can write an expression
`g(…)` with `g` a declared function or `address`: `c` drops there and `m` is free. At the other five
neither rises. -/
theorem nested_of_drops {a b : Nat}
    (capture : ∀ s, Capture (Operand args) s → c (.stmt s) sc ≤ a ∧ m (.stmt s) sc ≤ b)
    (destination : ∀ T y, c (.stmt (.declMemory T y none)) sc ≤ a ∧
      m (.stmt (.declMemory T y none)) sc ≤ b)
    (memoryChain : ∀ tag dst as cands, Operand args tag → DispatchNames as →
      as.length ≤ args.length → Candidates C sc cands →
      c (.stmt (CallArm.memoryChain tag dst as (memoryFail sc) cands)) sc < a)
    (candidate : sc.top = false → ∀ g as, sc.funs.any (·.1 == g) = true → DispatchNames as →
      as.length = args.length → c (.stmt (candidateCall res as g)) sc < a)
    (address : sc.top = false → ∀ T y,
      let s := RawStmt.decl T y (some (.binop .div (.name f) (.num selShift)))
      c (.stmt s) sc ≤ a ∧ m (.stmt s) sc ≤ b)
    (selector : sc.top = false → ∀ T y x,
      let s := RawStmt.decl T y
        (some (.binop .sub (.name f) (.binop .mul (.name x) (.num selShift))))
      c (.stmt s) sc ≤ a ∧ m (.stmt s) sc ≤ b)
    (receiver : sc.top = false → ∀ T y x,
      c (.stmt (.decl T y (some (.call "address" [.name x])))) sc < a)
    (selectorChain : sc.top = false → ∀ r sl as n s, (∀ x ∈ as, Operand args x) →
      as.length ≤ args.length → n ≤ C.funs.length → SelectorChain r sl as n s →
      c (.stmt s) sc ≤ a ∧ m (.stmt s) sc ≤ b) :
    Shapes C sc f args res (NestedLow c m sc a b) where
  capture s hs := .inr (capture s hs)
  destination T y := .inr (destination T y)
  memoryChain tag dst as cands ht hn hl hc := .inl (memoryChain tag dst as cands ht hn hl hc)
  candidate top g as hg hn hl := .inl (candidate top g as hg hn hl)
  address top T y := .inr (address top T y)
  selector top T y x := .inr (selector top T y x)
  receiver top T y x := .inl (receiver top T y x)
  selectorChain top r sl as n s ha hl hn hs := .inr (selectorChain top r sl as n s ha hl hn hs)

/-- **The cut agreement at `pair (pair c m) (potential C)`**, at any knot, from the bounds on the
shapes; `nested_of_leading` and `nested_of_drops` give those. -/
theorem nested_cut_agree (k : DecodeKnot C) (h : Outside sc f false) (hf : f ≠ callValueName)
    (keep : Shapes C sc f args res (NestedLow c m sc (c (.callRet f args res w t false rn sf) sc)
      (m (.callRet f args res w t false rn sf) sc))) :
    let μ := ElabV3.weightedRank C (pair (pair c m) (potential C))
    Agree sc (knotF C k (.callRet f args res w t false rn sf))
      (knotF C (cut μ (μ (.callRet f args res w t false rn sf) sc) k)
        (.callRet f args res w t false rn sf)) :=
  call_cut_agree k h hf (keep.map fun _ => stays_pair_iff.mpr)

/-! ## Where a declared name or `address` is charged -/

/-- **The clause `memoryChain` fails for `paymentAt u`** at a parent without arguments, if `u` charges
a function in scope: the chain of one test calls it. -/
theorem memoryChain_charged_fails {u : String → Nat} {g : String} (some : 1 ≤ C.funs.length)
    (declared : sc.funs.any (·.1 == g) = true) (charged : 0 < u g) :
    ¬ LeadingBounds C (paymentAt u) sc f [] res
      (paymentAt u (.callRet f [] res w t false rn sf) sc) := fun b => by
  have := b.memoryChain (.name "t") "d" [] [(g, 1)] (.inr ⟨_, rfl⟩) nofun (Nat.le_refl _)
    ⟨some, fun _ h => List.mem_singleton.mp h ▸ declared⟩
  simp only [CallArm.memoryChain, List.foldr, paymentAt, SlicePayment.stmtCost, LoopCodings.peak,
    LoopCodings.peaks, RawStmt.exprs, LoopCodings.most, SlicePayment.cost, ElabV3.exprPotential,
    ElabV3.exprPotentials, SlicePayment.withCalls] at this
  omega

/-- **The clause `receiver` fails for `paymentAt u`** at a parent without arguments, below the top, if
`u` charges `address`. -/
theorem receiver_charged_fails {u : String → Nat} (top : sc.top = false) (charged : 0 < u "address") :
    ¬ LeadingBounds C (paymentAt u) sc f [] res
      (paymentAt u (.callRet f [] res w t false rn sf) sc) := fun b => by
  have := b.receiver top (.named "address") "y" "a"
  simp only [paymentAt, SlicePayment.stmtCost, LoopCodings.peak, RawStmt.exprs, Option.toList,
    LoopCodings.most, SlicePayment.cost, ElabV3.exprPotential, ElabV3.exprPotentials,
    SlicePayment.withCalls] at this
  omega

/-- A candidate with a result costs at least the charge of its name. -/
private theorem candidate_charge (u : String → Nat) (r : Var × PrimTy) (g : String) :
    u g ≤ paymentAt u (.stmt (candidateCall (some r) [] g)) sc := by
  simp only [candidateCall, paymentAt, SlicePayment.stmtCost, LoopCodings.peak, RawStmt.exprs,
    LoopCodings.most, SlicePayment.cost, ElabV3.exprPotential, SlicePayment.withCalls]
  omega

/-- **The clause `candidate` fails for `paymentAt u`** at a parent without arguments and with a
result, below the top, if `u` charges a function in scope. -/
theorem candidate_charged_fails {u : String → Nat} {r : Var × PrimTy} {g : String}
    (top : sc.top = false) (declared : sc.funs.any (·.1 == g) = true) (charged : 0 < u g) :
    ¬ LeadingBounds C (paymentAt u) sc f [] (some r)
      (paymentAt u (.callRet f [] (some r) w t false rn sf) sc) := fun b =>
  absurd (Nat.le_trans (candidate_charge u r g) (b.candidate top g [] declared nofun rfl))
    (Nat.not_le.mpr charged)

/-- There the bounds on the shapes make `c` drop at the candidate. -/
theorem candidate_needs_drop {u : String → Nat} {r : Var × PrimTy} {g : String} {a : Nat}
    (top : sc.top = false) (declared : sc.funs.any (·.1 == g) = true) (charged : 0 < u g)
    (low : Shapes C sc f [] (some r) (NestedLow c (paymentAt u) sc a
      (paymentAt u (.callRet f [] (some r) w t false rn sf) sc))) :
    c (.stmt (candidateCall (some r) [] g)) sc < a :=
  (low.candidate top g [] declared nofun rfl).resolve_right fun h =>
    absurd (Nat.le_trans (candidate_charge u r g) h.2) (Nat.not_le.mpr charged)

end Nested

/-! ## Every callee -/

/-- **The hypothesis left at `#callValue`**: `OutsideAgree` at that callee alone. -/
def UndeclaredCallValue {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] [FreshNames] (C : Contract)
    (p : Call → ElabScope → α) : Prop :=
  ∀ args res w t rn sf sc, FreshCallValue.Undeclared sc →
    FreshCallValue.CutAgrees C p (knotWith (ElabV3.weightedRank C p) C)
      (.callRet callValueName args res w t false rn sf) sc

/-- **`OutsideAgree` at `pair (pair c m) (potential C)`, for every `FreshNames`**, from the bounds on
the shapes at every callee other than `#callValue` and the hypothesis at `#callValue`. -/
theorem outsideAgree_of_low {c m : Contract → Call → ElabScope → Nat}
    (low : ∀ [FreshNames] (C : Contract) f args res w t rn sf sc, Outside sc f false →
      f ≠ callValueName → Shapes C sc f args res (NestedLow (c C) (m C) sc
        (c C (.callRet f args res w t false rn sf) sc) (m C (.callRet f args res w t false rn sf) sc)))
    (callValue : ∀ [FreshNames] (C : Contract),
      UndeclaredCallValue C (pair (pair (c C) (m C)) (potential C))) :
    ∀ [FreshNames] (C : Contract), OutsideAgree C (pair (pair (c C) (m C)) (potential C)) := by
  intro _ C f args res w t rn sf sc h
  by_cases hf : f = callValueName
  · subst hf; exact callValue C args res w t rn sf sc h
  · exact nested_cut_agree _ ⟨rfl, h⟩ hf (low C f args res w t rn sf sc ⟨rfl, h⟩ hf)

/-- `LeadingBounds` of `d` at every ordinary Outside parent, for every `FreshNames`. -/
def OrdinaryBounds (d : Contract → Call → ElabScope → Nat) : Prop :=
  ∀ [FreshNames] (C : Contract) f args res w t rn sf sc, Outside sc f false → f ≠ callValueName →
    LeadingBounds C (d C) sc f args res (d C (.callRet f args res w t false rn sf) sc)

/-- The same from `LeadingBounds` of `c` and of `m`. -/
theorem outsideAgree_of_leading {c m : Contract → Call → ElabScope → Nat} (first : OrdinaryBounds c)
    (second : OrdinaryBounds m) (callValue : ∀ [FreshNames] (C : Contract),
      UndeclaredCallValue C (pair (pair (c C) (m C)) (potential C))) :
    ∀ [FreshNames] (C : Contract), OutsideAgree C (pair (pair (c C) (m C)) (potential C)) :=
  outsideAgree_of_low (fun C f args res w t rn sf sc h hf =>
    nested_of_leading (first C f args res w t rn sf sc h hf) (second C f args res w t rn sf sc h hf))
    callValue

-- A first component with decidable equality and a decidable order needs no further instance.
example {α : Type} [WellFoundedRelation α] [DecidableEq α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] :
    DecidableRel (WellFoundedRelation.rel (α := α × Nat)) := inferInstance

/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedOrdinaryOutside.call_cut_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms call_cut_agree
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedOrdinaryOutside.nested_cut_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nested_cut_agree
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedOrdinaryOutside.candidate_charged_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms candidate_charged_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedOrdinaryOutside.memoryChain_charged_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms memoryChain_charged_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedOrdinaryOutside.receiver_charged_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms receiver_charged_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedOrdinaryOutside.outsideAgree_of_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outsideAgree_of_low
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedOrdinaryOutside.outsideAgree_of_leading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outsideAgree_of_leading

end Solidity.ElabKnotLaws.RankClosed.NestedOrdinaryOutside
