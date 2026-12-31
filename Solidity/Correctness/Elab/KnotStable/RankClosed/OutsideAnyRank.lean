import Solidity.Correctness.Elab.KnotStable.RankClosed.OrdinaryOutsideRefined
import Solidity.Correctness.Elab.KnotStable.RankClosed.NestedCallValueOutside
import Solidity.Correctness.Elab.KnotStable.RankClosed.ReasonTrailing

/-!
# The Outside cut agreement at a rank in any well-founded order

`NestedOrdinaryOutside.call_cut_agree` is about the rank `pair d (potential C)` and
`OrdinaryOutsideRefined.nested_cut_agree` about `pair (pair c m) (refined C)`. Here the rank `p` is any
potential in a decidable well-founded order. Every comparison is a hypothesis.
`FreshCallValue.outsideAgree_of_keeps` is in any order too, but its `Keeps` asks for a drop at every call
of the same scope rank that is cheaper at `potential C`; here only the shapes and the reached calls count.

* `call_cut_agree`: the cut agreement of a call that is `Outside`, with a callee other than
  `#callValue`, at any knot. It asks `Carries` at the shapes of `NestedOrdinaryOutside.Shapes`: where
  `potential C` drops, `p` drops. Nothing is asked at any other call. `transfer_cut_agree` has it from
  a first component `d` that `Stays` on the shapes and a transfer to `p` of the drops of `potential C`
  where `d` stays, at the scope of the parent.
* `lex_cut_agree`: the rank `pair d q`, for any `d` and `q`. `q` owes the transfer only where `d` is
  equal. `refined_carries` is the transfer at `refined C`; two examples have the landed theorems back.
* `Compares.outsideAgree`: `OutsideAgree C p` from `Carries` at the ordinary shapes and the drop of `p`
  at the calls that `#callValue` reaches (`NestedCallValueOutside.ReachedClauses`).
  `outsideAgree_lex` is the form for `pair d q`.
* `Compares.insert`: a component goes into the rank if it meets a condition `K` at the same calls.
  `Compares.front` puts `n` before `p`, where `n` must not rise (`Stays`). `Compares.between` puts it
  between `a` and `b`, where `a` drops or `n` does not rise. `Compares.assoc` moves the outermost
  brackets; `Compares.between_last` uses it for a further last component.
  For counts and a single call, `EntryEnumNames.insert` is the step of `between_last`.

No charge and no final rank is chosen, the comparisons are not proved for one, and nothing here proves
`Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.OutsideAnyRank
open Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional RankPotential RankCompose
open StatementLexLift (Stays)
open TailLexLift (pair)
open FreshCallValue (CutAgrees Undeclared refined)
open NestedOrdinaryOutside (Shapes NestedLow)
open NestedCallValueOutside (ReachedClauses parent)

variable {α β γ ν : Type} [WellFoundedRelation α] [WellFoundedRelation β] [WellFoundedRelation γ]
  [WellFoundedRelation ν] {C : Contract} {sc : ElabScope} {i j : Call}

/-! ## The comparisons at one call -/

/-- The call `i` is below the parent `j` at the potential `p`, both at `sc`. -/
abbrev Below (p : Call → ElabScope → α) (sc : ElabScope) (j i : Call) : Prop :=
  WellFoundedRelation.rel (p i sc) (p j sc)

/-- `n` does not rise from the parent `j` to the call `i`: it drops or is equal. -/
abbrev Level (n : Call → ElabScope → α) (sc : ElabScope) (j i : Call) : Prop :=
  Stays n i sc (n j sc)

/-- Where `potential C` drops from `j` to `i`, `p` drops. -/
abbrev Carries (C : Contract) (p : Call → ElabScope → α) (sc : ElabScope) (j i : Call) : Prop :=
  potential C i sc < potential C j sc → Below p sc j i

/-- **A lexicographic rank carries the drop**: `d` stays, and `q` carries it where `d` is equal. -/
theorem carries_pair {d : Call → ElabScope → α} {q : Call → ElabScope → β}
    (first : Level d sc j i) (last : d i sc = d j sc → Carries C q sc j i) :
    Carries C (pair d q) sc j i :=
  fun low => Prod.lex_def.mpr (first.imp_right fun same => ⟨same, last same low⟩)

/-- **`refined C` carries the drop** below every call-return parent. -/
theorem refined_carries {f : String} {args : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat}
    {t ctor rn sf : Bool} : Carries C (refined C) sc (.callRet f args res w t ctor rn sf) i :=
  RefinedPotential.transfer (by rintro ⟨_, _, eq | ⟨_, eq, _⟩⟩ <;> cases eq)

/-! ## The ordinary call -/
section Ordinary
variable [FreshNames] {f : String} {args : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat}
  {t rn sf : Bool} {p : Call → ElabScope → α}

open Classical in
/-- Zero where `p` is below `a` if `potential C` is below `n`, and one elsewhere. -/
private noncomputable def misses (C : Contract) (p : Call → ElabScope → α) (n : Nat) (a : α)
    (i : Call) (sc : ElabScope) : Nat :=
  if potential C i sc < n → WellFoundedRelation.rel (p i sc) a then 0 else 1

/-- **The cut agreement of an ordinary Outside call at any potential**, at any knot, if at each shape
where `potential C` drops `p` drops. It is the landed theorem at a count that is zero where `p` is
right: a call below the parent at that count is below it at `p`. -/
theorem call_cut_agree [DecidableRel (WellFoundedRelation.rel (α := α))] (k : DecodeKnot C)
    (h : Outside sc f false) (hf : f ≠ callValueName)
    (keep : Shapes C sc f args res (Carries C p sc (.callRet f args res w t false rn sf))) :
    CutAgrees C p k (.callRet f args res w t false rn sf) sc := by
  intro st memo
  let j := Call.callRet f args res w t false rn sf
  let e := misses C p (potential C j sc) (p j sc)
  have here : e j sc = 0 := if_pos fun low => absurd low (Nat.lt_irrefl _)
  have landed (k : DecodeKnot C) := OutsideOrdinary.call_cut_agree (d := e) (w := w) (t := t)
    (rn := rn) (sf := sf) k h hf (NestedOrdinaryOutside.leadingBounds_iff.mpr
      (keep.map fun i hi => Nat.le_trans (Nat.le_of_eq (if_pos hi)) (Nat.zero_le _))) st memo
  refine (landed k).trans (.trans ?_ (landed _).symm)
  refine congrArg (fun k => knotF C k j sc st memo) ?_
  refine cut_congr fun i sc' low => (if_pos (Prod.lex_def.mpr ?_)).symm
  refine (Prod.lex_def.mp low).imp_right fun low => ⟨low.1, ?_⟩
  obtain low | ⟨le, low⟩ := CallLexLift.falls_iff.mp low.2
  · exact absurd (here ▸ low) (Nat.not_lt_zero _)
  · refine Classical.byContradiction fun high => ?_
    rw [here, show e i sc' = 1 from if_neg fun imp => high (imp low)] at le
    exact absurd le (by decide)

/-- **The same from a first component `d`** that stays on the shapes: `p` drops where `d` stays and
`potential C` drops. The transfer is asked only at the scope of the parent. -/
theorem transfer_cut_agree [DecidableRel (WellFoundedRelation.rel (α := α))]
    {d : Call → ElabScope → β} (k : DecodeKnot C) (h : Outside sc f false) (hf : f ≠ callValueName)
    (keep : Shapes C sc f args res (Level d sc (.callRet f args res w t false rn sf)))
    (transfer : ∀ i, Level d sc (.callRet f args res w t false rn sf) i →
      Carries C p sc (.callRet f args res w t false rn sf) i) :
    CutAgrees C p k (.callRet f args res w t false rn sf) sc :=
  call_cut_agree k h hf (keep.map transfer)

/-- **The cut agreement at `pair d q`**, for any two components, at any knot: `d` stays on the shapes,
and `q` carries the drops of `potential C` where `d` is equal. -/
theorem lex_cut_agree {d : Call → ElabScope → α} {q : Call → ElabScope → β}
    [DecidableRel (WellFoundedRelation.rel (α := α × β))] (k : DecodeKnot C) (h : Outside sc f false)
    (hf : f ≠ callValueName)
    (keep : Shapes C sc f args res (Level d sc (.callRet f args res w t false rn sf)))
    (last : ∀ i, d i sc = d (.callRet f args res w t false rn sf) sc →
      Carries C q sc (.callRet f args res w t false rn sf) i) :
    CutAgrees C (pair d q) k (.callRet f args res w t false rn sf) sc :=
  transfer_cut_agree k h hf keep fun i first => carries_pair first (last i)

-- `NestedOrdinaryOutside.call_cut_agree` is the case `q = potential C`.
example {d : Call → ElabScope → α} [DecidableRel (WellFoundedRelation.rel (α := α × Nat))]
    (k : DecodeKnot C) (h : Outside sc f false) (hf : f ≠ callValueName)
    (keep : Shapes C sc f args res fun i => Stays d i sc (d (.callRet f args res w t false rn sf) sc)) :
    CutAgrees C (StatementLexLift.pair d (potential C)) k (.callRet f args res w t false rn sf) sc :=
  lex_cut_agree k h hf keep fun _ _ => id

-- `OrdinaryOutsideRefined.nested_cut_agree` is the case `d = pair c m` and `q = refined C`.
example {c m : Call → ElabScope → Nat} (k : DecodeKnot C) (h : Outside sc f false)
    (hf : f ≠ callValueName)
    (keep : Shapes C sc f args res (NestedLow c m sc (c (.callRet f args res w t false rn sf) sc)
      (m (.callRet f args res w t false rn sf) sc))) :
    CutAgrees C (StatementLexLift.pair (StatementLexLift.pair c m) (refined C)) k
      (.callRet f args res w t false rn sf) sc :=
  lex_cut_agree k h hf (keep.map fun _ => NestedOrdinaryOutside.stays_pair_iff.mpr)
    fun _ _ => refined_carries

end Ordinary

/-! ## Every undeclared callee -/

/-- **The comparisons at every undeclared callee**: `P` from an ordinary parent to its shapes, and `Q`
from a parent `#callValue(e, as…)` to the calls it reaches. -/
structure Compares [FreshNames] (C : Contract) (P Q : ElabScope → Call → Call → Prop) : Prop where
  ordinary : ∀ f args res w t rn sf sc, f ≠ callValueName → sc.funs.all (·.1 != f) = true →
    Shapes C sc f args res (P sc (.callRet f args res w t false rn sf))
  callValue : ∀ e as res w rn sf sc, Undeclared sc →
    ReachedClauses C sc e as res w rn (Q sc (parent e as res w rn sf))

variable [FreshNames] {p : Call → ElabScope → α}

/-- **`OutsideAgree` at any potential**, from its comparisons. -/
theorem Compares.outsideAgree [DecidableRel (WellFoundedRelation.rel (α := α))]
    (low : Compares C (Carries C p) (Below p)) : OutsideAgree C p :=
  NestedCallValueOutside.outsideAgree_of_ordinary
    (fun f args res w t rn sf sc hf h =>
      call_cut_agree _ ⟨rfl, h⟩ hf (low.ordinary f args res w t rn sf sc hf h))
    (NestedCallValueOutside.callValue_outside low.callValue)

/-- **`OutsideAgree` at `pair d q`**: at the ordinary callees `d` stays on the shapes and `q` carries
the drops of `potential C` where `d` is equal; at `#callValue` the pair drops at the reached calls. -/
theorem outsideAgree_lex {d : Call → ElabScope → α} {q : Call → ElabScope → β}
    [DecidableRel (WellFoundedRelation.rel (α := α × β))]
    (low : Compares C (Level d) (Below (pair d q)))
    (last : ∀ f args res w t rn sf sc i, f ≠ callValueName → sc.funs.all (·.1 != f) = true →
      d i sc = d (.callRet f args res w t false rn sf) sc →
      Carries C q sc (.callRet f args res w t false rn sf) i) :
    OutsideAgree C (pair d q) :=
  Compares.outsideAgree {
    ordinary := fun f args res w t rn sf sc hf h =>
      (low.ordinary f args res w t rn sf sc hf h).map fun i first =>
        carries_pair first (last f args res w t rn sf sc i hf h)
    callValue := low.callValue }

/-! ## One more component -/

/-- **A component goes into the rank**: `p'` has the comparisons of `p` if it drops wherever `p` drops
and the new component meets `K`, and `K` holds at the same calls. -/
theorem Compares.insert {p' : Call → ElabScope → β} {K : ElabScope → Call → Call → Prop}
    (low : Compares C (Carries C p) (Below p)) (new : Compares C K K)
    (imp : ∀ sc j i, K sc j i → Below p sc j i → Below p' sc j i) :
    Compares C (Carries C p') (Below p') where
  ordinary f args res w t rn sf sc hf h :=
    (new.ordinary f args res w t rn sf sc hf h).map₂ (low.ordinary f args res w t rn sf sc hf h)
      fun _ held old drop => imp _ _ _ held (old drop)
  callValue e as res w rn sf sc h :=
    (new.callValue e as res w rn sf sc h).map₂ (low.callValue e as res w rn sf sc h)
      fun _ held old => imp _ _ _ held old

/-- **A component `n` in front of the rank**: it must not rise at the calls compared. -/
theorem Compares.front {n : Call → ElabScope → ν} (low : Compares C (Carries C p) (Below p))
    (new : Compares C (Level n) (Level n)) :
    Compares C (Carries C (pair n p)) (Below (pair n p)) :=
  low.insert new fun _ _ _ held old => Prod.lex_def.mpr (held.imp_right (⟨·, old⟩))

section Between
variable {a : Call → ElabScope → α} {b : Call → ElabScope → β} {q : Call → ElabScope → γ}
  {n : Call → ElabScope → ν}

/-- **A component `n` between `a` and `b`**: at the calls compared `a` drops, or `n` does not rise. -/
theorem Compares.between (low : Compares C (Carries C (pair a b)) (Below (pair a b)))
    (new : Compares C (fun sc j i => Below a sc j i ∨ Level n sc j i)
      fun sc j i => Below a sc j i ∨ Level n sc j i) :
    Compares C (Carries C (pair (pair a n) b)) (Below (pair (pair a n) b)) :=
  low.insert new fun _ _ _ held old => by
    rcases Prod.lex_def.mp old with first | ⟨same, last⟩
    · exact .left _ _ (.left _ _ first)
    · refine held.elim (fun first => .left _ _ (.left _ _ first)) fun held => ?_
      exact Prod.lex_def.mpr (held.imp (fun drop => Prod.lex_def.mpr (.inr ⟨same, drop⟩))
        fun eq => ⟨Prod.ext same eq, last⟩)

omit [FreshNames] in
/-- The two bracketings of three components have the same order. -/
theorem below_assoc :
    Below (pair (pair a b) q) sc j i ↔ Below (pair a (pair b q)) sc j i := by
  simp only [Below, WellFoundedRelation.rel, Prod.lex_def, Prod.mk.injEq, or_assoc, and_assoc,
    and_or_left]

/-- So the comparisons at one are those at the other. -/
theorem Compares.assoc : Compares C (Carries C (pair (pair a b) q)) (Below (pair (pair a b) q)) ↔
    Compares C (Carries C (pair a (pair b q))) (Below (pair a (pair b q))) := by
  have same : Below (pair (pair a b) q) = Below (pair a (pair b q)) :=
    funext fun _ => funext fun _ => funext fun _ => propext below_assoc
  have carried : Carries C (pair (pair a b) q) = Carries C (pair a (pair b q)) :=
    funext fun _ => funext fun _ => funext fun _ => implies_congr rfl (propext below_assoc)
  rw [same, carried]

/-- **`n` between `a` and `b` with a last component `q`**, as between a leading count and a payment. -/
theorem Compares.between_last
    (low : Compares C (Carries C (pair (pair a b) q)) (Below (pair (pair a b) q)))
    (new : Compares C (fun sc j i => Below a sc j i ∨ Level n sc j i)
      fun sc j i => Below a sc j i ∨ Level n sc j i) :
    Compares C (Carries C (pair (pair (pair a n) b) q)) (Below (pair (pair (pair a n) b) q)) :=
  Compares.assoc.mpr ((Compares.assoc.mp low).between new)

end Between

-- The hypotheses can be met, here with a constant first component and `ReasonTrailing.trailing` last.
example (C : Contract) :
    OutsideAgree C (pair (fun _ _ => 0 : Call → ElabScope → Nat) (ReasonTrailing.trailing C)) :=
  outsideAgree_lex {
      ordinary := fun _ _ _ _ _ _ _ _ _ _ => by constructor <;> intros <;> exact .inr rfl
      callValue := fun _ _ _ _ _ _ _ h =>
        (NestedCallValueOutside.clauses_of_keeps (ReasonTrailing.trailing_keeps C)
          (fun _ => ReasonTrailing.trailing_pays C) h).mono fun _ low => .right _ low }
    fun _ _ _ _ _ _ _ _ _ _ _ _ low => ReasonTrailing.of_refined (refined_carries low)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutsideAnyRank.call_cut_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms call_cut_agree
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutsideAnyRank.lex_cut_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lex_cut_agree
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutsideAnyRank.Compares.outsideAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compares.outsideAgree
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutsideAnyRank.outsideAgree_lex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outsideAgree_lex
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutsideAnyRank.Compares.front' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compares.front
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutsideAnyRank.Compares.between' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compares.between
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutsideAnyRank.Compares.between_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compares.between_last

end Solidity.ElabKnotLaws.RankClosed.OutsideAnyRank
