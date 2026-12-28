import Solidity.Correctness.Elab.KnotStable.RankClosed.LexLift
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPayment

/-!
# The Call reserves at a rank whose first component is a pair

`CallLexLift` and `LexLift` lift the Call reserves to `pair d q` for `d` in `Nat`. Here `d` takes
values in any type with a well-founded relation, so it may itself be a pair, as in
`nested c q = pair (pair c payment) q`. **Every lift is conditional on `c`, `payment` and `q`**:
their inequalities at the named calls are hypotheses, and no leading component is chosen.

* `bounds_iff`: `CallBoundsV2` at `pair d q` holds exactly when every call that `CallClauses` names
  `Falls`. `bounds_of_stays`: it is enough that `d` `Stays` there and `q` meets `CallBoundsV2`.
* `Pays`: `c` drops, or `c` does not rise and `payment` drops, or neither rises and `q` drops. This
  is the order of `nested c q` (`pays_iff`). It is asked call by call, so each clause may be paid by
  a different component (`nested_bounds_iff`, `nested_bounds_of_noRise`).
* `named_needs_leading`: with the landed potential last, `named` at `f(f, x)` needs a strict drop
  of `c`, at an `Outside` parent other than `#callValue`: neither other component drops there.
* `reached`, `nested_reached`: `ReachedDecreases` for the parents that are `Outside`, at any knot.
* `CallValueClauses`: the calls that the seven fields of `CallValueBounds` name.
  `callValueBounds_iff`, `callValueBounds_of_stays`, `nested_callValueBounds_iff` and
  `nested_callValueBounds_of_noRise` are the same lifts for them, and `nested_declaredCallValue`
  gives `DeclaredCallValue`. They hold for every `FreshNames`. `leading_noRise_of_nested`: that `c`
  does not rise is necessary there.

The examples at the end meet the conditions with a `c` that only counts the arguments of a call.
They show that the conditions are consistent on their own, not together with the bounds of the
other arms. Nothing here proves `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.NestedCallLift
open Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional
open ElabAgree.HoistConditional RankCompose CallArm
open CallLexLift (CallClauses NoRise bounds_iff_clauses)
open RankPotential (potential)
open RankPotential.LexLift (CallValueNoRise callValueBounds_imp lex_trans pair_trans)
open StatementLexLift LoopPayment

variable {α : Type} [WellFoundedRelation α] {C : Contract} {d : Call → ElabScope → α}
  {c q : Call → ElabScope → Nat} {i : Call} {sc : ElabScope} {m : α} {a b n : Nat}

/-! ## The order of the nested rank -/

/-- The leading component `c`, then `payment`, then `q`. -/
abbrev nested (c q : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  pair (pair c payment) q

/-- **The rule for one call**, below a parent with the values `a`, `b` and `n`: `c` drops, or `c`
does not rise and `payment` drops, or neither rises and `q` drops. -/
def Pays (c q : Call → ElabScope → Nat) (sc : ElabScope) (a b n : Nat) (i : Call) : Prop :=
  c i sc < a ∨ (c i sc ≤ a ∧ payment i sc < b) ∨ (c i sc ≤ a ∧ payment i sc ≤ b ∧ q i sc < n)

/-- `Pays` is `Falls` with the first two components as one. -/
theorem pays_iff_falls : Falls (pair c payment) q i sc (a, b) n ↔ Pays c q sc a b n i := by
  constructor
  · rintro (h | ⟨h, low⟩)
    · exact (falls_nat_iff.mp (rel_iff.mp h)).imp_right .inl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact .inr (.inr ⟨Nat.le_refl _, Nat.le_refl _, low⟩)
  · rintro (h | ⟨h, h'⟩ | ⟨h, h', low⟩)
    · exact .first (rel_iff.mpr (.first h))
    · exact .first (middle_drops (stays_nat_iff.mpr h) h')
    · exact .of_stays (middle_stays (stays_nat_iff.mpr h) (stays_nat_iff.mpr h')) low

/-- **`Pays` is exactly the order of the nested rank.** -/
theorem pays_iff :
    WellFoundedRelation.rel (nested c q i sc) ((a, b), n) ↔ Pays c q sc a b n i :=
  rel_iff.trans pays_iff_falls

/-- Where neither `c` nor `payment` rises, a drop of any one component is enough. -/
theorem Pays.of_noRise (first : c i sc ≤ a) (second : payment i sc ≤ b)
    (low : c i sc < a ∨ payment i sc < b ∨ q i sc < n) : Pays c q sc a b n i :=
  low.imp_right (Or.imp (⟨first, ·⟩) (⟨first, second, ·⟩))

variable [FreshNames]

/-! ## The reserve of one parent -/

section Bounds
variable {f : String} {args : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat} {resNew : Bool}

/-- **`CallBoundsV2` at the pair**, for a first component in any well-founded order: exactly when
every named call falls. -/
theorem bounds_iff : CallBoundsV2 C (pair d q) sc f args res w resNew (m, n) ↔
    CallClauses C sc f args res w resNew fun i => Falls d q i sc m n :=
  bounds_iff_clauses.trans ⟨.mono fun _ => rel_iff.mp, .mono fun _ => rel_iff.mpr⟩

/-- **Where `d` drops or is equal at every named call, the bounds of `q` are enough.** -/
theorem bounds_of_stays (keep : CallClauses C sc f args res w resNew fun i => Stays d i sc m)
    (low : CallBoundsV2 C q sc f args res w resNew n) :
    CallBoundsV2 C (pair d q) sc f args res w resNew (m, n) :=
  bounds_iff.mpr (keep.map₂ (fun _ => .of_stays) (bounds_iff_clauses.mp low))

/-- **`CallBoundsV2` at the nested rank**: exactly when every named call is paid, each by any of
the three components. -/
theorem nested_bounds_iff : CallBoundsV2 C (nested c q) sc f args res w resNew ((a, b), n) ↔
    CallClauses C sc f args res w resNew (Pays c q sc a b n) :=
  bounds_iff.trans ⟨.mono fun _ => pays_iff_falls.mp, .mono fun _ => pays_iff_falls.mpr⟩

/-- The same from separate conditions: `c` and `payment` do not rise at the named calls, and at
each of them some component drops. -/
theorem nested_bounds_of_noRise (first : NoRise C c sc f args res w resNew a)
    (second : NoRise C payment sc f args res w resNew b)
    (low : CallClauses C sc f args res w resNew fun i =>
      c i sc < a ∨ payment i sc < b ∨ q i sc < n) :
    CallBoundsV2 C (nested c q) sc f args res w resNew ((a, b), n) :=
  nested_bounds_iff.mpr ((first.map₂ (fun _ => And.intro) second).map₂
    (fun _ h => .of_noRise h.1 h.2) low)

/-- **What `named` asks of the leading component before the landed potential**: a strict drop from
`f(f, x)` to `f(x)`, at every `Outside` parent other than `#callValue`. The potential is the same at
the two (`named_fails`), and `payment` is zero at both. -/
theorem named_needs_leading {ct t rn sf : Bool} (h : Outside sc f ct) (hf : f ≠ callValueName)
    (x : String)
    (low : CallBoundsV2 C (nested c (potential C)) sc f [.name f, .name x] res w rn
      (nested c (potential C) (.callRet f [.name f, .name x] res w t ct rn sf) sc)) :
    c (.callRet f [.name x] res w false false rn false) sc <
      c (.callRet f [.name f, .name x] res w t ct rn sf) sc := by
  rcases (nested_bounds_iff.mp low).named f _ rfl with drop | ⟨_, drop⟩ | ⟨_, _, drop⟩
  · exact drop
  · exact absurd drop (Nat.not_lt_zero _)
  · exact absurd drop (Nat.not_lt.mpr (Nat.le_of_eq (named_fails (C := C) h hf x).symm))

end Bounds

/-! ## The dispatches of the parents that are `Outside` -/

/-- **The Call decreases of the parents that are `Outside`**, at any knot, for a first component in
any well-founded order, conditional on the clauses of each parent. -/
theorem reached {k : DecodeKnot C}
    (falls : ∀ f args res w t ct rn sf sc, Outside sc f ct →
      CallClauses C sc f args res w rn fun i => Falls d q i sc
        (d (.callRet f args res w t ct rn sf) sc) (q (.callRet f args res w t ct rn sf) sc)) :
    ∀ f args res w t ct rn sf sc, Outside sc f ct →
      ReachedDecreases C (pair d q) k sc f args res w t ct rn sf :=
  reached_of_reservesV2 fun f args res w t ct rn sf sc h =>
    bounds_iff.mpr (falls f args res w t ct rn sf sc h)

/-- **The same at the nested rank**: every named call is paid by some component. -/
theorem nested_reached {k : DecodeKnot C}
    (pays : ∀ f args res w t ct rn sf sc, Outside sc f ct →
      CallClauses C sc f args res w rn (Pays c q sc (c (.callRet f args res w t ct rn sf) sc)
        (payment (.callRet f args res w t ct rn sf) sc) (q (.callRet f args res w t ct rn sf) sc))) :
    ∀ f args res w t ct rn sf sc, Outside sc f ct →
      ReachedDecreases C (nested c q) k sc f args res w t ct rn sf :=
  reached fun f args res w t ct rn sf sc h =>
    (pays f args res w t ct rn sf sc h).mono fun _ => pays_iff_falls.mpr

/-! ## The call through a function value -/

section CallValue
variable {h : RawExpr} {rest : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat} {resNew : Bool}

/-- **The calls that the fields of `CallValueBounds` name**, for the parent `#callValue(h, rest…)`
at `sc`, each satisfying `Below`. The fields and their premises are those of `CallValueBounds`. -/
structure CallValueClauses (C : Contract) (sc : ElabScope) (h : RawExpr) (rest : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (resNew : Bool) (Below : Call → Prop) : Prop where
  named : ∀ g, h = .name g → Below (.callRet g rest res w false false resNew false)
  callee : ∀ ty y, Below (.stmt (.decl (.named ty) y (some h)))
  captured : ∀ k, Below (.stmt (candidateCall res rest (seName k)))
  member : ∀ r r' g s, h = .field r g → (r' = r ∨ r' = .env .selfAddress) →
    GeneratedExtCall r' g rest s → Below (.stmt s)
  capture : res = none → ∀ s, Capture (Operand (h :: rest)) s → Below (.stmt s)
  destination : res = none → ∀ T y, Below (.stmt (.declMemory T y none))
  memoryChain : res = none → ∀ tag dst as cands fail, Operand (h :: rest) tag →
    DispatchNames as → as.length = rest.length →
    cands.length ≤ C.funs.length → (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) →
    (fail = .revert ∨ fail = panicRevert) →
    Below (.stmt (CallArm.memoryChain tag dst as fail cands))

/-- Two conditions on the named calls combine pointwise. -/
theorem CallValueClauses.map₂ {P Q R : Call → Prop} (imp : ∀ i, P i → Q i → R i)
    (x : CallValueClauses C sc h rest res w resNew P)
    (y : CallValueClauses C sc h rest res w resNew Q) :
    CallValueClauses C sc h rest res w resNew R where
  named g e := imp _ (x.named g e) (y.named g e)
  callee ty z := imp _ (x.callee ty z) (y.callee ty z)
  captured k := imp _ (x.captured k) (y.captured k)
  member r r' g s e o t := imp _ (x.member r r' g s e o t) (y.member r r' g s e o t)
  capture e s t := imp _ (x.capture e s t) (y.capture e s t)
  destination e T z := imp _ (x.destination e T z) (y.destination e T z)
  memoryChain e tag dst as cands fail o ns l len fs hf :=
    imp _ (x.memoryChain e tag dst as cands fail o ns l len fs hf)
      (y.memoryChain e tag dst as cands fail o ns l len fs hf)

/-- A weaker condition on the named calls. -/
theorem CallValueClauses.mono {P Q : Call → Prop} (imp : ∀ i, P i → Q i)
    (x : CallValueClauses C sc h rest res w resNew P) :
    CallValueClauses C sc h rest res w resNew Q := x.map₂ (fun i p _ => imp i p) x

/-- `CallValueBounds` in any order is `CallValueClauses` at that order. -/
theorem callValueBounds_iff_clauses {p : Call → ElabScope → α} :
    CallValueBounds C p sc h rest res w resNew m ↔
      CallValueClauses C sc h rest res w resNew fun i => WellFoundedRelation.rel (p i sc) m :=
  ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩⟩

/-- **`CallValueBounds` at the pair**, for a first component in any well-founded order. -/
theorem callValueBounds_iff : CallValueBounds C (pair d q) sc h rest res w resNew (m, n) ↔
    CallValueClauses C sc h rest res w resNew fun i => Falls d q i sc m n :=
  callValueBounds_iff_clauses.trans ⟨.mono fun _ => rel_iff.mp, .mono fun _ => rel_iff.mpr⟩

/-- Where `d` drops or is equal at every named call, the bounds of `q` are enough. -/
theorem callValueBounds_of_stays
    (keep : CallValueClauses C sc h rest res w resNew fun i => Stays d i sc m)
    (low : CallValueBounds C q sc h rest res w resNew n) :
    CallValueBounds C (pair d q) sc h rest res w resNew (m, n) :=
  callValueBounds_iff.mpr (keep.map₂ (fun _ => .of_stays) (callValueBounds_iff_clauses.mp low))

/-- **The seven fields of `CallValueBounds` at the nested rank**, from the rule `Pays` at each
named call, which is also necessary. -/
theorem nested_callValueBounds_iff :
    CallValueBounds C (nested c q) sc h rest res w resNew ((a, b), n) ↔
      CallValueClauses C sc h rest res w resNew (Pays c q sc a b n) :=
  callValueBounds_iff.trans ⟨.mono fun _ => pays_iff_falls.mp, .mono fun _ => pays_iff_falls.mpr⟩

/-- The same from separate conditions, the first two in the form of `LexLift.CallValueNoRise`. -/
theorem nested_callValueBounds_of_noRise (first : CallValueNoRise C c sc h rest res w resNew a)
    (second : CallValueNoRise C payment sc h rest res w resNew b)
    (low : CallValueClauses C sc h rest res w resNew fun i =>
      c i sc < a ∨ payment i sc < b ∨ q i sc < n) :
    CallValueBounds C (nested c q) sc h rest res w resNew ((a, b), n) :=
  nested_callValueBounds_iff.mpr <| CallValueClauses.map₂
    (fun _ h => .of_noRise (Nat.le_of_lt_succ h.1) (Nat.le_of_lt_succ h.2))
    ((callValueBounds_iff_clauses.mp first).map₂ (fun _ => And.intro)
      (callValueBounds_iff_clauses.mp second)) low

/-- That `c` does not rise is necessary, whatever `q` is. -/
theorem leading_noRise_of_nested
    (low : CallValueBounds C (nested c q) sc h rest res w resNew ((a, b), n)) :
    CallValueNoRise C c sc h rest res w resNew a :=
  callValueBounds_imp (fun _ r => Nat.lt_succ_of_le <|
    (pays_iff.mp r).elim Nat.le_of_lt (·.elim And.left And.left)) low

end CallValue

/-- **`DeclaredCallValue` at the nested rank**, conditional on the rule at each parent
`#callValue(h, rest…)` without `targets`, in the scopes that declare the name. -/
theorem nested_declaredCallValue
    (pays : ∀ h rest res w rn sf sc, sc.funs.all (·.1 != callValueName) = false →
      CallValueClauses C sc h rest res w rn (Pays c q sc
        (c (.callRet callValueName (h :: rest) res w false false rn sf) sc)
        (payment (.callRet callValueName (h :: rest) res w false false rn sf) sc)
        (q (.callRet callValueName (h :: rest) res w false false rn sf) sc))) :
    DeclaredCallValue C (nested c q) :=
  declaredCallValue_of_bounds C fun h rest res w rn sf sc declared =>
    nested_callValueBounds_iff.mpr (pays h rest res w rn sf sc declared)

/-! ## Uses -/

/-- At `pair (pair c payment) (potential C)` the two results are the hypotheses `dispatch` and
`declared` of `RankOpen.stable_guarded`; the other hypotheses stay open. -/
example {R : RawExpr → RawExpr → Prop} (o : RankOpen C R (nested c (potential C)))
    (pays : ∀ f args res w t ct rn sf sc, Outside sc f ct →
      CallClauses C sc f args res w rn (Pays c (potential C) sc
        (c (.callRet f args res w t ct rn sf) sc) (payment (.callRet f args res w t ct rn sf) sc)
        (potential C (.callRet f args res w t ct rn sf) sc)))
    (value : ∀ h rest res w rn sf sc, sc.funs.all (·.1 != callValueName) = false →
      CallValueClauses C sc h rest res w rn (Pays c (potential C) sc
        (c (.callRet callValueName (h :: rest) res w false false rn sf) sc)
        (payment (.callRet callValueName (h :: rest) res w false false rn sf) sc)
        (potential C (.callRet callValueName (h :: rest) res w false false rn sf) sc))) :
    Stable (ElabV3.weightedRank C (nested c (potential C))) (knotF C)
      (knotWith (ElabV3.weightedRank C (nested c (potential C))) C) :=
  o.stable_guarded (lex_trans pair_trans Nat.lt_trans) (nested_reached pays)
    (nested_declaredCallValue value)

/-- A component that meets the conditions by itself: zero at every statement, and one more than the
number of arguments at a call. It is not proposed for the rank. -/
private def arity : Call → ElabScope → Nat
  | .callRet _ args .., _ => args.length + 1
  | _, _ => 0

-- The clauses of every parent hold, whatever `q` is; `arity` drops at each named call.
example (f args res w t ct rn sf sc) :
    CallClauses C sc f args res w rn (Pays arity q sc (arity (.callRet f args res w t ct rn sf) sc)
      (payment (.callRet f args res w t ct rn sf) sc) (q (.callRet f args res w t ct rn sf) sc)) := by
  constructor <;> intros <;> first
    | exact .inl (Nat.succ_pos _)
    | exact ⟨.inl (Nat.succ_pos _), .inl (Nat.succ_pos _), .inl (Nat.succ_pos _)⟩
    | (subst_vars; exact .inl (Nat.lt_succ_self _))

-- So do those of every `#callValue(h, rest…)`.
example (h rest res w rn sf sc) :
    CallValueClauses C sc h rest res w rn (Pays arity q sc
      (arity (.callRet callValueName (h :: rest) res w false false rn sf) sc)
      (payment (.callRet callValueName (h :: rest) res w false false rn sf) sc)
      (q (.callRet callValueName (h :: rest) res w false false rn sf) sc)) := by
  constructor <;> intros <;> first
    | exact .inl (Nat.succ_pos _)
    | exact .inl (Nat.lt_succ_self _)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedCallLift.pays_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms pays_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedCallLift.bounds_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms bounds_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedCallLift.bounds_of_stays' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms bounds_of_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedCallLift.nested_bounds_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms nested_bounds_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedCallLift.nested_bounds_of_noRise' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms nested_bounds_of_noRise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedCallLift.named_needs_leading' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms named_needs_leading
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedCallLift.reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reached
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedCallLift.nested_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nested_reached
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedCallLift.callValueBounds_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms callValueBounds_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedCallLift.callValueBounds_of_stays' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms callValueBounds_of_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedCallLift.nested_callValueBounds_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms nested_callValueBounds_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedCallLift.nested_callValueBounds_of_noRise' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms nested_callValueBounds_of_noRise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedCallLift.leading_noRise_of_nested' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms leading_noRise_of_nested
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedCallLift.nested_declaredCallValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nested_declaredCallValue

end Solidity.ElabKnotLaws.RankClosed.NestedCallLift
