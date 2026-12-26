import Solidity.Correctness.Elab.KnotStable.CallDecreasesV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.Dispatch

/-!
# The Call reserve at a lexicographic pair with any first component

`pair d q` puts a first component `d` before a second potential `q`, both in `Nat` and both
arbitrary. **Every result here is conditional on `d` and `q`**: the plan step
`et3r-rank-potential-bounds` supplies them, and no final potential is defined or proposed here.

A call `Falls` below a parent `(m, n)` when `d` drops strictly, or `d` does not rise and `q`
drops strictly.

* `capture`, `destination`, `memoryChain`, `named`, `captured`, `member`, `candidate`,
  `address`, `selector`, `receiver`, `selectorChain`: one lift lemma for each clause of
  `CallBoundsV2`. They are separate, so a clause that is false for `q` can still come from a
  strict drop of `d` (`Falls.of_drop`).
* `CallClauses`: the calls that the clauses name, with the premises of `CallBoundsV2`, each
  asked to satisfy a predicate `Below`. `PairFalls` and `NoRise` are the two named instances.
* `pair_bounds`: `CallBoundsV2` at the pair from `PairFalls`, which is also necessary
  (`pair_bounds_iff`), so no weaker condition is enough.
* `pair_reached`: `ReachedDecreases` at the pair for every parent that is `Outside` and every
  knot, in the form of the hypothesis `dispatch` of `RankOpen.stable_guarded`.
* `pair_bounds_of_noRise`, `pair_bounds_of_callBounds`: where `d` does not rise, the bounds of
  `q` give those of the pair; `const_bounds_iff`: for a constant `d` they are equivalent.
* `clause_fails`: where neither `d` nor `q` drops at a call that a clause names, in particular
  where `d` is the same there and at the parent, the clause is false for the pair. `bounds_fail` states it for
  the whole reserve, and `named_needs_drop` applies it to `named` at the landed potential.

A declared `#callValue` is no `Outside` parent and is not treated. No clause is proved for the
landed potential, and nothing here proves `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.CallLexLift
open Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional
open ElabAgree.HoistConditional ElabAgree.HoistBuiltinDecreases RankCompose CallArm

/-! ## The order -/

/-- The first component `d` before the potential `q`. -/
abbrev pair (d q : Call → ElabScope → Nat) (c : Call) (sc : ElabScope) : Nat × Nat :=
  (d c sc, q c sc)

/-- The call `i` at `sc` falls below a parent whose potentials are `m` and `n`: `d` drops
strictly, or `d` does not rise and `q` drops strictly. -/
abbrev Falls (d q : Call → ElabScope → Nat) (sc : ElabScope) (m n : Nat) (i : Call) : Prop :=
  d i sc < m ∨ d i sc ≤ m ∧ q i sc < n

variable {C : Contract} {d q : Call → ElabScope → Nat} {sc : ElabScope} {m n : Nat}
  {f : String} {args : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat} {resNew : Bool}

/-- `Falls` is the lexicographic order of the pair. -/
theorem falls_iff {i : Call} :
    WellFoundedRelation.rel (pair d q i sc) (m, n) ↔ Falls d q sc m n i := by
  refine (Prod.lex_def (r := (· < ·)) (s := (· < ·))).trans ?_
  dsimp only [Falls]
  omega

/-- A strict drop of `d` is enough, whatever `q` does. -/
theorem Falls.of_drop {i : Call} (h : d i sc < m) : Falls d q sc m n i := .inl h

/-! ## One lift for each clause of `CallBoundsV2` -/

/-- The clause `capture`. -/
theorem capture (h : ∀ e, Operand args e → ∀ T y,
      Falls d q sc m n (.stmt (.decl T y (some e))) ∧
        Falls d q sc m n (.stmt (.declMemory T y (some e))) ∧
        Falls d q sc m n (.stmt (.declStorage T y (some e)))) :
    ∀ e, Operand args e → ∀ T y,
      WellFoundedRelation.rel (pair d q (.stmt (.decl T y (some e))) sc) (m, n) ∧
        WellFoundedRelation.rel (pair d q (.stmt (.declMemory T y (some e))) sc) (m, n) ∧
        WellFoundedRelation.rel (pair d q (.stmt (.declStorage T y (some e))) sc) (m, n) :=
  fun e he T y => ⟨falls_iff.mpr (h e he T y).1, falls_iff.mpr (h e he T y).2.1,
    falls_iff.mpr (h e he T y).2.2⟩

/-- The clause `destination`. -/
theorem destination (h : ∀ T y, Falls d q sc m n (.stmt (.declMemory T y none))) :
    ∀ T y, WellFoundedRelation.rel (pair d q (.stmt (.declMemory T y none)) sc) (m, n) :=
  fun T y => falls_iff.mpr (h T y)

/-- The clause `memoryChain`. -/
theorem memoryChain (h : ∀ tag dst as cands, Operand args tag →
      DispatchNames as → as.length ≤ args.length →
      cands.length ≤ C.funs.length → (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) →
      Falls d q sc m n (.stmt (CallArm.memoryChain tag dst as (memoryFail sc) cands))) :
    ∀ tag dst as cands, Operand args tag →
      DispatchNames as → as.length ≤ args.length →
      cands.length ≤ C.funs.length → (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) →
      WellFoundedRelation.rel
        (pair d q (.stmt (CallArm.memoryChain tag dst as (memoryFail sc) cands)) sc) (m, n) :=
  fun tag dst as cands ht hn hl hc hs => falls_iff.mpr (h tag dst as cands ht hn hl hc hs)

/-- The clause `named`. -/
theorem named (h : ∀ g as, args = .name g :: as →
      Falls d q sc m n (.callRet g as res w false false resNew false)) :
    ∀ g as, args = .name g :: as → WellFoundedRelation.rel
      (pair d q (.callRet g as res w false false resNew false) sc) (m, n) :=
  fun g as he => falls_iff.mpr (h g as he)

/-- The clause `captured`. -/
theorem captured [FreshNames] (h : sc.top = false → ∀ a as k, args = a :: as →
      Falls d q sc m n (.stmt (candidateCall res as (seName k)))) :
    sc.top = false → ∀ a as k, args = a :: as → WellFoundedRelation.rel
      (pair d q (.stmt (candidateCall res as (seName k))) sc) (m, n) :=
  fun top a as k he => falls_iff.mpr (h top a as k he)

/-- The clause `member`. -/
theorem member (h : sc.top = false → ∀ r r' g as s, args = .field r g :: as →
      (r' = r ∨ r' = .env .selfAddress) → GeneratedExtCall r' g as s →
      Falls d q sc m n (.stmt s)) :
    sc.top = false → ∀ r r' g as s, args = .field r g :: as →
      (r' = r ∨ r' = .env .selfAddress) → GeneratedExtCall r' g as s →
      WellFoundedRelation.rel (pair d q (.stmt s) sc) (m, n) :=
  fun top r r' g as s he hr hs => falls_iff.mpr (h top r r' g as s he hr hs)

/-- The clause `candidate`. -/
theorem candidate [FreshNames] (h : sc.top = false → ∀ g as, sc.funs.any (·.1 == g) = true →
      DispatchNames as → as.length = args.length →
      Falls d q sc m n (.stmt (candidateCall res as g))) :
    sc.top = false → ∀ g as, sc.funs.any (·.1 == g) = true →
      DispatchNames as → as.length = args.length →
      WellFoundedRelation.rel (pair d q (.stmt (candidateCall res as g)) sc) (m, n) :=
  fun top g as hg hn hl => falls_iff.mpr (h top g as hg hn hl)

/-- The clause `address`. -/
theorem address (h : sc.top = false → ∀ T y,
      Falls d q sc m n (.stmt (.decl T y (some (.binop .div (.name f) (.num selShift)))))) :
    sc.top = false → ∀ T y, WellFoundedRelation.rel
      (pair d q (.stmt (.decl T y (some (.binop .div (.name f) (.num selShift))))) sc) (m, n) :=
  fun top T y => falls_iff.mpr (h top T y)

/-- The clause `selector`. -/
theorem selector (h : sc.top = false → ∀ T y a, Falls d q sc m n (.stmt (.decl T y
      (some (.binop .sub (.name f) (.binop .mul (.name a) (.num selShift))))))) :
    sc.top = false → ∀ T y a, WellFoundedRelation.rel (pair d q (.stmt (.decl T y
      (some (.binop .sub (.name f) (.binop .mul (.name a) (.num selShift)))))) sc) (m, n) :=
  fun top T y a => falls_iff.mpr (h top T y a)

/-- The clause `receiver`. -/
theorem receiver (h : sc.top = false → ∀ T y a,
      Falls d q sc m n (.stmt (.decl T y (some (.call "address" [.name a]))))) :
    sc.top = false → ∀ T y a, WellFoundedRelation.rel
      (pair d q (.stmt (.decl T y (some (.call "address" [.name a])))) sc) (m, n) :=
  fun top T y a => falls_iff.mpr (h top T y a)

/-- The clause `selectorChain`. -/
theorem selectorChain (h : sc.top = false → ∀ r sl as k s, (∀ a ∈ as, Operand args a) →
      as.length ≤ args.length → k ≤ C.funs.length → SelectorChain r sl as k s →
      Falls d q sc m n (.stmt s)) :
    sc.top = false → ∀ r sl as k s, (∀ a ∈ as, Operand args a) →
      as.length ≤ args.length → k ≤ C.funs.length → SelectorChain r sl as k s →
      WellFoundedRelation.rel (pair d q (.stmt s) sc) (m, n) :=
  fun top r sl as k s ha hl hk hs => falls_iff.mpr (h top r sl as k s ha hl hk hs)

/-! ## The condition at one parent -/

/-- **The calls that the clauses of `CallBoundsV2` name**, for the parent
`.callRet f args res w _ _ resNew _` at `sc`, each satisfying `Below`. The fields and their
premises are those of `CallBoundsV2`. No potential occurs, only raw syntax, generated names,
the scope and the number of functions of `C`. -/
structure CallClauses (C : Contract) [FreshNames] (sc : ElabScope) (f : String)
    (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat) (resNew : Bool)
    (Below : Call → Prop) : Prop where
  capture : ∀ e, Operand args e → ∀ T y,
    Below (.stmt (.decl T y (some e))) ∧ Below (.stmt (.declMemory T y (some e))) ∧
      Below (.stmt (.declStorage T y (some e)))
  destination : ∀ T y, Below (.stmt (.declMemory T y none))
  memoryChain : ∀ tag dst as cands, Operand args tag →
    DispatchNames as → as.length ≤ args.length →
    cands.length ≤ C.funs.length → (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) →
    Below (.stmt (CallArm.memoryChain tag dst as (memoryFail sc) cands))
  named : ∀ g as, args = .name g :: as → Below (.callRet g as res w false false resNew false)
  captured : sc.top = false → ∀ a as k, args = a :: as →
    Below (.stmt (candidateCall res as (seName k)))
  member : sc.top = false → ∀ r r' g as s, args = .field r g :: as →
    (r' = r ∨ r' = .env .selfAddress) → GeneratedExtCall r' g as s → Below (.stmt s)
  candidate : sc.top = false → ∀ g as, sc.funs.any (·.1 == g) = true → DispatchNames as →
    as.length = args.length → Below (.stmt (candidateCall res as g))
  address : sc.top = false → ∀ T y,
    Below (.stmt (.decl T y (some (.binop .div (.name f) (.num selShift)))))
  selector : sc.top = false → ∀ T y a, Below (.stmt (.decl T y
    (some (.binop .sub (.name f) (.binop .mul (.name a) (.num selShift))))))
  receiver : sc.top = false → ∀ T y a,
    Below (.stmt (.decl T y (some (.call "address" [.name a]))))
  selectorChain : sc.top = false → ∀ r sl as k s, (∀ a ∈ as, Operand args a) →
    as.length ≤ args.length → k ≤ C.funs.length → SelectorChain r sl as k s → Below (.stmt s)

variable [FreshNames]

/-- **The condition on `d` and `q`**: each named call falls below `(m, n)`. -/
abbrev PairFalls (C : Contract) (d q : Call → ElabScope → Nat) (sc : ElabScope) (f : String)
    (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat) (resNew : Bool)
    (m n : Nat) : Prop :=
  CallClauses C sc f args res w resNew (Falls d q sc m n)

/-- **The condition on `d` alone**: it does not rise above `m` on the named calls. -/
abbrev NoRise (C : Contract) (d : Call → ElabScope → Nat) (sc : ElabScope) (f : String)
    (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat) (resNew : Bool)
    (m : Nat) : Prop :=
  CallClauses C sc f args res w resNew fun i => d i sc ≤ m

/-- Two conditions on the named calls combine pointwise. -/
theorem CallClauses.map₂ {P Q R : Call → Prop} (h : ∀ i, P i → Q i → R i)
    (a : CallClauses C sc f args res w resNew P) (b : CallClauses C sc f args res w resNew Q) :
    CallClauses C sc f args res w resNew R where
  capture e he T y :=
    have a := a.capture e he T y
    have b := b.capture e he T y
    ⟨h _ a.1 b.1, h _ a.2.1 b.2.1, h _ a.2.2 b.2.2⟩
  destination T y := h _ (a.destination T y) (b.destination T y)
  memoryChain tag dst as cands ht hn hl hc hs :=
    h _ (a.memoryChain tag dst as cands ht hn hl hc hs)
      (b.memoryChain tag dst as cands ht hn hl hc hs)
  named g as he := h _ (a.named g as he) (b.named g as he)
  captured top x as k he := h _ (a.captured top x as k he) (b.captured top x as k he)
  member top r r' g as s he hr hs :=
    h _ (a.member top r r' g as s he hr hs) (b.member top r r' g as s he hr hs)
  candidate top g as hg hn hl := h _ (a.candidate top g as hg hn hl) (b.candidate top g as hg hn hl)
  address top T y := h _ (a.address top T y) (b.address top T y)
  selector top T y x := h _ (a.selector top T y x) (b.selector top T y x)
  receiver top T y x := h _ (a.receiver top T y x) (b.receiver top T y x)
  selectorChain top r sl as k s ha hl hk hs :=
    h _ (a.selectorChain top r sl as k s ha hl hk hs) (b.selectorChain top r sl as k s ha hl hk hs)

/-- A weaker condition on the named calls. -/
theorem CallClauses.mono {P Q : Call → Prop} (h : ∀ i, P i → Q i)
    (a : CallClauses C sc f args res w resNew P) : CallClauses C sc f args res w resNew Q :=
  a.map₂ (fun i p _ => h i p) a

/-- `CallBoundsV2` in any order is `CallClauses` at that order. -/
theorem bounds_iff_clauses {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}
    {bound : α} : CallBoundsV2 C p sc f args res w resNew bound ↔
      CallClauses C sc f args res w resNew fun i => WellFoundedRelation.rel (p i sc) bound :=
  ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩ =>
      ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩ =>
      ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩⟩

/-- **`CallBoundsV2` at the pair**, conditional on `d` and `q`, one lift for each clause. -/
theorem pair_bounds (h : PairFalls C d q sc f args res w resNew m n) :
    CallBoundsV2 C (pair d q) sc f args res w resNew (m, n) where
  capture := capture h.capture
  destination := destination h.destination
  memoryChain := memoryChain h.memoryChain
  named := named h.named
  captured := captured h.captured
  member := member h.member
  candidate := candidate h.candidate
  address := address h.address
  selector := selector h.selector
  receiver := receiver h.receiver
  selectorChain := selectorChain h.selectorChain

/-- `PairFalls` is also necessary: no weaker condition on `d` and `q` is enough. -/
theorem pair_bounds_iff : CallBoundsV2 C (pair d q) sc f args res w resNew (m, n) ↔
    PairFalls C d q sc f args res w resNew m n :=
  ⟨fun b => (bounds_iff_clauses.mp b).mono fun _ => falls_iff.mp, pair_bounds⟩

/-! ## The dispatches -/

/-- **The Call decreases of the parents that are `Outside`, at the pair and at any knot**,
conditional on `d` and `q`. -/
theorem pair_reached {k : DecodeKnot C}
    (falls : ∀ f args res w t c rn sf sc, Outside sc f c → PairFalls C d q sc f args res w rn
      (d (.callRet f args res w t c rn sf) sc) (q (.callRet f args res w t c rn sf) sc)) :
    ∀ f args res w t c rn sf sc, Outside sc f c →
      ReachedDecreases C (pair d q) k sc f args res w t c rn sf :=
  reached_of_reservesV2 fun f args res w t c rn sf sc h =>
    pair_bounds (falls f args res w t c rn sf sc h)

/-- At the measured knot this is the hypothesis `dispatch` of `RankOpen.stable_guarded`;
the other hypotheses stay open. -/
example {R : RawExpr → RawExpr → Prop} (o : RankOpen C R (pair d q))
    (trans : Transitive (Nat × Nat))
    (falls : ∀ f args res w t c rn sf sc, Outside sc f c → PairFalls C d q sc f args res w rn
      (d (.callRet f args res w t c rn sf) sc) (q (.callRet f args res w t c rn sf) sc))
    (declared : DeclaredCallValue C (pair d q)) :
    Stable (ElabV3.weightedRank C (pair d q)) (knotF C)
      (knotWith (ElabV3.weightedRank C (pair d q)) C) :=
  o.stable_guarded trans (pair_reached falls) declared

/-! ## A first component that does not rise -/

/-- **Where `d` does not rise, the bounds of `q` give the bounds of the pair.** -/
theorem pair_bounds_of_noRise (keep : NoRise C d sc f args res w resNew m)
    (b : CallBoundsV2 C q sc f args res w resNew n) :
    CallBoundsV2 C (pair d q) sc f args res w resNew (m, n) :=
  pair_bounds (keep.map₂ (fun _ h h' => .inr ⟨h, h'⟩) (bounds_iff_clauses.mp b))

/-- The same from `CallBounds`, the version for potentials in `Nat`. -/
theorem pair_bounds_of_callBounds (keep : NoRise C d sc f args res w resNew m)
    (b : CallBounds C q sc f args res w resNew n) :
    CallBoundsV2 C (pair d q) sc f args res w resNew (m, n) :=
  pair_bounds_of_noRise keep b.toV2

/-- `NoRise` is necessary for the pair, whatever `q` is. -/
theorem noRise_of_pair (b : CallBoundsV2 C (pair d q) sc f args res w resNew (m, n)) :
    NoRise C d sc f args res w resNew m :=
  (pair_bounds_iff.mp b).mono fun _ h => h.elim Nat.le_of_lt And.left

/-- **A first component that keeps the parent's value on every named call changes nothing**:
the bounds of the pair are those of `q`. -/
theorem same_bounds_iff (same : CallClauses C sc f args res w resNew fun i => d i sc = m) :
    CallBoundsV2 C (pair d q) sc f args res w resNew (m, n) ↔
      CallBoundsV2 C q sc f args res w resNew n :=
  ⟨fun b => bounds_iff_clauses.mpr <| same.map₂
      (fun _ e h => h.elim (fun l => absurd e (Nat.ne_of_lt l)) And.right) (pair_bounds_iff.mp b),
    pair_bounds_of_noRise (same.mono fun _ => Nat.le_of_eq)⟩

/-- **A constant first component gives back the bounds of `q`.** -/
theorem const_bounds_iff (a : Nat) :
    CallBoundsV2 C (pair (fun _ _ => a) q) sc f args res w resNew (a, n) ↔
      CallBoundsV2 C q sc f args res w resNew n :=
  same_bounds_iff (by constructor <;> intros <;> first | rfl | exact ⟨rfl, rfl, rfl⟩)

/-! ## Where the pair fails -/

omit [FreshNames] in
/-- **A false clause of `q` stays false for the pair.** A clause asks a decrease at the calls
`i x` with `P x`. If `q` does not drop at one of them, and `d` does not drop at that same call,
the clause fails for the pair. For a `d` with the parent's value there, `keep` is
`Nat.le_of_eq` of the equality. -/
theorem clause_fails {ι : Type} {P : ι → Prop} {i : ι → Call} {x : ι} (hx : P x)
    (keep : m ≤ d (i x) sc) (high : ¬ q (i x) sc < n) :
    ¬ ∀ x, P x → WellFoundedRelation.rel (pair d q (i x) sc) (m, n) := fun h =>
  (falls_iff.mp (h x hx)).elim (Nat.not_lt.mpr keep) fun l => high l.2

/-- `clause_fails` for the whole reserve, at a call `i` that some clause names: `gen` is a
projection of `CallClauses`. -/
theorem bounds_fail {i : Call}
    (gen : ∀ Below, CallClauses C sc f args res w resNew Below → Below i)
    (keep : m ≤ d i sc) (high : ¬ q i sc < n) :
    ¬ CallBoundsV2 C (pair d q) sc f args res w resNew (m, n) := fun b =>
  clause_fails (ι := Unit) (P := fun _ => True) (i := fun _ => i) (x := ()) trivial keep high
    fun _ _ => gen _ (bounds_iff_clauses.mp b)

/-- **What `named` asks of `d` beside the landed potential**: a strict drop from `f(f, x)` to
`f(x)`, at every `Outside` parent other than `#callValue`, since the two cost the same there
(`named_fails`). So a `d` that only does not rise is not enough. -/
theorem named_needs_drop {c t rn sf : Bool} (h : Outside sc f c) (hf : f ≠ callValueName)
    (x : String)
    (b : CallBoundsV2 C (pair d (RankPotential.potential C)) sc f [.name f, .name x] res w rn
      (pair d (RankPotential.potential C) (.callRet f [.name f, .name x] res w t c rn sf) sc)) :
    d (.callRet f [.name x] res w false false rn false) sc <
      d (.callRet f [.name f, .name x] res w t c rn sf) sc :=
  Nat.lt_of_not_le fun keep =>
    bounds_fail (fun _ g => g.named f _ rfl) keep
      (Nat.not_lt.mpr (Nat.le_of_eq (named_fails (C := C) h hf x).symm)) b

/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallLexLift.pair_bounds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pair_bounds_iff

/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallLexLift.pair_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pair_reached

/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallLexLift.pair_bounds_of_callBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pair_bounds_of_callBounds

/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallLexLift.const_bounds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms const_bounds_iff

/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallLexLift.bounds_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bounds_fail

/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallLexLift.named_needs_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms named_needs_drop

end Solidity.ElabKnotLaws.RankClosed.CallLexLift
