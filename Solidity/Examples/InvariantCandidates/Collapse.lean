import Solidity.Tools.Houdini
import Solidity.Goals.InvariantCandidatesFiltered
import Solidity.Semantics.Deploy
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.Close

/-! # Invariant candidates: a chain of drops that leaves nothing

`step` shifts `c` to `b` and `b` to `a`, then sets `c` to `1`. Each of
`a == 0`, `b == 0`, `c == 0` holds after the constructor, but each is kept only
by the next one, and nothing keeps `c == 0`. The filter drops one a round.

* `round1` … `round4`, `collapses`: the rounds, evaluated in the kernel.
* `c_refused`, `b_refused`, `a_refused`: each refused obligation is false, so
  the drops are not a weakness of the oracle.
* `c_false_after_one`, `b_false_after_two`, `a_false_after_three`: the runs.
* `too_few_rounds`, `too_few_rounds_bounded`: `none` settles nothing.
* `empty_sound`, `empty_says_nothing`, `empty_needs_safety`: the empty list.
* `bounds_inductive`: with `≤ 1` candidates the goal gives an invariant. -/
namespace Solidity.Examples.InvariantCandidates.Collapse

open Solidity Solidity.Houdini
open scoped Solidity.Scoped

def C : Contract := contract!{
  uint a; uint b; uint c;
  constructor() { a = 0; b = 0; c = 0; }
  function step() public { a = b; b = c; c = 1; }
}

/-- The state variable `r`, read in the current storage. -/
def sv (r : String) (h : C.rootType r = some (.prim .uint) := by rfl) : Tm C [] (.val .uint) :=
  .app2 .find (.app0 .storage) (.app0 (.root r h))

def zero : PrimTy.uint.Denote := ⟨0, rfl⟩
def one : PrimTy.uint.Denote := ⟨1, rfl⟩
theorem one_ne_zero : one ≠ zero := by decide

/-- `r == 0` -/
def isZero (r : String) (h : C.rootType r = some (.prim .uint) := by rfl) : Spec C [] :=
  .eq (sv r h) (.app0 (.lit zero))

/-- `r <= 1` -/
def atMostOne (r : String) (h : C.rootType r = some (.prim .uint) := by rfl) : Spec C [] :=
  .eq (.app2 (.binop .le (p := .uint) rfl) (sv r h) (.app0 (.lit one)))
    (.app0 (.lit (p := .bool) true))

def S : System C := houdiniSites[C](fun _ => [])

example : S = {
  entries := [{ name := "constructor", prog := sol[C]{ constructor(); } }],
  steps := [{ name := "step", prog := sol[C]{ step(); } }] } := by rfl

/-! ## The filter -/

def cs : List (Spec C []) := [isZero "a", isZero "b", isZero "c"]

/-- The bounds join the three candidates: `a <= 1` needs `b <= 1`, which
needs `c <= 1`. -/
def ds : List (Spec C []) := cs ++ [atMostOne "a", atMostOne "b", atMostOne "c"]

macro "collapse_obligation" : tactic => `(tactic| (
  apply Proves.valid (R := .all)
  simp only [S, List.getD, List.getElem?_cons_zero, Option.getD_some, Site.establishes,
    Site.preserves, isZero, atMostOne, sv, zero, one, Spec.toFml]
  sol_prove
  all_goals sol_leaf
  all_goals sol_close))

abbrev Entry (c : Spec C []) : Prop := Spec.Valid ((S.entries.getD 0 default).establishes c)
abbrev Step (J c : Spec C []) : Prop := Spec.Valid ((S.steps.getD 0 default).preserves J c)

theorem weaken {p a b : Spec C []} {P : Prog C [] []} (ha : Spec.Valid (.imp p (.box P a)))
    (h : ∀ σ, Spec.sat σ a → Spec.sat σ b) : Spec.Valid (.imp p (.box P b)) := by
  intro σ hp
  have ha := ha σ hp
  unfold Spec.sat at ha ⊢
  cases hr : Prog.run σ P with
  | ok o => rw [hr] at ha; exact h _ ha
  | error e => rw [hr] at ha; exact ha

theorem isZero_iff {r : String} {h : C.rootType r = some (.prim .uint)} {σ : State C []} :
    Spec.sat σ (isZero r h) ↔ (sv r h).eval σ = some zero :=
  ⟨fun ⟨_, h, h'⟩ => h.trans h'.symm, fun h => ⟨zero, h, rfl⟩⟩

theorem atMostOne_of_isZero {r : String} {h : C.rootType r = some (.prim .uint)}
    {σ : State C []} (hz : Spec.sat σ (isZero r h)) : Spec.sat σ (atMostOne r h) := by
  refine ⟨true, ?_, rfl⟩
  show Op2.eval σ.glob (.binop .le (p := .uint) rfl) ((sv r h).eval σ) (some one) = some true
  rw [isZero_iff.1 hz]; rfl

theorem entry : Entry (.and (isZero "a") (.and (isZero "b") (isZero "c"))) := by
  collapse_obligation

theorem entry_a : Entry (isZero "a") := weaken entry (fun _ h => h.1)
theorem entry_b : Entry (isZero "b") := weaken entry (fun _ h => h.2.1)
theorem entry_c : Entry (isZero "c") := weaken entry (fun _ h => h.2.2)

theorem step_a : Step (isZero "b") (isZero "a") := by collapse_obligation
theorem step_b : Step (isZero "c") (isZero "b") := by collapse_obligation
theorem step_a_le : Step (atMostOne "b") (atMostOne "a") := by collapse_obligation
theorem step_b_le : Step (atMostOne "c") (atMostOne "b") := by collapse_obligation
theorem step_c_le : Step .tt (atMostOne "c") := by collapse_obligation

theorem sat_of_conj {σ : State C []} {c : Spec C []} :
    ∀ {l : List (Spec C [])}, Spec.sat σ (conj l) → c ∈ l → Spec.sat σ c
  | [_], h, hc => List.mem_singleton.1 hc ▸ h
  | _ :: _ :: _, h, hc => (List.mem_cons.1 hc).elim (· ▸ h.1) (sat_of_conj h.2)

/-- A step proved from one candidate is preserved from any list with it. -/
theorem preserve_of {l : List (Spec C [])} {ks : List Nat} {i j : Nat}
    (h : Step (cand l j) (cand l i)) (hj : j ∈ ks) :
    Spec.Valid (Ob.spec S l (.preserve 0 ks i)) :=
  fun σ hσ => h σ ⟨hσ.1, sat_of_conj hσ.2 (List.mem_map_of_mem hj)⟩

/-- The last two are the safety of the empty list: past the end, `cand` is `true`. -/
def proved : List Ob :=
  [.establish 0 0, .establish 0 1, .establish 0 2,
   .preserve 0 [0, 1, 2] 0, .preserve 0 [0, 1, 2] 1, .preserve 0 [0, 1] 0,
   .establish 0 3, .preserve 0 [] 3]

theorem proved_valid : ∀ o ∈ proved, Spec.Valid (o.spec S cs) := by
  simp only [proved, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨entry_a, entry_b, entry_c, preserve_of (j := 1) step_a (by decide),
    preserve_of (j := 2) step_b (by decide), preserve_of (j := 1) step_a (by decide),
    weaken entry_a (fun _ _ => trivial), weaken step_c_le (fun _ _ => trivial)⟩

/-- Every obligation of the rounds that is true; `c_refused`, `b_refused` and
`a_refused` refute the others. -/
def O : Oracle Spec.Valid S cs :=
  .certified proved proved_valid

/-- Round 1 drops `c == 0`, at `step`. -/
theorem round1 : [0, 1, 2].filter (keeps O [0, 1, 2]) = [0, 1] ∧
    failures O [0, 1, 2] = [.preserve 0 [0, 1, 2] 2] := by decide +kernel

/-- Round 2 drops `b == 0`, which `c == 0` kept. -/
theorem round2 : [0, 1].filter (keeps O [0, 1]) = [0] ∧
    failures O [0, 1] = [.preserve 0 [0, 1] 1] := by decide +kernel

/-- Round 3 drops `a == 0`, which `b == 0` kept. -/
theorem round3 : [0].filter (keeps O [0]) = [] ∧
    failures O [0] = [.preserve 0 [0] 0] := by decide +kernel

/-- The empty list is a fixed point, and its own safety obligation is proved. -/
theorem round4 : [].filter (keeps O []) = [] ∧ keeps O [] cs.length = true := by decide +kernel

theorem collapses : filter O 3 = some [] := by decide +kernel

/-! ## The runs -/

/-- The state after deploying and running `P`, if it returns. -/
def after (P : Prog C [] []) : Option (State C []) := (Contract.deployT C P {}).toOption

/-- The values of `a`, `b` and `c`. -/
def abc (σ : State C []) : List (Option PrimTy.uint.Denote) :=
  [(sv "a").eval σ, (sv "b").eval σ, (sv "c").eval σ]

theorem run0 : (after sol[C]{ constructor(); }).map abc =
    some [some zero, some zero, some zero] := by decide +kernel
theorem run1 : (after sol[C]{ constructor(); step(); }).map abc =
    some [some zero, some zero, some one] := by decide +kernel
theorem run2 : (after sol[C]{ constructor(); step(); step(); }).map abc =
    some [some zero, some one, some one] := by decide +kernel
theorem run3 : (after sol[C]{ constructor(); step(); step(); step(); }).map abc =
    some [some one, some one, some one] := by decide +kernel

theorem c_false_after_one : ∃ σ, after sol[C]{ constructor(); step(); } = some σ ∧
    ¬ Spec.sat σ (isZero "c") := by
  obtain ⟨σ, h, e⟩ := Option.map_eq_some_iff.1 run1
  simp only [abc, List.cons.injEq] at e
  exact ⟨σ, h, by simp [isZero_iff, e.2.2.1, one_ne_zero]⟩

theorem b_false_after_two : ∃ σ, after sol[C]{ constructor(); step(); step(); } = some σ ∧
    ¬ Spec.sat σ (isZero "b") := by
  obtain ⟨σ, h, e⟩ := Option.map_eq_some_iff.1 run2
  simp only [abc, List.cons.injEq] at e
  exact ⟨σ, h, by simp [isZero_iff, e.2.1, one_ne_zero]⟩

theorem a_false_after_three :
    ∃ σ, after sol[C]{ constructor(); step(); step(); step(); } = some σ ∧
      ¬ Spec.sat σ (isZero "a") := by
  obtain ⟨σ, h, e⟩ := Option.map_eq_some_iff.1 run3
  simp only [abc, List.cons.injEq] at e
  exact ⟨σ, h, by simp [isZero_iff, e.1, one_ne_zero]⟩

/-! ## The refused obligations are false

Each uses the reachable state in which the current list still holds. -/

/-- `step` run once more after `P`. -/
def stepAfter (P : Prog C [] []) : Option (State C []) :=
  (after P).bind fun σ => (Prog.run σ sol[C]{ step(); }).toOption.map (·.st)

theorem refuted {P : Prog C [] []} {v w : List (Option PrimTy.uint.Denote)} {ks : List Nat}
    {i : Nat} (hv : (after P).map abc = some v) (hw : (stepAfter P).map abc = some w)
    (hJ : ∀ σ, abc σ = v → Spec.sat σ (conjAt cs ks))
    (hc : ∀ σ, abc σ = w → ¬ Spec.sat σ (cand cs i)) :
    ¬ Spec.Valid (Ob.spec S cs (.preserve 0 ks i)) := by
  intro h
  obtain ⟨σ, hσ, e⟩ := Option.map_eq_some_iff.1 hv
  obtain ⟨τ, hτ, e'⟩ := Option.map_eq_some_iff.1 hw
  have h := h σ ⟨trivial, hJ σ e⟩
  simp only [stepAfter, hσ, Option.bind_some] at hτ
  change (match Prog.run σ sol[C]{ step(); } with
    | .ok o => Spec.sat o.st (cand cs i) | .error e => e ≠ .panic) at h
  cases hr : Prog.run σ sol[C]{ step(); } with
  | error _ => simp [hr, Except.toOption] at hτ
  | ok o =>
    simp only [hr, Except.toOption, Option.map_some, Option.some.injEq] at hτ h
    exact hc τ e' (hτ ▸ h)

macro "collapse_values" : tactic => `(tactic| (
  intro σ e
  simp only [abc, List.cons.injEq] at e
  simp [conjAt, conj, cand, cs, Spec.sat, isZero_iff, e, one_ne_zero]))

theorem c_refused : ¬ Spec.Valid (Ob.spec S cs (.preserve 0 [0, 1, 2] 2)) :=
  refuted run0 (w := [some zero, some zero, some one]) (by decide +kernel)
    (by collapse_values) (by collapse_values)

theorem b_refused : ¬ Spec.Valid (Ob.spec S cs (.preserve 0 [0, 1] 1)) :=
  refuted run1 (w := [some zero, some one, some one]) (by decide +kernel)
    (by collapse_values) (by collapse_values)

theorem a_refused : ¬ Spec.Valid (Ob.spec S cs (.preserve 0 [0] 0)) :=
  refuted run2 (w := [some one, some one, some one]) (by decide +kernel)
    (by collapse_values) (by collapse_values)

/-! ## The empty list -/

/-- `filter_sound` at the empty list: the conjunction is `true`, and its
inductiveness says only that neither the constructor nor `step` panics. -/
theorem empty_sound : Inductive Spec.Valid S .tt :=
  (filter_sound (fun _ _ _ _ => sat_boxAnd) O collapses).2

/-- It says nothing of the variables: it holds after three calls, where all
three candidates are false. -/
theorem empty_says_nothing : ∃ σ, after sol[C]{ constructor(); step(); step(); step(); } =
    some σ ∧ Spec.sat σ (conj (kept cs [])) ∧ ∀ c ∈ cs, ¬ Spec.sat σ c := by
  obtain ⟨σ, h, e⟩ := Option.map_eq_some_iff.1 run3
  simp only [abc, List.cons.injEq] at e
  exact ⟨σ, h, trivial, by simp [cs, isZero_iff, e, one_ne_zero]⟩

/-- A system whose step always panics. -/
def panics : System C := .ofLoop .nil sol[C]{ assert(false); } .tt

/-- Why the goal asks for `ks ≠ []`: it reads the safety of each site from a
kept candidate's obligation, and the empty list has none. Here the rounds alone
reach the empty list, whose conjunction is not inductive; only the extra check
in `filter`, which `filter_sound` uses, refuses it. -/
theorem empty_needs_safety (O' : Oracle Spec.Valid panics []) (n : Nat) :
    filterFrom O' n [] = some [] ∧ ¬ Inductive Spec.Valid panics .tt ∧ filter O' n = none := by
  have hr : filterFrom O' n [] = some [] := by cases n <;> rfl
  have hp : ¬ Inductive Spec.Valid panics .tt := by
    intro h
    have h := h.2 _ (List.mem_singleton_self _) (State.init C) ⟨trivial, trivial⟩
    have e : (match Prog.run (State.init C) sol[C]{ assert(false); } with
      | .error .panic => true | _ => false) = true := by decide +kernel
    change (match Prog.run (State.init C) sol[C]{ assert(false); } with
      | .ok _ => True | .error e => e ≠ .panic) at h
    split at e <;> simp_all
  refine ⟨hr, hp, ?_⟩
  cases hf : filter O' n with
  | none => rfl
  | some ks =>
    have : ks = [] := by
      have := (filter_sound (fun _ _ _ _ => sat_boxAnd) O' hf).1
      cases ks with
      | nil => rfl
      | cons k _ => exact absurd (this k (List.mem_cons_self ..)) (Nat.not_lt_zero k)
    subst this
    exact absurd (filter_sound (fun _ _ _ _ => sat_boxAnd) O' hf).2 hp

/-! ## Bounds that are inductive -/

def provedBounds : List Ob :=
  [.establish 0 0, .establish 0 1, .establish 0 2, .establish 0 3, .establish 0 4, .establish 0 5] ++
  ([[0, 1, 2, 3, 4, 5], [0, 1, 3, 4, 5], [0, 3, 4, 5], [3, 4, 5]].flatMap fun ks =>
    [.preserve 0 ks 3, .preserve 0 ks 4, .preserve 0 ks 5]) ++
  [.preserve 0 [0, 1, 2, 3, 4, 5] 0, .preserve 0 [0, 1, 2, 3, 4, 5] 1, .preserve 0 [0, 1, 3, 4, 5] 0]

theorem bounds_valid {ks : List Nat} (h4 : 4 ∈ ks) (h5 : 5 ∈ ks) :
    ∀ o ∈ [Ob.preserve 0 ks 3, .preserve 0 ks 4, .preserve 0 ks 5], Spec.Valid (o.spec S ds) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨preserve_of (j := 4) step_a_le h4, preserve_of (j := 5) step_b_le h5,
    fun σ h => step_c_le σ ⟨h.1, trivial⟩⟩

theorem provedBounds_valid : ∀ o ∈ provedBounds, Spec.Valid (o.spec S ds) := by
  intro o ho
  simp only [provedBounds, List.mem_append, List.mem_flatMap] at ho
  rcases ho with (ho | ho) | ho
  · revert o
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨entry_a, entry_b, entry_c, weaken entry_a (fun _ => atMostOne_of_isZero),
      weaken entry_b (fun _ => atMostOne_of_isZero), weaken entry_c (fun _ => atMostOne_of_isZero)⟩
  · obtain ⟨ks, hk, ho⟩ := ho
    have h : ∀ ks ∈ [[0, 1, 2, 3, 4, 5], [0, 1, 3, 4, 5], [0, 3, 4, 5], [3, 4, 5]],
      4 ∈ ks ∧ 5 ∈ ks := by decide
    exact bounds_valid (h ks hk).1 (h ks hk).2 o ho
  · revert o
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨preserve_of (j := 1) step_a (by decide), preserve_of (j := 2) step_b (by decide),
      preserve_of (j := 1) step_a (by decide)⟩

def OB : Oracle Spec.Valid S ds := .certified provedBounds provedBounds_valid

theorem bounds_kept : filter OB 4 = some [3, 4, 5] := by decide +kernel

/-- The goal at the kept list. -/
theorem bounds_inductive : Inductive Spec.Valid S
    (.and (atMostOne "a") (.and (atMostOne "b") (atMostOne "c"))) :=
  ((show Goals.invariantCandidatesFiltered from invariant_candidates_filtered).1
    C S ds OB 4 [3, 4, 5] bounds_kept (List.cons_ne_nil _ _)).2

/-! ## Too few rounds -/

/-- Two rounds stop at `[a == 0]`, not yet a fixed point, and return `none`.
The survivor is not an invariant: `none` proves nothing of it. -/
theorem too_few_rounds : filter O 2 = none ∧ ¬ Inductive Spec.Valid S (isZero "a") :=
  ⟨by decide +kernel, fun h => a_refused (h.2 _ (List.mem_singleton_self _))⟩

/-- Nor does `none` say that no list would be kept: with the bounds three
rounds are too few, and a fourth finds an invariant. -/
theorem too_few_rounds_bounded : filter OB 3 = none ∧ filter OB 4 = some [3, 4, 5] :=
  ⟨by decide +kernel, bounds_kept⟩

/-- info: 'Solidity.Examples.InvariantCandidates.Collapse.collapses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms collapses

/--
info: 'Solidity.Examples.InvariantCandidates.Collapse.a_false_after_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms a_false_after_three

/-- info: 'Solidity.Examples.InvariantCandidates.Collapse.a_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a_refused

/-- info: 'Solidity.Examples.InvariantCandidates.Collapse.empty_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms empty_sound

/--
info: 'Solidity.Examples.InvariantCandidates.Collapse.empty_needs_safety' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms empty_needs_safety

/--
info: 'Solidity.Examples.InvariantCandidates.Collapse.bounds_inductive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms bounds_inductive

/--
info: 'Solidity.Examples.InvariantCandidates.Collapse.too_few_rounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms too_few_rounds

/--
info: 'Solidity.Examples.InvariantCandidates.Collapse.too_few_rounds_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms too_few_rounds_bounded

end Solidity.Examples.InvariantCandidates.Collapse
