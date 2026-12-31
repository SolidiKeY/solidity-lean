import Solidity.Goals.InvariantCandidatesFiltered
import Solidity.Examples.Tactics.Houdini

/-!
# The invariant filter returns a real invariant

Witnesses for `Goals.invariantCandidatesFiltered`, on the contract and the sites of
`Examples/Tactics/Houdini.lean` (`C`, `S`: the constructor and three functions). That file
keeps one of three candidates; here five candidates leave a conjunction of three, and
`z == 1`, not inductive alone (`z1_not_inductive`), stays because `w == 0` does.

* Hypotheses: `O` and `OC` (oracles whose accepted obligations are all derived), `filter_keeps`,
  `filter_keepsC`; the goal at them is `kept_inductive`, `kept_inductiveC`.
* Kept and dropped: `kept_not_tautology`, `dropped`. `rejected` lists the obligations the
  oracle refuses on the way, and both are really invalid, with callbacks too:
  `z2_not_established`, `x0_not_preserved` (and `C` versions).
* Broken by a step: `set_breaks_x0`, from the deployed state.
* The conjunction says something: `kept_holds_deployed`, `kept_false_somewhere`.
* Each hypothesis: without a sound oracle, `unsound_oracle`, `unsound_oracleC`; without the
  filter's answer, `not_an_answer`, `not_an_answerC`. No instance exists for `ks ≠ []`: the
  conclusion holds without it (`filter_sound`, in `Tools/Houdini.lean`, stated here at `[]` as
  `nonempty_unneeded`, `nonempty_unneededC`; `empty_answer` is a run that returns `[]`).
-/
namespace Solidity.Examples.NonVacuity.InvariantFilter

open Solidity Solidity.Houdini
open Solidity.Examples.Tactics.Houdini (C S sv lit)

def x0 : Spec C [] := .eq (sv "x") (lit 0)
def z2 : Spec C [] := .eq (sv "z") (lit 2)

/-- `x == y`, `z == 2`, `z == 1`, `w == 0`, `x == 0`. -/
def cs : List (Spec C []) :=
  [.eq (sv "x") (sv "y"), z2, .eq (sv "z") (lit 1), .eq (sv "w") (lit 0), x0]

/-- `x == y && z == 1 && w == 0`. -/
def J : Spec C [] := conj (kept cs [0, 2, 3])

/-! ## The hypotheses -/

/-- Round one: every candidate but `z == 2` passes. -/
def roundOne : List Ob :=
  [.establish 0 0, .establish 0 2, .establish 0 3, .establish 0 4,
   .preserve 0 [0, 1, 2, 3, 4] 0, .preserve 1 [0, 1, 2, 3, 4] 0, .preserve 2 [0, 1, 2, 3, 4] 0,
   .preserve 0 [0, 1, 2, 3, 4] 2, .preserve 1 [0, 1, 2, 3, 4] 2, .preserve 2 [0, 1, 2, 3, 4] 2,
   .preserve 0 [0, 1, 2, 3, 4] 3, .preserve 1 [0, 1, 2, 3, 4] 3, .preserve 2 [0, 1, 2, 3, 4] 3,
   .preserve 0 [0, 1, 2, 3, 4] 4, .preserve 1 [0, 1, 2, 3, 4] 4, .preserve 2 [0, 1, 2, 3, 4] 4]

/-- Round two: every candidate left but `x == 0` passes. -/
def roundTwo : List Ob :=
  [.preserve 0 [0, 2, 3, 4] 0, .preserve 1 [0, 2, 3, 4] 0, .preserve 2 [0, 2, 3, 4] 0,
   .preserve 0 [0, 2, 3, 4] 2, .preserve 1 [0, 2, 3, 4] 2, .preserve 2 [0, 2, 3, 4] 2,
   .preserve 0 [0, 2, 3, 4] 3, .preserve 1 [0, 2, 3, 4] 3, .preserve 2 [0, 2, 3, 4] 3,
   .preserve 0 [0, 2, 3, 4] 4, .preserve 2 [0, 2, 3, 4] 4]

/-- Round three: the three left pass. -/
def roundThree : List Ob :=
  [.preserve 0 [0, 2, 3] 0, .preserve 1 [0, 2, 3] 0, .preserve 2 [0, 2, 3] 0,
   .preserve 0 [0, 2, 3] 2, .preserve 1 [0, 2, 3] 2, .preserve 2 [0, 2, 3] 2,
   .preserve 0 [0, 2, 3] 3, .preserve 1 [0, 2, 3] 3, .preserve 2 [0, 2, 3] 3]

def proved : List Ob := roundOne ++ (roundTwo ++ roundThree)

local macro "filter_obligation" : tactic => `(tactic| (
  simp only [Ob.spec, S, cs, z2, x0, cand, conjAt, conj, List.map, List.getD, Site.establishes,
    Site.preserves, sv, lit, Spec.toFml]
  sol_prove
  all_goals sol_leaf
  all_goals sol_close))

theorem roundOne_derived : ∀ o ∈ roundOne, Proves C .all [] .nil (o.spec S cs).toFml := by
  intro o ho
  simp only [roundOne, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
    filter_obligation

theorem roundTwo_derived : ∀ o ∈ roundTwo, Proves C .all [] .nil (o.spec S cs).toFml := by
  intro o ho
  simp only [roundTwo, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    filter_obligation

theorem roundThree_derived : ∀ o ∈ roundThree, Proves C .all [] .nil (o.spec S cs).toFml := by
  intro o ho
  simp only [roundThree, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    filter_obligation

theorem proved_derived : ∀ o ∈ proved, Proves C .all [] .nil (o.spec S cs).toFml := fun o ho =>
  (List.mem_append.1 ho).elim (roundOne_derived o) fun ho =>
    (List.mem_append.1 ho).elim (roundTwo_derived o) (roundThree_derived o)

/-- An oracle that accepts exactly the derived obligations. -/
def O : Oracle Spec.Valid S cs := .proves .all proved proved_derived

theorem filter_keeps : filter O 3 = some [0, 2, 3] := by decide +kernel

theorem proved_derivedC (I : Invariant C) (pay : Bool) :
    ∀ o ∈ proved, ProvesC I.fml pay [] .nil (o.spec S cs).toFml := by
  have h : ∀ o ∈ proved, (o.spec S cs).toFml.callsBack pay = false := by
    cases pay <;> decide +kernel
  exact fun o ho => .plain (proved_derived o ho) (h o ho)

def OC (I : Invariant C) (pay : Bool) : Oracle (fun φ => Spec.ValidC I φ pay) S cs :=
  .provesC I pay proved (proved_derivedC I pay)

theorem filter_keepsC (I : Invariant C) (pay : Bool) : filter (OC I pay) 3 = some [0, 2, 3] :=
  filter_keeps

/-- The goal's first half, at these hypotheses. -/
theorem kept_inductive : Inductive Spec.Valid S J :=
  have goal : Goals.invariantCandidatesFiltered := invariant_candidates_filtered
  (goal.1 C S cs O 3 _ filter_keeps (List.cons_ne_nil _ _)).2

/-- The goal's second half, under every callback invariant. -/
theorem kept_inductiveC (I : Invariant C) (pay : Bool) :
    Inductive (fun φ => Spec.ValidC I φ pay) S J :=
  have goal : Goals.invariantCandidatesFiltered := invariant_candidates_filtered
  (goal.2 C I pay S cs (OC I pay) 3 _ (filter_keepsC I pay) (List.cons_ne_nil _ _)).2

/-! ## Runs of the sites -/

/-- The state `P` ends in from `σ`, or `σ` where it halts. -/
def after (σ : State C []) (P : Prog C [] []) : State C [] :=
  match Prog.run σ P with
  | .ok o => o.st
  | .error _ => σ

/-- The state the constructor leaves. -/
def deployed : State C [] := after (State.init C) sol[C]{ constructor(); }

/-- `x = 1` from the deployed state: `x != y`. -/
def skewed : State C [] := after deployed sol[C]{ x = 1; }

/-- The value of `t` in `σ`, as an integer. -/
def val (σ : State C []) (t : Tm C [] (.val .uint)) : Option Int := (t.eval σ).map Subtype.val

theorem val_eq {σ : State C []} {a b : Tm C [] (.val .uint)} (h : Spec.sat σ (.eq a b)) :
    val σ a = val σ b := by
  obtain ⟨v, ha, hb⟩ := h
  rw [val, val, ha, hb]

/-- An obligation valid with callbacks is valid, where `p` and `c` call nobody back. -/
theorem valid_of_callback {I : Invariant C} {pay : Bool} {p c : Spec C []} {P : Prog C [] []}
    (hp : p.toFml.callsBack pay = false) (hc : c.toFml.callsBack pay = false)
    (h : Spec.ValidC I (.imp p (.box P c)) pay) : Spec.Valid (.imp p (.box P c)) :=
  (Spec.valid_iff _).2 (valid_of_validC ((Spec.validC_iff I _ pay).1 h) hp hc)

/-! ## Kept and dropped candidates -/

/-- No kept candidate holds in every state. -/
theorem kept_not_tautology : ∀ c ∈ kept cs [0, 2, 3], ¬ Spec.Valid c := by
  intro c hc h
  simp only [kept, cs, cand, List.map, List.getD, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact absurd (val_eq (h skewed)) (by decide +kernel)
  · exact absurd (val_eq (h (State.init C))) (by decide +kernel)
  · exact absurd (val_eq (h (after deployed sol[C]{ w = 1; }))) (by decide +kernel)

/-- The candidates `z == 2` and `x == 0` are not in the answer. -/
theorem dropped : ∀ ks, filter O 3 = some ks → 1 ∉ ks ∧ 4 ∉ ks := by
  intro ks h
  cases filter_keeps.symm.trans h
  decide

/-- **`set()` breaks `x == 0`**: from the deployed state, where the kept conjunction and
`x == 0` hold, it returns, and `x == 0` is false. -/
theorem set_breaks_x0 : Spec.sat deployed (.and J x0) ∧
    ∃ o, Prog.run deployed sol[C]{ set(); } = .ok o ∧ ¬ Spec.sat o.st x0 :=
  ⟨⟨⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩, ⟨_, rfl, rfl⟩⟩, _, rfl,
    fun h => absurd (val_eq h) (by decide +kernel)⟩

/-- The obligations `O` refuses: `z == 2` after the constructor in round one, `x == 0` after
`set()` in round two. -/
theorem rejected : failures O [0, 1, 2, 3, 4] = [.establish 0 1] ∧
    failures O [0, 2, 3, 4] = [.preserve 1 [0, 2, 3, 4] 4] ∧ failures O [0, 2, 3] = [] := by
  decide +kernel

theorem z2_not_established : ¬ Spec.Valid (Ob.spec S cs (.establish 0 1)) := fun h =>
  absurd (val_eq (h (State.init C) trivial)) (by decide +kernel)

/-- `set()` does not preserve `x == 0`, assuming every candidate left in round two. -/
theorem x0_not_preserved : ¬ Spec.Valid (Ob.spec S cs (.preserve 1 [0, 2, 3, 4] 4)) := by
  intro h
  obtain ⟨⟨⟨hxy, hz, hw⟩, hx0⟩, o, hr, hx⟩ := set_breaks_x0
  have h : Spec.sat deployed (.box sol[C]{ set(); } x0) := h deployed ⟨trivial, hxy, hz, hw, hx0⟩
  simp only [Spec.sat, hr] at h
  exact hx h

theorem z2_not_establishedC (I : Invariant C) (pay : Bool) :
    ¬ Spec.ValidC I (Ob.spec S cs (.establish 0 1)) pay := fun h =>
  z2_not_established (valid_of_callback (by cases pay <;> decide +kernel)
    (by cases pay <;> decide +kernel) h)

theorem x0_not_preservedC (I : Invariant C) (pay : Bool) :
    ¬ Spec.ValidC I (Ob.spec S cs (.preserve 1 [0, 2, 3, 4] 4)) pay := fun h =>
  x0_not_preserved (valid_of_callback (by cases pay <;> decide +kernel)
    (by cases pay <;> decide +kernel) h)

/-- `z == 1` alone is not inductive: `poke()` breaks it where `w == 1`. -/
theorem z1_not_inductive : ¬ Inductive Spec.Valid S (conj (kept cs [2])) := fun h =>
  absurd (val_eq (h.2 _ (.tail _ (.tail _ (.head _))) (after deployed sol[C]{ w = 1; })
    ⟨trivial, _, rfl, rfl⟩)) (by decide +kernel)

/-! ## The kept conjunction says something -/

theorem kept_holds_deployed : Spec.sat deployed J := set_breaks_x0.1.1

theorem kept_false_somewhere : ∃ σ, ¬ Spec.sat σ J :=
  ⟨skewed, fun h => absurd (val_eq h.1) (by decide +kernel)⟩

/-! ## Each hypothesis -/

/-- Inductive with callbacks is inductive without, where `K` calls nobody back. -/
theorem inductive_of_callback {I : Invariant C} {pay : Bool} {K : Spec C []}
    (hK : K.toFml.callsBack pay = false)
    (h : Inductive (fun φ => Spec.ValidC I φ pay) S K) : Inductive Spec.Valid S K := by
  have hpre : ∀ s ∈ S.entries ++ S.steps, s.pre = .tt := by
    simp [S]
  refine ⟨fun s hs => valid_of_callback ?_ hK (h.1 s hs),
    fun s hs => valid_of_callback ?_ hK (h.2 s hs)⟩
  · rw [hpre s (List.mem_append_left _ hs)]; rfl
  · rw [hpre s (List.mem_append_right _ hs)]
    simp only [Spec.toFml, Fml.callsBack, hK, Bool.or_false]

/-- All five candidates together are not inductive. -/
theorem all_not_inductive : ¬ Inductive Spec.Valid S (conj (kept cs [0, 1, 2, 3, 4])) := fun h =>
  absurd (val_eq (h.1 _ (.head _) (State.init C) trivial).2.1) (by decide +kernel)

/-- `x == 0` alone is not inductive. -/
theorem x0_not_inductive : ¬ Inductive Spec.Valid S (conj (kept cs [4])) := by
  intro h
  obtain ⟨hσ, o, hr, hx⟩ := set_breaks_x0
  have h := h.2 ⟨"set", .tt, sol[C]{ set(); }⟩ (.tail _ (.head _)) deployed ⟨trivial, hσ.2⟩
  simp only [Spec.sat, hr] at h
  exact hx h

/-- An oracle that accepts everything: sound only for the predicate `True`. -/
def yes : Oracle (fun _ => True) S cs := ⟨fun _ => true, fun _ _ => trivial⟩

/-- **Without a sound oracle**: the answers of `yes` are not all valid, the filter returns a
nonempty list from them, and its conjunction is not inductive. -/
theorem unsound_oracle : (¬ ∀ o, yes.check o = true → Spec.Valid (o.spec S cs)) ∧
    ∃ ks, filter yes 1 = some ks ∧ ks ≠ [] ∧
      ¬ Inductive Spec.Valid S (conj (kept cs ks)) :=
  ⟨fun h => z2_not_established (h _ rfl), _, by decide +kernel, List.cons_ne_nil _ _, all_not_inductive⟩

theorem unsound_oracleC (I : Invariant C) (pay : Bool) :
    (¬ ∀ o, yes.check o = true → Spec.ValidC I (o.spec S cs) pay) ∧
    ∃ ks, filter yes 1 = some ks ∧ ks ≠ [] ∧
      ¬ Inductive (fun φ => Spec.ValidC I φ pay) S (conj (kept cs ks)) :=
  ⟨fun h => z2_not_establishedC I pay (h _ rfl), _, by decide +kernel, List.cons_ne_nil _ _,
    fun h => all_not_inductive (inductive_of_callback (by cases pay <;> decide +kernel) h)⟩

/-- **Without the filter's answer**: `[4]` is nonempty, no number of rounds returns it, and
`x == 0` is not inductive. -/
theorem not_an_answer : (∀ n, filter O n ≠ some [4]) ∧ [4] ≠ [] ∧
    ¬ Inductive Spec.Valid S (conj (kept cs [4])) :=
  ⟨fun _ h => x0_not_inductive (filter_inductive (fun _ _ _ _ => sat_boxAnd) O h
    (List.cons_ne_nil _ _)).2, List.cons_ne_nil _ _, x0_not_inductive⟩

theorem not_an_answerC (I : Invariant C) (pay : Bool) :
    (∀ n, filter (OC I pay) n ≠ some [4]) ∧ [4] ≠ [] ∧
    ¬ Inductive (fun φ => Spec.ValidC I φ pay) S (conj (kept cs [4])) := by
  have hn : ¬ Inductive (fun φ => Spec.ValidC I φ pay) S (conj (kept cs [4])) := fun h =>
    x0_not_inductive (inductive_of_callback (by cases pay <;> decide +kernel) h)
  exact ⟨fun _ h => hn (filter_inductive (fun _ _ _ _ => satC_boxAnd) (OC I pay) h
    (List.cons_ne_nil _ _)).2, List.cons_ne_nil _ _, hn⟩

/-- **`ks ≠ []` has no failing instance**: the first half's conclusion holds without it. -/
theorem nonempty_unneeded {C : Contract} {S : System C} {cs : List (Spec C [])}
    (O : Oracle Spec.Valid S cs) {n : Nat} (h : filter O n = some []) :
    (∀ i ∈ ([] : List Nat), i < cs.length) ∧ Inductive Spec.Valid S (conj (kept cs [])) :=
  filter_sound (fun _ _ _ _ => sat_boxAnd) O h

/-- The same for the second half. -/
theorem nonempty_unneededC {C : Contract} {I : Invariant C} {pay : Bool} {S : System C}
    {cs : List (Spec C [])} (O : Oracle (fun φ => Spec.ValidC I φ pay) S cs) {n : Nat}
    (h : filter O n = some []) : (∀ i ∈ ([] : List Nat), i < cs.length) ∧
      Inductive (fun φ => Spec.ValidC I φ pay) S (conj (kept cs [])) :=
  filter_sound (fun _ _ _ _ => satC_boxAnd) O h

/-- A run where `ks ≠ []` fails: from `z == 2` alone nothing is left. -/
theorem empty_answer : filter (Oracle.walk (.plain .all 4000) S [z2]) 1 = some [] := by
  decide +kernel

/-! ## Axioms -/

/-- info: 'Solidity.Examples.NonVacuity.InvariantFilter.kept_inductive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kept_inductive

/-- info: 'Solidity.Examples.NonVacuity.InvariantFilter.kept_inductiveC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms kept_inductiveC

/-- info: 'Solidity.Examples.NonVacuity.InvariantFilter.filter_keepsC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms filter_keepsC

/-- info: 'Solidity.Examples.NonVacuity.InvariantFilter.kept_not_tautology' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms kept_not_tautology

/-- info: 'Solidity.Examples.NonVacuity.InvariantFilter.dropped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dropped

/-- info: 'Solidity.Examples.NonVacuity.InvariantFilter.set_breaks_x0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms set_breaks_x0

/-- info: 'Solidity.Examples.NonVacuity.InvariantFilter.x0_not_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms x0_not_preserved

/-- info: 'Solidity.Examples.NonVacuity.InvariantFilter.z2_not_established' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms z2_not_established

/-- info: 'Solidity.Examples.NonVacuity.InvariantFilter.kept_false_somewhere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms kept_false_somewhere

/-- info: 'Solidity.Examples.NonVacuity.InvariantFilter.unsound_oracle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unsound_oracle

/-- info: 'Solidity.Examples.NonVacuity.InvariantFilter.unsound_oracleC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms unsound_oracleC

/-- info: 'Solidity.Examples.NonVacuity.InvariantFilter.not_an_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_an_answer

/-- info: 'Solidity.Examples.NonVacuity.InvariantFilter.not_an_answerC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_an_answerC

/-- info: 'Solidity.Examples.NonVacuity.InvariantFilter.nonempty_unneeded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms nonempty_unneeded

/-- info: 'Solidity.Examples.NonVacuity.InvariantFilter.nonempty_unneededC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms nonempty_unneededC

/-- info: 'Solidity.Examples.NonVacuity.InvariantFilter.empty_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms empty_answer

/-- info: 'Solidity.Examples.NonVacuity.InvariantFilter.rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rejected

/-- info: 'Solidity.Examples.NonVacuity.InvariantFilter.z2_not_establishedC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms z2_not_establishedC

/-- info: 'Solidity.Examples.NonVacuity.InvariantFilter.x0_not_preservedC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms x0_not_preservedC

/-- info: 'Solidity.Examples.NonVacuity.InvariantFilter.z1_not_inductive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms z1_not_inductive

end Solidity.Examples.NonVacuity.InvariantFilter
