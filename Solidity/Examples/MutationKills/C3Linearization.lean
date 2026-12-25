import Solidity.Frontend.C3Exactness.Controls
import Solidity.Frontend.C3Exactness.GraphControls

/-!
# Mutation kills: C3 linearization

One-change mutants of the definitions of `Frontend/C3Exactness/` and of `Env.merge`,
`Env.linearizeF` and `Env.linearize`, which they describe (protocol of
`docs/audits/direction-tools/mutation-run/`).  Each theorem of the first four sections fails
under a mutant that the C3 modules accepted, or refused only by the form of a proof whose
statement stayed true; the docstrings name the mutants.

The last section holds the equivalent mutants: the changed definition gives the same results,
so no true statement about those results tells the two apart.  The theorems there say why,
or are steps of such a theorem.
-/

namespace Solidity.Examples.MutationKills.C3Linearization
open Solidity.Source Solidity.Frontend.C3Exactness
variable {α : Type}

/-! ## The producer -/

/-- `C is B, A` with `A is X`. -/
def parents : Syn .unit := graphUnit [("X", []), ("A", ["X"]), ("B", []), ("C", ["B", "A"])]

/-- **The bases' linearizations are merged before the list of direct bases**: `A`'s parent `X`
comes before the other direct base `B`.  Mutant: the direct bases are merged first
(`C, A, B, X`), changed alike in `Env.linearizeF`, `ExactLin` and `IdentityLin`. -/
theorem parents_linearize : parents.env.linearize "C" = some ["C", "A", "X", "B"] := by
  decide +kernel

/-- Two contracts, with five and with six bases that no declaration names. -/
def undeclared : Syn .unit := graphUnit
  [("P", ["a", "b", "c", "d", "e"]), ("Q", ["a", "b", "c", "d", "e", "f"])]

/-- **The merge budget of two declarations is six**: it covers five names and the end of the
merge, and no more.  Only a unit refused by `basesOK` gets there.
Mutants: the budget `n * n + 2` is `n * n + 1` or `n + 2` (first part), or `n * n + 3` (second). -/
theorem merge_budget :
    undeclared.env.linearize "P" = some ["P", "e", "d", "c", "b", "a"] ∧
      undeclared.env.linearize "Q" = none ∧ undeclared.env.basesOK = false := by
  decide +kernel

/-! ## Merge traces and common orders -/

/-- **A step keeps every active list, emptied or not.**
Mutants: `residual` also keeps the lists that were empty, or drops those it empties. -/
theorem residual_length [DecidableEq α] (ls : List (List α)) (h : α) :
    (residual ls h).length = (active ls).length := List.length_map _

/-- **The fuel bound is exact on one name**: one unit less fails.
Mutant: `fuelBound` adds two to the number of occurrences. -/
theorem fuelBound_least :
    Env.merge (fuelBound [["a"]]) [["a"]] = some ["a"] ∧
      Env.merge (fuelBound [["a"]] - 1) [["a"]] = none := by decide

/-- **A common order may hold names of no input list.**
Mutant: `CommonOrder` also asks that each of its names occurs in the input. -/
theorem common_order_concat {ls : List (List α)} {out : List α} {x : α}
    (hc : CommonOrder ls out) (hx : x ∉ out) : CommonOrder ls (out ++ [x]) :=
  ⟨List.nodup_append.mpr ⟨hc.1, List.pairwise_singleton _ _, fun _ ha _ hb he =>
      hx (List.mem_singleton.mp hb ▸ he ▸ ha)⟩,
    fun l hl => (hc.2 l hl).trans (List.sublist_append_left _ _)⟩

/-- The same on one input: `1` occurs in no list of `[[0]]`.  Same mutant. -/
theorem common_order_extra : CommonOrder ([[0]] : List (List Nat)) [0, 1] := by
  unfold CommonOrder
  decide

/-! ## Declaration positions -/

/-- A position past the declarations has the empty name.
Mutant: `nameAt` gives it another name. -/
theorem nameAt_past {E : Env} {i : Nat} (hi : E.decls.length ≤ i) : nameAt E i = "" := by
  simp only [nameAt, List.getElem?_eq_none hi, Option.map_none, Option.getD_none]

/-- **The position given to undeclared names is no graph identity.**
Mutants: `GoodId` without its bound, or with `≤` for `<`. -/
theorem sentinel_not_good (E : Env) : ¬ GoodId E E.decls.length :=
  fun h => Nat.lt_irrefl _ h.1

/-! ## The control families and units -/

/-- **The `n` blocked candidates `a` come first, then `b`.**  Mutants of `choiceFamily`: one more
blocked list, the legal head first, no blocked list. -/
theorem choiceFamily_heads (n : Nat) (a b : α) :
    (Controls.choiceFamily n a b).map List.head? = List.replicate n (some a) ++ [some b] := by
  simp only [Controls.choiceFamily, List.map_append, List.map_replicate, List.head?_cons,
    List.map_cons, List.map_nil]

/-- The family with two blocked candidates.  Mutant: its last list is `[b, a, a]`. -/
theorem choiceFamily_two (a b : α) : Controls.choiceFamily 2 a b = [[a], [a], [b, a]] := rfl

/-- `C` names `A` both directly and through `B`.
Mutant: `graphRedundant` without the direct base. -/
theorem redundant_bases :
    graphRedundant.env.bases "C" = ["A", "B"] ∧ graphRedundant.env.bases "B" = ["A"] := by
  decide +kernel

/-- The contracts of the two units with interfaces are not abstract.
Mutants: `C` of `graphMixed` is, or `A` of `graphBadInterface`. -/
theorem concrete_contracts :
    graphMixed = .unit (.cons (.interface "IA" .nil .nil)
      (.cons (.interface "IB" (graphSpecs ["IA"]) .nil)
        (.cons (.contract false "C" .none (graphSpecs ["IB"]) .nil) .nil))) ∧
      graphBadInterface = .unit (.cons (.contract false "A" .none .nil .nil)
        (.cons (.interface "I" (graphSpecs ["A"]) .nil) .nil)) := ⟨rfl, rfl⟩

/-- The resolution control is for the legacy pipeline.  Mutant: `graphSettings` is `viaIR`. -/
theorem resolution_pipeline : graphResolution.pipeline = .legacy := rfl

/-! ## Equivalent mutants -/

/-- Empty lists offer no candidate and block none.  Equivalent mutants: a step of `Trace`, or
`Obstruction`, looks for the first head in `ls` instead of `active ls`. -/
theorem first_active [DecidableEq α] (ls : List (List α)) : first (active ls) = first ls := by
  have ha : admissible (active ls) = admissible ls := by
    funext h
    apply Bool.eq_iff_iff.mpr
    rw [admissible_iff, admissible_iff]
    refine ⟨fun hm l hl hin => ?_, fun hm l hl => hm l (List.mem_filter.mp hl).1⟩
    refine hm l (List.mem_filter.mpr ⟨hl, ?_⟩) hin
    simp only [ne_eq, decide_eq_true_eq]
    rintro rfl
    cases hin
  unfold first
  rw [ha]
  clear ha
  generalize admissible ls = p
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    cases l with
    | nil => exact ih
    | cons a l => simp only [active, ne_eq, reduceCtorEq, not_false_eq_true, decide_true,
        List.filter_cons_of_pos, List.findSome?_cons] at ih ⊢; rw [ih]

/-- A chosen head is in no tail, so each list holds it at most once.  Equivalent mutant:
`Env.merge` removes one occurrence of the chosen name instead of all.  (The same change of
`residual`, which takes any name, breaks `flatten_residual`.) -/
theorem erase_first [DecidableEq α] {ls : List (List α)} {h : α} (hf : first (active ls) = some h) :
    (active ls).map (fun l => l.erase h) = residual ls h := by
  refine List.map_congr_left fun l hl => ?_
  have ht := (first_head hf).2 l hl
  cases l with
  | nil => rfl
  | cons a l =>
    have hl' : l.filter (· ≠ h) = l := (filter_head (l := l) (h := h)
      (fun hm => ht (List.mem_of_mem_drop hm))).2 ht
    by_cases ha : a = h
    · subst ha
      simp only [List.erase_cons_head, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, if_false] at hl' ⊢
      exact hl'.symm
    · rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using ha), List.filter_cons,
        if_pos (by simpa only [ne_eq, decide_eq_true_eq] using ha), hl', List.erase_of_not_mem (l := l) ht]

/-- Removing any name keeps a common order, so an obstruction after any removal was there
before.  Equivalent mutant: `Stuck.step` removes any member instead of the first legal head. -/
theorem stuck_of_residual [DecidableEq α] {ls : List (List α)} {h : α} (hs : Stuck (residual ls h)) :
    Stuck ls := by
  refine (stuck_iff_no_common_order ls).mpr fun ⟨out, hc⟩ =>
    hs.not_common_order (out.filter (· ≠ h)) ⟨List.Pairwise.filter _ hc.1, fun l hl => ?_⟩
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hl
  exact (hc.2 old (List.mem_filter.mp hold).1).filter _

/-- An obstruction does not depend on the order of the lists.  Equivalent mutant:
`GraphBlocked.merge` puts the list of direct bases before the bases' linearizations. -/
theorem stuck_append_comm [DecidableEq α] (ls ms : List (List α)) :
    Stuck (ls ++ ms) ↔ Stuck (ms ++ ls) := by
  simp only [stuck_iff_no_common_order, CommonOrder, List.mem_append, or_comm]

/-- An inheritance edge at the end of a path. -/
theorem path_concat {E : Env} {c b x : String} (hp : CyclePath E c b) (hx : x ∈ E.bases b) :
    CyclePath E c x := by
  induction hp with
  | direct hb => exact .step hb (.direct hx)
  | step hb _ ih => exact .step hb (ih hx)

/-- One unit of fuel for each declaration not yet on the path `S` that led to `c`, and one more,
is enough for whatever run succeeds. -/
theorem linearizeF_of_path {E : Env} : ∀ (m k : Nat) (c : String) (S L : List String),
    E.linearizeF m c = some L → S.Nodup →
    (∀ s ∈ S, rank E s < E.decls.length ∧ CyclePath E s c) →
    E.decls.length < k + S.length → E.linearizeF k c = some L
  | 0, _, _, _, _, h, _, _, _ => by cases h
  | m + 1, k, c, S, L, h, hn, hS, hk => by
    have hlen : S.length ≤ E.decls.length := by
      simpa only [List.length_map] using
        nodup_subset_length hn (fun s hs => rank_name_mem (hS s hs).1)
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hc : c ∉ S := fun hm => by
      rw [(hS c hm).2.linearizeF_none] at h
      cases h
    unfold Env.linearizeF at h ⊢
    simp only at h ⊢
    cases hLs : (E.bases c).reverse.mapM (E.linearizeF m) with
    | none => rw [hLs] at h; cases h
    | some Ls =>
      obtain ⟨hl, hpt⟩ := Solidity.Frontend.Static.mapM_spec hLs
      rw [hLs] at h
      rw [mapM_complete _ Ls hl fun i b Lb hb hLb => ?_]
      · exact h
      · have hb' : b ∈ E.bases c := List.mem_reverse.mp (List.mem_of_getElem? hb)
        refine linearizeF_of_path m k b (c :: S) Lb (hpt i b Lb hb hLb)
          (List.nodup_cons.mpr ⟨hc, hn⟩) (fun s hs => ?_) (by rw [List.length_cons]; omega)
        rcases List.mem_cons.mp hs with rfl | hs
        · exact ⟨rank_lt_of_base hb', .direct hb'⟩
        · exact ⟨(hS s hs).1, path_concat (hS s hs).2 hb'⟩

/-- **The recursion budget never decides**, admitted unit or not: what some depth finds,
`Env.linearize` finds.  Equivalent mutant: `Env.linearize` runs with one more unit. -/
theorem linearize_of_linearizeF {E : Env} {m : Nat} {c : String} {L : List String}
    (h : E.linearizeF m c = some L) : E.linearize c = some L :=
  linearizeF_of_path m _ c [] L h .nil (fun _ hs => by cases hs) (Nat.lt_succ_self _)

/-- The equivalence itself: one more unit of recursion changes no result. -/
theorem linearize_succ (E : Env) (c : String) :
    E.linearizeF (E.decls.length + 2) c = E.linearize c := by
  cases h : E.linearizeF (E.decls.length + 2) c with
  | some L => exact (linearize_of_linearizeF h).symm
  | none =>
    cases h' : E.linearize c with
    | none => rfl
    | some L =>
      rw [linearizeF_of_path _ (E.decls.length + 2) c [] L h' .nil (fun _ hs => by cases hs)
        (by simp only [List.length_nil]; omega)] at h
      cases h

end Solidity.Examples.MutationKills.C3Linearization

/-- info: 'Solidity.Examples.MutationKills.C3Linearization.parents_linearize' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.C3Linearization.parents_linearize
/-- info: 'Solidity.Examples.MutationKills.C3Linearization.merge_budget' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.C3Linearization.merge_budget
/-- info: 'Solidity.Examples.MutationKills.C3Linearization.residual_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.C3Linearization.residual_length
/-- info: 'Solidity.Examples.MutationKills.C3Linearization.fuelBound_least' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.C3Linearization.fuelBound_least
/-- info: 'Solidity.Examples.MutationKills.C3Linearization.common_order_concat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.C3Linearization.common_order_concat
/-- info: 'Solidity.Examples.MutationKills.C3Linearization.common_order_extra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.C3Linearization.common_order_extra
/-- info: 'Solidity.Examples.MutationKills.C3Linearization.nameAt_past' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.C3Linearization.nameAt_past
/-- info: 'Solidity.Examples.MutationKills.C3Linearization.sentinel_not_good' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.C3Linearization.sentinel_not_good
/-- info: 'Solidity.Examples.MutationKills.C3Linearization.choiceFamily_heads' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.C3Linearization.choiceFamily_heads
/-- info: 'Solidity.Examples.MutationKills.C3Linearization.choiceFamily_two' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.C3Linearization.choiceFamily_two
/-- info: 'Solidity.Examples.MutationKills.C3Linearization.redundant_bases' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.C3Linearization.redundant_bases
/-- info: 'Solidity.Examples.MutationKills.C3Linearization.concrete_contracts' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.C3Linearization.concrete_contracts
/-- info: 'Solidity.Examples.MutationKills.C3Linearization.resolution_pipeline' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.C3Linearization.resolution_pipeline
/-- info: 'Solidity.Examples.MutationKills.C3Linearization.first_active' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.C3Linearization.first_active
/-- info: 'Solidity.Examples.MutationKills.C3Linearization.erase_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.C3Linearization.erase_first
/-- info: 'Solidity.Examples.MutationKills.C3Linearization.stuck_of_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.C3Linearization.stuck_of_residual
/-- info: 'Solidity.Examples.MutationKills.C3Linearization.stuck_append_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.C3Linearization.stuck_append_comm
/-- info: 'Solidity.Examples.MutationKills.C3Linearization.path_concat' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.C3Linearization.path_concat
/-- info: 'Solidity.Examples.MutationKills.C3Linearization.linearizeF_of_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.C3Linearization.linearizeF_of_path
/-- info: 'Solidity.Examples.MutationKills.C3Linearization.linearize_of_linearizeF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.C3Linearization.linearize_of_linearizeF
/-- info: 'Solidity.Examples.MutationKills.C3Linearization.linearize_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.C3Linearization.linearize_succ
