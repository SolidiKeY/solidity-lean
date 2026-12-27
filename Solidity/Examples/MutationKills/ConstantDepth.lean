import Solidity.Frontend.ConstantDepth.Controls

/-!
# Mutation kills: constant depth

A mutation run (protocol of `docs/audits/direction-tools/mutation-run/`) over the
definitions `Frontend/ConstantDepth/` works with: `rank`, `reaches`, `Walk`, `levels`,
`acyclicB`, `constNodes`, `reachable`, `Env.constDeps`, `Env.lookup`, `Decl.isConst`.

- Four mutants passed every recorded check: three of `Walk` and one of `Decl.isConst`.
  `walk_zero_iff`, `walk_one_iff`, `reach_iff_walk` and `immutable_not_const` fail under them.
- Other mutants broke a proof script or an axiom pin, but no evaluated control. The
  lookup, duplicate and order theorems fail under those the docstrings name.
- Equivalent mutants also break only proof scripts. `levels` as the declaration count, one
  more than now, or the number of constants gives the same values and refusals under the
  clash-free, acyclic contract (`evalConst_eq_of_levels`). `reachable` with one round fewer or
  more has the same members from a start in the closed list (`mem_iter_iff_reach`). With two
  rounds fewer that still holds, but `rank` of an inherited name, which is no node, changes
  (`inherited_rank`). The cycle test over all declarations is the same test
  (`acyclicB_all_decls`).
-/

namespace Solidity.Examples.MutationKills.ConstantDepth
open Solidity.Source Solidity.Frontend.Static Solidity.Frontend.ConstantDepth
open Solidity.Frontend.ConstantDepth.Controls

/-! ## Walks -/

/-- A walk of no steps stays where it is, and may stop at any node.
Mutants: a step does not count; a walk ends only at a node without dependencies. -/
theorem walk_zero_iff {E : Env} {a b : Frontend.ConstantDepth.Node} : Walk E 0 a b ↔ a = b :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .nil a⟩

/-- A walk of one step is one dependency. Mutant: a step does not count. -/
theorem walk_one_iff {E : Env} {a b : Frontend.ConstantDepth.Node} :
    Walk E 1 a b ↔ b ∈ E.constDeps a := by
  constructor
  · intro h
    cases h with
    | cons hab h => cases h; exact hab
  · exact fun h => .cons h (.nil b)

/-- Walks reach exactly the reachable nodes. Mutants: a walk has at most one step; a walk
ends only at a node without dependencies. -/
theorem reach_iff_walk {E : Env} {a b : Frontend.ConstantDepth.Node} :
    Reach E.constDeps a b ↔ ∃ n, Walk E n a b := by
  constructor
  · intro h
    induction h with
    | refl a => exact ⟨0, .nil a⟩
    | step hab _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .cons hab hn⟩
  · rintro ⟨n, h⟩
    induction h with
    | nil a => exact .refl a
    | cons hab _ ih => exact .step hab ih

/-! ## Constants -/

/-- `contract C { uint256 immutable I = 5; uint256 constant J = I + 1; }` -/
def immutableE : Env := (Syn.unit (listTop [.contract false "C" .none .nil
  (.cons (.stateVar u256T none (some .immutable) none false "I" (.some (num 5)))
    (.cons (memberConst "J" (plus (.ident "I") (num 1))) .nil))])).env

/-- An immutable is no constant: no node, no edge, no compile-time value.
Mutant: `Decl.isConst` holds for immutables too. -/
theorem immutable_not_const : constNodes immutableE = [(some "C", "J")] ∧
    immutableE.constDeps (some "C", "J") = [] ∧
    valueOf immutableE (some "C") "I" = none ∧ valueOf immutableE (some "C") "J" = none := by
  decide

/-! ## Lookup -/

/-- A private declaration is found only from its own contract, or at file level.
Mutants: private members are visible in derived contracts; the found contract's
declarations are returned without the visibility filter. -/
theorem lookup_private {E : Env} {c x : String} {d : Decl}
    (hd : d ∈ E.lookup (some c) x) (hp : d.isPrivate = true) :
    d.scope = some c ∨ d.scope = none := by
  unfold Env.lookup at hd
  simp only at hd
  split at hd
  · have hf := List.mem_filter.mp hd
    have hs := (declared_identity hf.1).1
    simp only [hp, Bool.not_true, Bool.or_false, beq_iff_eq] at hf
    exact .inl (hs.trans hf.2)
  · exact .inr (declared_identity hd).1

/-- ```
uint256 constant X = 100;
contract K { uint256 private constant X = 5; uint256 constant Y = X + 1; }
contract L is K { uint256 constant Z = X + 1; }
``` -/
def privateE : Env := (Syn.unit (listTop [fileConst "X" (num 100),
  .contract false "K" .none .nil
    (.cons (.stateVar u256T (some .priv) (some .constant) none false "X" (.some (num 5)))
      (.cons (memberConst "Y" (plus (.ident "X") (num 1))) .nil)),
  .contract false "L" .none (.cons (.inherit ⟨"K", []⟩ .none) .nil)
    (.cons (memberConst "Z" (plus (.ident "X") (num 1))) .nil)])).env

/-- `K` reads its private `X`; the derived `L` passes over it to the file-level `X`.
Mutants: a hidden private member ends the search; a contract does not fall back to the file
level; private members are visible in derived contracts. -/
theorem private_passed_over : valueOf privateE (some "K") "Y" = some 6 ∧
    valueOf privateE (some "L") "Z" = some 101 := by decide

/-- In `scopedE`, the path `K.X` finds the member `K` declares; `L.X`, inherited, and the longer
`K.X.Y` find nothing. This records what the model does.
Mutants: the member is looked up through the bases; parts after the second are ignored. -/
theorem lookupPath_exact :
    (scopedE.lookupPath none ⟨"K", ["X"]⟩).map (fun d => (d.scope, d.name)) = [(some "K", "X")] ∧
    (scopedE.lookupPath none ⟨"L", ["X"]⟩).length = 0 ∧
    (scopedE.lookupPath none ⟨"K", ["X", "Y"]⟩).length = 0 := by decide

/-! ## Depth bounds -/

/-- Every bound from the number of constants on evaluates alike, values and refusals,
under the clash-free, acyclic contract. There equivalent mutants: `levels` is `E.decls.length`, `E.decls.length + 2` or the number of
constants. -/
theorem evalConst_eq_of_levels {E : Env} {scope : Option String} {e : Syn .expr} {n : Nat}
    (hw : E.decls.Pairwise fun a b => a.clash E b = false) (ha : ConstsAcyclic E)
    (hn : (constNodes E).length ≤ n) :
    (tevalP E scope (nconstP E n scope) e).map TRes.val = evalConst E scope e := by
  cases hr : tevalP E scope (nconstP E n scope) e with
  | some r =>
    cases r with
    | ev v hv => exact (Solidity.Frontend.ConstantDepth.evalConst_complete hw ha hv).symm
  | none =>
    cases he : evalConst E scope e with
    | none => rfl
    | some v =>
      have h := teval_with_oracle (evalConst_sound he) (nconstP E n scope) (by
        intro x t q _ hx
        cases hx with
        | mk hl hc hi hv hev hq =>
          exact nconst_rank_complete hw ha n hl
            (Nat.le_trans (List.length_filter_le _ _) hn) (.mk hl hc hi hv hev hq))
      rw [hr] at h
      cases h

/-- From a start in the closed list `U`, one round fewer than its length already saturates,
and more rounds change nothing. For such starts equivalent mutants: `reachable` runs
`U.length - 1`, `U.length` or `U.length + 2` rounds. -/
theorem mem_iter_iff_reach {α : Type} [DecidableEq α] {succ : α → List α} {U : List α}
    (hU : ∀ a, a ∈ U → ∀ b, b ∈ succ a → b ∈ U) {a b : α} (ha : a ∈ U) {n : Nat}
    (hn : U.length ≤ n + 1) : b ∈ iter succ n [a] ↔ Reach succ a b := by
  constructor
  · exact iter_sound succ a n [a] (fun c hc => by rw [List.mem_singleton.mp hc]; exact .refl a) b
  · intro h
    rcases iter_closed_or_long succ n [a] with hc | hc
    · exact hc.reach h (iter_superset succ n [a] a (List.mem_singleton.mpr rfl))
    · apply Classical.byContradiction
      intro hb
      have hnd := iter_nodup succ n [a] (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
      have hle := Nodup.length_le_of_subset (U := U) (List.nodup_cons.mpr ⟨hb, hnd⟩) (by
        intro c hc'
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact Closed.reach hU h ha
        · exact iter_sub hU n [a] (fun c hc => List.mem_singleton.mp hc ▸ ha) c hc')
      simp only [List.length_cons, List.length_nil] at hc hle
      omega

/-- On a chain of six constants five rounds reach the end and four do not, so the bound of
`mem_iter_iff_reach` is exact. -/
theorem iter_bound_tight : (none, cname 0) ∉ iter chainE.constDeps 4 [(none, cname 5)] ∧
    (none, cname 0) ∈ iter chainE.constDeps 5 [(none, cname 5)] := by decide

/-- `contract K { uint256 constant A = B; uint256 constant B = A; } contract L is K {}` -/
def inheritedE : Env := (Syn.unit (listTop [
  .contract false "K" .none .nil
    (.cons (memberConst "A" (.ident "B")) (.cons (memberConst "B" (.ident "A")) .nil)),
  .contract false "L" .none (.cons (.inherit ⟨"K", []⟩ .none) .nil) .nil])).env

/-- `A` seen from `L` is no node itself, but reaches both nodes of `K`.
Mutant: `reachable` runs `U.length - 1` rounds. -/
theorem inherited_rank : (some "L", "A") ∉ constNodes inheritedE ∧
    rank inheritedE (some "L", "A") = 2 := by decide

/-! ## Cycle test and node lists -/

/-- A declaration that is no constant starts no dependency. -/
theorem constDeps_nonconst {E : Env} {d : Decl} (hd : d ∈ E.decls) (hc : d.isConst = false) :
    E.constDeps (d.scope, d.name) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b hb
  obtain ⟨d', _, _, _, hl, hc', _⟩ := mem_constDeps_iff.mp hb
  have hx := (lookup_identity (E := E) (d := d') (by rw [hl]; exact List.mem_cons_self)).2
  have hm : d ∈ E.declared d.scope d.name := List.mem_filter.mpr
    ⟨hd, by simpa only [beq_self_eq_true, Bool.true_and, bne_iff_ne] using hx⟩
  have hs : E.lookup d.scope d.name = E.declared d.scope d.name := by
    cases hsc : d.scope with
    | none => rfl
    | some c =>
      obtain ⟨tail, ht⟩ := linearize_starts E c
      have hv : E.visible (some c) (some c) d.name = E.declared (some c) d.name := by
        simp only [Env.visible, beq_self_eq_true, Bool.true_or]
        exact List.filter_eq_self.mpr fun _ _ => rfl
      have hne : (E.declared (some c) d.name).isEmpty = false := by
        rw [hsc] at hm
        exact List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hm)
      unfold Env.lookup
      simp only [ht, List.map_cons, List.find?_cons, hv, hne, Bool.not_false]
  rw [← hs, hl] at hm
  cases List.mem_singleton.mp hm
  rw [hc] at hc'
  cases hc'

/-- Starting the cycle test from every declaration changes nothing.
Equivalent mutant: `acyclicB` without the filter to constants. -/
theorem acyclicB_all_decls (E : Env) : acyclicB E = E.decls.all fun d =>
    (E.constDeps (d.scope, d.name)).all fun m =>
      !(reachable E.constDeps (constNodes E) m).contains (d.scope, d.name) := by
  rw [acyclicB, List.all_filter, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro hd
  cases hc : d.isConst with
  | true => exact Iff.rfl
  | false => rw [constDeps_nonconst hd hc]; exact Iff.rfl

/-- Each of two clashing declarations counts in the rank. Mutant: duplicates count once. -/
theorem duplicate_rank : rank duplicateE (none, "X") = 2 := by decide

/-- On the diamond `D → B, C → A`, nodes are listed in declaration order and those reachable
from `D` breadth first.
Mutants: `constNodes` reversed; `insertNew` puts a new node in front. -/
theorem diamond_orders :
    constNodes diamondE = [(none, "A"), (none, "B"), (none, "C"), (none, "D")] ∧
    reachable diamondE.constDeps (constNodes diamondE) (none, "D") =
      [(none, "D"), (none, "B"), (none, "C"), (none, "A")] := by decide

/-! Axiom pins. -/

/-- info: 'Solidity.Examples.MutationKills.ConstantDepth.walk_zero_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms walk_zero_iff
/-- info: 'Solidity.Examples.MutationKills.ConstantDepth.walk_one_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms walk_one_iff
/-- info: 'Solidity.Examples.MutationKills.ConstantDepth.reach_iff_walk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms reach_iff_walk
/-- info: 'Solidity.Examples.MutationKills.ConstantDepth.immutable_not_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms immutable_not_const
/-- info: 'Solidity.Examples.MutationKills.ConstantDepth.lookup_private' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms lookup_private
/-- info: 'Solidity.Examples.MutationKills.ConstantDepth.private_passed_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms private_passed_over
/-- info: 'Solidity.Examples.MutationKills.ConstantDepth.lookupPath_exact' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms lookupPath_exact
/-- info: 'Solidity.Examples.MutationKills.ConstantDepth.evalConst_eq_of_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms evalConst_eq_of_levels
/-- info: 'Solidity.Examples.MutationKills.ConstantDepth.mem_iter_iff_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mem_iter_iff_reach
/-- info: 'Solidity.Examples.MutationKills.ConstantDepth.iter_bound_tight' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms iter_bound_tight
/-- info: 'Solidity.Examples.MutationKills.ConstantDepth.inherited_rank' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms inherited_rank
/-- info: 'Solidity.Examples.MutationKills.ConstantDepth.constDeps_nonconst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms constDeps_nonconst
/-- info: 'Solidity.Examples.MutationKills.ConstantDepth.acyclicB_all_decls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms acyclicB_all_decls
/-- info: 'Solidity.Examples.MutationKills.ConstantDepth.duplicate_rank' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms duplicate_rank
/-- info: 'Solidity.Examples.MutationKills.ConstantDepth.diamond_orders' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms diamond_orders

end Solidity.Examples.MutationKills.ConstantDepth
