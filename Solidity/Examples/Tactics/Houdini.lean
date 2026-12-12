import Solidity.Tools.Houdini
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.Close

/-!
# Houdini keeps only the inductive candidates

A contract with storage `x`, `y`, `z`, `w`: its constructor sets
`x = 0; y = 0; z = 1; w = 0;`, and its public functions are `copy`
(`y = x;`), `set` (`x = 3; y = 3;`) and `poke` (`if (w == 1) { z = 2; }`).
Three candidates are proposed:

0. `x == y`: true in every reachable state and inductive;
1. `z == 2`: false (the constructor sets `z = 1`);
2. `z == 1`: true in every reachable state (no function writes `w`, so
   `poke` never fires) but not inductive: from `x == y ∧ z == 1` alone,
   `poke` may run with `w == 1`.

Round 1 drops `z == 2` (not established); with `z == 2` gone, round 2 drops
`z == 1` (`poke` does not preserve it); round 3 keeps `x == y` alone.  The
oracle is the kernel's walk together with obligations derived by
`sol_prove`, `sol_leaf`, `sol_close`; `filter` then yields that
`x == y` is inductive, with and without callbacks.
-/

namespace Solidity.Examples.Tactics.Houdini

open Solidity Solidity.Houdini
open scoped Solidity.Scoped

def C : Contract := contract!{ uint x; uint y; uint z; uint w; }

/-- The storage variable `r`. -/
def sv (r : String) (h : C.rootType r = some (.prim .uint) := by rfl) : Tm C [] (.val .uint) :=
  .app2 .find (.app0 .storage) (.app0 (.root r h))

/-- The `uint` literal `n`. -/
def lit (n : Nat) (h : PrimTy.uint.inRange (n : Int) = true := by decide) :
    Tm C [] (.val .uint) :=
  .app0 (.lit ⟨n, h⟩)

/-- The constructor establishes; `copy`, `set` and `poke` preserve. -/
def S : System C where
  entries := [{ name := "constructor", prog := sol[C]{ x = 0; y = 0; z = 1; w = 0; } }]
  steps := [{ name := "copy", prog := sol[C]{ y = x; } },
            { name := "set", prog := sol[C]{ x = 3; y = 3; } },
            { name := "poke", prog := sol[C]{ if (w == 1) { z = 2; } } }]

/-- True and inductive, false, true but not inductive. -/
def cs : List (Spec C []) := [.eq (sv "x") (sv "y"), .eq (sv "z") (lit 2), .eq (sv "z") (lit 1)]

/-- An obligation: its formula unfolded, walked and closed. -/
macro "houdini_obligation" : tactic => `(tactic| (
  simp only [Ob.spec, S, cs, cand, conjAt, conj, List.map, List.getD, Site.establishes,
    Site.preserves, sv, lit, Spec.toFml]
  sol_prove
  all_goals sol_leaf
  all_goals sol_close))

/-- The obligations the walk leaves to the closer, each derived. -/
def proved : List Ob :=
  [.establish 0 0, .establish 0 2,
   .preserve 0 [0, 2] 0, .preserve 1 [0, 2] 0, .preserve 2 [0, 2] 0,
   .preserve 0 [0, 2] 2, .preserve 1 [0, 2] 2,
   .preserve 0 [0] 0, .preserve 1 [0] 0, .preserve 2 [0] 0]

theorem proved_derived : ∀ o ∈ proved, Proves C .all [] .nil (o.spec S cs).toFml := by
  intro o ho
  simp only [proved, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    houdini_obligation

/-- The walk (its round-1 preservations hold vacuously: `z == 2 ∧ z == 1`
is contradictory), or a derived obligation. -/
def O : Oracle Spec.Valid S cs :=
  (Oracle.walk (.plain .all 4000) S cs).or (.proves .all proved proved_derived)

/-- The rounds: `z == 2` is not established, `z == 1` not preserved by `poke`. -/
example : failures O [0, 1, 2] = [.establish 0 1] := by decide +kernel
example : failures O [0, 2] = [.preserve 2 [0, 2] 2] := by decide +kernel
example : failures O [0] = [] := by decide +kernel

/-- **Only the true and inductive candidate survives.** -/
theorem kept_only_xy : filter O 3 = some [0] := by decide +kernel

/-- Two rounds are not enough to reach the fixpoint. -/
example : filter O 2 = none := by decide +kernel

/-- **`x == y` is inductive**: the constructor establishes it and every
public function preserves it. -/
theorem xy_inductive : Inductive Spec.Valid S (.eq (sv "x") (sv "y")) :=
  (invariant_candidates_filtered.2.1 C .all 4000 S cs proved proved_derived 3 [0]
    kept_only_xy (List.cons_ne_nil _ _))

/-- Under callbacks keeping any invariant `I`: the same derivations, with no
callback site, are derivations of the calculus with callbacks. -/
theorem proved_derivedC (I : Invariant C) (pay : Bool) :
    ∀ o ∈ proved, ProvesC I.fml pay [] .nil (o.spec S cs).toFml := by
  intro o ho
  simp only [proved, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact .plain (proved_derived _ (by simp [proved])) (by cases pay <;> decide +kernel)

/-- The oracle under callbacks: the walk of obligations with no callback
site, or a derived obligation. -/
def OC (I : Invariant C) (pay : Bool) : Oracle (fun φ => Spec.ValidC I φ pay) S cs :=
  (Oracle.walk (.callback I pay 4000) S cs).or (.provesC I pay proved (proved_derivedC I pay))

/-- What the oracle under callbacks accepts does not read the invariant. -/
theorem kept_only_xyC (pay : Bool) : filter (OC .top pay) 3 = some [0] := by
  cases pay <;> decide +kernel

/-- The same filter under callbacks keeps `x == y`, inductive with callbacks
keeping any invariant `I`. -/
theorem xy_inductiveC (I : Invariant C) (pay : Bool) :
    Inductive (fun φ => Spec.ValidC I φ pay) S (.eq (sv "x") (sv "y")) :=
  invariant_candidates_filtered.2.2 C I pay 4000 S cs proved (proved_derivedC I pay) 3 [0]
    (kept_only_xyC pay) (List.cons_ne_nil _ _)

/-- info: 'Solidity.Examples.Tactics.Houdini.xy_inductive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms xy_inductive

/-- info: 'Solidity.Examples.Tactics.Houdini.xy_inductiveC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms xy_inductiveC

end Solidity.Examples.Tactics.Houdini
