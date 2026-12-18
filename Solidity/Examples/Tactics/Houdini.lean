import Solidity.Tools.Houdini
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.Close

/-! The constructor establishes both x == y and z == 1. Only x == y is inductive:
poke can change z when w == 1. The false z == 2 drops before this is visible. -/
namespace Solidity.Examples.Tactics.Houdini

open Solidity Solidity.Houdini
open scoped Solidity.Scoped

def C : Contract := contract!{
  uint x; uint y; uint z; uint w;
  constructor() { x = 0; y = 0; z = 1; w = 0; }
  function copy() public { y = x; }
  function set() public { x = 3; y = 3; }
  function poke() public { if (w == 1) { z = 2; } }
}

def sv (r : String) (h : C.rootType r = some (.prim .uint) := by rfl) : Tm C [] (.val .uint) :=
  .app2 .find (.app0 .storage) (.app0 (.root r h))

def lit (n : Nat) (h : PrimTy.uint.inRange (n : Int) = true := by decide) :
    Tm C [] (.val .uint) :=
  .app0 (.lit ⟨n, h⟩)

def S : System C := houdiniSites[C](fun _ => [])

example : S = {
  entries := [{ name := "constructor", prog := sol[C]{ constructor(); } }],
  steps := [{ name := "copy", prog := sol[C]{ copy(); } },
            { name := "set", prog := sol[C]{ set(); } },
            { name := "poke", prog := sol[C]{ poke(); } }] } := by rfl

example : S.steps.map (·.name) = C.funs.map (·.1) := by decide +kernel

/-- Any successful generation covers the constructor and every function of `C`. -/
example [FreshNames] {args : String → List RawExpr} {S' : System C}
    (h : System.ofContract C args = .ok S') :
    S'.entries.map Site.name = ["constructor"] ∧ S'.steps.map Site.name = ["copy", "set", "poke"] :=
  System.coverage h

def cs : List (Spec C []) := [.eq (sv "x") (sv "y"), .eq (sv "z") (lit 2), .eq (sv "z") (lit 1)]

macro "houdini_obligation" : tactic => `(tactic| (
  simp only [Ob.spec, S, cs, cand, conjAt, conj, List.map, List.getD, Site.establishes,
    Site.preserves, sv, lit, Spec.toFml]
  sol_prove
  all_goals sol_leaf
  all_goals sol_close))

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

example : failures O [0, 1, 2] = [.establish 0 1] := by decide +kernel
example : failures O [0, 2] = [.preserve 2 [0, 2] 2] := by decide +kernel
example : failures O [0] = [] := by decide +kernel

theorem kept_only_xy : filter O 3 = some [0] := by decide +kernel

theorem xy_inductive : Inductive Spec.Valid S (.eq (sv "x") (sv "y")) :=
  (invariant_candidates_filtered.1 C S cs O 3 [0] kept_only_xy (List.cons_ne_nil _ _)).2

/-- Use a loop with an initialization prefix, testing the guard before
each copy. A second candidate fails at entry. -/
def loopSystem : System C :=
  .ofLoop sol[C]{ x = 0; y = 0; z = 1; } sol[C]{ y = x; } (.eq (sv "w") (lit 1))

def loopCandidates : List (Spec C []) :=
  [.eq (sv "x") (sv "y"), .eq (sv "z") (lit 2)]

def loopOracle : Oracle Spec.Valid loopSystem loopCandidates :=
  .proves .all [.establish 0 0, .preserve 0 [0, 1] 0, .preserve 0 [0] 0] (by
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;>
      simp only [Ob.spec, loopSystem, System.ofLoop, loopCandidates, cand, conjAt, conj, List.map,
        List.getD, Site.establishes, Site.preserves, sv, lit, Spec.toFml] <;> sol_prove
    all_goals sol_leaf
    all_goals sol_close)

example : Inductive Spec.Valid loopSystem (.eq (sv "x") (sv "y")) :=
  (filter_sound (fun _ _ _ _ => sat_boxAnd) loopOracle
    (n := 2) (ks := [0]) (by decide +kernel)).2

-- Empty conjunctions still require a successful safety obligation.
example : filter (Oracle.certified (V := Spec.Valid) (S := loopSystem)
    (cs := []) [] (by simp)) 0 = none := by decide +kernel

theorem proved_derivedC (I : Invariant C) (pay : Bool) :
    ∀ o ∈ proved, ProvesC I.fml pay [] .nil (o.spec S cs).toFml := by
  intro o ho
  simp only [proved, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact .plain (proved_derived _ (by simp [proved])) (by cases pay <;> decide +kernel)

def OC (I : Invariant C) (pay : Bool) : Oracle (fun φ => Spec.ValidC I φ pay) S cs :=
  (Oracle.walk (.callback I pay 4000) S cs).or (.provesC I pay proved (proved_derivedC I pay))

theorem kept_only_xyC (pay : Bool) : filter (OC .top pay) 3 = some [0] := by
  cases pay <;> decide +kernel

theorem xy_inductiveC (I : Invariant C) (pay : Bool) :
    Inductive (fun φ => Spec.ValidC I φ pay) S (.eq (sv "x") (sv "y")) :=
  (invariant_candidates_filtered.2 C I pay S cs (OC I pay) 3 [0] (kept_only_xyC pay)
    (List.cons_ne_nil _ _)).2

/-- info: 'Solidity.Examples.Tactics.Houdini.xy_inductive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms xy_inductive

/-- info: 'Solidity.Examples.Tactics.Houdini.xy_inductiveC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms xy_inductiveC

end Solidity.Examples.Tactics.Houdini
