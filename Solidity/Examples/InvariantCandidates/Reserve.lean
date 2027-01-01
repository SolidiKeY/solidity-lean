import Solidity.Examples.Tactics.Houdini
import Solidity.Goals.InvariantCandidatesFiltered
import Solidity.Semantics.Deploy

/-! Inequality candidates on a contract whose functions take a parameter.

`owed <= reserve` and `reserve <= cap` are kept. `reserve == owed` is false after the
constructor and drops in round 1. `owed == 0` passes that round, which assumes all four
candidates, and drops in round 2, which no longer assumes `reserve == owed`. Both dropped
candidates are false on a run from deployment (`deploy_breaks`, `promise_breaks`), so none
here is true but not inductive.

The generator takes one fixed list of argument expressions per function. The constructor
takes none; each function is called with `block.timestamp`, which its body does not read and
which validity, over all states, leaves arbitrary. The results are stated for those calls; no
theorem here transfers them to calls written with other arguments. -/
namespace Solidity.Examples.InvariantCandidates.Reserve

open Solidity Solidity.Houdini
open scoped Solidity.Scoped

def Reserve : Contract := contract!{
  uint reserve; uint owed; uint cap;
  constructor() { reserve = 5; owed = 0; cap = 10; }
  function fund(uint amount) public { require(amount <= cap - reserve); reserve += amount; }
  function promise(uint amount) public { require(amount <= reserve - owed); owed += amount; }
  function settle(uint amount) public { require(amount <= owed); owed -= amount; reserve -= amount; }
}

def S : System Reserve :=
  houdiniSites[Reserve](fun f => if f = "constructor" then [] else [.env .timestamp])

example : S = {
  entries := [{ name := "constructor", prog := sol[Reserve]{ constructor(); } }],
  steps := [{ name := "fund", prog := sol[Reserve]{ fund(block.timestamp); } },
            { name := "promise", prog := sol[Reserve]{ promise(block.timestamp); } },
            { name := "settle", prog := sol[Reserve]{ settle(block.timestamp); } }] } := by rfl

abbrev root (r : String) (h : Reserve.rootType r = some (.prim .uint) := by rfl) :
    Tm Reserve [] (.val .uint) := .app2 .find (.app0 .storage) (.app0 (.root r h))

abbrev atMost (a b : Tm Reserve [] (.val .uint)) : Spec Reserve [] :=
  .eq (.app2 (.binop .le (p := .uint) rfl) a b) (.app0 (.lit true))

/-- `owed <= reserve`, `reserve <= cap`, `owed == 0`, `reserve == owed`. -/
def cs : List (Spec Reserve []) :=
  [atMost (root "owed") (root "reserve"), atMost (root "reserve") (root "cap"),
   .eq (root "owed") (.app0 (.lit ⟨0, by decide⟩)), .eq (root "reserve") (root "owed")]

/-! ## Derived obligations, each from the candidates listed in it

"Gives" and "keeps" speak of runs that finish: the box also accepts a run that reverts. -/

abbrev Derives (o : Ob) : Prop := Proves Reserve .all [] .nil (o.spec S cs).toFml

macro "reserve_obligation" : tactic => `(tactic| (simp only [Derives, S, cs]; houdini_obligation))

/-- `constructor();` gives `owed <= reserve`. -/
theorem ctor_solvent : Derives (.establish 0 0) := by reserve_obligation
/-- `constructor();` gives `reserve <= cap`. -/
theorem ctor_capped : Derives (.establish 0 1) := by reserve_obligation
/-- `constructor();` gives `owed == 0`. -/
theorem ctor_zero : Derives (.establish 0 2) := by reserve_obligation
/-- `fund(block.timestamp);` keeps `owed <= reserve`. -/
theorem fund_solvent : Derives (.preserve 0 [0] 0) := by reserve_obligation
/-- `promise(block.timestamp);` gives `owed <= reserve` with no candidate assumed. -/
theorem promise_solvent : Derives (.preserve 1 [] 0) := by reserve_obligation
/-- `settle(block.timestamp);` keeps `owed <= reserve`. -/
theorem settle_solvent : Derives (.preserve 2 [0] 0) := by reserve_obligation
/-- `fund(block.timestamp);` gives `reserve <= cap` with no candidate assumed. -/
theorem fund_capped : Derives (.preserve 0 [] 1) := by reserve_obligation
/-- `promise(block.timestamp);` keeps `reserve <= cap`. -/
theorem promise_capped : Derives (.preserve 1 [1] 1) := by reserve_obligation
/-- `settle(block.timestamp);` keeps `reserve <= cap`. -/
theorem settle_capped : Derives (.preserve 2 [1] 1) := by reserve_obligation
/-- `fund(block.timestamp);` keeps `owed == 0`. -/
theorem fund_zero : Derives (.preserve 0 [2] 2) := by reserve_obligation
/-- `promise(block.timestamp);` keeps `owed == 0` when `reserve == owed` is assumed too. -/
theorem promise_zero : Derives (.preserve 1 [2, 3] 2) := by reserve_obligation
/-- `settle(block.timestamp);` keeps `owed == 0`. -/
theorem settle_zero : Derives (.preserve 2 [2] 2) := by reserve_obligation

def derived : List Ob :=
  [.establish 0 0, .establish 0 1, .establish 0 2,
   .preserve 0 [0] 0, .preserve 1 [] 0, .preserve 2 [0] 0,
   .preserve 0 [] 1, .preserve 1 [1] 1, .preserve 2 [1] 1,
   .preserve 0 [2] 2, .preserve 1 [2, 3] 2, .preserve 2 [2] 2]

/-- Every listed obligation is derived. -/
theorem derived_derives : ∀ o ∈ derived, Derives o := by
  simp only [derived, List.forall_mem_cons]
  exact ⟨ctor_solvent, ctor_capped, ctor_zero, fund_solvent, promise_solvent, settle_solvent,
    fund_capped, promise_capped, settle_capped, fund_zero, promise_zero, settle_zero, nofun⟩

/-! ## The oracle: a derived obligation also answers for any larger conjunction -/

/-- A conjunction holds when every member does. -/
theorem sat_conj {C : Contract} {σ : State C []} :
    ∀ {l : List (Spec C [])}, Spec.sat σ (conj l) ↔ ∀ φ ∈ l, Spec.sat σ φ
  | [] => by simp [conj, Spec.sat]
  | [_] => by simp [conj]
  | _ :: _ :: _ => by simp only [conj, Spec.sat, sat_conj, List.forall_mem_cons]

/-- `o` is `b`, or `b` with more candidates assumed. -/
def covers (b o : Ob) : Bool :=
  match b, o with
  | .preserve s js c, .preserve s' ks c' => s == s' && c == c' && js.all ks.contains
  | b, o => b == o

/-- Assuming more candidates keeps an obligation valid. -/
theorem covers_valid {C : Contract} {S : System C} {cs : List (Spec C [])} {b o : Ob}
    (h : covers b o = true) (hb : Spec.Valid (b.spec S cs)) : Spec.Valid (o.spec S cs) := by
  unfold covers at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at h
    obtain ⟨⟨rfl, rfl⟩, hsub⟩ := h
    intro σ hp
    refine hb σ ⟨hp.1, sat_conj.2 fun φ hφ => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hφ
    exact sat_conj.1 hp.2 _ (List.mem_map_of_mem (hsub i hi))
  · exact eq_of_beq h ▸ hb

def table : Oracle Spec.Valid S cs where
  check o := derived.any (covers · o)
  sound o h := by
    obtain ⟨b, hb, hc⟩ := List.any_eq_true.1 h
    exact covers_valid hc (Proves.valid (derived_derives b hb))

def walk : Oracle Spec.Valid S cs := .walk (.plain .all 4000) S cs

/-- The derived table, then the walk on what the table does not answer. -/
def O : Oracle Spec.Valid S cs := table.or walk

-- The walk, at its 4000 steps, closes none of the derived obligations.
-- (Compiled evaluation, not a kernel fact.)
/-- info: true -/
#guard_msgs in #eval derived.all fun o => !walk.check o

/-! ## The rounds, in the kernel -/

example : failures O [0, 1, 2, 3] = [.establish 0 3] := by decide +kernel
example : failures O [0, 1, 2] = [.preserve 1 [0, 1, 2] 2] := by decide +kernel
example : failures O [0, 1] = [] := by decide +kernel

/-- The filter keeps `owed <= reserve` and `reserve <= cap`. -/
theorem kept_solvent_capped : filter O 3 = some [0, 1] := by decide +kernel

/-- `owed <= reserve && reserve <= cap` is inductive, from the goal. -/
theorem solvent_capped_inductive : Inductive Spec.Valid S
    (.and (atMost (root "owed") (root "reserve")) (atMost (root "reserve") (root "cap"))) :=
  have goal : Goals.invariantCandidatesFiltered := invariant_candidates_filtered
  (goal.1 Reserve S cs O 3 [0, 1] kept_solvent_capped (List.cons_ne_nil _ _)).2

/-! ## Runs that break the dropped candidates -/

/-- Deployment, by the system's constructor site, at `block.timestamp == 1`. -/
def deployed : TRes (State Reserve []) :=
  Contract.deployT Reserve (S.entries.getD 0 default).prog { timestamp := ⟨1, by decide⟩ }

/-- Then `promise(block.timestamp)`, by the system's site: `promise(1)`. -/
def promised : TRes (State Reserve []) := do
  let o ← Prog.run (← deployed) (S.steps.getD 1 default).prog
  pure o.st

/-- `reserve`, `owed` and `cap`. -/
def values (σ : State Reserve []) : List (Option Int) :=
  [root "reserve", root "owed", root "cap"].map fun t => (t.eval σ).map (·.1)

example : deployed.toOption.map values = some [some 5, some 0, some 10] := by decide +kernel
example : promised.toOption.map values = some [some 5, some 1, some 10] := by decide +kernel

/-- A run whose end state evaluates `a` and `b` apart breaks `a == b`. -/
theorem breaks {C : Contract} {r : TRes (State C [])} {p : PrimTy} {a b : Tm C [] (.val p)}
    (h : (r.toOption.map fun σ => decide (a.eval σ = b.eval σ)) = some false) :
    ∃ σ, r = .ok σ ∧ ¬ Spec.sat σ (.eq a b) := by
  cases r with
  | error => cases h
  | ok σ =>
    refine ⟨σ, rfl, fun ⟨v, ha, hb⟩ => ?_⟩
    exact of_decide_eq_false (Option.some.inj h) (ha.trans hb.symm)

/-- `reserve == owed` is false after deployment. -/
theorem deploy_breaks : ∃ σ, deployed = .ok σ ∧ ¬ Spec.sat σ (cand cs 3) :=
  breaks (by decide +kernel)

/-- `owed == 0` is false after deployment and `promise(1)`. -/
theorem promise_breaks : ∃ σ, promised = .ok σ ∧ ¬ Spec.sat σ (cand cs 2) :=
  breaks (by decide +kernel)

/-- info: 'Solidity.Examples.InvariantCandidates.Reserve.solvent_capped_inductive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms solvent_capped_inductive

/-- info: 'Solidity.Examples.InvariantCandidates.Reserve.promise_breaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms promise_breaks

/-- info: 'Solidity.Examples.InvariantCandidates.Reserve.deploy_breaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deploy_breaks

end Solidity.Examples.InvariantCandidates.Reserve
