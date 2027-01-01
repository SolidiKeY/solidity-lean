import Solidity.Goals.InvariantCandidatesFiltered
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.Close
import Solidity.Calculus.CallbackDerive
import Solidity.Examples.Tactics.Callback

/-!
# Filtering invariant candidates when control leaves the contract

`settle()` books a debt (`owed` to `0`, `paid` up) and then pays it by a value
call, whose callee may leave any storage in which the invariant `I`,
`owed + paid <= 10`, holds.  Houdini's filter runs on five candidates with an
oracle for plain validity and one for callback validity:

| | candidate | plain | callbacks |
|---|---|---|---|
| 0 | `owed + paid <= 10` | kept | kept |
| 1 | `owed <= paid + 3` | kept | lost |
| 2 | `paid <= owed + 10` | kept | kept |
| 3 | `paid <= owed` | lost | lost |
| 4 | `owed + paid == 10` | lost | lost |

* `kept_plain`, `kept_callback`: the kernel evaluates both filters;
  `plain_most` and `callback_most`: no other oracle keeps more.
* `settle_leaves`: what `settle()` preserves with callbacks holds in every storage
  in which `I` holds.  `owed = 10`, `paid = 0` is one where candidate 1 fails
  (`lost_1`), so no oracle keeps it (`callback_most`).  Against a callee
  that also keeps candidate 1 nothing is lost (`kept_strong`).
  So the loss is relative to `I`, which does not imply candidate 1.  Whether a
  concrete re-entrant execution reaches such a state is not decided here.
* `callback_inductive`: from the goal `invariantCandidatesFiltered`, the
  conjunction kept with callbacks is inductive with callbacks.
* `Early`: the call before the bookkeeping.  Without callbacks the same three
  candidates are kept; with them the filter returns `none`, whatever the oracle
  (`Early.callback_none`).  The run that refutes 0, 2, 3 and 4 resumes
  in the storage `0`, `10` (`Early.settle_twice`), which an ordinary run
  of `settle()` from the same books also ends in (`Early.settle_books`).

`Examples/Tactics/Houdini.lean` filters with a callback oracle too, on a
contract that calls nobody, where the two readings agree.  Here they differ.
The callee is `msg.sender`, and validity ranges over every state, so over every
sender.
-/

namespace Solidity.Examples.InvariantCandidates.Callback

open Solidity Solidity.Houdini
open Solidity.Examples.Tactics.Callback (execOfRun u)
open scoped Solidity.Scoped

/-! ## Tables of obligations from one fact per site -/

section Table

variable {C : Contract} {cs : List (Spec C [])}

/-- A reading `T` of statements that takes `.tt` and `.and` as they are, as both
`Spec.sat` and `Spec.satC` do at a state, reads a conjunction as its conjuncts. -/
theorem reads_conj {T : Spec C [] → Prop} (htt : T .tt)
    (hand : ∀ a b, T (.and a b) ↔ T a ∧ T b) : ∀ {ks : List Nat},
    T (conjAt cs ks) ↔ ∀ i ∈ ks, T (cand cs i)
  | [] => by simp [conjAt, conj, htt]
  | [i] => by simp [conjAt, conj]
  | i :: j :: ks => by
    rw [List.forall_mem_cons, ← reads_conj htt hand (ks := j :: ks)]
    exact hand _ _

/-- `reads_conj` without callbacks. -/
abbrev plainConj (σ : State C []) {ks : List Nat} :=
  reads_conj (cs := cs) (T := Spec.sat σ) (ks := ks) trivial fun _ _ => Iff.rfl

/-- `reads_conj` with callbacks. -/
abbrev callbackConj (I : Invariant C) (σ : State C []) {ks : List Nat} :=
  reads_conj (cs := cs) (T := Spec.satC I true σ) (ks := ks) trivial fun _ _ => Iff.rfl

/-- Consequence for `V`: assume a whole conjunction where candidate `0` was
enough, keep one conjunct of what was proved. -/
def Picks (V : Spec C [] → Prop) : Prop :=
  ∀ (cs : List (Spec C [])) (p : Spec C []) (P : Prog C [] []) (js : List Nat) (i : Nat), i ∈ js →
    (V (.imp p (.box P (conjAt cs js))) → V (.imp p (.box P (cand cs i)))) ∧
    ∀ ks, 0 ∈ ks → V (.imp (.and p (cand cs 0)) (.box P (conjAt cs js))) →
      V (.imp (.and p (conjAt cs ks)) (.box P (cand cs i)))

theorem picks : Picks (C := C) Spec.Valid := by
  have post {σ : State C []} {cs : List (Spec C [])} {P : Prog C [] []} {js : List Nat} {i : Nat}
      (hi : i ∈ js) (h : Spec.sat σ (.box P (conjAt cs js))) : Spec.sat σ (.box P (cand cs i)) := by
    simp only [Spec.sat] at h ⊢
    cases hr : Prog.run σ P <;> simp only [hr] at h ⊢
    · exact h
    · exact (plainConj _).1 h i hi
  exact fun cs p P js i hi => ⟨fun h σ hp => post hi (h σ hp),
    fun ks h0 h σ hp => post hi (h σ ⟨hp.1, (plainConj _).1 hp.2 0 h0⟩)⟩

theorem picksC (I : Invariant C) : Picks (C := C) (Spec.ValidC I ·) := by
  have post {σ : State C []} {cs : List (Spec C [])} {P : Prog C [] []} {js : List Nat} {i : Nat}
      (hi : i ∈ js) (h : Spec.satC I true σ (.box P (conjAt cs js))) :
      Spec.satC I true σ (.box P (cand cs i)) := by
    intro o ho
    have := h o ho
    cases o with
    | ok o => exact (callbackConj _ _).1 this i hi
    | halt _ | violated => exact this
  exact fun cs p P js i hi => ⟨fun h σ hp => post hi (h σ hp),
    fun ks h0 h σ hp => post hi (h σ ⟨hp.1, (callbackConj _ _).1 hp.2 0 h0⟩)⟩

/-- The obligations of the rounds `rounds` that the constructor (`E`), the
first function (`A`) and the second one (`B`) meet. -/
def table (E A B : List Nat) (rounds : List (List Nat)) : List Ob :=
  E.map (.establish 0) ++
    rounds.flatMap fun ks => A.map (.preserve 0 ks) ++ B.map (.preserve 1 ks)

theorem table_sound {V : Spec C [] → Prop} {S : System C} (hV : Picks V) {E A B : List Nat}
    {rounds : List (List Nat)} (h0 : ∀ ks ∈ rounds, 0 ∈ ks)
    (hE : V ((S.entries.getD 0 default).establishes (conjAt cs E)))
    (hA : V ((S.steps.getD 0 default).preserves (cand cs 0) (conjAt cs A)))
    (hB : V ((S.steps.getD 1 default).preserves (cand cs 0) (conjAt cs B))) :
    ∀ o ∈ table E A B rounds, V (o.spec S cs) := by
  intro o ho
  simp only [table, List.mem_append, List.mem_map, List.mem_flatMap] at ho
  rcases ho with ⟨i, hi, rfl⟩ | ⟨ks, hk, ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩⟩
  · exact (hV cs _ _ E i hi).1 hE
  · exact (hV cs _ _ A i hi).2 ks (h0 ks hk) hA
  · exact (hV cs _ _ B i hi).2 ks (h0 ks hk) hB

end Table

/-! ## The candidates and the closers, for either contract -/

abbrev T (C : Contract) := Tm C [] (.val .uint)

def sv {C : Contract} (r : String) (h : C.rootType r = some (.prim .uint) := by rfl) : T C :=
  .app2 .find (.app0 .storage) (.app0 (.root r h))

def lit {C : Contract} (n : Nat) (h : PrimTy.uint.inRange (n : Int) = true := by decide) : T C :=
  .app0 (.lit ⟨n, h⟩)

def add {C : Contract} (a b : T C) : T C := .app2 (.binop .add rfl) a b

def le {C : Contract} (a b : T C) : Spec C [] :=
  .eq (.app2 (.binop .le (p := .uint) rfl) a b) (Tm.lit (p := .bool) true)

def candidates {C : Contract} (owed paid : T C) : List (Spec C []) :=
  [le (add owed paid) (lit 10),
   le owed (add paid (lit 3)),
   le paid (add owed (lit 10)),
   le paid owed,
   .eq (add owed paid) (lit 10)]

/-- The storage of either contract with the given `owed` and `paid`. -/
macro "books(" owed:num ", " paid:num ")" : term =>
  `(.cons (.prim (u $owed)) (.cons (.prim (u $paid)) .nil))

/-- A state with `10` in funds; the sender and the contract are at the default address. -/
def world {C : Contract} (st : Storage C) : State C [] :=
  { storage := st, H := [], heap := Heap.empty, env := (), selfBalance := ⟨10, rfl⟩ }

/-- The oracle that knows the obligations of the first round and of the round
`ks`: the constructor establishes candidates 0 to 3, `accrue()` preserves 0 to 2
and `settle()` preserves `B`. -/
def oracle {C : Contract} {S : System C} {cs : List (Spec C [])} {V : Spec C [] → Prop}
    (hV : Picks V) (B ks : List Nat) (h0 : 0 ∈ ks)
    (hE : V ((S.entries.getD 0 default).establishes (conjAt cs [0, 1, 2, 3])))
    (hA : V ((S.steps.getD 0 default).preserves (cand cs 0) (conjAt cs [0, 1, 2])))
    (hB : V ((S.steps.getD 1 default).preserves (cand cs 0) (conjAt cs B))) : Oracle V S cs :=
  .certified (table [0, 1, 2, 3] [0, 1, 2] B [[0, 1, 2, 3, 4], ks])
    (table_sound hV (by simp [h0]) hE hA hB)

/-- A valid formula whose programs never hand control out is valid with callbacks. -/
theorem lift {C : Contract} {I : Invariant C} {φ : Spec C []} (h : Spec.Valid φ)
    (hn : φ.toFml.callsBack true = false) : Spec.ValidC I φ :=
  fun σ => (Spec.satC_iff_sat I true φ hn σ).2 (h σ)

macro "site_simp " S:ident cs:ident : tactic => `(tactic|
  simp only [$S:ident, $cs:ident, candidates, cand, conjAt, conj, List.map, List.getD,
    Site.establishes, Site.preserves, sv, lit, add, le, Spec.toFml])

macro "site_plain " S:ident cs:ident : tactic => `(tactic| (
  refine Proves.valid (R := .all) ?_
  site_simp $S $cs
  sol_prove
  all_goals sol_leaf
  all_goals sol_close))

macro "site_callback " S:ident cs:ident : tactic => `(tactic| (
  refine (Spec.validC_iff _ _ true).2 (ProvesC.fmlValid ?_)
  site_simp $S $cs
  sol_prove))

/-- Every candidate holds in a given state, by evaluation. -/
macro "all_hold" : tactic => `(tactic| (
  intro i
  match i with
  | 0 | 1 | 2 | 3 => exact ⟨true, by with_unfolding_all rfl, rfl⟩
  | 4 => exact ⟨⟨10, rfl⟩, by with_unfolding_all rfl, rfl⟩
  | _ + 5 => exact trivial))

/-- A candidate fails in a given state, by evaluation. -/
macro "fails" : tactic => `(tactic| (
  rintro ⟨v, h1, h2⟩
  exact absurd (h1.trans h2.symm) (by with_unfolding_all decide)))

/-! ## The bookkeeping before the call -/

def Payer : Contract := contract!{
  uint owed; uint paid;
  constructor() { owed = 0; paid = 0; }
  function accrue() public { require(owed < 3); require(owed + paid < 10); owed += 1; }
  function settle() public {
    uint amt = owed; owed = 0; paid += amt;
    (bool ok, ) = payable(msg.sender).call{value: amt}("");
  }
}

def S : System Payer := houdiniSites[Payer](fun _ => [])

example : S.steps.map (·.name) = ["accrue", "settle"] := by decide +kernel

def cs : List (Spec Payer []) := candidates (sv "owed") (sv "paid")

/-- What a callee keeps: candidate 0. -/
def I : Invariant Payer := ⟨dl[Payer]{ owed + paid <= 10 }, rfl⟩

theorem ctor_fact :
    Spec.Valid ((S.entries.getD 0 default).establishes (conjAt cs [0, 1, 2, 3])) := by
  site_plain S cs

theorem accrue_fact :
    Spec.Valid ((S.steps.getD 0 default).preserves (cand cs 0) (conjAt cs [0, 1, 2])) := by
  site_plain S cs

theorem settle_fact :
    Spec.Valid ((S.steps.getD 1 default).preserves (cand cs 0) (conjAt cs [0, 1, 2])) := by
  site_plain S cs

theorem settle_factC :
    Spec.ValidC I ((S.steps.getD 1 default).preserves (cand cs 0) (conjAt cs [0, 2])) := by
  site_callback S cs

/-- The oracle for plain validity. -/
def O : Oracle Spec.Valid S cs :=
  oracle picks [0, 1, 2] [0, 1, 2] (by decide) ctor_fact accrue_fact settle_fact

/-- The oracle for callback validity. -/
def OC : Oracle (Spec.ValidC I ·) S cs :=
  oracle (picksC I) [0, 2] [0, 2] (by decide) (lift ctor_fact (by decide +kernel))
    (lift accrue_fact (by decide +kernel)) settle_factC

theorem kept_plain : filter O 3 = some [0, 1, 2] := by decide +kernel

theorem kept_callback : filter OC 3 = some [0, 2] := by decide +kernel

/-- **The list kept with callbacks is inductive with callbacks**, from the goal. -/
theorem callback_inductive :
    Inductive (Spec.ValidC I ·) S (.and (le (add (sv "owed") (sv "paid")) (lit 10))
      (le (sv "paid") (add (sv "owed") (lit 10)))) :=
  have goal : Goals.invariantCandidatesFiltered := invariant_candidates_filtered
  (goal.2 Payer I true S cs OC 3 [0, 2] kept_callback (List.cons_ne_nil _ _)).2

/-! ### The callback states behind the losses -/

/-- `owed = 5`, `paid = 5` meets every candidate. -/
theorem all_at_55 : ∀ i, Spec.satC I true (world books(5, 5)) (cand cs i) := by all_hold

/-- From there `settle()` books `0` and `10`, pays, and the callee may leave any
storage in which `I` holds; nothing runs after it.  So what `settle()` preserves
holds in each of them. -/
theorem settle_leaves {ks : List Nat} (st : Storage Payer)
    (hI : (I.fml.stateInv true).holds (world st))
    (h : Spec.ValidC I ((S.steps.getD 1 default).preserves (conjAt cs ks) (conjAt cs ks))) :
    ∀ i ∈ ks, Spec.satC I true (world st) (cand cs i) := by
  have H := h (world books(5, 5)) ⟨trivial, (callbackConj _ _).2 fun i _ => all_at_55 i⟩ _
    (.cons (.callBody rfl
      (.cons (execOfRun rfl rfl) (.cons (execOfRun rfl rfl) (.cons (execOfRun rfl rfl)
        (.cons (execOfRun rfl rfl)
        (.cons (ExecS.sendResume (st := st) (nt := []) (sb := ⟨10, rfl⟩)
          rfl rfl ?exit ?resume) .nil)))))) .nil)
  case exit => with_unfolding_all exact rfl
  case resume => exact hI
  exact (callbackConj _ _).1 H

/-- `I` holds at `owed = 10`, `paid = 0`; candidate 1 does not. -/
theorem lost_1 : (I.fml.stateInv true).holds (world books(10, 0)) ∧
    ¬ Spec.satC I true (world books(10, 0)) (cand cs 1) :=
  ⟨by with_unfolding_all exact rfl, by fails⟩

/-- **No oracle for callback validity keeps candidate 1, 3 or 4.** -/
theorem callback_most (O' : Oracle (Spec.ValidC I ·) S cs) {n : Nat} {ks : List Nat}
    (h : filter O' n = some ks) : ∀ i ∈ ks, i ∈ [0, 2] := by
  obtain ⟨hlt, -, hs⟩ := filter_sound (fun _ _ _ _ => satC_boxAnd) O' h
  have leaves := fun st hI => settle_leaves (ks := ks) st hI (hs _ (.tail _ (.head _)))
  intro i hi
  have hi5 : i < 5 := hlt i hi
  match i with
  | 0 | 2 => decide
  | 1 => exact (lost_1.2 (leaves _ lost_1.1 1 hi)).elim
  | 3 => exact absurd (leaves books(0, 10) (by with_unfolding_all exact rfl) 3 hi) (by fails)
  | 4 => exact absurd (leaves books(0, 0) (by with_unfolding_all exact rfl) 4 hi) (by fails)

/-- Without callbacks `settle()` from `owed = 5`, `paid = 5` ends in `0` and `10`,
and the constructor in `0` and `0`. -/
theorem plain_runs :
    (Prog.run (world books(5, 5)) (S.steps.getD 1 default).prog).map (·.st.storage) =
      .ok books(0, 10) ∧
    (Prog.run (world books(5, 5)) (S.entries.getD 0 default).prog).map (·.st.storage) =
      .ok books(0, 0) := by
  constructor <;> with_unfolding_all rfl

/-- **No oracle for plain validity keeps candidate 3 or 4.** -/
theorem plain_most (O' : Oracle Spec.Valid S cs) {n : Nat} {ks : List Nat}
    (h : filter O' n = some ks) : ∀ i ∈ ks, i ∈ [0, 1, 2] := by
  obtain ⟨hlt, he, hs⟩ := filter_sound (fun _ _ _ _ => sat_boxAnd) O' h
  have e : Spec.sat (world books(0, 0)) (conjAt cs ks) :=
    he _ (.head _) (world books(5, 5)) trivial
  have at55 : ∀ i, Spec.sat (world books(5, 5)) (cand cs i) := by all_hold
  have s : Spec.sat (world books(0, 10)) (conjAt cs ks) :=
    hs _ (.tail _ (.head _)) (world books(5, 5)) ⟨trivial, (plainConj _).2 fun i _ => at55 i⟩
  intro i hi
  have hi5 : i < 5 := hlt i hi
  match i with
  | 0 | 1 | 2 => decide
  | 3 => exact absurd ((plainConj _).1 s 3 hi) (by fails)
  | 4 => exact absurd ((plainConj _).1 e 4 hi) (by fails)

/-! ### A callee that keeps more -/

/-- Candidates 0 and 1. -/
def strong : Invariant Payer := ⟨dl[Payer]{ owed + paid <= 10 ∧ owed <= paid + 3 }, rfl⟩

theorem settle_strong :
    Spec.ValidC strong ((S.steps.getD 1 default).preserves (cand cs 0) (conjAt cs [0, 1, 2])) := by
  site_callback S cs

def OStrong : Oracle (Spec.ValidC strong ·) S cs :=
  oracle (picksC strong) [0, 1, 2] [0, 1, 2] (by decide) (lift ctor_fact (by decide +kernel))
    (lift accrue_fact (by decide +kernel)) settle_strong

/-- Against a callee that keeps candidate 1 too, the plain list is kept. -/
theorem kept_strong : filter OStrong 3 = filter O 3 := by decide +kernel

/-! ## Control: the call before the bookkeeping -/

namespace Early

def Payer : Contract := contract!{
  uint owed; uint paid;
  constructor() { owed = 0; paid = 0; }
  function accrue() public { require(owed < 3); require(owed + paid < 10); owed += 1; }
  function settle() public {
    uint amt = owed;
    (bool ok, ) = payable(msg.sender).call{value: amt}("");
    owed = 0; paid += amt;
  }
}

def S : System Payer := houdiniSites[Payer](fun _ => [])

def cs : List (Spec Payer []) := candidates (sv "owed") (sv "paid")

def I : Invariant Payer := ⟨dl[Payer]{ owed + paid <= 10 }, rfl⟩

theorem ctor_fact :
    Spec.Valid ((S.entries.getD 0 default).establishes (conjAt cs [0, 1, 2, 3])) := by
  site_plain S cs

theorem accrue_fact :
    Spec.Valid ((S.steps.getD 0 default).preserves (cand cs 0) (conjAt cs [0, 1, 2])) := by
  site_plain S cs

theorem settle_fact :
    Spec.Valid ((S.steps.getD 1 default).preserves (cand cs 0) (conjAt cs [0, 1, 2])) := by
  site_plain S cs

theorem settle_factC :
    Spec.ValidC I ((S.steps.getD 1 default).preserves (cand cs 0) (conjAt cs [1])) := by
  site_callback S cs

def O : Oracle Spec.Valid S cs :=
  oracle picks [0, 1, 2] [0, 1, 2] (by decide) ctor_fact accrue_fact settle_fact

def OC : Oracle (Spec.ValidC I ·) S cs :=
  oracle (picksC I) [1] [0] (by decide) (lift ctor_fact (by decide +kernel))
    (lift accrue_fact (by decide +kernel)) settle_factC

/-- Without callbacks the list is the one of the other order. -/
theorem kept_plain : filter O 3 = some [0, 1, 2] := by decide +kernel

/-- With this oracle only candidate 1 is left after the first round, the second
loses it, and the filter refuses the empty conjunction.  No oracle does better:
`callback_none`. -/
theorem kept_callback : filter OC 3 = none ∧
    [0, 1, 2, 3, 4].filter (keeps OC [0, 1, 2, 3, 4]) = [1] ∧
    [1].filter (keeps OC [1]) = [] := by decide +kernel

/-- An ordinary run of `settle()` from `owed = 5`, `paid = 5` ends in `0` and `10`:
the storage in which `settle_twice` resumes. -/
theorem settle_books :
    (Prog.run (world books(5, 5)) (S.steps.getD 1 default).prog).map (·.st.storage) =
      .ok books(0, 10) := by
  with_unfolding_all rfl

/-- From `owed = 5`, `paid = 5`, when the call resumes with `0` and `10` in the books,
`settle()` books its `5` on top and ends in `0` and `15`. -/
theorem settle_twice {J : Spec Payer []} {ks : List Nat}
    (hJ : Spec.satC I true (world books(5, 5)) J)
    (h : Spec.ValidC I ((S.steps.getD 1 default).preserves J (conjAt cs ks))) :
    ∀ i ∈ ks, Spec.satC I true (world books(0, 15)) (cand cs i) := by
  have H := h (world books(5, 5)) ⟨trivial, hJ⟩ _
    (.cons (.callBody rfl
      (.cons (execOfRun rfl rfl) (.cons (execOfRun rfl rfl)
        (.cons (ExecS.sendResume (st := books(0, 10)) (nt := []) (sb := ⟨10, rfl⟩)
          rfl rfl ?exit ?resume)
        (.cons (execOfRun rfl rfl) (.cons (execOfRun rfl rfl) .nil)))))) .nil)
  case exit => with_unfolding_all exact rfl
  case resume => with_unfolding_all exact rfl
  exact (callbackConj _ _).1 H

/-- From `owed = 0`, `paid = 11`, where candidate 1 holds, control leaves with `I` broken. -/
theorem settle_exit {J Q : Spec Payer []} (hJ : Spec.satC I true (world books(0, 11)) J) :
    ¬ Spec.ValidC I ((S.steps.getD 1 default).preserves J Q) := by
  intro h
  refine h (world books(0, 11)) ⟨trivial, hJ⟩ _
    (.violated (.callBody (o := .violated) rfl
      (.cons (execOfRun rfl rfl) (.cons (execOfRun rfl rfl)
        (.violated (ExecS.sendViolated rfl rfl fun hI => ?_))))))
  simp only [StateInv.at, Fml.stateInv, I, holds] at hI
  exact absurd hI (by with_unfolding_all decide)

/-- **With callbacks no candidate survives, whatever the oracle**: 0, 2, 3 and 4
fail when the call resumes with `0` and `10` in the books, and 1 alone lets `I` break at the call. -/
theorem callback_none (O' : Oracle (Spec.ValidC I ·) S cs) (n : Nat) : filter O' n = none := by
  cases h : filter O' n with
  | none => rfl
  | some ks =>
    obtain ⟨hlt, -, hs⟩ := filter_sound (fun _ _ _ _ => satC_boxAnd) O' h
    have hs := hs _ (.tail _ (.head _))
    have at55 : ∀ i, Spec.satC I true (world books(5, 5)) (cand cs i) := by all_hold
    have twice := settle_twice ((callbackConj _ _).2 fun i _ => at55 i) hs
    refine (settle_exit ((callbackConj _ _).2 fun i hi => ?_) hs).elim
    have hi5 : i < 5 := hlt i hi
    match i with
    | 0 => exact absurd (twice 0 hi) (by fails)
    | 1 => exact ⟨true, by with_unfolding_all rfl, rfl⟩
    | 2 => exact absurd (twice 2 hi) (by fails)
    | 3 => exact absurd (twice 3 hi) (by fails)
    | 4 => exact absurd (twice 4 hi) (by fails)

end Early

-- The results rest on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [``kept_plain, ``kept_callback, ``callback_inductive, ``callback_most, ``plain_most,
      ``kept_strong, ``Early.kept_plain, ``Early.kept_callback, ``Early.callback_none] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.InvariantCandidates.Callback
