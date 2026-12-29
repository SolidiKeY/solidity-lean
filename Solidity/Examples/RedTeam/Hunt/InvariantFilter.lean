import Solidity.Calculus.Closers
import Solidity.Calculus.Close
import Solidity.Calculus.Surface
import Solidity.Tools.Houdini

/-!
# Hunt: the invariant-candidate filter

No false claim was found. The attacks run against the plain half of
`Solidity.Goals.invariantCandidatesFiltered`; attacks 4 and 6 also against its callback half.

`trace` deploys a contract on fresh storage and runs numbered steps. `not_kept`: a candidate that is
false after some trace is kept by no sound oracle, at no round limit; `not_kept_callback` is its
form for the callback half of the goal, for sites and candidates that call nobody back.

1. **An oracle that answers yes wrongly.** The premise that excludes it is `Oracle.sound`. One wrong
   yes makes the filter keep a conjunction that is not inductive (`WrongOracle.bad_result`); no
   oracle for `Spec.Valid` has that table (`WrongOracle.excluded`).
2. **A round limit reached too early.** The filter refuses (`RoundLimit.refused`). The list it held
   is not inductive (`RoundLimit.held_not_inductive`). An answer is the same at every larger limit
   (`filter_limit`).
3. **Duplicates and `false`.** Here both copies stay (`Duplicates.run`), and the conjunction is
   inductive (`Duplicates.run_inductive`). `false` is refused where the first entry returns from
   the fresh state (`FalseCandidate.refused`). *Boundary*: with a constructor that always reverts it is kept, and is
   inductive because nothing is deployed (`FalseCandidate.kept_vacuously`).
4. **A candidate that the constructor does not establish.** It is dropped although every function
   preserves it with the other candidate (`NotEstablished.run`, `NotEstablished.preserved`), and no
   oracle keeps it (`NotEstablished.refused`, `NotEstablished.refused_callback`).
5. **A function missing from the system.** The filter answers for the system it is given, so
   without `poke` it keeps a conjunction that is not inductive for the contract
   (`MissingFunction.run`). `System.ofContract` does not generate that system
   (`MissingFunction.not_generated`). *Boundary*, stated in `Solidity/Tools/Houdini.lean`: a
   generated system covers the functions in `Contract.funs`, for one choice of arguments. `x == 0` is kept for `set(0)` and refused for `set(1)`
   (`MissingFunction.one_argument`).
6. **A candidate that needs a dropped one.** It survives the round that drops the other and is
   dropped in the next (`Dependent.rounds`); what stays is inductive (`Dependent.run_inductive`,
   `Dependent.run_callback`), and no oracle keeps either (`Dependent.refused`,
   `Dependent.refused_callback`).
-/

namespace Solidity.HuntInvariantFilter

open Solidity.Houdini
open scoped Solidity.Scoped

/-! ## What a kept candidate must survive -/

section Reach

variable {C : Contract}

/-- Classical at `∀` and `wt`; the readings used here compute. -/
@[local instance] noncomputable def decSat : {Γ : Ctx} → (σ : State C Γ) → (φ : Spec C Γ) →
    Decidable (Spec.sat σ φ)
  | _, _, .tt => .isTrue trivial
  | _, σ, .eq a b =>
    decidable_of_iff ((a.eval σ).isSome = true ∧ a.eval σ = b.eval σ) (by
      cases h : a.eval σ <;> simp [Spec.sat, h, eq_comm])
  | _, σ, .wellFormed s => Classical.propDecidable _
  | _, σ, .not φ => @instDecidableNot _ (decSat σ φ)
  | _, σ, .and φ ψ => @instDecidableAnd _ _ (decSat σ φ) (decSat σ ψ)
  | _, σ, .imp φ ψ => @instDecidableForall _ _ (decSat σ φ) (decSat σ ψ)
  | _, _, .all _ _ _ => Classical.propDecidable _
  | _, σ, .box P φ => by
    unfold Spec.sat
    cases Prog.run σ P with
    | ok o => exact decSat o.st φ
    | error e => exact inferInstanceAs (Decidable (e ≠ .panic))
  | _, σ, .diamond P φ => by
    unfold Spec.sat
    cases Prog.run σ P with
    | ok o => exact decSat o.st φ
    | error e => exact inferInstanceAs (Decidable (e = .exhausted))

theorem sat_conj {σ : State C []} : ∀ {l : List (Spec C [])},
    Spec.sat σ (conj l) ↔ ∀ c ∈ l, Spec.sat σ c
  | [] => by simp [conj, Spec.sat]
  | [c] => by simp [conj]
  | c :: d :: ds => by
    rw [List.forall_mem_cons, ← sat_conj (l := d :: ds)]
    rfl

/-- The state a site leaves when its precondition holds and its program returns. -/
noncomputable def after (σ : State C []) (s : Site C) : Option (State C []) :=
  if Spec.sat σ s.pre then
    match Prog.run σ s.prog with
    | .ok o => some o.st
    | .error _ => none
  else none

/-- Deploy on fresh storage with the first entry, then run the steps numbered `js`. -/
noncomputable def trace (S : System C) (js : List Nat) : Option (State C []) :=
  js.foldl (fun σ j => σ.bind fun σ => S.steps[j]?.bind (after σ))
    (S.entries[0]?.bind (after (State.init C)))

theorem sat_after {p J : Spec C []} {s : Site C} {σ τ : State C []}
    (hv : Spec.Valid (.imp p (.box s.prog J))) (hp : Spec.sat σ s.pre → Spec.sat σ p)
    (h : after σ s = some τ) : Spec.sat τ J := by
  unfold after at h
  split at h
  · rename_i hs
    have hb := hv σ (hp hs)
    simp only [Spec.sat] at hb
    split at h <;> rename_i hr
    · rw [hr] at hb; cases h; exact hb
    · cases h
  · cases h

/-- An inductive formula holds after every trace. -/
theorem sat_trace {S : System C} {J : Spec C []} (hJ : Inductive Spec.Valid S J)
    (js : List Nat) : ∀ {τ : State C []}, trace S js = some τ → Spec.sat τ J := by
  have hfold : ∀ (js : List Nat) (σ : Option (State C [])), (∀ τ, σ = some τ → Spec.sat τ J) →
      ∀ τ, js.foldl (fun σ j => σ.bind fun σ => S.steps[j]?.bind (after σ)) σ = some τ →
        Spec.sat τ J := by
    intro js
    induction js with
    | nil => exact fun _ h => h
    | cons j js ih =>
      refine fun σ hσ => ih _ fun τ h => ?_
      obtain ⟨ρ, hρ, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
      exact sat_after (hJ.2 s (List.mem_of_getElem? hs)) (fun hp => ⟨hp, hσ ρ hρ⟩) h
  refine fun {τ} => hfold js _ (fun τ h => ?_) τ
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
  exact sat_after (hJ.1 s (List.mem_of_getElem? hs)) id h

/-- The trace returns, and `φ` is false in the state it leaves. -/
def Breaks (S : System C) (js : List Nat) (φ : Spec C []) : Prop :=
  (trace S js).any (fun σ => !decide (Spec.sat σ φ)) = true

@[local instance] noncomputable def decBreaks {S : System C} {js : List Nat} {φ : Spec C []} :
    Decidable (Breaks S js φ) :=
  inferInstanceAs (Decidable (_ = true))

/-- A formula that a trace breaks is not inductive. -/
theorem not_inductive {S : System C} {J : Spec C []} {js : List Nat} (hb : Breaks S js J) :
    ¬ Inductive Spec.Valid S J := fun hJ => by
  obtain ⟨σ, hσ, hn⟩ := (Option.any_eq_true ..).1 hb
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hn
  exact hn (sat_trace hJ js hσ)

/-- **No oracle keeps a candidate that a trace breaks**, whatever it answers, at any round limit. -/
theorem not_kept {S : System C} {cs : List (Spec C [])} (O : Oracle Spec.Valid S cs) {n : Nat}
    {ks js : List Nat} {i : Nat} (h : filter O n = some ks) (hb : Breaks S js (cand cs i)) :
    i ∉ ks := fun hi => by
  obtain ⟨σ, hσ, hn⟩ := (Option.any_eq_true ..).1 hb
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hn
  exact hn (sat_conj.1 (sat_trace (filter_sound (fun _ _ _ _ => sat_boxAnd) O h).2 js hσ) _
    (List.mem_map_of_mem hi))

theorem conj_quiet {pay : Bool} : ∀ {l : List (Spec C [])},
    (∀ c ∈ l, c.toFml.callsBack pay = false) → (conj l).toFml.callsBack pay = false
  | [], _ => rfl
  | [c], h => h c (List.mem_singleton_self c)
  | c :: d :: ds, h => by
    show (c.toFml.callsBack pay || (conj (d :: ds)).toFml.callsBack pay) = false
    rw [h c (List.mem_cons_self ..), conj_quiet fun e he => h e (List.mem_cons_of_mem c he)]
    rfl

/-- `not_kept` for the callback half of the goal, where neither the sites nor the candidates call
out. -/
theorem not_kept_callback {I : Invariant C} {pay : Bool} {S : System C} {cs : List (Spec C [])}
    (hS : ∀ s ∈ S.entries ++ S.steps, (s.establishes .tt).toFml.callsBack pay = false)
    (hcs : ∀ c ∈ cs, c.toFml.callsBack pay = false)
    (O : Oracle (fun φ => Spec.ValidC I φ pay) S cs) {n : Nat} {ks js : List Nat} {i : Nat}
    (h : filter O n = some ks) (hb : Breaks S js (cand cs i)) : i ∉ ks := fun hi => by
  obtain ⟨hlt, hJ⟩ := filter_sound (fun _ _ _ _ => satC_boxAnd) O h
  have hq : (conj (kept cs ks)).toFml.callsBack pay = false := conj_quiet fun c hc => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
    rw [cand, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlt k hk)]
    exact hcs _ (List.getElem_mem _)
  have hplain : Inductive Spec.Valid S (conj (kept cs ks)) := by
    refine ⟨fun s hs σ => (Spec.satC_iff_sat I pay _ ?_ σ).1 (hJ.1 s hs σ),
      fun s hs σ => (Spec.satC_iff_sat I pay _ ?_ σ).1 (hJ.2 s hs σ)⟩
    · have := hS s (List.mem_append_left _ hs)
      simp only [Site.establishes, Spec.toFml, Fml.callsBack_imp, Fml.callsBack_modal,
        Bool.or_eq_false_iff] at this ⊢
      exact ⟨this.1, this.2.1, hq⟩
    · have := hS s (List.mem_append_right _ hs)
      simp only [Site.establishes, Site.preserves, Spec.toFml, Fml.callsBack_imp,
        Fml.callsBack_and, Fml.callsBack_modal, Bool.or_eq_false_iff] at this ⊢
      exact ⟨⟨this.1, hq⟩, this.2.1, hq⟩
  obtain ⟨σ, hσ, hn⟩ := (Option.any_eq_true ..).1 hb
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hn
  exact hn (sat_conj.1 (sat_trace hplain js hσ) _ (List.mem_map_of_mem hi))

/-- A larger round limit does not change an answer. -/
theorem filterFrom_mono {V : Spec C [] → Prop} {S : System C} {cs : List (Spec C [])}
    (O : Oracle V S cs) {js : List Nat} : ∀ {n m : Nat} {ks : List Nat}, n ≤ m →
      filterFrom O n ks = some js → filterFrom O m ks = some js
  | 0, 0, _, _, h => h
  | 0, _ + 1, ks, _, h => by
    simp only [filterFrom] at h ⊢
    split at h
    · subst ks; simpa using h
    · cases h
  | n + 1, m + 1, ks, hle, h => by
    simp only [filterFrom] at h ⊢
    split at h <;> rename_i hl
    · rw [if_pos hl]; exact h
    · rw [if_neg hl]; exact filterFrom_mono O (Nat.le_of_succ_le_succ hle) h

/-- **The answer does not depend on the round limit**: a limit too small gives no answer. -/
theorem filter_limit {V : Spec C [] → Prop} {S : System C} {cs : List (Spec C [])}
    (O : Oracle V S cs) {n m : Nat} {ks : List Nat} (hle : n ≤ m) (h : filter O n = some ks) :
    filter O m = some ks := by
  have hr : filterFrom O n (List.range cs.length) = some ks := by
    simp only [filter] at h
    split at h
    · cases h
    · exact h
  simp only [filter, hr, filterFrom_mono O hle hr] at h ⊢
  exact h

end Reach

attribute [local instance] decBreaks

/-! ## The contract of the attacks -/

/-- `z == 1` is preserved while `w == 0` is assumed, and `arm` breaks `w == 0`. -/
def C : Contract := contract!{
  uint x; uint z; uint w;
  constructor() { x = 0; z = 1; w = 0; }
  function arm() public { w = 1; }
  function poke() public { if (w == 1) { z = 2; } }
}

/-- `r == n` for a `uint` state variable `r`. -/
def is {C : Contract} (r : String) (n : Nat) (h : C.rootType r = some (.prim .uint) := by rfl)
    (hn : PrimTy.uint.inRange (n : Int) = true := by decide) : Spec C [] :=
  .eq (.app2 .find (.app0 .storage) (.app0 (.root r h))) (.app0 (.lit ⟨n, hn⟩))

def S : System C := houdiniSites[C](fun _ => [])

def cs : List (Spec C []) := [is "x" 0, is "w" 0, is "z" 1]

/-- Derive each obligation of a table. -/
local macro "hunt_obligations" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals
    simp only [Ob.spec, cand, conjAt, conj, List.map, List.getD, Site.establishes,
      Site.preserves, is, Spec.toFml, $ds,*]
    sol_prove
  all_goals sol_leaf
  all_goals sol_close))

def proved : List Ob :=
  [.establish 0 0, .establish 0 1, .establish 0 2,
    .preserve 0 [0, 1, 2] 0, .preserve 1 [0, 1, 2] 0, .preserve 1 [0, 1, 2] 1,
    .preserve 0 [0, 1, 2] 2, .preserve 1 [0, 1, 2] 2,
    .preserve 0 [0, 2] 0, .preserve 1 [0, 2] 0, .preserve 0 [0, 2] 2,
    .preserve 0 [0] 0, .preserve 1 [0] 0]

theorem derived : ∀ o ∈ proved, Proves C .all [] .nil (o.spec S cs).toFml := by
  unfold proved
  hunt_obligations [S, cs]

def O : Oracle Spec.Valid S cs := .proves .all proved derived

theorem quiet {pay : Bool} :
    ∀ s ∈ S.entries ++ S.steps, (s.establishes .tt).toFml.callsBack pay = false := by
  cases pay <;> decide +kernel

/-! ## 6. A candidate that needs a dropped one -/

namespace Dependent

/-- `z == 1` survives the round that drops `w == 0`, then fails without it. -/
theorem rounds : failures O [0, 1, 2] = [.preserve 0 [0, 1, 2] 1] ∧
    failures O [0, 2] = [.preserve 1 [0, 2] 2] ∧ failures O [0] = [] := by decide +kernel

theorem run : filter O 3 = some [0] := by decide +kernel

theorem run_inductive : Inductive Spec.Valid S (is "x" 0) :=
  (invariant_candidates_filtered.1 C S cs O 3 [0] run (List.cons_ne_nil _ _)).2

/-- The same run and result with callbacks. -/
theorem run_callback (I : Invariant C) (pay : Bool) :
    ∃ A : Oracle (fun φ => Spec.ValidC I φ pay) S cs, filter A 3 = some [0] ∧
      Inductive (fun φ => Spec.ValidC I φ pay) S (is "x" 0) :=
  have hq : ∀ o ∈ proved, (o.spec S cs).toFml.callsBack pay = false := by
    cases pay <;> decide +kernel
  let A : Oracle (fun φ => Spec.ValidC I φ pay) S cs :=
    .provesC I pay proved fun o ho => .plain (derived o ho) (hq o ho)
  have hA : filter A 3 = some [0] := run
  ⟨A, hA, (invariant_candidates_filtered.2 C I pay S cs A 3 [0] hA (List.cons_ne_nil _ _)).2⟩

/-- `constructor(); arm();` leaves `w = 1`, and `poke();` then `z = 2`. -/
theorem broken : Breaks S [0] (cand cs 1) ∧ Breaks S [0, 1] (cand cs 2) := by decide +kernel

/-- No oracle keeps either of them. -/
theorem refused (O : Oracle Spec.Valid S cs) {n : Nat} {ks : List Nat}
    (h : filter O n = some ks) : 1 ∉ ks ∧ 2 ∉ ks :=
  ⟨not_kept O h broken.1, not_kept O h broken.2⟩

/-- The same with callbacks, under every invariant and payment policy. -/
theorem refused_callback {I : Invariant C} {pay : Bool}
    (O : Oracle (fun φ => Spec.ValidC I φ pay) S cs) {n : Nat} {ks : List Nat}
    (h : filter O n = some ks) : 1 ∉ ks ∧ 2 ∉ ks := by
  have hcs : ∀ c ∈ cs, c.toFml.callsBack pay = false := by cases pay <;> decide +kernel
  exact ⟨not_kept_callback quiet hcs O h broken.1, not_kept_callback quiet hcs O h broken.2⟩

end Dependent

/-! ## 2. The round limit -/

namespace RoundLimit

/-- Two rounds drop `w == 0` and `z == 1`; the list `[0]` is not yet seen to be stable. -/
theorem refused : filter O 0 = none ∧ filter O 1 = none ∧ filter O 2 = none := by decide +kernel

/-- The list held after one round is not inductive: returning it at the limit would be wrong. -/
theorem held_not_inductive : (List.range 3).filter (keeps O (List.range 3)) = [0, 2] ∧
    ¬ Inductive Spec.Valid S (conj (kept cs [0, 2])) :=
  ⟨by decide +kernel, not_inductive (js := [0, 1]) (by decide +kernel)⟩

end RoundLimit

/-! ## 1. An oracle that answers yes wrongly -/

namespace WrongOracle

/-- `O`, and one wrong yes: `poke` preserves `z == 1`. It is an oracle for the trivial validity
only: `Oracle.sound` holds of no such table at `Spec.Valid` (`excluded`). -/
def lying : Oracle (fun _ => True) S cs where
  check o := O.check o || o == .preserve 1 [0, 2] 2
  sound _ _ := trivial

/-- Without `Oracle.sound` at `Spec.Valid` the filter keeps a conjunction that is not inductive. -/
theorem bad_result : filter lying 2 = some [0, 2] ∧
    ¬ Inductive Spec.Valid S (conj (kept cs [0, 2])) :=
  ⟨by decide +kernel, RoundLimit.held_not_inductive.2⟩

/-- The premise `Oracle.sound` excludes this table: no oracle for `Spec.Valid` answers so. -/
theorem excluded (A : Oracle Spec.Valid S cs) : A.check ≠ lying.check := fun h => by
  have hc : keeps A = keeps lying := by funext ks i; simp only [keeps, h]
  have hf : ∀ n ks, filterFrom A n ks = filterFrom lying n ks := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => intro ks; simp only [filterFrom, hc, ih]
  have hk : filter A 2 = filter lying 2 := by simp only [filter, hc, hf]
  exact (Dependent.refused A (hk.trans bad_result.1)).2 (by decide)

end WrongOracle

/-! ## 3. Duplicates, and `false` -/

namespace Duplicates

def twice : List (Spec C []) := [is "x" 0, is "x" 0, .not .tt]

def table : Oracle Spec.Valid S twice :=
  .proves .all [.establish 0 0, .establish 0 1,
    .preserve 0 [0, 1, 2] 0, .preserve 1 [0, 1, 2] 0,
    .preserve 0 [0, 1, 2] 1, .preserve 1 [0, 1, 2] 1,
    .preserve 0 [0, 1] 0, .preserve 1 [0, 1] 0, .preserve 0 [0, 1] 1, .preserve 1 [0, 1] 1]
    (by hunt_obligations [S, twice])

/-- Both copies are kept and `false` is dropped. -/
theorem run : filter table 2 = some [0, 1] := by decide +kernel

theorem run_inductive : Inductive Spec.Valid S (.and (is "x" 0) (is "x" 0)) :=
  (invariant_candidates_filtered.1 C S twice table 2 [0, 1] run (List.cons_ne_nil _ _)).2

end Duplicates

namespace FalseCandidate

/-- No oracle keeps `false` where the first entry returns from the fresh state. -/
theorem refused {C : Contract} {S : System C} {cs : List (Spec C [])}
    (O : Oracle Spec.Valid S cs) {n i : Nat} {ks : List Nat} (hd : (trace S []).isSome = true)
    (hi : cand cs i = .not .tt) (h : filter O n = some ks) : i ∉ ks := by
  refine not_kept (js := []) O h ?_
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 hd
  simp [Breaks, hσ, hi, Spec.sat]

theorem deploys : (trace S []).isSome = true := by decide +kernel

/-- A contract that no transaction deploys. -/
def R : Contract := contract!{
  uint x;
  constructor() { revert(); }
  function set() public { x = 1; }
}

def SR : System R := houdiniSites[R](fun _ => [])

def onlyFalse : Oracle Spec.Valid SR [.not .tt] :=
  .proves .all [.establish 0 0, .preserve 0 [0] 0] (by hunt_obligations [SR])

/-- Boundary: here `false` is kept, and it is inductive: there is no deployed state. -/
theorem kept_vacuously : filter onlyFalse 1 = some [0] ∧ Inductive Spec.Valid SR (.not .tt) ∧
    (trace SR []).isNone = true :=
  have run : filter onlyFalse 1 = some [0] := by decide +kernel
  ⟨run, (invariant_candidates_filtered.1 R SR _ onlyFalse 1 [0] run (List.cons_ne_nil _ _)).2,
    by decide +kernel⟩

end FalseCandidate

/-! ## 4. A candidate that the constructor does not establish -/

namespace NotEstablished

/-- Every function preserves `x == 0 ∧ z == 2`; the constructor sets `z = 1`. -/
def late : List (Spec C []) := [is "x" 0, is "z" 2]

def table : Oracle Spec.Valid S late :=
  .proves .all [.establish 0 0,
    .preserve 0 [0, 1] 0, .preserve 1 [0, 1] 0, .preserve 0 [0, 1] 1, .preserve 1 [0, 1] 1,
    .preserve 0 [0] 0, .preserve 1 [0] 0] (by hunt_obligations [S, late])

/-- The entry alone drops it. -/
theorem run : failures table [0, 1] = [.establish 0 1] ∧ filter table 2 = some [0] := by
  decide +kernel

/-- Both steps preserve it, from the candidate list. -/
theorem preserved : ∀ s < 2, Spec.Valid ((Ob.preserve s [0, 1] 1).spec S late) := fun s hs =>
  table.sound _ (by revert s; decide +kernel)

theorem refused (O : Oracle Spec.Valid S late) {n : Nat} {ks : List Nat}
    (h : filter O n = some ks) : 1 ∉ ks :=
  not_kept (js := []) O h (by decide +kernel)

theorem refused_callback {I : Invariant C} {pay : Bool}
    (O : Oracle (fun φ => Spec.ValidC I φ pay) S late) {n : Nat} {ks : List Nat}
    (h : filter O n = some ks) : 1 ∉ ks :=
  not_kept_callback (js := []) quiet (by cases pay <;> decide +kernel) O h (by decide +kernel)

end NotEstablished

/-! ## 5. A function missing from the system -/

namespace MissingFunction

/-- `S` without `poke`. -/
def short : System C := { S with steps := S.steps.take 1 }

def table : Oracle Spec.Valid short cs :=
  .proves .all [.establish 0 0, .establish 0 1, .establish 0 2,
    .preserve 0 [0, 1, 2] 0, .preserve 0 [0, 1, 2] 2, .preserve 0 [0, 2] 0, .preserve 0 [0, 2] 2]
    (by hunt_obligations [short, S, cs, List.take])

/-- The filter answers for the system it is given: `z == 1` is kept, and is not inductive for the
whole contract. -/
theorem run : filter table 2 = some [0, 2] ∧ Inductive Spec.Valid short (conj (kept cs [0, 2])) ∧
    ¬ Inductive Spec.Valid S (conj (kept cs [0, 2])) :=
  have run : filter table 2 = some [0, 2] := by decide +kernel
  ⟨run, (invariant_candidates_filtered.1 C short cs table 2 _ run (List.cons_ne_nil _ _)).2,
    RoundLimit.held_not_inductive.2⟩

/-- `System.ofContract` never generates it, for any arguments. -/
theorem not_generated [FreshNames] (args : String → List RawExpr) :
    System.ofContract C args ≠ .ok short := fun h =>
  absurd (System.coverage h).2 (by decide +kernel)

/-- `set` takes an argument. -/
def D : Contract := contract!{
  uint x;
  constructor() { x = 0; }
  function set(uint v) public { x = v; }
}

def zero : System D := houdiniSites[D](fun f => if f = "set" then [.num 0] else [])
def one : System D := houdiniSites[D](fun f => if f = "set" then [.num 1] else [])

def setZero : Oracle Spec.Valid zero [is "x" 0] :=
  .proves .all [.establish 0 0, .preserve 0 [0] 0] (by hunt_obligations [zero])

/-- Boundary: a generated system names every function, but calls it at the given arguments only.
`x == 0` is kept for `set(0)`; no oracle keeps it for `set(1)`. -/
theorem one_argument : zero.steps.map Site.name = D.funs.map Prod.fst ∧
    filter setZero 1 = some [0] ∧
    ∀ (O : Oracle Spec.Valid one [is "x" 0]) (n : Nat) (ks : List Nat),
      filter O n = some ks → 0 ∉ ks :=
  ⟨by decide +kernel, by decide +kernel,
    fun O _ _ h => not_kept (js := [0]) O h (by decide +kernel)⟩

end MissingFunction

open Lean Elab Command in
run_elab do
  let targets := [``not_kept, ``not_kept_callback, ``filter_limit, ``Dependent.rounds,
    ``Dependent.run_inductive, ``Dependent.run_callback, ``NotEstablished.refused_callback,
    ``Dependent.refused, ``Dependent.refused_callback,
    ``RoundLimit.refused, ``RoundLimit.held_not_inductive, ``WrongOracle.bad_result,
    ``WrongOracle.excluded, ``Duplicates.run_inductive, ``FalseCandidate.refused,
    ``FalseCandidate.deploys, ``FalseCandidate.kept_vacuously, ``NotEstablished.run,
    ``NotEstablished.preserved, ``NotEstablished.refused, ``MissingFunction.run,
    ``MissingFunction.not_generated, ``MissingFunction.one_argument]
  -- One traversal for all targets: they share almost every dependency.
  let (_, found) := ((targets.forM CollectAxioms.collect).run (← getEnv)).run {}
  unless found.axioms.all [``propext, ``Classical.choice, ``Quot.sound].contains do
    throwError "unexpected logical dependencies: {found.axioms}"

end Solidity.HuntInvariantFilter
