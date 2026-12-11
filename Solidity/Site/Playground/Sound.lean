import Solidity.Site.PlaygroundDraft
import Solidity.Calculus.Sound

/-! # The playground's `Sound` conjunct

`checkWithGoals_sound`: every goal a successful `DirectRuntime.checkWithGoals`
run captures is `Backed`: a result shown as proved means `ValidA` of the
captured obligation at the invariant `⊤` under `assumptionsOf`, a result shown
as wrong means its negation, anything else claims nothing. This is the `Sound`
conjunct of `Solidity.Goals.playground`; the other conjuncts and the
composition are other steps.

The proof follows the runtime and reuses the existing soundness theorems:

* the request plan only verifies goals whose contract the shared decoder built,
  and that contract reads in the legacy order (`contract_order`), so the order
  component of `ValidA` holds; listing captures carry no result (`Good`,
  `requestPlan_good`);
* `compiledResult` answers `proved` only where nothing calls back and the walk
  `Seq.run` closes every leaf (`Seq.run_sound`, `Proves.fmlValid`; the
  runtime's arithmetic leaf closer by `SpecProposal.leaf_sound` and its own
  `Stronger.sound`), and otherwise defers to `Frontend.directResult`;
* `directResult` answers `proved` from `SpecProposal.sound` or the arithmetic
  decision's proof, and `refuted` only with a state `Fml.eval3Peel` evaluated to
  false (`Fml.not_valid_of_eval3Peel`).

The runtime's definitions are private to `Solidity.Tools.DirectRuntime`; they
are named here by their private names, not copied. -/

namespace Solidity.Site.Playground.SoundProof

open Lean Solidity Solidity.Tools.DirectRuntime Solidity.Site.PlaygroundDraft
open Solidity.Frontend Solidity.Frontend.ExecutableAst.Shared

open Lean Elab Command in
/-- Name private declarations of an imported module (no copy is made). -/
local elab "open_private " ids:ident* " from " mod:ident " in " ns:ident : command =>
  modifyScope fun sc => { sc with openDecls := ids.toList.map (fun id =>
    OpenDecl.explicit id.getId (mkPrivateNameCore mod.getId (ns.getId ++ id.getId))) ++ sc.openDecls }

open_private compiledResult arithmeticLeaf prepareLeaf Stronger Stronger.sound RequestPlan
  RequestPlan.done RequestPlan.listing RequestPlan.verify RequestPlan.trace requestPlan successfulTrace finishRow buildObligation hasAnnotatedLoop unrollLoops
  from Solidity.Tools.DirectRuntime in Solidity.Tools.DirectRuntime
open_private decodeContract from Solidity.Frontend.ExecutableAst.Shared.Translate
  in Solidity.Frontend.ExecutableAst.Shared


/-! ## Successful results of an `Except` computation -/

/-- Every successful result of `x` satisfies `P`. -/
def Post {ε α : Type} (P : α → Prop) (x : Except ε α) : Prop := ∀ a, x = .ok a → P a

theorem post_pure {ε α : Type} {P : α → Prop} {a : α} (h : P a) : Post P (pure a : Except ε α) :=
  fun _ e => by cases e; exact h

theorem post_throw {ε α : Type} {P : α → Prop} {e : ε} : Post P (throw e : Except ε α) :=
  fun _ h => nomatch h

theorem post_bind {ε α β : Type} {P : β → Prop} {Q : α → Prop} {x : Except ε α}
    {f : α → Except ε β} (hx : Post Q x) (hf : ∀ a, Q a → Post P (f a)) : Post P (x >>= f) := by
  intro b h
  cases x with
  | error e => cases h
  | ok a => exact hf a (hx a rfl) b h

theorem post_bind' {ε α β : Type} {P : β → Prop} {x : Except ε α}
    {f : α → Except ε β} (hf : ∀ a, Post P (f a)) : Post P (x >>= f) :=
  post_bind (Q := fun _ => True) (fun _ _ => trivial) (fun a _ => hf a)

/-- `Q` holds whenever `x` answers. -/
def Reach {α : Type} (Q : Prop) (x : Option α) : Prop := ∀ a, x = some a → Q

theorem reach_none {α : Type} {Q : Prop} : Reach Q (none : Option α) := fun _ h => nomatch h

theorem reach_none_bind {α β : Type} {Q : Prop} {f : α → Option β} :
    Reach Q ((none : Option α) >>= f) := fun _ h => nomatch h

theorem reach_bind {α β : Type} {Q : Prop} {x : Option α} {f : α → Option β}
    (hf : ∀ a, Reach Q (f a)) : Reach Q (x >>= f) := by
  intro b h
  cases x with
  | none => cases h
  | some a => exact hf a b h

/-! ## The decoder's contract reads in the legacy order -/

theorem decodeContract_order (read : Reader) (j : Json) :
    Post (fun C => C.evalOrder = {}) (decodeContract read j) := by
  unfold decodeContract
  repeat' first
    | exact post_throw
    | exact post_pure rfl
    | (refine post_bind' ?_; intro _)
    | split
    | dsimp only

theorem contract_order (read : Reader) (j : Json) :
    Post (fun C => C.evalOrder = {}) (contract read j) := by
  unfold contract
  refine post_bind (decodeContract_order read j) ?_
  intro C hC
  repeat' first
    | exact post_throw
    | exact post_pure hC
    | (refine post_bind' ?_; intro _)
    | split
    | dsimp only


/-! ## What a result object shows -/

theorem shownOf_status (status reason : String) :
    shownOf (Json.mkObj [("status", toJson status), ("reason", toJson reason)]) = shown status := rfl

theorem shownOf_witness (status reason : String) (witness : Json) :
    shownOf (Json.mkObj [("status", toJson status), ("reason", toJson reason),
      ("counterexample", witness)]) = shown status := rfl

/-! ## Validity under the runtime's assumption record -/

theorem holds_of_valid {C : Contract} {φ : Fml C []} (ho : C.evalOrder = {})
    (hcb : φ.callsBack false = false) (hv : Fml.Valid φ) : Holds φ := by
  refine ⟨?_, (validC_false_iff hcb).2 hv⟩
  show (if OrderReading.legacy.matches C.evalOrder then OrderReading.legacy
    else OrderReading.viaIR).matches C.evalOrder = true
  rw [ho]
  rfl

theorem not_holds_of_not_valid {C : Contract} {φ : Fml C []}
    (hcb : φ.callsBack false = false) (hv : ¬ Fml.Valid φ) : ¬ Holds φ :=
  fun h => hv ((validC_false_iff hcb).1 h.2)

/-! ## The runtime's two deciders -/

/-- The source witness search answers only with a state it evaluated to false. -/
theorem directSourceWitness_refutes {C : Contract} {φ : Fml C []} {witness : Json}
    (h : Tools.directSourceWitness C φ = some witness) : ¬ Fml.Valid φ := by
  refine (?_ : Reach (¬ Fml.Valid φ) (Tools.directSourceWitness C φ)) witness h
  unfold Tools.directSourceWitness
  repeat' first
    | exact reach_none
    | exact reach_none_bind
    | (refine reach_bind ?_; intro _)
    | split
    | dsimp only
  all_goals
    intro _ _
    exact Fml.not_valid_of_eval3Peel _ _
      (eq_of_beq ‹(Fml.eval3Peel _ _ _ φ == Tools.Tri.ff) = true›)

/-- `Frontend.directResult`: the shared checker's verdict is true. -/
theorem directResult_claims (C : Contract) (φ : Fml C []) (ho : C.evalOrder = {}) :
    Claims (shownOf (directResult C φ)) φ := by
  unfold directResult
  split
  · exact trivial
  · rename_i hcb
    have hcb : φ.callsBack false = false := by simpa using hcb
    split
    · rename_i hres
      rw [shownOf_status]
      exact holds_of_valid ho hcb (Proves.fmlValid (SpecProposal.sound 128 hres Seq.SLeaf.nil))
    · split
      · rename_i hda
        rw [shownOf_status]
        obtain ⟨⟨hv⟩, _⟩ := Option.isSome_iff_exists.1 hda
        exact holds_of_valid ho hcb hv
      · split
        · rename_i hw
          rw [shownOf_witness]
          exact not_holds_of_not_valid hcb (directSourceWitness_refutes hw)
        · exact trivial

/-- The runtime's own arithmetic leaf closer proves the sequent it closes. -/
theorem arithmeticLeaf_sound {C : Contract} {R : RuleSet} {Γ : Ctx} (H : Hyps C [] Γ)
    (φ : Fml C Γ) (ls : List (Seq.SLeaf C)) (h : arithmeticLeaf H φ = some ls)
    (hl : ∀ l ∈ ls, Proves C R [] l.2.1 l.2.2) : Proves C R [] H φ := by
  unfold arithmeticLeaf at h
  split at h
  · rename_i heq
    exact SpecProposal.leaf_sound H φ ls (heq.trans h) hl
  · split at h
    · rename_i hc
      rw [Bool.and_eq_true] at hc
      obtain ⟨⟨hv⟩, _⟩ := Option.isSome_iff_exists.1 hc.2
      exact Proves.closeHolds (fun σ => Stronger.sound _ σ (hv σ)) hc.1
    · exact SpecProposal.leaf_sound H φ ls h hl

/-- `compiledResult`: the verdict the runtime records is true of its obligation. -/
theorem compiledResult_claims (C : Contract) (φ : Fml C []) (ho : C.evalOrder = {}) :
    Claims (shownOf (compiledResult C φ)) φ := by
  unfold compiledResult
  split
  · rename_i h
    rw [Bool.and_eq_true] at h
    obtain ⟨hcb, hrun⟩ := h
    have hcb : φ.callsBack false = false := by simpa using hcb
    rw [shownOf_status]
    obtain ⟨ls, hsome, hempty⟩ := (Option.any_eq_true _ _).1 hrun
    obtain ⟨⟨ls', b'⟩, hr, rfl⟩ := Option.map_eq_some_iff.1 hsome
    have hnil : ls' = [] := List.isEmpty_iff.1 hempty
    subst hnil
    exact holds_of_valid ho hcb (Proves.fmlValid
      (Seq.run_sound (P := fun l : Seq.SLeaf C => Proves C .all [] l.2.1 l.2.2)
        arithmeticLeaf_sound (fun {_} H c h {_ _} live => Seq.refuteLanded_sound H c h live)
        _ _ _ _ _ _ hr Seq.SLeaf.nil))
  · exact directResult_claims C φ ho

/-! ## The request plan -/

/-- A plan whose goals read in the legacy order and whose listing goals carry no result. -/
inductive Good : RequestPlan → Prop
  | done (result : Except String Json) : Good (RequestPlan.done result)
  | listing (goal : RequestGoalCapture) (next : Unit → RequestPlan) :
      goal.result = none → Good (next ()) → Good (RequestPlan.listing goal next)
  | verify (goal : RequestGoalCapture) (next : Json → RequestPlan) :
      goal.contract.evalOrder = {} → (∀ result, Good (next result)) →
      Good (RequestPlan.verify goal next)

theorem trace_backed {plan : RequestPlan} (h : Good plan) :
    ∀ g ∈ (RequestPlan.trace plan).2.toList, Backed g := by
  induction h with
  | done result => intro g hg; exact nomatch hg
  | listing goal next hres _ ih =>
    intro g hg
    change g ∈ (#[goal] ++ (RequestPlan.trace (next ())).2).toList at hg
    simp only [Array.toList_append, List.mem_append, List.mem_singleton] at hg
    rcases hg with rfl | hg
    · intro r hr; rw [hres] at hr; cases hr
    · exact ih g hg
  | verify goal next ho _ ih =>
    intro g hg
    change g ∈ (#[_] ++
      (RequestPlan.trace (next (compiledResult goal.contract goal.formula))).2).toList at hg
    simp only [Array.toList_append, List.mem_append, List.mem_singleton] at hg
    rcases hg with rfl | hg
    · intro r hr
      cases hr
      exact compiledResult_claims goal.contract goal.formula ho
    · exact ih _ g hg

theorem good_foldr {step : Json → (Array Json → RequestPlan) → Array Json → RequestPlan}
    {finish : Array Json → RequestPlan} (hfinish : ∀ rows, Good (finish rows))
    (hstep : ∀ n next rows, (∀ rows, Good (next rows)) → Good (step n next rows))
    (nodes : Array Json) : ∀ rows, Good ((Array.foldr step finish nodes) rows) := by
  rw [← Array.foldr_toList]
  induction nodes.toList with
  | nil => exact hfinish
  | cons n ns ih => exact fun rows => hstep n _ rows ih

theorem requestPlan_good (request : Json) : Post Good (requestPlan request) := by
  unfold requestPlan
  refine post_bind' ?_
  intro source
  refine post_bind (contract_order executableReader source) ?_
  intro base hbase
  repeat' first
    | exact post_throw
    | (refine post_bind' ?_; intro _)
    | split
    | dsimp only
  all_goals refine post_pure ?_
  all_goals refine good_foldr ?_ ?_ _ _
  all_goals first
    | exact fun _ => Good.done _
    | skip
  all_goals
    intro n next rows ih
    have hpush : ∀ name specified result, Good (match finishRow n name specified result with
        | .error reason => RequestPlan.done (.error reason)
        | .ok result => next (rows.push result)) := by
      intro name specified result
      split
      · exact Good.done _
      · exact ih _
    split
    · exact Good.done _
    · exact ih rows
    · split
      · exact hpush _ _ _
      · split
        · exact hpush _ _ _
        · rename_i d goal heq
          have hg : goal.contract.evalOrder = {} ∧ goal.result = none := by
            refine (?_ : Post (fun p : FunDecl × RequestGoalCapture =>
              p.2.contract.evalOrder = {} ∧ p.2.result = none) _) _ heq
            refine post_bind' ?_
            intro p
            refine post_bind' ?_
            intro φ
            exact post_pure ⟨hbase, rfl⟩
          first
            | exact Good.listing _ _ hg.2 (hpush _ _ _)
            | (refine Good.verify _ _ hg.1 ?_
               intro result
               split
               · split
                 · exact hpush _ _ _
                 · rename_i retried hretried
                   refine Good.verify _ _ ?_ (fun r => hpush _ _ r)
                   refine (?_ : Post (fun g : RequestGoalCapture => g.contract.evalOrder = {}) _)
                     _ hretried
                   refine post_bind' ?_
                   intro φ
                   exact post_pure hbase
               · exact hpush _ _ _)

/-! ## The playground's `Sound` conjunct -/

/-- **Every captured verdict of a successful run is true of its obligation**
under the runtime's assumption record (`Sound`, a conjunct of
`Solidity.Goals.playground`). -/
theorem checkWithGoals_sound : ∀ (request rows : Lean.Json)
    (goals : Array Solidity.Tools.DirectRuntime.RequestGoalCapture),
    Solidity.Tools.DirectRuntime.checkWithGoals request = .ok (rows, goals) →
      Solidity.Site.PlaygroundDraft.Sound goals := by
  intro request rows goals h
  unfold checkWithGoals at h
  cases hplan : requestPlan request with
  | error reason => rw [hplan] at h; cases h
  | ok plan =>
    rw [hplan] at h
    change successfulTrace (RequestPlan.trace plan) = .ok (rows, goals) at h
    unfold successfulTrace at h
    have hgood := requestPlan_good request plan hplan
    cases htrace : (RequestPlan.trace plan).1 with
    | error reason => rw [htrace] at h; cases h
    | ok result =>
      rw [htrace] at h
      cases h
      exact trace_backed hgood

/-- info: 'Solidity.Site.Playground.SoundProof.checkWithGoals_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkWithGoals_sound

end Solidity.Site.Playground.SoundProof
