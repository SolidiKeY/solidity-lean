import Solidity.Examples.Summaries.Support
import Solidity.Automation.Summary.Sound

/-! Concrete intrinsic body halts exercise both canonical certificate routes.
The successful branch retains the entire call/callee correspondence, including
frames and the exact returned state; these controls do not replace execution.
-/
namespace Solidity.Examples.Summaries.BodyHalts
open Solidity.Automation.Summary Solidity.Examples.Summaries.Support

def BodyHalts : Contract := contract!{
  function fail(uint x) pure returns (uint r) { r = x; revert(); }
  function succeed(uint x) pure returns (uint r) { r = x; }
}
local instance : InContract := ⟨BodyHalts⟩
open scoped Solidity.Scoped

def spec (m : Modality) : Specification BodyHalts [.val .uint] [.val .uint]
    [.val .uint, .val .uint] :=
  { body := summary_body dl!{ [ y = fail(7); ] true }
    requires := cdlIn![uint x]{ x == 7 }
    ensures := cdlIn![uint x, old, oldNet, uint r]{ r == x }
    modality := m, mutability := .pure }

/-- Solidity: `fail(7)` has a true requires clause and may revert under box. -/
theorem certified : (spec .box).Certified := by
  apply certifyScalar _ ?_ rfl rfl
  sol_prove
  all_goals (sol_leaf; sol_close)

def args : Args BodyHalts [] [.val .uint] :=
  .snoc .nil .uint (.user "x") (.simple (.lit 7 rfl))
def ret : CallRet [] [.val .uint] [] := .val .uint (.user "r") none
def input : State BodyHalts [] := State.init BodyHalts
def actuals : TEnv BodyHalts input.H [.val .uint] := (⟨7, by decide⟩, ())
def payload : List UInt8 := []

/-- Solidity: evaluating the actual `7` succeeds before entering `fail`. -/
theorem arguments_ok : args.evalT input = .ok actuals := rfl

/-- Solidity: the true requires clause is not a vacuous caller premise. -/
theorem pre (m : Modality) : holds input (Fml.callPre args (spec m).requires m) := by
  have h : Fml.Valid (Fml.callPre args (spec m).requires m) := by
    unfold Fml.callPre args spec
    cases m <;> (sol_prove; all_goals (sol_leaf; sol_close))
  exact h input

/-- Solidity: after the successful argument read, the real body returns exact bytes. -/
theorem body_reverts : Prog.run (ret.enterT (input.withEnv actuals)).st
    (spec .box).body = .error (.revert) := by
  rfl

/-- Solidity: bare `revert()` returns precisely the empty payload. -/
theorem exact_payload : THalt.data .revert = payload := rfl

/-- Solidity: the existing call equation propagates the actual body halt unchanged. -/
theorem call_reverts : Stmt.run input (.call "fail" args ret (spec .box).body) =
    .error (.revert) := by
  change TRun.call args ret (spec .box).body.ext (spec .box).body.runR input = _
  rw [TRun.call_eq, arguments_ok]
  change TRun.callFrom ret (spec .box).body.ext (spec .box).body.runR input
    (ret.enterT (input.withEnv actuals)) = _
  unfold TRun.callFrom
  rw [show (spec .box).body.runR (ret.enterT (input.withEnv actuals)).st =
    .error (.revert) from body_reverts]
  rfl

def key : Key := leafKey BodyHalts "fail" "x=7; r=x; pure; box"
def saved : Cache (fun _ : Key => (spec .box).Certified) :=
  ({} : Cache (fun _ : Key => (spec .box).Certified)).insert key (.proved certified)

/-- Solidity: the exact key is accepted without invoking a verifier. -/
theorem accepted : saved.check key (fun _ => none) =
    (some (.proved certified), saved, false) :=
  Cache.check_hit _ _ _ _ (Cache.lookup_insert _ _ _)

/-- Solidity: the directly certified canonical route retains every outcome obligation. -/
def directlyCertified :=
  (call_summary_sound (fun _ => BodyHalts) (fun _ => [.val .uint])
    (fun _ => [.val .uint]) (fun _ => [.val .uint, .val .uint])
    (fun _ => spec .box) key).1 certified "fail" args ret input (pre .box)

/-- Solidity: the cache-accepted canonical route retains exactly the same obligations. -/
def cacheAccepted :=
  (call_summary_sound (fun _ => BodyHalts) (fun _ => [.val .uint])
    (fun _ => [.val .uint]) (fun _ => [.val .uint, .val .uint])
    (fun _ => spec .box) key).2 saved (fun _ => none)
    (by rw [accepted]; trivial) "fail" args ret input (pre .box)

/-- Solidity: both canonical routes accept this exact nonpanic body revert. -/
theorem canonical_halt :
    ((spec .box).modality.onTHalt (.revert) ∧
      (.revert : THalt) ≠ .panic) ∧
    ((spec .box).modality.onTHalt (.revert) ∧
      (.revert : THalt) ≠ .panic) :=
  ⟨directlyCertified.1 _ call_reverts, cacheAccepted.1 _ call_reverts⟩

/-- Solidity: each canonical route witnesses the exact actual halt and its payload. -/
theorem exact_canonical_routes :
    (∃ e, Stmt.run input (.call "fail" args ret (spec .box).body) = .error e ∧
      e.data = payload ∧ (spec .box).modality.onTHalt e ∧ e ≠ .panic) ∧
    (∃ e, Stmt.run input (.call "fail" args ret (spec .box).body) = .error e ∧
      e.data = payload ∧ (spec .box).modality.onTHalt e ∧ e ≠ .panic) :=
  ⟨⟨.revert, call_reverts, exact_payload, canonical_halt.1⟩,
   ⟨.revert, call_reverts, exact_payload, canonical_halt.2⟩⟩

/-- Solidity: diamond rejects the actual body revert, independently of the postcondition. -/
theorem diamond_rejects (post : Out BodyHalts input.H [] → Prop) :
    ¬ Modality.diamond.afterRunTR post
      (Stmt.run input (.call "fail" args ret (spec .box).body)) := by
  rw [call_reverts]
  intro h
  cases h.1

/-- Solidity: a reverting actual cannot satisfy diamond callPre. Body execution is later. -/
theorem reverting_argument_pre {Γ ps : Ctx} (σ : State BodyHalts Γ)
    (a : Args BodyHalts Γ ps) (req : Fml BodyHalts ps) (e : THalt)
    (halt : a.evalT σ = .error e) (revert : e = .revert ∨ ∃ d, e = .revertWith d) :
    ¬ holds σ (Fml.callPre a req .diamond) := by
  intro h
  have rejected := ((holds_callPre h).1 e halt).1
  rcases revert with rfl | ⟨d, rfl⟩ <;> cases rejected

/-- Solidity: panic is excluded for both modalities, including box. -/
theorem panic_excluded (m : Modality) {α : Type} (post : α → Prop) :
    ¬ m.afterRunTR post (.error .panic) := by
  intro h
  exact h.2 rfl

/-- Solidity: true argument preconditions cannot certify a reverting body as diamond. -/
theorem no_diamond_certificate : ¬ (spec .diamond).Certified := by
  intro certificate
  have requires := (holds_callPre (pre .diamond)).2 actuals arguments_ok
  have contract := certificate.contract ret (input.withEnv actuals) requires
  change Modality.diamond.afterRunTR _
    ((Prog.run (ret.enterT (input.withEnv actuals)).st (spec .box).body).map _) at contract
  rw [body_reverts] at contract
  cases contract.1

def successSpec (m : Modality) : Specification BodyHalts [.val .uint] [.val .uint]
    [.val .uint, .val .uint] :=
  { spec m with body := summary_body dl!{ [ y = succeed(7); ] true } }

/-- Solidity: `succeed` proves the same meaningful scalar postcondition in both modes. -/
theorem success_certified (m : Modality) : (successSpec m).Certified := by
  apply certifyScalar _ ?_ rfl rfl
  cases m <;> (sol_prove; all_goals (sol_leaf; sol_close))

/-- Solidity: successful body execution preserves the entire caller state and heap extent. -/
theorem call_succeeds : Stmt.run input
    (.call "succeed" args ret (successSpec .diamond).body) =
      .ok ⟨input, List.prefix_refl _⟩ := by
  rfl

/-- Solidity: canonical success provides actual callee, post, frames, and exact result equality. -/
def successfulCorrespondence :=
  (successSpec .diamond).call_run_outcomes (success_certified .diamond)
    "succeed" args ret input (pre .diamond)

/-- Solidity: the canonical success branch is inhabited by the actual complete result. -/
def successfulWitness := successfulCorrespondence.2 _ call_succeeds

end Solidity.Examples.Summaries.BodyHalts
