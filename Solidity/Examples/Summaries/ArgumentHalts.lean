import Solidity.Examples.Summaries.Library
import Solidity.Automation.Summary.Sound

/-! Executed argument failures at the intrinsic summary boundary.  The callee
certificate is the existing Library certificate; only the caller's divisor
changes. Arithmetic argument failure (`8 / 0`, checked `max + 1`) is the bare
typed `revert` here, where solc 0.8.38 returns `Panic(0x12)` / `Panic(0x11)`;
the box admits it;
this records the counterexample to a panic-based boundary requirement.
These controls concern typed intrinsic execution, not external EVM
execution or a source-to-intrinsic correspondence theorem. -/
namespace Solidity.Examples.Summaries.ArgumentHalts

open Solidity.Automation.Summary
open Solidity.Examples.Summaries.Library

private abbrev Caller : Ctx := [.val .uint, .val .uint]

/-- Solidity: `increment(8 / d)`, `d` the caller's last-declared local (`.here`). -/
def arguments : Args Library Caller [.val .uint] :=
  .snoc .nil .uint (.user "x")
    (.binop .div rfl rfl (.simple (.lit 8 rfl)) (.simple (.local .here)))

/-- Solidity: assign the return to the caller's earlier local (holding 77). -/
def target : CallRet Caller [.val .uint] Caller :=
  .val .uint (.user "r") (some (.there .here))

private def caller (d : PrimTy.uint.Denote) : State Library Caller :=
  ((State.init Library).push (t := .val .uint) (PrimTy.ofLit .uint 77 rfl)).push (t := .val .uint) d

/-- Solidity: `d = 0`, retaining an unrelated caller local / return target. -/
def failing := caller (PrimTy.ofLit .uint 0 rfl)

/-- Solidity: `d = 2`, with the same caller and return frame. -/
def succeeding := caller (PrimTy.ofLit .uint 2 rfl)

/-- Solidity: evaluating `8 / 0` as the actual argument reverts, with no
panic constructor or revert payload in the complete typed result. -/
theorem argument_reverts : arguments.evalT failing = .error .revert := rfl

/-- Solidity: `r = increment(8 / 0)` returns the complete typed revert error
before entering the certified body, for either modality. -/
theorem call_reverts (m : Modality) :
    Stmt.run failing (.call "increment" arguments target (spec m).body) =
      .error .revert := rfl

/-- Solidity: the box precondition admits the executed argument revert.
This is a counterexample to rejecting this state because panic is excluded. -/
theorem box_pre_at_failure :
    holds failing (Fml.callPre arguments (spec .box).requires (spec .box).modality) := by
  unfold Fml.callPre
  rw [holds_modal_iff, Args.runSt_declsThen, argument_reverts]
  exact ⟨trivial, nofun⟩

/-- A run is the bare typed `revert` when its kernel-decided test says so. -/
private theorem of_reverts {α : Type} {r : TRes α}
    (h : (match r with | .error .revert => true | _ => false) = true) : r = .error .revert := by
  match r, h with | .error .revert, _ => rfl

/-- Solidity: `increment(d + 1)`, checked addition on the same local `d`. -/
def overflowArguments : Args Library Caller [.val .uint] :=
  .snoc .nil .uint (.user "x")
    (.binop .add rfl rfl (.simple (.local .here)) (.simple (.lit 1 rfl)))

/-- Solidity: `d = 2**256 - 1`, the same caller frame and return target. -/
def overflowing := caller (PrimTy.ofLit .uint (2 ^ 256 - 1) (by decide +kernel))

/-- Solidity: the checked `type(uint).max + 1` argument halts with the typed
`revert` (no data), where solc 0.8.38 reverts with `Panic(0x11)`. -/
theorem overflow_argument_reverts :
    overflowArguments.evalT overflowing = .error .revert :=
  of_reverts (by decide +kernel)

/-- Solidity: `r = increment(d + 1)` at `d = 2**256 - 1` returns the complete
typed `revert` error before entering the certified body. -/
theorem overflow_call_reverts (m : Modality) :
    Stmt.run overflowing (.call "increment" overflowArguments target (spec m).body) =
      .error .revert := by
  cases m <;> exact of_reverts (by decide +kernel)

/-- Solidity: the box precondition admits the overflowing argument as well. -/
theorem box_pre_at_overflow :
    holds overflowing
      (Fml.callPre overflowArguments (spec .box).requires (spec .box).modality) := by
  unfold Fml.callPre
  rw [holds_modal_iff, Args.runSt_declsThen, overflow_argument_reverts]
  exact ⟨trivial, nofun⟩

/-- The canonical export at the Library key, for one modality. -/
private abbrev exported (m : Modality) :=
  call_summary_sound (fun _ => Library) (fun _ => [.val .uint])
    (fun _ => [.val .uint]) (fun _ => [.val .uint, .val .uint]) (fun _ => spec m) key

/-- Solidity: the actual `increment(8 / 0)` run is exactly `.error .revert` (no
state is returned; solc: `Panic(0x12)`), computed from the run itself; the
directly certified route of the canonical export, instantiated at that run,
adds only its halt clause, which for the box is `True ∧ revert ≠ panic`.
Likewise (solc: `Panic(0x11)`) for
`increment(d + 1)` at `d = 2**256 - 1`. -/
theorem direct_box_halts :
    (Stmt.run failing (.call "increment" arguments target (spec .box).body) = .error .revert ∧
      (spec .box).modality.onTHalt .revert ∧ THalt.revert ≠ .panic) ∧
    (Stmt.run overflowing (.call "increment" overflowArguments target (spec .box).body) =
        .error .revert ∧
      (spec .box).modality.onTHalt .revert ∧ THalt.revert ≠ .panic) :=
  ⟨⟨call_reverts .box, ((exported .box).1 (certified .box) "increment" arguments target
      failing box_pre_at_failure).1 .revert (call_reverts .box)⟩,
   ⟨overflow_call_reverts .box, ((exported .box).1 (certified .box) "increment"
      overflowArguments target overflowing box_pre_at_overflow).1 .revert
      (overflow_call_reverts .box)⟩⟩

/-- Solidity: direct certification rejects `increment(8 / 0)` under the
diamond because revert is not an allowed diamond halt. -/
theorem direct_diamond_rejects :
    ¬ holds failing (Fml.callPre arguments (spec .diamond).requires (spec .diamond).modality) := by
  intro pre
  have outcomes :=
    (call_summary_sound (fun _ => Library) (fun _ => [.val .uint])
      (fun _ => [.val .uint]) (fun _ => [.val .uint, .val .uint])
      (fun _ => spec .diamond) key).1 (certified .diamond)
      "increment" arguments target failing pre
  exact nomatch (outcomes.1 .revert (call_reverts .diamond)).1

private def cache (m : Modality) : Cache (fun _ : Key => (spec m).Certified) :=
  ({} : Cache (fun _ : Key => (spec m).Certified)).insert key (.proved (certified m))

private theorem accepted (m : Modality) :
    ((cache m).check key (fun _ => none)).1 = some (.proved (certified m)) := by
  exact congrArg Prod.fst (Cache.check_hit _ _ _ _ (Cache.lookup_insert _ _ _))

/-- Solidity: an actual accepted cache verdict cannot license the failing
argument under the diamond; the canonical export retains its halt reading. -/
theorem cached_diamond_rejects :
    ((cache .diamond).check key (fun _ => none)).1 = some (.proved (certified .diamond)) ∧
      ¬ holds failing (Fml.callPre arguments (spec .diamond).requires (spec .diamond).modality) := by
  refine ⟨accepted .diamond, ?_⟩
  intro pre
  have outcomes :=
    (call_summary_sound (fun _ => Library) (fun _ => [.val .uint])
      (fun _ => [.val .uint]) (fun _ => [.val .uint, .val .uint])
      (fun _ => spec .diamond) key).2 (cache .diamond) (fun _ => none)
        (by rw [accepted]; trivial)
      "increment" arguments target failing pre
  exact nomatch (outcomes.1 .revert (call_reverts .diamond)).1

/-- Solidity: the same two runs are exactly `.error .revert` (computed from the
runs); the cache-accepted route of the canonical export (an actual `proved`
hit) yields at them its halt clause, for the box `True ∧ revert ≠ panic`. -/
theorem cached_box_halts :
    ((cache .box).check key (fun _ => none)).1 = some (.proved (certified .box)) ∧
    (Stmt.run failing (.call "increment" arguments target (spec .box).body) = .error .revert ∧
      (spec .box).modality.onTHalt .revert ∧ THalt.revert ≠ .panic) ∧
    (Stmt.run overflowing (.call "increment" overflowArguments target (spec .box).body) =
        .error .revert ∧
      (spec .box).modality.onTHalt .revert ∧ THalt.revert ≠ .panic) :=
  ⟨accepted .box,
   ⟨call_reverts .box, ((exported .box).2 (cache .box) (fun _ => none)
      (by rw [accepted]; trivial) "increment" arguments target failing
      box_pre_at_failure).1 .revert (call_reverts .box)⟩,
   ⟨overflow_call_reverts .box, ((exported .box).2 (cache .box) (fun _ => none)
      (by rw [accepted]; trivial) "increment" overflowArguments target overflowing
      box_pre_at_overflow).1 .revert (overflow_call_reverts .box)⟩⟩

/-- Solidity: changing only `d` to 2 evaluates the same argument to 4. -/
theorem argument_succeeds :
    arguments.evalT succeeding = .ok (PrimTy.ofLit .uint 4 rfl, ()) := rfl

/-- Solidity: `increment(8 / 2)` inhabits the same specification's call
precondition, for box and diamond alike. -/
theorem pre_inhabited (m : Modality) :
    holds succeeding (Fml.callPre arguments (spec m).requires (spec m).modality) := by
  unfold Fml.callPre
  rw [holds_modal_iff, Args.runSt_declsThen, argument_succeeds]
  simp only [Except.bind, Prog.runSt_nil, Frames.runSt_drop, Frames.runSt_nil]
  simp only [Modality.afterRunTR]
  exact ⟨rfl, nofun⟩

end Solidity.Examples.Summaries.ArgumentHalts
