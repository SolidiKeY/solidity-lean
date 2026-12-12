import Solidity.Tools.Goal

/-! The plan goal `oracleRatchetGated` (`or1-oracle-ratchet`), one module per goal.

Soundness is relative to the Lean semantics. The outside oracles (pinned solc with
EthereumJS, and the solc test authors' semanticTests expectations) are run by
`scripts/oracle-ratchet/run.mjs`, which turns each oracle case into a `Row` and hands the
committed manifest (`scripts/oracle-ratchet/manifest.json`) and the rows to
`scripts/oracle-ratchet/Check.lean`. That checker decides with `gate` and `improves` below,
so the theorem here is about the verdict the runner actually uses.

The statement does not run solc or an EVM and does not say the model agrees with them: it
says that an accepted run has, for every recorded case, exactly the verdict the manifest
pins (agree, or a known mismatch with its finding id and outcome), that no unrecorded case
mismatches, and that an accepted baseline update only turns known mismatches into
agreements. Expected values come from solc/EVM or the test authors, never from the model. -/

namespace Solidity.OracleRatchet

/-- What one oracle comparison observed. `mismatch` carries a fingerprint of both sides'
observations, so a known mismatch whose outcome changed is a different value. `blocked`
means no bilateral comparison happened (unsupported input, resource limit). -/
inductive Observed where
  | agree
  | mismatch (outcome : String)
  | blocked (reason : String)
  deriving DecidableEq, Repr

/-- The verdict the committed manifest pins for one case. -/
inductive Pin where
  | agree
  | knownMismatch (finding : String) (outcome : String)
  deriving DecidableEq, Repr

/-- The observation a pin demands. -/
def Pin.verdict : Pin → Observed
  | .agree => .agree
  | .knownMismatch _ outcome => .mismatch outcome

/-- One recorded oracle case of the manifest. -/
structure Case where
  id : String
  pin : Pin
  deriving DecidableEq, Repr

/-- One case of a run. -/
structure Row where
  id : String
  observed : Observed
  deriving DecidableEq, Repr

def Observed.isMismatch : Observed → Bool
  | .mismatch _ => true
  | _ => false

def Pin.isAgree : Pin → Bool
  | .agree => true
  | _ => false

/-- The observation recorded for `id`, if the run has one. -/
def lookup (run : List Row) (id : String) : Option Observed :=
  (run.find? fun r => r.id == id).map Row.observed

def unique (ids : List String) : Bool := ids.eraseDups.length == ids.length

/-- The gate: identifiers are unique, every recorded case is in the run with exactly its
pinned verdict, and every unrecorded case of the run does not mismatch. -/
def gate (manifest : List Case) (run : List Row) : Bool :=
  unique (manifest.map Case.id) && unique (run.map Row.id) &&
  manifest.all (fun c => lookup run c.id == some c.pin.verdict) &&
  run.all (fun r => !r.observed.isMismatch || manifest.any (fun c => c.id == r.id))

/-- A baseline update may only improve: every old case stays recorded with the same pin or
becomes `agree`, and every known mismatch of the new manifest is an old one, unchanged. -/
def improves (old new : List Case) : Bool :=
  old.all (fun c => new.any (fun c' => c'.id == c.id && (c'.pin == c.pin || c'.pin.isAgree))) &&
  new.all (fun c' => c'.pin.isAgree || old.any (fun c => c.id == c'.id && c.pin == c'.pin))

end Solidity.OracleRatchet

namespace Solidity.Goals

open Solidity.Goal Solidity.OracleRatchet

/-- An accepted oracle run has, for every recorded case, the verdict the manifest pins, and
no unrecorded case mismatches; an accepted baseline update only improves the counts. -/
@[goal Solidity.Goals.oracleRatchetGated_holds "or1-oracle-ratchet"]
def oracleRatchetGated : Prop :=
  (∀ (manifest : List Case) (run : List Row), gate manifest run = true →
    (∀ c ∈ manifest, lookup run c.id = some c.pin.verdict) ∧
    (∀ r ∈ run, r.observed.isMismatch = true → ∃ c ∈ manifest, c.id = r.id)) ∧
  (∀ old new : List Case, improves old new = true →
    (∀ c ∈ old, ∃ c' ∈ new, c'.id = c.id ∧ (c'.pin = c.pin ∨ c'.pin = .agree)) ∧
    (∀ c' ∈ new, c'.pin ≠ .agree → ∃ c ∈ old, c.id = c'.id ∧ c.pin = c'.pin))

theorem oracleRatchetGated_holds : oracleRatchetGated := by
  refine ⟨fun manifest run h => ?_, fun old new h => ?_⟩
  · simp only [gate, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨_, _⟩, hpin⟩, hnew⟩ := h
    refine ⟨fun c hc => ?_, fun r hr hm => ?_⟩
    · simpa using hpin c hc
    · have := hnew r hr
      simp only [hm, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at this
      exact this
  · simp only [improves, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
      beq_iff_eq] at h
    obtain ⟨hold, hnew⟩ := h
    refine ⟨fun c hc => ?_, fun c' hc' hne => ?_⟩
    · obtain ⟨c', hc', hid, hp⟩ := hold c hc
      refine ⟨c', hc', hid, ?_⟩
      rcases hp with hp | hp
      · exact Or.inl hp
      · right; cases h : c'.pin <;> simp_all [Pin.isAgree]
    · rcases hnew c' hc' with hp | ⟨c, hc, hid, hp⟩
      · exact absurd (by cases h : c'.pin <;> simp_all [Pin.isAgree]) hne
      · exact ⟨c, hc, hid, hp⟩

end Solidity.Goals
