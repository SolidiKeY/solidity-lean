import Solidity.Correctness.Panic.Provenance
import Solidity.Examples.Panic.ProvenanceControl

/-!
# Red team: coverage of the clauses cut from `panicCodeProvenance` (audit SF2-S3)

Commit `6de63d6ad` cut the site-code and external-revert clauses from
`Solidity.Goals.panicCodeProvenance`. Each clause that still has a proof on
master is restated here in its original wording and closed by citing that
proof. The `Run.catchHalt` trichotomy on external revert payloads has no
theorem on master (only a `#guard` on one payload in
`Semantics/Panic/Run/Tests.lean`); it is reported as uncovered and not stated.
-/

namespace Solidity.Examples.RedTeam.Panic.CoverageReview

open Solidity.Panic Solidity.Semantics.Panic Solidity.Correctness.Panic

/-- Removed clause: the sites carry their solc codes (`siteCode_code`). -/
example : ∀ site : Site, (siteCode site).code = site.code := siteCode_code

/-- Removed clause: the nine original sites carry the nine solc `Panic(uint256)`
codes (`siteCode_codes`). -/
example : (siteCode .assertion).code = 0x01 ∧ (siteCode .arithmetic).code = 0x11 ∧
    (siteCode .zeroDivisor).code = 0x12 ∧ (siteCode .enumConversion).code = 0x21 ∧
    (siteCode .storageEncoding).code = 0x22 ∧ (siteCode .emptyPop).code = 0x31 ∧
    (siteCode .bounds).code = 0x32 ∧ (siteCode .allocation).code = 0x41 ∧
    (siteCode .zeroInternalFunction).code = 0x51 := siteCode_codes

/-- Removed clause: external revert bytes are never an intrinsic halt
(`externalRevert_ne_intrinsic`, read in the other direction). -/
example : ∀ (code : Code) (origin : Raised) (data : List UInt8),
    Halt.intrinsic code origin ≠ .externalRevert data :=
  fun code origin data e => externalRevert_ne_intrinsic data code origin e.symm

/-- Control (the audit's separator): `assert(false)` as the body of a called
contract function halts on the intrinsic runner with an intrinsic origin at the
assertion site, whose code is `Panic(0x01)`. -/
example {C : Contract} {Γ ρ : Ctx} (rets : Binders ρ) (σ : State C Γ) :
    ∃ origin : Raised, origin.site = .assertion ∧
      Run.call .nil (.rets rets.toRet) .refl
          (Run.assert Solidity.Examples.Panic.ProvenanceControl.fail) σ =
        .error (.intrinsic (siteCode origin.site) origin) ∧
      (siteCode origin.site).code = 0x01 := by
  obtain ⟨origin, site, e⟩ := Solidity.Examples.Panic.ProvenanceControl.selfCall_fails rets σ
  exact ⟨origin, site, e, by rw [site]; exact siteCode_codes.1⟩

end Solidity.Examples.RedTeam.Panic.CoverageReview
