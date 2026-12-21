import Solidity.Semantics.Run

/-!
# Panic-carrying typed results

A parallel result interface; the existing `THalt`, `TRes` and run are unchanged.
Origins are parameters, independent of the later typed-origin implementation.
Successes retain their entire type (including `Out` or `Grew` and their proofs).
The projection below forgets information in one result. It is not a theorem
relating the old and new interpreters: a self-call's catch can observe a changed
panic code and hence choose a different continuation.
-/

namespace Solidity.Semantics.Panic

/-- Intrinsic solc panic classes, kept in the core independently of Source.
The source-association step relates these to the source model's classes. -/
inductive Code where
  | generic | assert | arithmetic | divZero | enumConv | storageEncoding
  | popEmpty | index | alloc | zeroFn
  deriving Repr, DecidableEq

/-- The concrete `Panic(uint256)` code assigned by solc. -/
def Code.code : Code → Nat
  | .generic => 0x00
  | .assert => 0x01
  | .arithmetic => 0x11
  | .divZero => 0x12
  | .enumConv => 0x21
  | .storageEncoding => 0x22
  | .popEmpty => 0x31
  | .index => 0x32
  | .alloc => 0x41
  | .zeroFn => 0x51


/-- An intrinsic failure has a solc code and a caller-supplied typed origin.
External revert bytes remain external even when they encode `Panic(uint256)`.
`revertWith` retains explicit local revert data without labeling it external.
Exhaustion and divergence are separate from all reverting outcomes. -/
inductive Halt (Origin : Type) where
  | intrinsic (code : Code) (origin : Origin)
  | externalRevert (data : List UInt8)
  | revert
  | revertWith (data : List UInt8)
  | exhausted
  | diverge
  deriving Repr, DecidableEq

/-- Full success values, with panic provenance retained on failure. -/
abbrev Result (Origin α : Type) := Except (Halt Origin) α

namespace Halt



end Halt

namespace Result




def success {Origin α : Type} (value : α) : Result Origin α := .ok value


end Result
end Solidity.Semantics.Panic

namespace Solidity.Semantics.Panic

namespace Halt

/-- Interpret intrinsic origins locally in V1. An operation and an assertion
may share a solc code but project respectively to `revert` and `panic`.
The producer must prove classifier adequacy; this is no interpreter erasure. -/
def toV1With {Origin : Type} (classify : Code → Origin → THalt) : Halt Origin → THalt
  | .intrinsic code origin => classify code origin
  | .externalRevert data => THalt.ofData data
  | .revert => .revert
  | .revertWith data => .revertWith data
  | .exhausted => .exhausted
  | .diverge => .diverge


end Halt

namespace Result

/-- A local classifier changes only the interpretation of intrinsic failures. -/
def toV1With {Origin α : Type} (classify : Code → Origin → THalt) :
    Result Origin α → TRes α
  | .ok value => .ok value
  | .error halt => .error (halt.toV1With classify)


theorem toV1With_bind {Origin α β : Type} (classify : Code → Origin → THalt)
    (result : Result Origin α) (next : α → Result Origin β) :
    toV1With classify (result >>= next) =
      (result.toV1With classify >>= fun value => (next value).toV1With classify) := by
  cases result <;> rfl


end Result
end Solidity.Semantics.Panic
