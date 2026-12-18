import Solidity.Semantics.ContractWorld
import Solidity.Semantics.ExternalReturnBytes

/-!
# H11226 proposal for intrinsic external responses

The producer supplies bytes independently of the caller's binders. A successful
call with undecodable data remains a success at this boundary. Only the typed
consumer can report a decoding halt. No bytes are inferred from legacy words.
-/
namespace Solidity.ExternalReturnDataV2
open Semantics

inductive Response where
  | success (data : List UInt8)
  | failure (data : List UInt8)
  deriving DecidableEq, Repr

/-- A parallel response table. Missing keys remain missing. -/
abbrev Producer := List (ExtKey × Response)

def deliver (producer : Producer) (key : ExtKey) : Option Response :=
  lookupBy key producer

def successBytes : Response → Option (List UInt8)
  | .success data => some data
  | .failure _ => none

def failureBytes : Response → Option (List UInt8)
  | .success _ => none
  | .failure data => some data

theorem delivered_success {producer : Producer} {key : ExtKey} {data : List UInt8}
    (h : deliver producer key = some (.success data)) :
    (deliver producer key).bind successBytes = some data ∧
    (deliver producer key).bind failureBytes = none := by
  rw [h]
  exact ⟨rfl, rfl⟩

theorem delivered_failure {producer : Producer} {key : ExtKey} {data : List UInt8}
    (h : deliver producer key = some (.failure data)) :
    (deliver producer key).bind failureBytes = some data ∧
    (deliver producer key).bind successBytes = none := by
  rw [h]
  exact ⟨rfl, rfl⟩

variable {C : Contract} {H : HTy} {ρ : Ctx}

/-- Retain the entire decoder result, even the unused word remainder.
A decoder halt is distinct from every external failure. -/
inductive Observation (C : Contract) (H : HTy) (ρ : Ctx) where
  | returned (decoded : TRes (TEnv C H ρ × List Word))
  | error (reason : List UInt8)
  | panic (code : Word)
  | other (data : List UInt8)

def observe (rets : Binders ρ) : Response → Observation C H ρ
  | .success data => .returned (ExternalReturnBytes.decode rets data)
  | .failure data =>
    match ExternalReturnBytes.classify data with
    | .error reason => .error reason
    | .panic code => .panic code
    | .other => .other data

/-- Success and failure stay distinct, even with equal bytes. -/
theorem success_ne_failure (data data' : List UInt8) :
    Response.success data ≠ .failure data' := nofun

/-- A delivered success always reaches the decoder, whatever its bytes. -/
theorem observe_success (rets : Binders ρ) (data : List UInt8) :
    observe (C := C) (H := H) rets (.success data) =
      .returned (ExternalReturnBytes.decode rets data) := rfl

/-- A delivered failure never becomes a returned observation. -/
theorem observe_failure_ne_returned (rets : Binders ρ) (data : List UInt8)
    (r : TRes (TEnv C H ρ × List Word)) :
    observe rets (.failure data) ≠ .returned r := by
  intro h
  simp only [observe] at h
  split at h <;> cases h

/-- A refinement of the handler selection and primitive decoding at the
external table branch of TRun.tryCall: it keeps the error reason and the unused
word remainder, which that branch drops. No theorem here relates it to
TRun.tryCall itself. -/
def intrinsic (rets : Binders ρ) : ExtResult → Observation C H ρ
  | .ok vs => .returned (rets.decodeT vs)
  | .error reason => .error reason
  | .panic code => .panic code
  | .other data => .other data

/-- Relate the supplied bytes to the actual legacy entry. Complete reads
must supply precisely the demanded words. A short read can agree with an
empty legacy word list for nonempty binders. Neither rule manufactures data. -/
inductive Compatible : {ρ : Ctx} → Binders ρ → Response → ExtResult → Prop where
  | complete {ρ : Ctx} {rets : Binders ρ} {data vs}
      (read : ExternalReturnBytes.words ρ.length data = .ok vs) :
      Compatible rets (.success data) (.ok vs)
  | short {ρ : Ctx} {bs : Binders ρ} {p : PrimTy} {x : Var} {data}
      (read : ExternalReturnBytes.words (ρ.length + 1) data = .error .revert) :
      Compatible (bs.snoc p x) (.success data) (.ok [])
  | error {ρ : Ctx} {rets : Binders ρ} {data reason}
      (view : ExternalReturnBytes.classify data = .error reason) :
      Compatible rets (.failure data) (.error reason)
  | panic {ρ : Ctx} {rets : Binders ρ} {data code}
      (view : ExternalReturnBytes.classify data = .panic code) :
      Compatible rets (.failure data) (.panic code)
  | other {ρ : Ctx} {rets : Binders ρ} {data}
      (view : ExternalReturnBytes.classify data = .other) :
      Compatible rets (.failure data) (.other data)

theorem observe_eq_intrinsic {rets : Binders ρ} {raw : Response} {legacy : ExtResult}
    (h : Compatible rets raw legacy) :
    observe (C := C) (H := H) rets raw = intrinsic rets legacy := by
  cases h with
  | complete read => simp only [observe, intrinsic, ExternalReturnBytes.decode, read]; rfl
  | short read =>
    simp only [observe, intrinsic, ExternalReturnBytes.decode, List.length_cons, read,
      ExternalReturnBytes.empty_snoc]
    rfl
  | error view | panic view | other view => simp only [observe, intrinsic, view]

/-- At one key, a supplied response and the frame transaction's legacy entry
give the same observation, given both lookups and the explicit compatibility
premise. Every hypothesis is supplied by the caller. -/
theorem context_agreement {K : Type} {contracts : K → Contract}
    (ctx : ContractWorld.Context) (w : ContractWorld.World contracts)
    (self : ContractWorld.Address) (producer : Producer) (key : ExtKey)
    {rets : Binders ρ} {raw : Response} {legacy : ExtResult}
    (supplied : deliver producer key = some raw)
    (entry : lookupBy key ctx.ext = some legacy)
    (compat : Compatible rets raw legacy) :
    (deliver producer key).map (observe (C := C) (H := H) rets) =
      (lookupBy key (ctx.tx w self).ext).map (intrinsic rets) := by
  change _ = (lookupBy key ctx.ext).map (intrinsic rets)
  rw [supplied, entry]
  exact congrArg some (observe_eq_intrinsic compat)

end Solidity.ExternalReturnDataV2
