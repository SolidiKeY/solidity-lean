import Solidity.Backend.Scalar.Typed
import Solidity.Backend.Environment.ByteConstants

/-!
# Reversible numeric coordinates for byte-memory semantics

Compatibility building block for the full-machine bytes prerequisite of
`Solidity.Goals.compilerTotal`. The existing scalar and environment slices
use different intrinsic representations of the same unsigned words. This
transport reuses both representations and preserves every byte of memory.
It adds no opcode semantics, accepted-program premise or endpoint claim.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine

/-- The existing unsigned packaging, with the scalar word's intrinsic bound. -/
def environmentWord (w : Scalar.Word) : Environment.Word :=
  lenU w.toNat w.isLt

theorem encode_environmentWord (w : Scalar.Word) :
    Scalar.encodeValue .uint (environmentWord w) = w := by
  apply BitVec.eq_of_toNat_eq
  simp only [Scalar.encode_uint_toNat, environmentWord, lenU, Int.toNat_natCast]

theorem environmentWord_encode (w : Environment.Word) :
    environmentWord (Scalar.encodeValue .uint w) = w := by
  apply Scalar.encode_uint_injective
  exact encode_environmentWord _

/-- Numeric coordinates for the existing byte-memory slice, not a full machine. -/
structure NumericSlice where
  stack : Scalar.Stack
  memory : Environment.Memory

def NumericSlice.toEnvironment (s : NumericSlice) : Environment.Slice :=
  ⟨s.stack.map environmentWord, s.memory⟩

def NumericSlice.ofEnvironment (s : Environment.Slice) : NumericSlice :=
  ⟨s.stack.map (Scalar.encodeValue .uint), s.memory⟩

theorem NumericSlice.of_to (s : NumericSlice) :
    ofEnvironment s.toEnvironment = s := by
  cases s with
  | mk stack memory =>
    simp only [toEnvironment, ofEnvironment, List.map_map]
    have h : (fun w => Scalar.encodeValue .uint (environmentWord w)) = id := by
      funext w
      exact encode_environmentWord w
    simp only [Function.comp_def, h, List.map_id]

theorem NumericSlice.to_of (s : Environment.Slice) :
    (ofEnvironment s).toEnvironment = s := by
  cases s with
  | mk stack memory =>
    simp only [toEnvironment, ofEnvironment, List.map_map]
    have h : (fun w => environmentWord (Scalar.encodeValue .uint w)) = id := by
      funext w
      exact environmentWord_encode w
    simp only [Function.comp_def, h, List.map_id]

/-- Change coordinates around an existing evaluator; do not copy its cases. -/
def transport (f : Environment.Slice → Option Environment.Slice)
    (s : NumericSlice) : Option NumericSlice :=
  (f s.toEnvironment).map NumericSlice.ofEnvironment

/-- Exact successful-result agreement in both directions, including memory. -/
theorem transport_some_iff (f : Environment.Slice → Option Environment.Slice)
    (s t : NumericSlice) :
    transport f s = some t ↔ f s.toEnvironment = some t.toEnvironment := by
  constructor
  · intro h
    cases step : f s.toEnvironment with
    | none => simp only [transport, step, Option.map_none, reduceCtorEq] at h
    | some result =>
      simp only [transport, step, Option.map_some, Option.some.injEq] at h
      rw [← h, NumericSlice.to_of]
  · intro h
    simp only [transport, h, Option.map_some, NumericSlice.of_to]

/-- Refusal is preserved exactly; this does not classify refusals as EVM faults. -/
theorem transport_none_iff (f : Environment.Slice → Option Environment.Slice)
    (s : NumericSlice) :
    transport f s = none ↔ f s.toEnvironment = none := by
  cases step : f s.toEnvironment <;> simp only [transport, step, Option.map_none,
    Option.map_some, reduceCtorEq]

/-- Existing sequential semantics compose through the same reversible transport. -/
theorem transport_bind (f g : Environment.Slice → Option Environment.Slice)
    (s : NumericSlice) :
    transport (fun t => (f t).bind g) s =
      (transport f s).bind (transport g) := by
  cases step : f s.toEnvironment <;>
    simp only [transport, step, Option.bind_none, Option.map_none,
      Option.bind_some, Option.map_some, NumericSlice.to_of]

#print axioms encode_environmentWord
#print axioms environmentWord_encode
#print axioms NumericSlice.of_to
#print axioms NumericSlice.to_of
#print axioms transport_some_iff
#print axioms transport_none_iff
#print axioms transport_bind

end Solidity.Backend.Passes.Bytes.FullMachine
