import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.ProducerPower

/-! Checked signed readback after an explicit word capture, including parsed-name aliases.
This does not establish that the public producer selects or performs the capture. -/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerPower
open Solidity.Lowering.G16.Arithmetic
open Solidity.Lowering.V07

open UncheckedQuotRemProducerV2 in
/-- After a word capture, actual signed-readback checking evaluates either the
new head as exponent or the shifted caller slot, according to parsed-name lookup.
Both branches remain supported; this does not assert public capture selection. -/
theorem signed_readback_after_word [FreshNames] {E : Source.Env}
    (G : Source.Glob E) (F : Source.Fr) (st : Source.St E)
    (K : Contract) (names : ECtx) (exponent : String) (counter width bits : Nat)
    (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (exponentValid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (power : Idx names.toNCtx.ctx (.val .uint))
    (exponentType : names.toNCtx.lookupTy (Var.ofName exponent) = some (.val .uint))
    (exponentIndex : names.toNCtx.idx (Var.ofName exponent) (.val .uint) = .ok power)
    (state : State K names.toNCtx.ctx) (word y : Int)
    (hw : Source.IntTy.u256.lo ≤ word ∧ word ≤ Source.IntTy.u256.hi)
    (hy : (UnsignedNarrowing.ty bits exponentValid).lo ≤ y ∧
      y ≤ (UnsignedNarrowing.ty bits exponentValid).hi)
    (readExponent : TEnv.get power state.env =
      integerValue (UnsignedNarrowing.ty bits exponentValid) y hy) :
    let name := toString (Var.fresh "se" counter)
    let after : ECtx := (name, .val .uint 256) :: names
    let reached : State K after.toNCtx.ctx := state.push (t := .val .uint)
      (integerValue .u256 word hw)
    let selected := if Var.ofName name = Var.ofName exponent then word else y
    (check K after.toNCtx .int
      (signedAt width (.binop .powW (.name name) (.name exponent)))).map
      (fun value => value.evalT reached) =
      .ok (.ok (integerValue (SignedWidthCasts.ty width valid)
        ((SignedWidthCasts.ty width valid).wrap (word^selected.toNat))
        ((SignedWidthCasts.ty width valid).wrap_mem (word^selected.toNat)))) := by
  dsimp only
  let name := toString (Var.fresh "se" counter)
  have baseType : (ECtx.toNCtx ((name, .val .uint 256) :: names)).lookupTy
      (Var.ofName name) = some (.val .uint) := by
    rw [scalar_capture_lookup]
    simp only [↓reduceIte]
  have exponentType' : (ECtx.toNCtx ((name, .val .uint 256) :: names)).lookupTy
      (Var.ofName exponent) = some (.val .uint) := by
    rw [scalar_capture_lookup, exponentType]
    split <;> rfl
  by_cases same : Var.ofName name = Var.ofName exponent
  · dsimp only [name] at same
    simp only [same, ↓reduceIte]
    exact signed_power_check_result G F st K
      (ECtx.toNCtx ((name, .val .uint 256) :: names)) name exponent width valid 256 (by decide)
      .here .here baseType (scalar_capture_idx_same names name name .uint 256 rfl)
      exponentType' (scalar_capture_idx_same names name exponent .uint 256 same)
      _ word word hw hw rfl rfl
  · dsimp only [name] at same
    have shifted : (ECtx.toNCtx ((name, .val .uint 256) :: names)).idx
        (Var.ofName exponent) (.val .uint) = .ok (.there power) := by
      rw [scalar_capture_idx_ne names name exponent .uint .uint 256 same, exponentIndex]
      rfl
    simp only [same, ↓reduceIte]
    exact signed_power_check_result G F st K
      (ECtx.toNCtx ((name, .val .uint 256) :: names)) name exponent width valid bits exponentValid
      .here (.there power) baseType (scalar_capture_idx_same names name name .uint 256 rfl)
      exponentType' shifted _ word y hw hy rfl readExponent


end Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerPower
