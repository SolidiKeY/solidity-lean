import Solidity.Correctness.Elab.KnotStable.HoistArgumentTrace
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings
import Solidity.Correctness.Elab.KnotStable.StmtTraceExistence.Hoist
import Solidity.Correctness.Lowering.Total.Versions.Marked
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat

/-! Kernel-checked production applications of decoder, arithmetic, conversion and byte-prefix stability.
These checks retain an arbitrary well-founded measure and full run equality;
they do not establish recursive Hoist stability or a concrete rank. -/
namespace Solidity.Examples.ElabTotal.KnotStableHoist

variable {C : Contract} [FreshNames]
  {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- The actual public decoder rejects zero arguments without invoking a recursive callback.
Only the function table is fixed; every other scope field and both state
layers remain arbitrary in the equality of complete runs. -/
theorem publicDecode_noArguments (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.decode" []
    (knotF C
      (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.decodeBadArity_dispatch
  change (true = true) ∧ (true = true) ∧ (0 : Nat) ≠ 2
  decide

/-- Two arguments select the wrong-count refusal for the internal decoder,
whose production shape needs four; this exercises its distinct name/arity
branch rather than using the public decoder's two-argument shape. -/
theorem internalDecode_twoArguments (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call abiDecodeName [.num 0, .num 0]
    (knotF C
      (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.decodeBadArity_dispatch
  change (true = true) ∧ (true = true) ∧ (2 : Nat) ≠ 4
  decide

/-- The actual public decoder rejects a tuple type even with its expected
argument count. This full-run equality keeps every published measure arbitrary
and requires no decrease for the internal call that the refusal never reaches. -/
theorem publicDecode_tupleType (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.decode" [.name "payload", .tuple [.name "uint256"]]
    (knotF C
      (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.publicDecodeTuple_dispatch
  change (true = true) ∧ ("abi.decode" = "abi.decode")
  exact ⟨rfl, rfl⟩

/-- The actual internal decoder refuses a nonnumeric offset even with four
arguments, preserving the complete run for an arbitrary published measure. -/
theorem internalDecode_nonnumericOffset (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call abiDecodeName [.name "payload", .name "uint256", .name "offset", .num 1]
    (knotF C
      (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.internalDecodeMalformed_dispatch
  change (true = true) ∧ (abiDecodeName = abiDecodeName) ∧ True
  exact ⟨rfl, rfl, True.intro⟩

/-- The actual internal decoder refuses a nonnumeric length even with four
arguments, preserving the complete run for an arbitrary published measure. -/
theorem internalDecode_nonnumericLength (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call abiDecodeName [.name "payload", .name "uint256", .num 0, .name "length"]
    (knotF C
      (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.internalDecodeMalformed_dispatch
  change (true = true) ∧ (abiDecodeName = abiDecodeName) ∧ True
  exact ⟨rfl, rfl, True.intro⟩

/-- The actual x + 1 dispatch preserves the complete run for arbitrary scope and measure. -/
theorem addition_name_literal (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .binop .add (.name "x") (.num 1)
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.leafBinary_dispatch
  change (false = false) ∧ (false = false) ∧ True ∧ True
  exact ⟨rfl, rfl, True.intro, True.intro⟩

/-- A tuple operand exercises the production refusal path while retaining complete run equality. -/
theorem addition_tuple_operand (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .binop .add (.tuple [.name "item"]) (.name "x")
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.leafBinary_dispatch
  change (false = false) ∧ (false = false) ∧ True ∧ True
  exact ⟨rfl, rfl, True.intro, True.intro⟩

/-- The actual 5 % 2 call remains a binary expression after folding and uses leaf dispatch. -/
theorem modulus_literals (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .binop .mod (.num 5) (.num 2)
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.leafBinary_dispatch
  change (false = false) ∧ (false = false) ∧ True ∧ True
  exact ⟨rfl, rfl, True.intro, True.intro⟩

/-- The actual address() conversion refuses zero arguments before any callback.
The published measure and all other scope fields remain arbitrary; the equality
preserves errors and both state layers in the complete run. -/
theorem address_noArguments (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let contract := C
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "address" []
    (knotF contract (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ contract)) (.hoist e)).run scope =
      (knotF contract (knotWith μ contract) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.conversionBadArity_dispatch
  exact ⟨rfl, by decide⟩

/-- The actual E() enum conversion refuses zero arguments with the selected enum table.
The published measure and all other scope fields remain arbitrary; the equality
preserves errors and both state layers in the complete run. -/
theorem enum_noArguments (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let contract := ({ vars := [], enums := [("E", ["A", "B"])] } : Contract)
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "E" []
    (knotF contract (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ contract)) (.hoist e)).run scope =
      (knotF contract (knotWith μ contract) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.conversionBadArity_dispatch
  exact ⟨rfl, by decide⟩

/-- The actual uint16(1, 2) cast refuses two arguments before hoisting either operand.
The published measure and all other scope fields remain arbitrary; the equality
preserves errors and both state layers in the complete run. -/
theorem cast_twoArguments (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let contract := ({ vars := [] } : Contract)
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "uint16" [.num 1, .num 2]
    (knotF contract (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ contract)) (.hoist e)).run scope =
      (knotF contract (knotWith μ contract) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.conversionBadArity_dispatch
  have hn : narrowTy? "uint16" = some (.uint, 16) :=
    (Correctness.Lowering.Total.FunctionTypeRoundTrip.narrowTy?_mk _).trans (by decide)
  have hc : castTy? "uint16" = some (.uint, 16) := by
    unfold castTy?
    rw [hn]
  constructor
  · change (ElabAgree.Conversion.select _ _ "uint16" _).isSome = true
    rw [ElabAgree.Conversion.select, hc]
    rfl
  · decide

open Correctness.Lowering.Total.FunctionTypeParserLaws.Str
open Correctness.Lowering.Total.FunctionTypeRoundTrip

omit [FreshNames] in
/-- Reduce the actual byte-prefix suffix parser to the published character-list parser. -/
private theorem bytesPrefix_width (l : List Char) :
    ((String.mk l).drop 12).toNat? = natL (l.drop 12) := by
  rw [drop_mk, toNat?_mk]

/-- The actual #bytesPrefixx(payload) call refuses its malformed width.
The measure and all scope fields except the function table remain arbitrary;
the complete run equality retains errors and both state layers. -/
theorem bytesPrefix_malformedWidth (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "#bytesPrefixx" [.name "payload"]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.bytesPrefixRefusal_dispatch
  refine ⟨rfl, ?_, ?_⟩
  · exact (startsWith_mk _ _).trans (by decide)
  · have hw : ("#bytesPrefixx".drop 12).toNat? = none := (bytesPrefix_width _).trans (by decide)
    change (match ("#bytesPrefixx".drop 12).toNat? with
      | none => True
      | some n => if (0 < n && n ≤ 32) then ([.name "payload"] : List RawExpr).length ≠ 1 else True)
    rw [hw]
    decide

/-- The actual #bytesPrefix0(payload) call refuses width zero.
The measure and all scope fields except the function table remain arbitrary;
the complete run equality retains errors and both state layers. -/
theorem bytesPrefix_zeroWidth (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "#bytesPrefix0" [.name "payload"]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.bytesPrefixRefusal_dispatch
  refine ⟨rfl, ?_, ?_⟩
  · exact (startsWith_mk _ _).trans (by decide)
  · have hw : ("#bytesPrefix0".drop 12).toNat? = some 0 := (bytesPrefix_width _).trans (by decide)
    change (match ("#bytesPrefix0".drop 12).toNat? with
      | none => True
      | some n => if (0 < n && n ≤ 32) then ([.name "payload"] : List RawExpr).length ≠ 1 else True)
    rw [hw]
    decide

/-- The actual #bytesPrefix33(payload) call refuses width above 32.
The measure and all scope fields except the function table remain arbitrary;
the complete run equality retains errors and both state layers. -/
theorem bytesPrefix_largeWidth (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "#bytesPrefix33" [.name "payload"]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.bytesPrefixRefusal_dispatch
  refine ⟨rfl, ?_, ?_⟩
  · exact (startsWith_mk _ _).trans (by decide)
  · have hw : ("#bytesPrefix33".drop 12).toNat? = some 33 := (bytesPrefix_width _).trans (by decide)
    change (match ("#bytesPrefix33".drop 12).toNat? with
      | none => True
      | some n => if (0 < n && n ≤ 32) then ([.name "payload"] : List RawExpr).length ≠ 1 else True)
    rw [hw]
    decide

/-- The actual #bytesPrefix4() call refuses its missing argument.
The measure and all scope fields except the function table remain arbitrary;
the complete run equality retains errors and both state layers. -/
theorem bytesPrefix_noArguments (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "#bytesPrefix4" []
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.bytesPrefixRefusal_dispatch
  refine ⟨rfl, ?_, ?_⟩
  · exact (startsWith_mk _ _).trans (by decide)
  · have hw : ("#bytesPrefix4".drop 12).toNat? = some 4 := (bytesPrefix_width _).trans (by decide)
    change (match ("#bytesPrefix4".drop 12).toNat? with
      | none => True
      | some n => if (0 < n && n ≤ 32) then ([] : List RawExpr).length ≠ 1 else True)
    rw [hw]
    decide

/-- The actual address(0) conversion preserves its leaf argument and conversion capture.
The published measure and remaining scope fields stay arbitrary; complete
run equality retains outcomes and both state layers. -/
theorem address_leafArgument (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "address" [.num 0]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.leafConversion_dispatch
  exact ⟨rfl, trivial⟩
/-- The actual E(x) conversion preserves name lookup, enum conversion and all refusals.
The published measure and remaining scope fields stay arbitrary; complete
run equality retains outcomes and both state layers. -/
theorem enum_leafArgument (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let contract := ({ vars := [], enums := [("E", ["A", "B"])] } : Contract)
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "E" [.name "x"]
    (knotF contract (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ contract)) (.hoist e)).run scope =
      (knotF contract (knotWith μ contract) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.leafConversion_dispatch
  exact ⟨rfl, trivial⟩
/-- The actual uint16(300) conversion preserves its literal argument and conversion capture.
The published measure and remaining scope fields stay arbitrary; complete
run equality retains outcomes and both state layers. -/
theorem cast_leafArgument (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let contract := ({ vars := [] } : Contract)
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "uint16" [.num 300]
    (knotF contract (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ contract)) (.hoist e)).run scope =
      (knotF contract (knotWith μ contract) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.leafConversion_dispatch
  have hn : narrowTy? "uint16" = some (.uint, 16) :=
    (Correctness.Lowering.Total.FunctionTypeRoundTrip.narrowTy?_mk _).trans (by decide)
  have hc : castTy? "uint16" = some (.uint, 16) := by
    unfold castTy?
    rw [hn]
  constructor
  · change (ElabAgree.Conversion.select _ _ "uint16" _).isSome = true
    rw [ElabAgree.Conversion.select, hc]
    rfl
  · trivial

/-- The actual #bytesPrefix4(7) reaches a type refusal with valid width and arity.
The measure and remaining scope fields stay arbitrary; complete run equality
retains refusals and both state layers. -/
theorem bytesPrefix_numericTypeRefusal (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "#bytesPrefix4" [.num 7]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.bytesPrefixTypeRefusal_dispatch
  exact ⟨rfl, (startsWith_mk _ _).trans (by decide), trivial⟩

/-- The actual #bytesPrefix4(true) reaches a type refusal with valid width and arity.
The measure and remaining scope fields stay arbitrary; complete run equality
retains refusals and both state layers. -/
theorem bytesPrefix_booleanTypeRefusal (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "#bytesPrefix4" [.bool true]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.bytesPrefixTypeRefusal_dispatch
  exact ⟨rfl, (startsWith_mk _ _).trans (by decide), trivial⟩

/-- The actual #bytesPrefix4(block.timestamp) refuses before any operand callback.
The measure and remaining scope fields stay arbitrary; complete run equality
retains refusals and both state layers. -/
theorem bytesPrefix_environmentTypeRefusal (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "#bytesPrefix4" [.env .timestamp]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.bytesPrefixTypeRefusal_dispatch
  exact ⟨rfl, (startsWith_mk _ _).trans (by decide), trivial⟩

/-- The actual byte-prefix call refuses a singleton tuple containing ignored() before evaluating it.
The measure and remaining scope fields stay arbitrary; complete run equality
retains refusals and both state layers. -/
theorem bytesPrefix_tupleTypeRefusal (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "#bytesPrefix4" [.tuple [.call "ignored" []]]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.bytesPrefixTypeRefusal_dispatch
  exact ⟨rfl, (startsWith_mk _ _).trans (by decide), trivial⟩

/-- Actual addmod under ir scheduling preserves left-to-right argument captures,
all outcomes and state at an arbitrary measured entry. -/
theorem modular_addmod_ir (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let contract := { C with evalOrder := EvalOrder.viaIR }
    let e : RawExpr := .modular .addmod (.num 3) (.num 5) (.num 7)
    (knotF contract (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ contract)) (.hoist e)).run sc =
      (knotF contract (knotWith μ contract) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.leafModular_dispatch
  exact ⟨trivial, trivial, trivial⟩

/-- Actual addmod under legacy scheduling preserves modulus-first checking and reverse operand captures,
all outcomes and state at an arbitrary measured entry. -/
theorem modular_addmod_legacy (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let contract := { C with evalOrder := {} }
    let e : RawExpr := .modular .addmod (.num 3) (.num 5) (.num 7)
    (knotF contract (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ contract)) (.hoist e)).run sc =
      (knotF contract (knotWith μ contract) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.leafModular_dispatch
  exact ⟨trivial, trivial, trivial⟩

/-- Actual mulmod under ir scheduling preserves left-to-right argument captures,
all outcomes and state at an arbitrary measured entry. -/
theorem modular_mulmod_ir (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let contract := { C with evalOrder := EvalOrder.viaIR }
    let e : RawExpr := .modular .mulmod (.name "x") (.env .timestamp) (.num 7)
    (knotF contract (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ contract)) (.hoist e)).run sc =
      (knotF contract (knotWith μ contract) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.leafModular_dispatch
  exact ⟨trivial, trivial, trivial⟩

/-- Actual mulmod under legacy scheduling preserves modulus-first checking and reverse operand captures,
all outcomes and state at an arbitrary measured entry. -/
theorem modular_mulmod_legacy (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let contract := { C with evalOrder := {} }
    let e : RawExpr := .modular .mulmod (.name "x") (.env .timestamp) (.num 7)
    (knotF contract (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ contract)) (.hoist e)).run sc =
      (knotF contract (knotWith μ contract) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.leafModular_dispatch
  exact ⟨trivial, trivial, trivial⟩

/-- Actual `++x` preserves typed refusals, captures and both state layers
at an arbitrary measured production entry. -/
theorem incDec_preInc_name (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .incDec .preInc (.name "x")
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.leafIncDec_dispatch
  trivial

/-- Actual `x++` preserves typed refusals, captures and both state layers
at an arbitrary measured production entry. -/
theorem incDec_postInc_name (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .incDec .postInc (.name "x")
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.leafIncDec_dispatch
  trivial

/-- Actual `--x` preserves typed refusals, captures and both state layers
at an arbitrary measured production entry. -/
theorem incDec_preDec_name (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .incDec .preDec (.name "x")
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.leafIncDec_dispatch
  trivial

/-- Actual `x--` preserves typed refusals, captures and both state layers
at an arbitrary measured production entry. -/
theorem incDec_postDec_name (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .incDec .postDec (.name "x")
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.leafIncDec_dispatch
  trivial

/-- The actual named initializer refuses missingFields; the arbitrary measure and
complete run retain all refusal outcomes and state. -/
theorem named_missingFields (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let contract := { C with structs := [] }
    let e : RawExpr := .named "missing" [] []
    (knotF contract (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ contract)) (.hoist e)).run sc =
      (knotF contract (knotWith μ contract) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.namedRefusal_dispatch
  exact Or.inl (by
    dsimp only [Contract.structFields, Contract.structName?, Semantics.lookupBy, RawExpr.hasIncDec]
    decide)

/-- The actual named initializer refuses wrongCount; the arbitrary measure and
complete run retain all refusal outcomes and state. -/
theorem named_wrongCount (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let contract := { C with structs := [] }
    let e : RawExpr := .named "Account" ["balance"] [.num 0]
    (knotF contract (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ contract)) (.hoist e)).run sc =
      (knotF contract (knotWith μ contract) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.namedRefusal_dispatch
  exact Or.inr (Or.inl (by
    dsimp only [Contract.structFields, Contract.structName?, Semantics.lookupBy, RawExpr.hasIncDec]
    decide))

/-- The actual named initializer refuses wrongMember; the arbitrary measure and
complete run retain all refusal outcomes and state. -/
theorem named_wrongMember (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let contract := { C with structs := [] }
    let e : RawExpr := .named "Account" ["balance", "unknown"] [.num 0, .num 0]
    (knotF contract (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ contract)) (.hoist e)).run sc =
      (knotF contract (knotWith μ contract) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.namedRefusal_dispatch
  exact Or.inr (Or.inl (by
    dsimp only [Contract.structFields, Contract.structName?, Semantics.lookupBy, RawExpr.hasIncDec]
    decide))

/-- The actual named initializer refuses effectReorder; the arbitrary measure and
complete run retain all refusal outcomes and state. -/
theorem named_effectReorder (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let contract := { C with structs := [] }
    let e : RawExpr := .named "Account" ["token", "balance"] [.num 0, .incDec .postInc (.name "x")]
    (knotF contract (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ contract)) (.hoist e)).run sc =
      (knotF contract (knotWith μ contract) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.namedRefusal_dispatch
  exact Or.inr (Or.inr (by
    dsimp only [Contract.structFields, Contract.structName?, Semantics.lookupBy, RawExpr.hasIncDec]
    simp only [List.any_cons, List.any_nil, RawExpr.any, Bool.false_or, Bool.true_or, Bool.and_true]
    decide))

/-- The actual `keccak256(())` entry refuses its empty tuple argument.
The arbitrary measure and complete run equality retain refusal outcomes and state. -/
theorem hashTuple_keccak_empty (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "keccak256" [.tuple []]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.hashTupleRefusal_dispatch
  exact ⟨rfl, rfl, by decide, [], rfl⟩

/-- The actual `sha256((7,))` entry refuses its numeric tuple argument.
The arbitrary measure and complete run equality retain refusal outcomes and state. -/
theorem hashTuple_sha_numeric (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "sha256" [.tuple [.num 7]]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.hashTupleRefusal_dispatch
  exact ⟨rfl, rfl, by decide, [.num 7], rfl⟩

/-- The actual `ripemd160((x++,))` entry refuses before evaluating the ignored increment.
The arbitrary measure and complete run equality retain refusal outcomes and state. -/
theorem hashTuple_ripemd_effect (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "ripemd160" [.tuple [.incDec .postInc (.name "x")]]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.hashTupleRefusal_dispatch
  exact ⟨rfl, rfl, by decide, [.incDec .postInc (.name "x")], rfl⟩

/-- The actual `abi.encodeWithSelector()` entry refuses before any recursive callback.
The arbitrary measure and complete run equality retain refusal outcomes and state. -/
theorem selector_empty (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.encodeWithSelector" []
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.selectorEmptyRefusal_dispatch
  exact ⟨rfl, Or.inl rfl⟩

/-- The actual `abi.encodeWithSignature()` entry refuses before any recursive callback.
The arbitrary measure and complete run equality retain refusal outcomes and state. -/
theorem signature_empty (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.encodeWithSignature" []
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.selectorEmptyRefusal_dispatch
  exact ⟨rfl, Or.inr (Or.inl rfl)⟩

/-- The actual `abi.encodeCall()` entry refuses before any recursive callback.
The arbitrary measure and complete run equality retain refusal outcomes and state. -/
theorem encodeCall_empty (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.encodeCall" []
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.selectorEmptyRefusal_dispatch
  exact ⟨rfl, Or.inr (Or.inr rfl)⟩

/-- The actual `abi.encodeCall(f)` entry refuses before argument effects or function resolution.
The arbitrary measure and complete run equality retain refusal outcomes and state. -/
theorem encodeCall_oneArgument (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.encodeCall" [.name "f"]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.selectorCallBadArity_dispatch
  exact ⟨rfl, rfl, by decide⟩

/-- The actual `abi.encodeCall(f, (), 0)` entry refuses before argument effects or function resolution.
The arbitrary measure and complete run equality retain refusal outcomes and state. -/
theorem encodeCall_threeArguments (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.encodeCall" [.name "f", .tuple [], .num 0]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.selectorCallBadArity_dispatch
  exact ⟨rfl, rfl, by decide⟩

/-- The actual `abi.encodeCall(x++)` entry refuses before argument effects or function resolution.
The arbitrary measure and complete run equality retain refusal outcomes and state. -/
theorem encodeCall_ignoredIncrement (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.encodeCall" [.incDec .postInc (.name "x")]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.selectorCallBadArity_dispatch
  exact ⟨rfl, rfl, by decide⟩

/-- The actual `abi.encodeCall(0, ())` entry refuses before evaluating its callee.
The arbitrary measure and complete run equality retain refusal outcomes and state. -/
theorem encodeCall_numericCallee (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.encodeCall" [.num 0, .tuple []]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.selectorCallCalleeRefusal_dispatch
  exact ⟨rfl, rfl, True.intro⟩

/-- The actual `abi.encodeCall(true, ())` entry refuses before evaluating its callee.
The arbitrary measure and complete run equality retain refusal outcomes and state. -/
theorem encodeCall_booleanCallee (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.encodeCall" [.bool true, .tuple []]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.selectorCallCalleeRefusal_dispatch
  exact ⟨rfl, rfl, True.intro⟩

/-- The actual `abi.encodeCall(x++, ())` entry refuses before evaluating its callee.
The arbitrary measure and complete run equality retain refusal outcomes and state. -/
theorem encodeCall_effectfulCallee (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.encodeCall" [.incDec .postInc (.name "x"), .tuple []]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.selectorCallCalleeRefusal_dispatch
  exact ⟨rfl, rfl, True.intro⟩

/-- `abi.encodeCall(true.f, ())` refuses before receiver or tuple effects.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem encodeCall_booleanField (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.encodeCall" [.field (.bool true) "f", .tuple []]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.selectorCallFieldRefusal_dispatch
  exact ⟨rfl, rfl, True.intro⟩

/-- `abi.encodeCall(().f, ())` refuses before receiver or tuple effects.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem encodeCall_emptyTupleField (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.encodeCall" [.field (.tuple []) "f", .tuple []]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.selectorCallFieldRefusal_dispatch
  exact ⟨rfl, rfl, True.intro⟩

/-- `abi.encodeCall((x++,).f, ())` refuses before receiver or tuple effects.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem encodeCall_effectfulTupleField (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.encodeCall" [.field (.tuple [.incDec .postInc (.name "x")]) "f", .tuple []]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.selectorCallFieldRefusal_dispatch
  exact ⟨rfl, rfl, True.intro⟩

/-- `erc7201()` refuses before callbacks or argument effects.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem erc7201_emptyArity (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "erc7201" []
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.erc7201BadArity_dispatch
  exact ⟨rfl, rfl, by decide⟩

/-- `erc7201(0, 1)` refuses before callbacks or argument effects.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem erc7201_twoArguments (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "erc7201" [.num 0, .num 1]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.erc7201BadArity_dispatch
  exact ⟨rfl, rfl, by decide⟩

/-- `erc7201(x++, 0)` refuses before callbacks or argument effects.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem erc7201_effectfulWrongArity (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "erc7201" [.incDec .postInc (.name "x"), .num 0]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.erc7201BadArity_dispatch
  exact ⟨rfl, rfl, by decide⟩

/-- `abi.encodePacked(())` refuses before encoder callbacks or tuple effects.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem packed_emptyTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.encodePacked" [.tuple []]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.packedTupleRefusal_dispatch
  exact ⟨rfl, Or.inl rfl⟩

/-- `string.concat((0,))` refuses before encoder callbacks or tuple effects.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem concat_numericTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "string.concat" [.tuple [.num 0]]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.packedTupleRefusal_dispatch
  exact ⟨rfl, Or.inr (Or.inl rfl)⟩

/-- `bytes.concat((x++,))` refuses before encoder callbacks or tuple effects.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem concat_effectfulTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "bytes.concat" [.tuple [.incDec .postInc (.name "x")]]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.packedTupleRefusal_dispatch
  exact ⟨rfl, Or.inr (Or.inr rfl)⟩

/-- `abi.encode(())` refuses before standard encoding or tuple effects.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem standard_emptyTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.encode" [.tuple []]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.standardTupleRefusal_dispatch
  exact ⟨rfl, rfl⟩

/-- `abi.encode((0,))` refuses before standard encoding or tuple effects.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem standard_numericTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.encode" [.tuple [.num 0]]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.standardTupleRefusal_dispatch
  exact ⟨rfl, rfl⟩

/-- `abi.encode((x++,))` refuses before standard encoding or tuple effects.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem standard_effectfulTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.encode" [.tuple [.incDec .postInc (.name "x")]]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.standardTupleRefusal_dispatch
  exact ⟨rfl, rfl⟩

/-- `abi.encodeWithSelector(())` refuses at the tuple selector before remaining effects.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem selector_emptyTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.encodeWithSelector" [.tuple []]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.selectorTupleRefusal_dispatch
  exact ⟨rfl, rfl⟩

/-- `abi.encodeWithSelector((0,))` refuses at the tuple selector before remaining effects.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem selector_numericTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.encodeWithSelector" [.tuple [.num 0]]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.selectorTupleRefusal_dispatch
  exact ⟨rfl, rfl⟩

/-- `abi.encodeWithSelector((x++,), y++)` refuses at the tuple selector before remaining effects.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem selector_effectfulTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.encodeWithSelector" [.tuple [.incDec .postInc (.name "x")], .incDec .postInc (.name "y")]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.selectorTupleRefusal_dispatch
  exact ⟨rfl, rfl⟩

/-- `abi.encodeWithSelector(0, ())` preserves marks then refuses at the first payload.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem selectorPayload_emptyTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.encodeWithSelector" [.num 0, .tuple []]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.selectorPayloadTupleRefusal_dispatch
  exact ⟨rfl, rfl⟩

/-- `abi.encodeWithSelector(0, (0,))` preserves marks then refuses at the first payload.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem selectorPayload_numericTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.encodeWithSelector" [.num 0, .tuple [.num 0]]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.selectorPayloadTupleRefusal_dispatch
  exact ⟨rfl, rfl⟩

/-- `abi.encodeWithSelector(0, (x++,), y++)` preserves marks then refuses at the first payload.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem selectorPayload_effectfulTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.encodeWithSelector" [.num 0, .tuple [.incDec .postInc (.name "x")], .incDec .postInc (.name "y")]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.selectorPayloadTupleRefusal_dispatch
  exact ⟨rfl, rfl⟩

/-- `abi.encodeWithSignature("f()", ())` preserves marks then refuses at the first payload.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem signaturePayload_emptyTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.encodeWithSignature" [.bytesLit [102, 40, 41], .tuple []]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.signaturePayloadTupleRefusal_dispatch
  exact ⟨rfl, rfl, rfl⟩

/-- `abi.encodeWithSignature("f()", (0,))` preserves marks then refuses at the first payload.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem signaturePayload_numericTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.encodeWithSignature" [.bytesLit [102, 40, 41], .tuple [.num 0]]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.signaturePayloadTupleRefusal_dispatch
  exact ⟨rfl, rfl, rfl⟩

/-- `abi.encodeWithSignature("f()", (x++,), y++)` preserves marks then refuses at the first payload.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem signaturePayload_effectfulTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.encodeWithSignature" [.bytesLit [102, 40, 41], .tuple [.incDec .postInc (.name "x")], .incDec .postInc (.name "y")]
    (knotF C (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.signaturePayloadTupleRefusal_dispatch
  exact ⟨rfl, rfl, rfl⟩

/-- `#bytesIndex((),0,32)` refuses the tuple base before subsequent effects.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem bytesIndex_emptyTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#bytesIndex" [.tuple [], .num 0, .num 32]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.bytesIndexTupleRefusal_dispatch
  trivial

/-- `#bytesIndex((0,),1,32)` refuses the tuple base before subsequent effects.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem bytesIndex_numericTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#bytesIndex" [.tuple [.num 0], .num 1, .num 32]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.bytesIndexTupleRefusal_dispatch
  trivial

/-- `#bytesIndex((x++,),0,32)` refuses the tuple base before subsequent effects.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem bytesIndex_effectfulTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#bytesIndex" [.tuple [.incDec .postInc (.name "x")], .num 0, .num 32]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.bytesIndexTupleRefusal_dispatch
  trivial

/-- `#sliceIndex(0,32,(),32)` refuses the tuple index before capture or addition.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem sliceIndex_emptyTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#sliceIndex" [.num 0, .num 32, .tuple [], .num 32]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.sliceIndexTupleRefusal_dispatch
  trivial

/-- `#sliceIndex(0,32,(0,),32)` refuses the tuple index before capture or addition.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem sliceIndex_numericTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#sliceIndex" [.num 0, .num 32, .tuple [.num 0], .num 32]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.sliceIndexTupleRefusal_dispatch
  trivial

/-- `#sliceIndex(x++,32,(y++,),z++)` refuses the tuple index before capture or addition.
The arbitrary measure and full run equality retain refusal outcomes and state. -/
theorem sliceIndex_effectfulTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#sliceIndex" [.incDec .postInc (.name "x"), .num 32, .tuple [.incDec .postInc (.name "y")], .incDec .postInc (.name "z")]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.sliceIndexTupleRefusal_dispatch
  trivial

/-- `#bytesIndex(0,(),32)` preserves base capture and refuses the tuple index.
The arbitrary measure and full run equality retain errors and returned state. -/
theorem bytesIndex_index_emptyTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#bytesIndex" [.num 0, .tuple [], .num 32]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.bytesIndexTupleIndexRefusal_dispatch
  trivial

/-- `#bytesIndex(0,(0,),32)` preserves base capture and refuses the tuple index.
The arbitrary measure and full run equality retain errors and returned state. -/
theorem bytesIndex_index_numericTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#bytesIndex" [.num 0, .tuple [.num 0], .num 32]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.bytesIndexTupleIndexRefusal_dispatch
  trivial

/-- `#bytesIndex(0,(x++,),32)` preserves base capture and refuses the tuple index.
The arbitrary measure and full run equality retain errors and returned state. -/
theorem bytesIndex_index_effectfulTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#bytesIndex" [.num 0, .tuple [.incDec .postInc (.name "x")], .num 32]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.bytesIndexTupleIndexRefusal_dispatch
  trivial

/-- `#sliceLength(())` preserves fresh capture and refuses the tuple view.
The arbitrary measure and full run equality retain errors and returned state. -/
theorem sliceLength_emptyTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#sliceLength" [.tuple []]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.sliceLengthTupleRefusal_dispatch
  trivial

/-- `#sliceLength((0,))` preserves fresh capture and refuses the tuple view.
The arbitrary measure and full run equality retain errors and returned state. -/
theorem sliceLength_numericTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#sliceLength" [.tuple [.num 0]]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.sliceLengthTupleRefusal_dispatch
  trivial

/-- `#sliceLength((x++,))` preserves fresh capture and refuses the tuple view.
The arbitrary measure and full run equality retain errors and returned state. -/
theorem sliceLength_effectfulTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#sliceLength" [.tuple [.incDec .postInc (.name "x")]]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.sliceLengthTupleRefusal_dispatch
  trivial

/-- `#sliceAt((),0)` preserves fresh capture and refuses the tuple view.
The arbitrary measure and full run equality retain errors and returned state. -/
theorem sliceAt_emptyTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#sliceAt" [.tuple [], .num 0]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.sliceAtTupleRefusal_dispatch
  trivial

/-- `#sliceAt((0,),1)` preserves fresh capture and refuses the tuple view.
The arbitrary measure and full run equality retain errors and returned state. -/
theorem sliceAt_numericTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#sliceAt" [.tuple [.num 0], .num 1]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.sliceAtTupleRefusal_dispatch
  trivial

/-- `#sliceAt((x++,),y++)` preserves fresh capture and refuses the tuple view.
The arbitrary measure and full run equality retain errors and returned state. -/
theorem sliceAt_effectfulTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#sliceAt" [.tuple [.incDec .postInc (.name "x")], .incDec .postInc (.name "y")]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.sliceAtTupleRefusal_dispatch
  trivial

/-- `#sliceDecode(())` preserves fresh capture and refuses the tuple view.
The arbitrary measure and full run equality retain errors and returned state. -/
theorem sliceDecode_emptyTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#sliceDecode" [.tuple []]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.sliceDecodeTupleRefusal_dispatch
  trivial

/-- `#sliceDecode((0,),0)` preserves fresh capture and refuses the tuple view.
The arbitrary measure and full run equality retain errors and returned state. -/
theorem sliceDecode_numericTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#sliceDecode" [.tuple [.num 0], .num 0]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.sliceDecodeTupleRefusal_dispatch
  trivial

/-- `#sliceDecode((x++,),y++)` preserves fresh capture and refuses the tuple view.
The arbitrary measure and full run equality retain errors and returned state. -/
theorem sliceDecode_effectfulTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#sliceDecode" [.tuple [.incDec .postInc (.name "x")], .incDec .postInc (.name "y")]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.sliceDecodeTupleRefusal_dispatch
  trivial

/-- `#sliceCopy(())` preserves fresh capture and refuses the tuple view.
The arbitrary measure and full run equality retain errors and returned state. -/
theorem sliceCopy_emptyTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#sliceCopy" [.tuple []]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.sliceCopyTupleRefusal_dispatch
  trivial

/-- `#sliceCopy((0,))` preserves fresh capture and refuses the tuple view.
The arbitrary measure and full run equality retain errors and returned state. -/
theorem sliceCopy_numericTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#sliceCopy" [.tuple [.num 0]]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.sliceCopyTupleRefusal_dispatch
  trivial

/-- `#sliceCopy((x++,))` preserves fresh capture and refuses the tuple view.
The arbitrary measure and full run equality retain errors and returned state. -/
theorem sliceCopy_effectfulTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#sliceCopy" [.tuple [.incDec .postInc (.name "x")]]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.sliceCopyTupleRefusal_dispatch
  trivial

/-- The actual descriptor length with endpoint `32` preserves shared opening
and its resulting state under an arbitrary published measure. -/
theorem sliceDescriptorLength_numeric (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#sliceLength" [.call "#sliceDesc" [.name "a", .num 0, .num 32]]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.sliceDescriptorLength_dispatch
  trivial

/-- The actual descriptor length with endpoint `0` preserves shared opening
and its resulting state under an arbitrary published measure. -/
theorem sliceDescriptorLength_zero (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#sliceLength" [.call "#sliceDesc" [.name "a", .num 0, .num 0]]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.sliceDescriptorLength_dispatch
  trivial

/-- The actual descriptor length with endpoint `(x++,)` preserves shared opening
and its resulting state under an arbitrary published measure. -/
theorem sliceDescriptorLength_effectfulTuple (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#sliceLength" [.call "#sliceDesc" [.name "a", .num 0, .tuple [.incDec .postInc (.name "x")]]]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.sliceDescriptorLength_dispatch
  trivial

/-- The actual numeric descriptor (4, 12) preserves its complete run.
This internal-path stability claim does not establish source bounds validity. -/
theorem sliceDescriptorNumericLength_positive
    (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#sliceLength" [.call "#sliceDesc" [.name "a", .num 4, .num 12]]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.sliceDescriptorNumericLength_dispatch
  trivial

/-- The actual numeric descriptor (7, 7) preserves its complete run.
This internal-path stability claim does not establish source bounds validity. -/
theorem sliceDescriptorNumericLength_equal
    (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#sliceLength" [.call "#sliceDesc" [.name "a", .num 7, .num 7]]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.sliceDescriptorNumericLength_dispatch
  trivial

/-- The actual numeric descriptor (9, 3) preserves its complete run.
This internal-path stability claim does not establish source bounds validity. -/
theorem sliceDescriptorNumericLength_reversed
    (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#sliceLength" [.call "#sliceDesc" [.name "a", .num 9, .num 3]]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.sliceDescriptorNumericLength_dispatch
  trivial

/-- The actual leaf endpoint preserves the complete internal descriptor run;
this does not assert source admission or bounds validity. -/
theorem sliceDescriptorLeafLength_name
    (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#sliceLength" [.call "#sliceDesc" [.name "a", .num 0, .name "n"]]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.sliceDescriptorLeafLength_dispatch
  trivial

/-- The actual leaf endpoint preserves the complete internal descriptor run;
this does not assert source admission or bounds validity. -/
theorem sliceDescriptorLeafLength_bool
    (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#sliceLength" [.call "#sliceDesc" [.name "a", .num 0, .bool true]]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.sliceDescriptorLeafLength_dispatch
  trivial

/-- The actual leaf endpoint preserves the complete internal descriptor run;
this does not assert source admission or bounds validity. -/
theorem sliceDescriptorLeafLength_env
    (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .call "#sliceLength" [.call "#sliceDesc" [.name "a", .num 0, .env .selfAddress]]
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.sliceDescriptorLeafLength_dispatch
  trivial

/-- `addmod(x++, f(y), 0)` refuses before evaluating either recursive operand. -/
theorem modular_zeroNumeral (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .modular .addmod (.incDec .postInc (.name "x"))
      (.call "f" [.name "y"]) (.num 0)
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.zeroModulus_dispatch
  rfl

/-- `mulmod(f(), g(), 1 - 1)`: an exact zero constant modulus also refuses first. -/
theorem modular_zeroConstant (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .modular .mulmod (.call "f" []) (.call "g" [])
      (.binop .sub (.num 1) (.num 1))
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.zeroModulus_dispatch
  exact ⟨1, rfl, by decide⟩

/-- `Pair(x++)` against the two-member `Pair` refuses before hoisting `x++`. -/
theorem struct_badArity (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let contract : Contract := { vars := [], structs := [("Pair", "Pair{a:uint;b:uint8}")] }
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "Pair" [.incDec .postInc (.name "x")]
    (knotF contract (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ contract)) (.hoist e)).run scope =
      (knotF contract (knotWith μ contract) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.structBadArity_dispatch
  refine ⟨rfl, rfl, rfl, ?_, rfl, by decide⟩
  have narrow : narrowTy? "Pair" = none :=
    (Correctness.Lowering.Total.FunctionTypeRoundTrip.narrowTy?_mk _).trans (by decide)
  have cast : castTy? "Pair" = none := by unfold castTy?; rw [narrow]; rfl
  simp only [ElabAgree.Conversion.select, ElabAgree.Conversion.dedicated, Semantics.lookupBy, cast]
  decide

/-- `5(x++)`, a call through the literal `5`, refuses before hoisting `x++`. -/
theorem callValue_literalCallee (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let contract : Contract := { vars := [] }
    let e : RawExpr := .call callValueName [.num 5, .incDec .postInc (.name "x")]
    (knotF contract (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ contract)) (.hoist e)).run sc =
      (knotF contract (knotWith μ contract) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.callValueRefusal_dispatch
  refine ⟨rfl, rfl, ?_, trivial⟩
  rw [Bool.and_eq_false_iff]
  exact Or.inr rfl
end Solidity.Examples.ElabTotal.KnotStableHoist
