import Solidity.Frontend.AdditionalConstructorInitializationV1
import Solidity.Calculus.Logic

/-! Snapshot controls only, not a port or admission of the frozen ERC20 input. -/
namespace Solidity.Examples.Frontend.AdditionalConstructorInitializationV1

open Solidity.Frontend.AdditionalConstructorInitializationV1

private def C : Contract := { vars := [
  ("name", .ref BytesRef), ("symbol", .ref BytesRef),
  ("decimals", .prim .uint), ("totalSupply", .prim .uint),
  ("balanceOf", .ref (.mapping .uint (.prim .uint))),
  ("allowance", .ref (.mapping .uint (.ref (.mapping .uint (.prim .uint)))))] }

private def layout : Layout C := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private def inputs : State C Inputs := {
  storage := Storage.init C
  H := [BytesRef, BytesRef]
  heap := (⟨[⟨65, rfl⟩, ⟨66, rfl⟩], by decide⟩,
           ⟨[⟨90, rfl⟩], by decide⟩, ())
  env := (⟨255, rfl⟩, some ⟨1, rfl⟩, some ⟨0, rfl⟩, ()) }

private def inspectState (σ : State C []) : Option (List Int) := do
  let name : Tm C [] (.path (.ref BytesRef)) := .app0 (.root "name" layout.name)
  let symbol : Tm C [] (.path (.ref BytesRef)) := .app0 (.root "symbol" layout.symbol)
  let index : Tm C [] (.val .uint) := .app0 (.lit ⟨0, rfl⟩)
  let n ← (Tm.app2 .len (.app0 .storage) name).eval σ
  let s ← (Tm.app2 .len (.app0 .storage) symbol).eval σ
  let a ← (Tm.app2 .find (.app0 .storage) (.app2 (.at (.arr .dyn)) name index)).eval σ
  let b ← (Tm.app2 .find (.app0 .storage) (.app2 (.at (.arr .dyn)) symbol index)).eval σ
  return [n.val, s.val, a.val, b.val]

private def inspect (st : Storage C) : Option (List Int) :=
  inspectState { State.init C with storage := st }

-- Distinct inputs expose exchanged indices and overwritten roots.
#guard ((snapshot layout).eval inputs >>= inspect) == some [2, 1, 65, 90]

-- Aliasing is included: both parameters may refer to the first array.
private def aliased : State C Inputs :=
  inputs.setLocal (.there .here) (some ⟨0, rfl⟩)
#guard ((snapshot layout).eval aliased >>= inspect) == some [2, 2, 65, 65]

-- The unchanged initialized-reference domain must reject either unset input.
#guard ((snapshot layout).eval (inputs.setLocal (.there .here) none)).isNone
#guard ((snapshot layout).eval (inputs.setLocal (.there (.there .here)) none)).isNone

-- A saved snapshot is independent of later mutations of its source heap.
private def changed : State C Inputs :=
  { inputs with heap := (⟨[⟨88, rfl⟩], by decide⟩, ⟨[⟨89, rfl⟩], by decide⟩, ()) }
#guard ((snapshot layout).eval changed >>= inspect) == some [1, 1, 88, 89]
#guard ((snapshot layout).eval inputs >>= fun saved =>
  inspectState { changed with storage := saved, env := () }) == some [2, 1, 65, 90]

private def emptyName : State C Inputs :=
  { inputs with heap := (⟨[], by decide⟩, ⟨[⟨90, rfl⟩], by decide⟩, ()) }
#guard ((snapshot layout).eval emptyName >>= fun saved =>
  let σ : State C [] := { State.init C with storage := saved }
  ((Tm.app2 .len (.app0 .storage) (.app0 (.root "name" layout.name))).eval σ).map
    (fun n => n.val)) == some 0


-- The ghost update captures decimals and the original snapshot in the intended order.
#guard ((ghostUpdate layout).applyV inputs |>.map
  (fun p => (p.2 (.val .uint) .here).val)) == some 255
#guard ((ghostUpdate layout).applyV inputs >>= fun p =>
  inspect (p.2 .old (.there .here))) == some [2, 1, 65, 90]

/-- The approved ghost capture succeeds for every initialized input pair and
leaves the global state unchanged; no constructor admission is asserted. -/
example {B : Contract} (layout : Layout B) (σ : State B Inputs)
    (h : holds σ (Fml.refInputs B Inputs)) :
    ∃ locals, (ghostUpdate layout).applyV σ = some (σ.globG, locals) := by
  obtain ⟨saved, hs⟩ := snapshot_total layout σ h
  apply Upd.applyV_of_globT
  simp only [ghostUpdate, Upd.globT, Rhs.eval, hs, Option.bind_some]
  rfl

/-- A copied input reads back exactly after writing a default byte-array root. -/
example {B : Contract} {H : HTy} (heap : Heap H) (r : HRef H BytesRef)
    (name : Name) (root : B.rootType name = some (.ref BytesRef)) :
    let copy := MVal.copyMToSt heap (T := .ref BytesRef) r
    ((Storage.init B).write (SRef.ofRoot name root) copy).bind
      (fun st => st.find (SRef.ofRoot name root)) = some copy := by
  dsimp only
  simp only [Storage.write, SVal.isPrim, Ty.isPrimitive, Bool.false_eq_true, if_false,
    Storage.find, Storage.init, SRef.ofRoot, SVal.find_nil, SFields.dflt_get,
    default_overlay_copy, Storage.save, SVal.save, Option.bind_eq_bind, Option.bind_some,
    SFields.get_set_same]

/-- The approved postcondition forces zero allowance for arbitrary uint256 keys,
including values outside the address range. This is not a constructor theorem. -/
example {B : Contract} {Γ : Ctx} (layout : Layout B) (σ : State B Γ)
    (decimals : Idx Γ (.val .uint)) (before : Idx Γ .old)
    (h : holds σ (postcondition layout decimals before))
    (owner spender : PrimTy.uint.Denote) :
    (Tm.app2 .find (.app0 .storage)
      (.app2 (.at .map)
        (.app2 (.at .map) (.app0 (.root "allowance" layout.allowance))
          (.pvV (.there .here))) (.pvV .here)) :
      Tm B (.val .uint :: .val .uint :: Γ) (.val .uint)).denote
        ((σ.push (t := .val .uint) owner).push (t := .val .uint) spender) =
      some ⟨0, rfl⟩ :=
  h.2.2.2.2.2 owner spender

-- Alias instantiation: no distinct-reference premise is required.
example := copied_roots_readback layout inputs.heap ⟨0, rfl⟩ ⟨0, rfl⟩

-- Kernel-checked links from the executed snapshot to both complete source copies.
example := snapshot_readback layout inputs ⟨0, rfl⟩ ⟨1, rfl⟩ rfl rfl
example := snapshot_readback layout aliased ⟨0, rfl⟩ ⟨0, rfl⟩ rfl rfl
example := snapshot_readback layout emptyName ⟨0, rfl⟩ ⟨1, rfl⟩ rfl rfl

-- A differently typed local forces the postcondition to follow the actual
-- weakened output context rather than treating it as the initial ghost context.
private def pushesLocal : Prog C Inputs (.val .bool :: Inputs) :=
  .cons (.declLocal .bool (.fresh "u01Control" 0) none) .nil

example : execution layout pushesLocal =
    .upd .diamond (ghostUpdate layout)
      (.upd .diamond (Problem.deployUpd C)
        (.modal .diamond
          (.cons (.declLocal .bool (.fresh "u01Control" 0) none) .nil) .nil
          (postcondition layout (.there .here) (.there (.there .here))))) := rfl

/-- The unchanged domain supplies both exact root copies and exact ghost capture,
without a separate initialization, range, storage or distinctness premise. -/
example {B : Contract} (layout : Layout B) (σ : State B Inputs)
    (h : holds σ (Fml.refInputs B Inputs)) :
    ∃ (name symbol : HRef σ.H BytesRef) (saved : Storage B),
      TEnv.get (.there (.there .here)) σ.env = some name ∧
      TEnv.get (.there .here) σ.env = some symbol ∧
      saved.find (SRef.ofRoot "name" layout.name) =
        some (MVal.copyMToSt σ.heap (T := .ref BytesRef) name) ∧
      saved.find (SRef.ofRoot "symbol" layout.symbol) =
        some (MVal.copyMToSt σ.heap (T := .ref BytesRef) symbol) ∧
      ((ghostUpdate layout).applyV σ).map (fun p =>
        (p.1, p.2 (.val .uint) .here, p.2 .old (.there .here))) =
        some (σ.globG, TEnv.get .here σ.env, saved) := by
  obtain ⟨name, symbol, saved, hn, hs, hv, hname, hsymbol⟩ := snapshot_exact layout σ h
  exact ⟨name, symbol, saved, hn, hs, hname, hsymbol, ghostUpdate_capture layout σ saved hv⟩

-- The original guard admits these aliased inputs; no new premise is supplied.
example := snapshot_exact layout aliased (by intro _ _; trivial)
example := snapshot_exact layout emptyName (by intro _ _; trivial)

-- Metadata controls only; this synthetic record is not a source/capture receipt.
private def inputMetadata : Solidity.Frontend.SolcFun := {
  name := "constructor", sourceSignature := "constructor(string,string,uint8)",
  line := 0, tag := .skip, params := [("_name", "string memory"),
    ("_symbol", "string memory"), ("_decimals", "uint8")], body := .ok [],
  paramRanges := [("_decimals", 0, 255)],
  elemRanges := [("_name", 0, 255, none), ("_symbol", 0, 255, none)] }

example : checkInputMetadata inputMetadata inputContext = .ok () := rfl
example : (checkInputMetadata inputMetadata []).isOk = false := rfl
example : (checkInputMetadata { inputMetadata with paramRanges := [] }
    inputContext).isOk = false := rfl
example : (checkInputMetadata { inputMetadata with elemRanges := [] }
    inputContext).isOk = false := rfl
example : (checkInputMetadata { inputMetadata with payable := true }
    inputContext).isOk = false := rfl

-- The closed recipe retains one execution, both reference binders, the original
-- refInputs guard and the exact existing call precondition with its self bound.
example : checkedFormula layout pushesLocal inputMetadata inputContext = .ok
    (.bind .diamond (Var.ofName "_name") (.mem BytesRef)
      (.bind .diamond (Var.ofName "_symbol") (.mem BytesRef)
        (.all (Var.ofName "_decimals") .uint
          (.imp (Fml.refInputs C Inputs)
            (.imp (Solidity.Frontend.Problem.callPre C inputContext false
              [(Var.ofName "_decimals", 0, 255)] false
              [(Var.ofName "_name", 0, 255, none),
                (Var.ofName "_symbol", 0, 255, none)] true)
              (execution layout pushesLocal)))))) := rfl

-- Reconstruction controls use an empty synthetic constructor, not the selected
-- ERC20 source and not an admitted benchmark member.
private def constructorControl : Contract := { C with ctor := some {
  params := [("_name", .ref BytesRef), ("_symbol", .ref BytesRef), ("_decimals", .prim .uint)],
  paramLocs := [("_name", .memory), ("_symbol", .memory)],
  widths := [("_decimals", 8)], body := [] } }

example : (checkedLayout C).isOk = true := rfl
example : (checkedLayout { C with vars := [] }).isOk = false := rfl
example : (reconstructFormula C inputMetadata).isOk = false := rfl
-- Runtime elaborator control only; it creates no constructor correctness theorem.
#guard (reconstructFormula constructorControl inputMetadata).isOk
example : (reconstructFormula { constructorControl with
    ctor := constructorControl.ctor.map fun d => { d with payable := true } }
    inputMetadata).isOk = false := rfl
example : (reconstructFormula { constructorControl with
    ctor := constructorControl.ctor.map fun d => { d with paramLocs := [] } }
    inputMetadata).isOk = false := rfl

-- The approved-suite constructor shape, as the importer reads the selected
-- ERC20 constructor (roots, widths, parameters and its three assignments); a
-- mirror of its shape, not a port of the frozen source.
private def erc20Shape : Contract := {
  vars := [("totalSupply", .prim .uint), ("balanceOf", .ref (.mapping .uint (.prim .uint))),
    ("allowance", .ref (.mapping .uint (.ref (.mapping .uint (.prim .uint))))),
    ("name", .ref BytesRef), ("symbol", .ref BytesRef), ("decimals", .prim .uint)],
  widths := [("balanceOf{}#address", 20), ("allowance{}#address", 20),
    ("allowance[]{}#address", 20), ("name[]", 8), ("name[]#bytes", 1), ("name#string", 1),
    ("symbol[]", 8), ("symbol[]#bytes", 1), ("symbol#string", 1), ("decimals", 8)] }

private def erc20Ctor (elementWidth : Nat) : Contract := { erc20Shape with ctor := some {
  params := [("_name", .ref BytesRef), ("_symbol", .ref BytesRef), ("_decimals", .prim .uint)],
  paramLocs := [("_name", .memory), ("_symbol", .memory)],
  widths := [("_name[]", elementWidth), ("_name[]#bytes", 1), ("_name#string", 1),
    ("_symbol[]", 8), ("_symbol[]#bytes", 1), ("_symbol#string", 1), ("_decimals", 8)],
  body := [.assign (.name "name") (.name "_name"), .assign (.name "symbol") (.name "_symbol"),
    .assign (.name "decimals") (.name "_decimals")] } }

-- The ordinary statement route refuses the narrow string arguments whole
-- (U01-CTOR-SHAPE); the additive V2 route checks them against the constructor's
-- own parameter shapes and reconstructs the unchanged call.
#guard !(reconstructFormula (erc20Ctor 8) inputMetadata).isOk
#guard (reconstructFormulaV2 (erc20Ctor 8) inputMetadata).isOk
#guard (reconstructFormulaV2 constructorControl inputMetadata).isOk
-- Refused control: a byte element of another width still fails the existing
-- downstream shape checks of the constructor body (`name = _name`).
#guard !(reconstructFormulaV2 (erc20Ctor 16) inputMetadata).isOk
#guard !(reconstructFormulaV2 { erc20Ctor 8 with
  ctor := (erc20Ctor 8).ctor.map fun d => { d with payable := true } } inputMetadata).isOk
#guard !(reconstructFormulaV2 C inputMetadata).isOk

-- The kernel accepts the V2 formula for the approved shape, quoted as the
-- declaration command quotes it.
private def erc20Ctor8 : Contract := erc20Ctor 8
open Lean in
run_cmd do
  let C ← Elab.Command.liftTermElabM <| Solidity.Frontend.importedContract ``erc20Ctor8
  let .ok φ := reconstructFormulaV2 C inputMetadata | throwError "refused"
  Elab.Command.liftCoreM <| addDecl <| .defnDecl <| mkDefinitionValEx `U01ShapeControl.u01 []
    (mkApp2 (mkConst ``Fml) (mkConst ``erc20Ctor8) (ctxE []))
    (Fml.quote (mkConst ``erc20Ctor8) φ) .abbrev .safe []

-- The declaration path on the synthetic control: the reconstructed formula,
-- quoted as `declareAdditionalConstructorInitializationV1` quotes it, is accepted
-- by the kernel. A control of the quotation only, not an admitted member.
open Lean in
run_cmd do
  let C ← Elab.Command.liftTermElabM <| Solidity.Frontend.importedContract ``constructorControl
  let .ok φ := reconstructFormula C inputMetadata | throwError "refused"
  Elab.Command.liftCoreM <| addDecl <| .defnDecl <| mkDefinitionValEx `U01QuoteControl.u01 []
    (mkApp2 (mkConst ``Fml) (mkConst ``constructorControl) (ctxE []))
    (Fml.quote (mkConst ``constructorControl) φ) .abbrev .safe []

-- Refused declaration controls. An ordinary import with its own explicit
-- constructor is captured but is not the frozen ERC20 source: nothing is declared.
/-- error: U01 constructor frozen source identity mismatch -/
#guard_msgs in
solc_import_additional_constructor_v1 "../../../tests/solc/Counter.ast.json"
  hash 0x2d54a4ea32c96108 as U01CounterControl.Counter source 0 declaring U01CounterControl.u01
run_cmd do
  if (← Lean.getEnv).contains `U01CounterControl.u01 then throwError "declared"
-- An import without the requested capture is refused before any identity check.
solc_import "../../../tests/solc/Counter.ast.json" hash 0x2d54a4ea32c96108 as U01PlainControl.Counter
/-- error: U01 constructor requires the actual normalization capture of U01PlainControl.Counter -/
#guard_msgs in
run_cmd declareAdditionalConstructorInitializationV1 `U01PlainControl.Counter 0 `U01PlainControl.u01
-- A declaration inside the import namespace is refused before anything else.
/-- error: U01 constructor declaration must not be under the import namespace U01PlainControl.Counter -/
#guard_msgs in
run_cmd do
  let N := `U01PlainControl.Counter
  declareAdditionalConstructorInitializationV1 N 0 (N ++ `constructor)

end Solidity.Examples.Frontend.AdditionalConstructorInitializationV1
