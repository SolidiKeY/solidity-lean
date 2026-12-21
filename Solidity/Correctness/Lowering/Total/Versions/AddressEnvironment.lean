import Solidity.Correctness.Lowering.Total.Decode.Casts
import Solidity.Correctness.Lowering.Total.Decode.Marked
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Base
import Solidity.Lowering.V07.AddressConversions

/-! Additive H3765 review draft. The numeric spelling retains an explicit address
node: `uint160(address(uint160(msg.value)))`. Its uint160 result widens at a
uint declaration. This is a model-address normalization, not literal Solidity
acceptance of `address(msg.value)`. Frozen decode successes take precedence.
Only msg.value address conversions are newly recognized by spelling; no
full-domain, pipeline simulation, V2, or finish-line
claim is made. The registry uses a language conversion name, not a reserved
internal name, and therefore does not claim Registry.WellFormed. -/
namespace Solidity.Correctness.Lowering.Total.Version.AddressEnvironment

open Source (Syn)
open Solidity.Lowering.V07

/-- The existing 160-bit Source integer type. -/
abbrev u160 := AddressConversions.ty

/-- Explicit narrowing, with the Source conversion syntax shared by Casts. -/
def narrow (e : Syn .expr) : Syn .expr :=
  Decode.Casts.conversion (.int false 160 (by decide)) (by decide) e

/-- The address origin remains an actual Source syntax node. -/
def address (e : Syn .expr) : Syn .expr :=
  Decode.Casts.conversion .address (by decide) (narrow e)

/-- Numeric projection of the address, suitable for the model's uint carrier. -/
def numeric (e : Syn .expr) : Syn .expr := narrow (address e)

/-- The only newly recognized environment-word conversion in this draft. -/
def spelling : CallSpellExt.CallSpelling where
  name := "address"
  spell
    | [.env .msgValue] => some (numeric (.member (.ident "msg") "value"))
    | _ => none

/-- Keep the source block around a top-level while body: the shared unbrace
helper otherwise removes the block needed for a sole declaration. This adapter does
not recursively repair nested loops; those remain an explicit coverage limit. -/
def scopedLoop : RawStmt → RawStmt
  | .whileLoop spec c body => .whileLoop spec c [.block body]
  | s => s

/-- Shared spelling and traversal over address-aware tables, with top-level
while body scope retained. The original request and frozen guard are unchanged. -/
def candidate (r : Request) : Option SourceProgram :=
  Decode.Calls.decode Decode.tablesA [spelling]
    { r with input := { r.input with raw := r.input.raw.map scopedLoop } }

/-- Preserve every already successful frozen decode, with no domain premise. -/
def decode (r : Request) : Option SourceProgram :=
  match Decode.decode r with
  | some s => some s
  | none => candidate r

/-- Exact compatibility, including the inferred Source program. -/
theorem preserves {r : Request} {s : SourceProgram} (h : Decode.decode r = some s) :
    decode r = some s := by simp only [decode, h]

/-- The additive branch is selected exactly when frozen decoding fails. -/
theorem fallback {r : Request} (h : Decode.decode r = none) : decode r = candidate r := by
  simp only [decode, h]

/-- The established recursive spelling relation pins the new Source syntax. -/
theorem association : CallSpellExt.ExprX Decode.tablesA [spelling]
    (.call "address" [.env .msgValue]) (numeric (.member (.ident "msg") "value")) :=
  .claimed rfl rfl

/-- No expression traversal is duplicated by the new version. -/
theorem expression : Decode.Calls.expr Decode.tablesA [spelling]
    (.call "address" [.env .msgValue]) =
      some (numeric (.member (.ident "msg") "value")) :=
  Decode.Calls.of_spelling association

/-- The exact model expression has its address-origin marker in every context. -/
theorem origin (C : Contract) (locals : ECtx) :
    markOf? C locals "#address" (.call "address" [.env .msgValue]) = some 20 := rfl

/-- The address origin survives scalarShape metadata; this is not a capture execution theorem. -/
theorem capture_origin (C : Contract) (locals : ECtx) :
    Semantics.lookupBy "#address"
      (Decode.SuccessfulExpr.Capture.scalarShape C locals (.call "address" [.env .msgValue])) = some 20 :=
  Decode.SuccessfulExpr.Capture.scalarShape_address C (origin C locals)

/-- Source permits each step of the explicit numeric address spelling. -/
def typed {Γ : Source.Ctx} {e : Syn .expr}
    (d : Source.Typed Γ e (.int Source.IntTy.u256)) :
    Source.Typed Γ (numeric e) (.int u160) :=
  .convElem (.convElem (.convElem d rfl rfl) rfl rfl) rfl rfl

/-- Narrowing uses the existing Source law, including a prior 256-bit wrap. -/
theorem modulo (x : Int) : u160.wrap (Source.IntTy.u256.wrap x) =
    x % ((2 ^ 160 : Nat) : Int) := by
  exact UnsignedNarrowing.word_then_narrow 160 (by decide) x

/-- The Source address obtained after narrowing, without any range assumption. -/
def addressValue (x : Int) : Roadmap.Address :=
  AddressConversions.addressOfInteger (u160.wrap x) (u160.wrap_mem x)

/-- The address's exact observation is the input modulo 2^160. -/
theorem address_value (x : Int) : ((addressValue x).val : Int) =
    x % ((2 ^ 160 : Nat) : Int) := by
  rw [addressValue, AddressConversions.addressOfInteger_observe]
  exact UnsignedNarrowing.wrap_eq 160 (by decide) x

/-- Exact Source value association for the retained address node. -/
theorem source_address {D : Source.Layout} (x : Int) :
    Source.convExplicitVal (.address false)
      (Source.intWrap u160 x : Source.Val D (.int u160)) =
        .ok (.address (addressValue x)) :=
  AddressConversions.source_from_uint (u160.wrap x) (u160.wrap_mem x)

/-- The numeric projection reads the very same address, not an unrelated value. -/
theorem source_numeric {D : Source.Layout} (x : Int) :
    Source.convExplicitVal (.int u160)
      (.address (addressValue x) : Source.Val D (.address false)) =
        .ok (.int (addressValue x).val (AddressConversions.address_range (addressValue x))) :=
  AddressConversions.source_to_uint (addressValue x)

/-- Resolved counterpart of the three explicit Source conversions. -/
def resolved {E : Source.Env} {Γ : Source.RCtx}
    (e : Source.RExpr E Γ (.int Source.IntTy.u256)) : Source.RExpr E Γ (.int u160) :=
  .convExplicit (.convExplicit (.convExplicit e (τ := .int u160) rfl)
    (τ := .address false) rfl) rfl

/-- The typed spelling resolves to precisely those three conversions. -/
theorem resolves {Γ : Source.Ctx} {e : Syn .expr}
    (d : Source.Typed Γ e (.int Source.IntTy.u256)) :
    (typed d).toR = resolved d.toR := rfl

/-- Value association composes through actual Source evaluation, preserving state. -/
theorem eval_resolved {E : Source.Env} {Γ : Source.RCtx}
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (s mid : Source.EMState E Γ) (e : Source.RExpr E Γ (.int Source.IntTy.u256))
    (x : Int) (hx : Source.IntTy.u256.lo ≤ x ∧ x ≤ Source.IntTy.u256.hi)
    (read : (Source.evalE G F fuel e).run s = (.ok (.val (.int x hx)), mid)) :
    (Source.evalE G F (fuel + 3) (resolved e)).run s =
      (.ok (.val (.int (addressValue x).val
        (AddressConversions.address_range (addressValue x)))), mid) := by
  apply AddressConversions.source_to_run G F (fuel + 2) s mid
  apply AddressConversions.source_from_run G F (fuel + 1) s mid
  rw [Source.evalE, Source.Hoare.run_bind, read]
  rfl

/-- msg.value is a bounded word by construction, with no added range premise. -/
theorem msg_range (F : Source.Fr) :
    Source.IntTy.u256.lo ≤ (F.value.val : Int) ∧
      (F.value.val : Int) ≤ Source.IntTy.u256.hi := by
  have h := F.value.isLt
  change 0 ≤ (F.value.val : Int) ∧ (F.value.val : Int) ≤ ((2^256-1 : Nat) : Int)
  omega

/-- The environment read itself evaluates, rather than being postulated. -/
theorem eval_msg {E : Source.Env} {Γ : Source.RCtx}
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (s : Source.EMState E Γ) :
    (Source.evalE G F (fuel + 1) (.magic .msg "value" rfl)).run s =
      (.ok (.val (.int F.value.val (msg_range F))), s) := by
  simp only [Source.evalE, Source.mkInt, dif_pos (msg_range F)]
  rfl

/-- Exact execution of the msg.value spelling, including the numeric address
projection and unchanged Source state. No model execution is assumed here. -/
theorem eval_msg_numeric {E : Source.Env} {Γ : Source.RCtx}
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (s : Source.EMState E Γ) :
    (Source.evalE G F (fuel + 4) (resolved (.magic .msg "value" rfl))).run s =
      (.ok (.val (.int (addressValue F.value.val).val
        (AddressConversions.address_range (addressValue F.value.val)))), s) :=
  eval_resolved G F (fuel + 1) s s _ _ (msg_range F) (eval_msg G F fuel s)

/-- Review interface: the decoded spelling evaluates to the observed address
modulo 2^160 and retains address-origin metadata. This is a Source expression
and metadata result, not a model execution or whole-loop simulation. -/
theorem msg_association {E : Source.Env} {Γ : Source.RCtx}
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (s : Source.EMState E Γ)
    (C : Contract) (locals : ECtx) :
    ∃ a : Roadmap.Address,
      (Source.evalE G F (fuel + 4) (resolved (.magic .msg "value" rfl))).run s =
        (.ok (.val (.int a.val (AddressConversions.address_range a))), s) ∧
      (a.val : Int) = (F.value.val : Int) % ((2 ^ 160 : Nat) : Int) ∧
      CallSpellExt.ExprX Decode.tablesA [spelling]
        (.call "address" [.env .msgValue]) (numeric (.member (.ident "msg") "value")) ∧
      Semantics.lookupBy "#address"
        (Decode.SuccessfulExpr.Capture.scalarShape C locals
          (.call "address" [.env .msgValue])) = some 20 :=
  ⟨addressValue F.value.val, eval_msg_numeric G F fuel s,
    address_value F.value.val, association, capture_origin C locals⟩

end Solidity.Correctness.Lowering.Total.Version.AddressEnvironment
