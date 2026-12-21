import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2
import Solidity.Lowering.G16.Arithmetic
import Solidity.Lowering.G16.UnsignedQuotRem
import Solidity.Lowering.V07.P12ContextExtension
import Solidity.Lowering.V07.SignedNegation

namespace Solidity.Examples.Lowering.Sim.UncheckedV2
open Solidity.Correctness.Lowering.Sim
open Solidity.Goals.Shrink.Lowering

example : diagramV3.Assoc Coverage.uncheckedBody Coverage.uncheckedEmitted
    Solidity.Lowering.V07.ContextMap.empty := UncheckedV2.unchecked_associated

example (b : Body) (u : Emitted) (m : Solidity.Lowering.V07.ContextMap b.ctx u.Γ)
    (h : AssociationV2.AssocV2 b u m) : diagramV3.Assoc b u m :=
  UncheckedV2.of_assocV2 h

example [FreshNames] : diagramV3.FrameTotal := UncheckedV2.frame_matching

#print axioms UncheckedV2.unchecked_production
#print axioms UncheckedV2.unchecked_associated
#print axioms UncheckedV2.initial_matching
#print axioms UncheckedV2.frame_matching
#print axioms UncheckedV2.empty_normalization
#print axioms UncheckedV2.unchecked_block_action
#print axioms UncheckedV2.unchecked_suffix_action
#print axioms UncheckedV2.unchecked_completed_iff
#print axioms UncheckedV2.unchecked_all_timeout_iff
#print axioms UncheckedV2.runsV3_iff_simulates
#print axioms UncheckedV2.folded_rational_value
#check @UncheckedV2.arithmetic_simulates
#print axioms UncheckedV2.arithmetic_simulates
#print axioms UncheckedV2.unsigned_quotrem_simulates
#print axioms UncheckedV2.unsigned_effect_quotrem_simulates
#print axioms UncheckedV2.converted_unsigned_effect_quotrem_simulates

-- A payload-preserving division panic is not an unqualified revert.
example : Solidity.THalt.ofData (Solidity.Source.panicData .divZero) ≠ .revert := by decide

end Solidity.Examples.Lowering.Sim.UncheckedV2

private def producerTag {C : Solidity.Contract} {Γ Δ : Solidity.Ctx} : Solidity.Stmt C Γ Δ → String
  | .assignLocal _ (.binop op _ _ _ _) => if op == .add then "checked add" else if op == .addW then "wrapping addW" else "other binop"
  | _ => "other statement"

-- Executable producer regression, not a kernel proof of Production.
private def producerEntry (explicitBlock : Bool) : String := Id.run do
  letI : Solidity.FreshNames := Solidity.Goals.Shrink.Lowering.productionNames
  let C : Solidity.Contract := { vars := [] }
  let body : List Solidity.RawStmt := [.assign (.name "z") (.binop .add (.name "a") (.name "b"))]
  let raw := if explicitBlock then [.unchecked body] else body
  let locals : Solidity.ECtx := [("z", .val .uint), ("a", .val .uint), ("b", .val .uint)]
  match (((Solidity.elabStmtsP C raw).run { funs := [], unchecked := !explicitBlock }).run (locals, 0)).run {} with
  | .error e => return e
  | .ok ((p, _), _) => return String.intercalate "," (p.map fun s => producerTag s.s)

/-- info: ("checked add", "wrapping addW") -/
#guard_msgs in
#eval (producerEntry false, producerEntry true)

example : Solidity.Correctness.Lowering.Total.Decode.binop .addW = none := rfl

namespace Solidity.Examples.Lowering.Sim.UncheckedV2.Nonempty
open Solidity.Correctness.Lowering
open Solidity.Correctness.Lowering.Sim
open Solidity.Goals.Shrink.Lowering

private def C : Source.Ctx :=
  { env := (Source.Syn.unit (.cons
      (.contract false Total.Decode.contractName .none .nil .nil) .nil)).env,
    scope := some Total.Decode.contractName, locals := [] }
private def L : List (String × Source.STy) := [("x", .int .u256)]
private def raw : List RawStmt :=
  [.assign (.name "x") (.binop .add (.name "x") (.name "x"))]
private def rewritten : List RawStmt :=
  [.assign (.name "x") (.binop .addW (.name "x") (.name "x"))]
private def synItems : Source.Syn (.list (.item .body)) :=
  .cons (.uncheckedItem (.block (.cons (.stmtItem (.simpleStmt
    (.exprStmt (.assign .assign (.ident "x")
      (.addSub .add (.ident "x") (.ident "x")))))) .nil))) .nil

private def derivation : Source.ItemsD C L synItems L := by
  have x : Source.Typed (C.at L) (.ident "x") (.int .u256) := .loc rfl rfl
  exact .unchecked (.stmt (.expr
    (.assign (.loc rfl rfl) (.arith rfl x x rfl rfl rfl) rfl rfl) rfl) .nil) .nil

private def source : Total.SourceProgram :=
  ⟨C.env, [], false, .body, Source.tysOf L, Source.tysOf L, derivation.toR⟩
private def body : Body where
  E := C.env
  returns := []
  modifier := false
  control := .body
  ctx := Source.tysOf L
  input :=
    { raw := rewritten, resolved := .block derivation.toR,
      returnSlots := none, scope := { funs := [], unchecked := true },
      before := ⟨([("x", .val .uint)], 0), {}⟩ }
  site := .loop

-- Only association-relevant fields are supplied; the inherited metadata is
-- deliberately not a Production receipt.
private def emitted : Emitted where
  C := { vars := [] }
  Γ := [.val .uint]
  output := { Coverage.uncheckedEmitted.output with
    names := @ECtx.toNCtx productionNames [("x", .val .uint)] |>.names,
    program := ⟨_, .cons (.assignLocal .here
      (Solidity.Lowering.G16.Arithmetic.wrappingValue .u256 .add
        (.simple (.local .here)) (.simple (.local .here)))) .nil⟩ }

/-- Actual typed resolution retains exactly the conversions handled by the adapter. -/
theorem resolved_eq : body.input.resolved =
    UncheckedV2.convertedArithmeticBlock .u256 .add .here .here .here (.inl rfl) := rfl

/-- The nonempty spelling witness executes the same full action as the bare
wrapping block at the explicitly adjusted horizon. -/
theorem resolved_run (G : Source.Glob C.env) (F : Source.Fr) (n nps : Nat)
    (ph : Option (Source.Ph C.env)) (ls : Source.Locals C.env.layout body.ctx) :
    Source.execS G F (n + 10) nps ph body.input.resolved ls =
      Source.execS G F (n + 8) nps ph
        (UncheckedV2.arithmeticBlock (R := []) (M := false) .u256 .add .here .here .here) ls := by
  rw [resolved_eq]
  exact UncheckedV2.converted_block_identity G F n nps ph ls .u256 .add .here .here .here _

/-- `unchecked { x = x + x; }` has a nonempty spelling with actual rewrite provenance.
This association witness makes no claim that the frozen producer emits it. -/
theorem associated : UncheckedV2.AssocV3 body emitted
    (Solidity.Lowering.V07.ContextMap.empty.cons (.int .u256) (.val .uint)) := by
  refine Or.inr ⟨rfl, rfl, .cons _ _ .nil (liftable_int .u256), ?_, rfl, Or.inl ?_⟩
  · intro x T mem
    cases mem
  · refine ⟨raw, source, ?_, ?_, rfl⟩
    · simp only [raw, body, rewritten, uncheckStmts]
      rfl
    · refine ⟨rfl, C, L, synItems, L, derivation, rfl, rfl, ?_, rfl⟩
      exact .unchecked (.stmt (.simple (.assign (.name "x")
        (.binop rfl (.name "x") (.name "x") rfl))) .nil) .nil

#print axioms associated
#print axioms resolved_run
#print axioms UncheckedV2.converted_arithmetic_simulates
end Solidity.Examples.Lowering.Sim.UncheckedV2.Nonempty

namespace Solidity.Examples.Lowering.Sim.UncheckedV2.Negation
open Solidity.Correctness.Lowering.Sim
open Solidity.Lowering.V07

/-- `unchecked { x = -x; }` at int8 minimum completes with x still -128,
including the whole statement's locals and global state, for either caller frame. -/
example (G : Source.Glob MixedAssignmentControls.E)
    (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph MixedAssignmentControls.E)) :
    (Source.execS G F 8 nps ph
      (UncheckedV2.negationBlock (R := []) (M := false) (SignedWidthCasts.ty 8 (by decide))
        .here .here (.inl rfl)) SignedNegation.Controls.src.1).run
      (.nil, SignedNegation.Controls.src.2) =
      (.ok (.normal SignedNegation.Controls.src.1), (.nil, SignedNegation.Controls.src.2)) := by
  have wrap : (SignedWidthCasts.ty 8 (by decide)).wrap (-(-128)) = -128 := by decide
  have run := UncheckedV2.negation_source (R := []) (M := false) G F 0 nps ph
    SignedNegation.Controls.src 8 (by decide) .here .here (.inl rfl) (-128) (by decide) rfl
  simpa only [Source.intWrap, wrap] using run

#print axioms UncheckedV2.negation_source
#print axioms UncheckedV2.negation_simulates
end Solidity.Examples.Lowering.Sim.UncheckedV2.Negation

namespace Solidity.Examples.Lowering.Sim.UncheckedV2.Power
open Solidity.Correctness.Lowering.Sim
open Solidity.Lowering.V07 Solidity.Lowering.G16.Arithmetic Source.SemanticsExamples

private def t : Source.IntTy := SignedWidthCasts.ty 8 (by decide)

/-- Executable boundary checks of the whole assignment in both source pipelines;
these complement the universal kernel theorem, not producer admission. -/
private def check (pipeline : Roadmap.Pipeline) (x y expected : Int) : Bool :=
  let src : Source.EMState E0 [.int t, .int .u256] :=
    (.cons (Source.intWrap t x) (.cons (Source.intWrap .u256 y) .nil), s0)
  let tgt : State (default : Contract) [.val .int, .val .uint] :=
    ((State.init default).push (integerValue .u256 (Source.IntTy.u256.wrap y) (Source.IntTy.u256.wrap_mem y))).push
      (integerValue t (t.wrap x) (t.wrap_mem x))
  let statement := UncheckedV2.powerBlock (E := E0) (R := []) (M := false)
    t 256 (by decide) .here .here (.there .here) (.inl rfl)
  let program : Prog (default : Contract) [.val .int, .val .uint] [.val .int, .val .uint] :=
    .cons (.assignLocal .here (TypedPower.value t (.simple (.local .here))
      (.simple (.local (.there .here))))) .nil
  let sourceResult := match (Source.execS (G0 pipeline) F0 9 0 none statement src.1).run
      (.nil, src.2) with
    | (.ok (.normal ls), _) => (ls.get .here).key
    | _ => none
  let targetResult := match program.runF 0 tgt with
    | .ok out => some (TEnv.get .here out.st.env).val
    | _ => none
  sourceResult == some expected && targetResult == some expected

/-- info: true -/
#guard_msgs in
#eval IO.println (reprStr ([Roadmap.Pipeline.legacy, .viaIR].all fun p =>
  check p (-128) 2 0 && check p (-128) 1 (-128) && check p 0 0 1 &&
    check p 1 256 1))

#print axioms UncheckedV2.power_simulates
end Solidity.Examples.Lowering.Sim.UncheckedV2.Power

namespace Solidity.Examples.Lowering.Sim.UncheckedV2.SignedQuotRem
open Solidity.Correctness.Lowering.Sim
open Solidity.Lowering.V07 Solidity.Lowering.G16.Arithmetic Source.SemanticsExamples

private def t : Source.IntTy := SignedWidthCasts.ty 8 (by decide)

/-- Boundary executions of the complete guarded assignment, not producer admission. -/
private def check (pipeline : Roadmap.Pipeline) (rem : Bool) (x y : Int)
    (expected : Option Int) : Bool :=
  let src : Source.EMState E0 [.int t, .int t] :=
    (.cons (Source.intWrap t x) (.cons (Source.intWrap t y) .nil), s0)
  let tgt : State (default : Contract) [.val .int, .val .int] :=
    ((State.init default).push (integerValue t (t.wrap y) (t.wrap_mem y))).push
      (integerValue t (t.wrap x) (t.wrap_mem x))
  let statement := UncheckedV2.quotientBlock (E := E0) (R := []) (M := false)
    t rem .here .here (.there .here) (.inl rfl)
  let operand := Solidity.Lowering.G16.Arithmetic.SignedQuotRem.operand
    (C := default) (Γ := [.val .int, .val .int]) 8 (by decide) rem false .here (.there .here)
  let program := operand.code.join (.cons (.assignLocal .here
    (Solidity.Lowering.G16.Arithmetic.SignedQuotRem.value 8 (by decide) rem
      (.simple (.local .here)) (.simple (.local (.there .here))))) .nil)
  let sourceResult := match (Source.execS (G0 pipeline) F0 10 0 none statement src.1).run
      (.nil, src.2) with
    | (.ok (.normal ls), _) => expected == (ls.get .here).key
    | (.error (.revert data), _) => expected.isNone && data == Source.panicData .divZero
    | _ => false
  let targetResult := match program.runF 0 tgt with
    | .ok out => expected == some (TEnv.get .here out.st.env).val
    | .error halt => expected.isNone && halt == THalt.ofData (Source.panicData .divZero)
  sourceResult && targetResult

/-- info: true -/
#guard_msgs in
#eval IO.println (reprStr ([Roadmap.Pipeline.legacy, .viaIR].all fun p =>
  check p false (-128) (-1) (some (-128)) && check p true (-128) (-1) (some 0) &&
  check p false (-128) 0 none && check p true (-128) 0 none &&
  check p false (-7) 3 (some (-2)) && check p true (-7) 3 (some (-1))))

#print axioms UncheckedV2.signed_quotrem_simulates
end Solidity.Examples.Lowering.Sim.UncheckedV2.SignedQuotRem

namespace Solidity.Examples.Lowering.Sim.UncheckedV2.Effects
open Solidity.Correctness.Lowering.Sim
open Solidity.Lowering.V07 Solidity.Lowering.G16.Arithmetic Source.SemanticsExamples

private def t : Source.IntTy := UnsignedNarrowing.ty 8 (by decide)

/-- Explicit pipeline results check both caller writes, destination aliasing and a sentinel local. -/
private def check (pipeline : Roadmap.Pipeline) (op : RingOp) (alias : Bool) (expected : Int) : Bool :=
  let v (n : Int) := integerValue t (t.wrap n) (t.wrap_mem n)
  let src : Source.EMState E0 [.int t, .int t, .int t, .int t] :=
    (.cons (Source.intWrap t 77) (.cons (Source.intWrap t 2)
      (.cons (Source.intWrap t 255) (.cons (Source.intWrap t 99) .nil))), s0)
  let tgt : State (default : Contract) [.val .uint, .val .uint, .val .uint, .val .uint] :=
    ((((State.init default).push (v 99)).push (v 255)).push (v 2)).push (v 77)
  let statement := UncheckedV2.effectArithmeticBlock (E := E0) (R := []) (M := false)
    t op (if alias then .there .here else .here) (.there .here) (.there (.there .here))
  let operand := CheckedAssignment.operand t op false pipeline
    (C := default) (Γ := [.val .uint, .val .uint, .val .uint, .val .uint])
    (.there .here) (.there (.there .here))
  let out : Idx [.val .uint, .val .uint, .val .uint, .val .uint] (.val .uint) :=
    if alias then .there .here else .here
  let program := Prog.cons (.block (operand.code.join (.cons
    (.assignLocal (.there (.there out))
      (wrappingValue t op (.simple (.local .here)) (.simple (.local (.there .here))))) .nil))) .nil
  let want := [some (if alias then 77 else expected), some (if alias then expected else 255), some 255, some 99]
  let sourceResult := match (Source.execS (G0 pipeline) F0 9 0 none statement src.1).run (.nil, src.2) with
    | (.ok (.normal ls), _) => [ (ls.get .here).key, (ls.get (.there .here)).key,
        (ls.get (.there (.there .here))).key, (ls.get (.there (.there (.there .here)))).key ] == want
    | _ => false
  let targetResult := match program.runF 0 tgt with
    | .ok q => [ some (TEnv.get .here q.st.env).val, some (TEnv.get (.there .here) q.st.env).val,
        some (TEnv.get (.there (.there .here)) q.st.env).val,
        some (TEnv.get (.there (.there (.there .here))) q.st.env).val ] == want
    | _ => false
  sourceResult && targetResult

/-- info: true -/
#guard_msgs in
#eval IO.println (reprStr ([false, true].all fun alias =>
  check .legacy .add alias 1 && check .viaIR .add alias 254 &&
  check .legacy .sub alias 253 && check .viaIR .sub alias 0 &&
  check .legacy .mul alias 254 && check .viaIR .mul alias 1))

#print axioms UncheckedV2.effect_arithmetic_simulates
end Solidity.Examples.Lowering.Sim.UncheckedV2.Effects


namespace Solidity.Examples.Lowering.Sim.UncheckedV2.TypedEffects
open Solidity.Correctness.Lowering
open Solidity.Correctness.Lowering.Sim

private def C : Source.Ctx :=
  { env := (Source.Syn.unit (.cons
      (.contract false Total.Decode.contractName .none .nil .nil) .nil)).env,
    scope := some Total.Decode.contractName, locals := [] }
private def L : List (String × Source.STy) :=
  [("z", .int .u256), ("i", .int .u256), ("a", .int .u256)]
private def items : Source.Syn (.list (.item .body)) :=
  .cons (.uncheckedItem (.block (.cons (.stmtItem (.simpleStmt
    (.exprStmt (.assign .assign (.ident "z") (.addSub .add
      (.assign .assign (.ident "i") (.ident "a")) (.ident "i")))))) .nil))) .nil

private def derivation : Source.ItemsD C L items L := by
  have a : Source.Typed (C.at L) (.ident "a") (.int .u256) := .loc (i := 2) rfl rfl
  have i : Source.Typed (C.at L) (.ident "i") (.int .u256) := .loc (i := 1) rfl rfl
  have write : Source.Typed (C.at L) (.assign .assign (.ident "i") (.ident "a"))
      (.int .u256) := .assign (.loc (i := 1) rfl rfl) a rfl rfl
  exact .unchecked (.stmt (.expr (.assign (.loc (i := 0) rfl rfl)
    (.arith rfl write i rfl rfl rfl) rfl rfl) rfl) .nil) .nil

/-- Actual typing retains the four conversions of the effectful adapter. -/
theorem resolved_eq : Source.RStmt.block derivation.toR =
    UncheckedV2.convertedEffectArithmeticBlock .u256 .add .here (.there .here)
      (.there (.there .here)) (.inl rfl) := rfl

/-- Full action equality preserves the pipeline-dependent write/read order.
This fixture supplies typing provenance, not a production or coverage receipt. -/
theorem resolved_run (G : Source.Glob C.env) (F : Source.Fr) (n nps : Nat)
    (ph : Option (Source.Ph C.env)) (ls : Source.Locals C.env.layout (Source.tysOf L)) :
    Source.execS G F (n + 12) nps ph (.block derivation.toR) ls =
      Source.execS G F (n + 9) nps ph
        (UncheckedV2.effectArithmeticBlock (R := []) (M := false) .u256 .add
          .here (.there .here) (.there (.there .here))) ls := by
  rw [resolved_eq]
  exact UncheckedV2.converted_effect_block_identity G F n nps ph ls .u256 .add _ _ _ _

#print axioms resolved_run
#print axioms UncheckedV2.converted_effect_arithmetic_simulates
private def powerItems : Source.Syn (.list (.item .body)) :=
  .cons (.uncheckedItem (.block (.cons (.stmtItem (.simpleStmt
    (.exprStmt (.assign .assign (.ident "z") (.exp (.ident "i") (.ident "a")))))) .nil))) .nil

private def powerDerivation : Source.ItemsD C L powerItems L := by
  have i : Source.Typed (C.at L) (.ident "i") (.int .u256) := .loc (i := 1) rfl rfl
  have a : Source.Typed (C.at L) (.ident "a") (.int .u256) := .loc (i := 2) rfl rfl
  exact .unchecked (.stmt (.expr (.assign (.loc (i := 0) rfl rfl)
    (.exp rfl i a rfl rfl rfl) rfl rfl) rfl) .nil) .nil

/-- Actual exponentiation typing supplies both the base and outer conversions. -/
theorem power_resolved_eq : Source.RStmt.block powerDerivation.toR =
    UncheckedV2.convertedPowerBlock .u256 256 (by decide) .here (.there .here)
      (.there (.there .here)) (.inl rfl) := rfl

/-- Typed power executes the existing all-width power case at its adjusted horizon. -/
theorem power_resolved_run (G : Source.Glob C.env) (F : Source.Fr) (n nps : Nat)
    (ph : Option (Source.Ph C.env)) (ls : Source.Locals C.env.layout (Source.tysOf L)) :
    Source.execS G F (n + 10) nps ph (.block powerDerivation.toR) ls =
      Source.execS G F (n + 9) nps ph
        (UncheckedV2.powerBlock (R := []) (M := false) .u256 256 (by decide)
          .here (.there .here) (.there (.there .here)) (.inl rfl)) ls := by
  rw [power_resolved_eq]
  exact UncheckedV2.converted_power_block_identity G F n nps ph ls .u256 256 (by decide) _ _ _ _

#print axioms power_resolved_run
#print axioms UncheckedV2.converted_power_simulates
end Solidity.Examples.Lowering.Sim.UncheckedV2.TypedEffects


namespace Solidity.Examples.Lowering.Sim.UncheckedV2.SignedEffects
open Solidity.Correctness.Lowering.Sim
open Solidity.Lowering.V07 Solidity.Lowering.G16.Arithmetic Source.SemanticsExamples

private def t : Source.IntTy := SignedWidthCasts.ty 8 (by decide)

/-- Check the pipeline-selected zero guard, signed wrapping, both writes and a sentinel. -/
private def check (pipeline : Roadmap.Pipeline) (rem alias : Bool)
    (x y : Int) (expected : Option Int) : Bool :=
  let v (n : Int) := integerValue t (t.wrap n) (t.wrap_mem n)
  let src : Source.EMState E0 [.int t, .int t, .int t, .int t] :=
    (.cons (Source.intWrap t 77) (.cons (Source.intWrap t y)
      (.cons (Source.intWrap t x) (.cons (Source.intWrap t 99) .nil))), s0)
  let tgt : State (default : Contract) [.val .int, .val .int, .val .int, .val .int] :=
    ((((State.init default).push (v 99)).push (v x)).push (v y)).push (v 77)
  let dest : Source.Idx [.int t, .int t, .int t, .int t] (.int t) :=
    if alias then .there .here else .here
  let out : Idx [.val .int, .val .int, .val .int, .val .int] (.val .int) :=
    if alias then .there .here else .here
  let statement := UncheckedV2.effectQuotientBlock (E := E0) (R := []) (M := false)
    t rem dest (.there .here) (.there (.there .here))
  let operand := SignedQuotRem.assignmentOperand 8 (by decide) rem false pipeline
    (C := default) (Γ := [.val .int, .val .int, .val .int, .val .int])
    (.there .here) (.there (.there .here))
  let program := Prog.cons (.block (operand.code.join (.cons
    (.assignLocal (.there (.there out)) (SignedQuotRem.value 8 (by decide) rem
      (.simple (.local .here)) (.simple (.local (.there .here))))) .nil))) .nil
  let want := [if alias then some 77 else expected, if alias then expected else some x, some x, some 99]
  let sourceResult := match (Source.execS (G0 pipeline) F0 9 0 none statement src.1).run (.nil, src.2) with
    | (.ok (.normal ls), _) => expected.isSome &&
        [ (ls.get .here).key, (ls.get (.there .here)).key,
          (ls.get (.there (.there .here))).key, (ls.get (.there (.there (.there .here)))).key ] == want
    | (.error (.revert data), _) => expected.isNone && data == Source.panicData .divZero
    | _ => false
  let targetResult := match program.runF 0 tgt with
    | .ok q => expected.isSome &&
        [ some (TEnv.get .here q.st.env).val, some (TEnv.get (.there .here) q.st.env).val,
          some (TEnv.get (.there (.there .here)) q.st.env).val,
          some (TEnv.get (.there (.there (.there .here))) q.st.env).val ] == want
    | .error halt => expected.isNone && halt == THalt.ofData (Source.panicData .divZero)
  sourceResult && targetResult

/-- info: true -/
#guard_msgs in
#eval IO.println (reprStr ([false, true].all fun alias =>
  check .legacy false alias 0 2 (some 0) && check .viaIR false alias 0 2 none &&
  check .legacy false alias 2 0 none && check .viaIR false alias 2 0 (some 1) &&
  check .legacy true alias 0 2 (some 0) && check .viaIR true alias 0 2 none &&
  check .legacy true alias 2 0 none && check .viaIR true alias 2 0 (some 0) &&
  check .legacy false alias (-128) (-1) (some (-128)) &&
  check .legacy true alias (-128) (-1) (some 0) &&
  check .legacy false alias (-7) 3 (some (-2)) && check .legacy true alias (-7) 3 (some (-1)) &&
  check .viaIR false alias (-128) (-1) (some 1) && check .viaIR true alias (-128) (-1) (some 0)))

#print axioms UncheckedV2.signed_effect_quotrem_simulates
end Solidity.Examples.Lowering.Sim.UncheckedV2.SignedEffects


namespace Solidity.Examples.Lowering.Sim.UncheckedV2.TypedSignedEffects
open Solidity.Correctness.Lowering
open Solidity.Correctness.Lowering.Sim
open Solidity.Lowering.V07

private def C : Source.Ctx :=
  { env := (Source.Syn.unit (.cons
      (.contract false Total.Decode.contractName .none .nil .nil) .nil)).env,
    scope := some Total.Decode.contractName, locals := [] }
private def t : Source.IntTy := SignedWidthCasts.ty 256 (by decide)
private def L : List (String × Source.STy) := [("z", .int t), ("i", .int t), ("a", .int t)]
private def items (rem : Bool) : Source.Syn (.list (.item .body)) :=
  .cons (.uncheckedItem (.block (.cons (.stmtItem (.simpleStmt
    (.exprStmt (.assign .assign (.ident "z") (.mulDivMod (if rem then .mod else .div)
      (.assign .assign (.ident "i") (.ident "a")) (.ident "i")))))) .nil))) .nil

private def derivation (rem : Bool) : Source.ItemsD C L (items rem) L := by
  have a : Source.Typed (C.at L) (.ident "a") (.int t) := .loc (i := 2) rfl rfl
  have i : Source.Typed (C.at L) (.ident "i") (.int t) := .loc (i := 1) rfl rfl
  have write : Source.Typed (C.at L) (.assign .assign (.ident "i") (.ident "a"))
      (.int t) := .assign (.loc (i := 1) rfl rfl) a rfl rfl
  cases rem <;> exact .unchecked (.stmt (.expr (.assign (.loc (i := 0) rfl rfl)
    (.arith rfl write i rfl rfl rfl) rfl rfl) rfl) .nil) .nil

/-- Actual division and remainder typing retain four identity conversions.
Integer locals may hold zero; the typing witness adds no nonzero premise. -/
theorem resolved_eq (rem : Bool) : Source.RStmt.block (derivation rem).toR =
    UncheckedV2.convertedEffectQuotientBlock t rem .here (.there .here)
      (.there (.there .here)) (.inl rfl) := by cases rem <;> rfl

/-- Typed quotient/remainder actions retain both pipeline orders and runtime panics.
This establishes typing provenance, not actual producer selection or coverage. -/
theorem resolved_run (rem : Bool) (G : Source.Glob C.env) (F : Source.Fr) (n nps : Nat)
    (ph : Option (Source.Ph C.env)) (ls : Source.Locals C.env.layout (Source.tysOf L)) :
    Source.execS G F (n + 12) nps ph (.block (derivation rem).toR) ls =
      Source.execS G F (n + 9) nps ph
        (UncheckedV2.effectQuotientBlock (R := []) (M := false) t rem
          .here (.there .here) (.there (.there .here))) ls := by
  rw [resolved_eq]
  exact UncheckedV2.converted_effect_quotient_block_identity G F n nps ph ls t rem _ _ _ _

#print axioms resolved_run
#print axioms UncheckedV2.converted_signed_effect_quotrem_simulates
end Solidity.Examples.Lowering.Sim.UncheckedV2.TypedSignedEffects

namespace Solidity.Examples.Lowering.Sim.UncheckedV2.UnsignedEffects
open Solidity.Correctness.Lowering.Sim
open Solidity.Lowering.V07 Source.SemanticsExamples

/-- Zero is tested before the write in legacy order and after it in viaIR order.
Both zero placements are checked; the destination aliases the written operand. -/
private def check (pipeline : Roadmap.Pipeline) (rem assignedZero : Bool) : Bool :=
  let t := UnsignedNarrowing.ty 8 (by decide)
  let x : Int := if assignedZero then 0 else 7
  let y : Int := if assignedZero then 7 else 0
  let panic := (pipeline == .legacy) != assignedZero
  let src : Source.EMState E0 [.int t, .int t] :=
    (.cons (Source.intWrap t y) (.cons (Source.intWrap t x) .nil), s0)
  let tgt : State (default : Contract) [.val .uint, .val .uint] :=
    ((State.init default).push (integerValue t (t.wrap x) (t.wrap_mem x))).push
      (integerValue t (t.wrap y) (t.wrap_mem y))
  let statement := UncheckedV2.convertedEffectQuotientBlock (E := E0) (R := []) (M := false)
    t rem .here .here (.there .here) (.inl rfl)
  let operand := UnsignedQuotRemPass.effectsOperand (C := default)
    (Γ := [.val .uint, .val .uint]) pipeline rem .here (.there .here)
  let program := Prog.cons (Solidity.Lowering.G17.storePrimitiveOperand .here operand) .nil
  let expected : Int := if rem || assignedZero then 0 else 1
  let sourceOk := match (Source.execS (G0 pipeline) F0 12 0 none statement src.1).run (.nil, src.2) with
    | (.ok (.normal ls), _) => !panic &&
        (ls.get .here).key == some expected && (ls.get (.there .here)).key == some x
    | (.error (.revert data), _) => panic && data == Source.panicData .divZero
    | _ => false
  let targetOk := match program.runF 0 tgt with
    | .ok q => !panic && (TEnv.get .here q.st.env).val == expected &&
        (TEnv.get (.there .here) q.st.env).val == x
    | .error halt => panic && halt == THalt.ofData (Source.panicData .divZero)
  sourceOk && targetOk

/-- info: true -/
#guard_msgs in
#eval IO.println (reprStr ([Roadmap.Pipeline.legacy, .viaIR].all fun p =>
  [false, true].all fun assignedZero => check p false assignedZero && check p true assignedZero))
end Solidity.Examples.Lowering.Sim.UncheckedV2.UnsignedEffects

namespace Solidity.Examples.Lowering.Sim.UncheckedV2.Scope
open Solidity.Correctness.Lowering.Sim
open Solidity.Lowering.V07 Source.SemanticsExamples

private def t : Source.IntTy := UnsignedNarrowing.ty 8 (by decide)
private abbrev Γ : Source.RCtx := [.int t, .int t]
private def locals : Source.Locals E0.layout Γ :=
  .cons (Source.intWrap t 255) (.cons (Source.intWrap t 1) .nil)
private def assign {k : Source.SCtx} (op : Source.BinOp) : Source.RStmt E0 [] false k Γ Γ :=
  .expr (.assign (.local .here) (.binary op (.local .here) (.local (.there .here))))

/-- The unchecked addition wraps to zero; the suffix subtracts in the caller's
checkedness mode, so it panics only when the outer frame is checked. -/
private def suffixMode (pipeline : Roadmap.Pipeline) (checked : Bool) : Bool :=
  let items : Source.RItems E0 [] false ⟨false, false⟩ Γ Γ :=
    .unchecked (.stmt (assign .add) .nil) (.stmt (assign .sub) .nil)
  match (Source.execItems (G0 pipeline) {F0 with checked := checked} 12 0 none items locals).run
      (.nil, s0) with
  | (.error (.revert data), _) => checked && data == Source.panicData .arithmetic
  | (.ok (.normal ls), _) => !checked && (ls.get .here).key == some 255 &&
      (ls.get (.there .here)).key == some 1
  | _ => false

/-- Return, break and continue bypass a suffix that would otherwise overflow. -/
private def abruptSuffix (pipeline : Roadmap.Pipeline) (exit : Nat) : Bool :=
  let jump : Source.RStmt E0 [] false ⟨true, true⟩ Γ Γ :=
    match exit with | 0 => .brk | 1 => .cont | _ => .ret rfl
  let items : Source.RItems E0 [] false ⟨true, false⟩ Γ Γ :=
    .unchecked (.stmt jump .nil) (.stmt (assign .add) .nil)
  let same (ls : Source.Locals E0.layout Γ) :=
    (ls.get .here).key == some 255 && (ls.get (.there .here)).key == some 1
  match (Source.execItems (G0 pipeline) {F0 with checked := true} 12 0 none items locals).run
      (.nil, s0) with
  | (.ok (.brk ls), _) => exit == 0 && same ls
  | (.ok (.cont ls), _) => exit == 1 && same ls
  | (.ok (.ret ls), _) => exit == 2 && same ls
  | _ => false

/-- info: true -/
#guard_msgs in
#eval IO.println (reprStr ([Roadmap.Pipeline.legacy, .viaIR].all fun p =>
  suffixMode p true && suffixMode p false && [0, 1, 2].all (abruptSuffix p)))
end Solidity.Examples.Lowering.Sim.UncheckedV2.Scope
