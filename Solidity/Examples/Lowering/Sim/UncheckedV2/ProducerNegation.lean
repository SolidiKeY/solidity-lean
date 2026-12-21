import Solidity.Syntax.Elab.Stmt
import Solidity.Syntax.Quote
import Solidity.Syntax.Elab.UncheckedEntryV2
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Elab.KnotStable.HoistArgumentTrace
import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2
import Solidity.Lowering.G16.Arithmetic
import Solidity.Lowering.G16.UnsignedQuotRem
import Solidity.Lowering.V07.P12ContextExtension
import Solidity.Lowering.V07.SignedNegation
import Solidity.Correctness.Lowering.Total.Decode.Casts
/-! Kernel controls for quoted actual unchecked signed-negation output.
The elaboration command executes the published producer and quotes its result;
these controls do not prove an ElaborationReceipt. In these fixtures, the
producer retains two cast locals, so its program is not the single assignment required by the local
negation simulation theorem. Production binding toward `Solidity.Goals.loweringBySimulationV3` remains a
separate obligation. The se01 regression below exhibits an accepted fresh-name
aliasing miswrite and proves that no caller-context embedding conceals it. -/
namespace Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerNegation
private def C : Contract := { vars := [] }
private def locals : ECtx := [("z", .val .int 8), ("a", .val .int 8)]
private def Γ : Ctx := [.val .int, .val .int]
private def fixtureLocals (n : Nat) : ECtx :=
  if n = 2 then [("z", .val .int 256), ("se01", .val .int 256)] else locals
private def fixtureRaw (n : Nat) :=
  Correctness.Lowering.Sim.UncheckedV2.ProducerNegation.raw
    (if n = 2 then "se01" else if n = 1 then "a" else "z")
    (if n = 2 then "se01" else "a")
private structure Captured where
  program : Blk C Γ
  lowerCounter : Nat
  counter : Nat
  lowerLocals : ECtx
  finalLocals : ECtx
  lowerMemo : CallMemo
  finalMemo : CallMemo

open Lean Elab Term in
elab "capture_unchecked_negation_control%" n:num : term => do
  let live := fixtureLocals n.getNat
  letI : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"
  let raw := fixtureRaw n.getNat
  let loweredResult := (((lowerLoops none raw).run { funs := [] }).run (live, 0)).run {}
  match loweredResult with
  | .error e => throwError "lowering refused: {e}"
  | .ok ((lowered, st), memo) => do
    if st.1 ≠ live then throwError "lowering changed named locals"
    if !memo.starts.isEmpty || !memo.bodies.isEmpty then throwError "lowering changed memo"
    let elabResult := (((elabStmtsP C lowered).run { funs := [] }).run st).run memo
    match elabResult with
    | .error e => throwError "elaboration refused: {e}"
    | .ok ((ss, after), finalMemo) => do
      if after.1 ≠ live then throwError "elaboration did not restore named locals"
      if !finalMemo.starts.isEmpty || !finalMemo.bodies.isEmpty then
        throwError "elaboration changed memo"
      match SProg.chain live.toNCtx.names Γ ss with
      | .error e => throwError "placement refused: {e}"
      | .ok p => do
        let (pe, ge, de) := Prog.quoteShared (mkConst ``C) p.2
        let family := mkLambda `Δ BinderInfo.default (mkConst ``Ctx)
          (mkAppN (mkConst ``Prog) #[mkConst ``C, ge, mkBVar 0])
        let block := mkAppN (mkConst ``Sigma.mk [0,0]) #[mkConst ``Ctx, family, de, pe]
        let emptyMemo ← elabTerm (← `(show CallMemo from {})) none
        return mkAppN (mkConst ``Captured.mk) #[block, toExpr st.2, toExpr after.2,
          mkApp (mkConst ``fixtureLocals) (toExpr n.getNat),
          mkApp (mkConst ``fixtureLocals) (toExpr n.getNat), emptyMemo, emptyMemo]
-- The producer execution above is external; only the quoted data below is kernel checked.
private def actual : Captured := capture_unchecked_negation_control% 0
private def aliased : Captured := capture_unchecked_negation_control% 1
private def collision : Captured := capture_unchecked_negation_control% 2
private theorem snapshots :
    actual.lowerCounter = 0 ∧ actual.counter = 2 ∧
    actual.lowerLocals = locals ∧ actual.finalLocals = locals ∧
    actual.lowerMemo = ({} : CallMemo) ∧ actual.finalMemo = ({} : CallMemo) ∧
    aliased.lowerCounter = 0 ∧ aliased.counter = 2 ∧
    aliased.lowerLocals = locals ∧ aliased.finalLocals = locals ∧
    aliased.lowerMemo = ({} : CallMemo) ∧ aliased.finalMemo = ({} : CallMemo) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem collision_snapshots :
    collision.lowerCounter = 0 ∧ collision.counter = 2 ∧
    collision.lowerLocals = fixtureLocals 2 ∧ collision.finalLocals = fixtureLocals 2 ∧
    collision.lowerMemo = ({} : CallMemo) ∧ collision.finalMemo = ({} : CallMemo) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
#print axioms collision_snapshots
#print axioms snapshots
private theorem actual_context : actual.program.1 = [.val .int, .val .uint, .val .int, .val .int] := rfl
private theorem not_local_theorem_context : actual.program.1 ≠ Γ := by decide
#print axioms actual_context
#print axioms not_local_theorem_context
private def Δ : Ctx := [.val .int, .val .uint, .val .int, .val .int]
private def ordinaryProgram : Prog C Γ Δ := actual.program.2
private def aliasProgram : Prog C Γ Δ := aliased.program.2
private def collisionProgram : Prog C Γ Δ := collision.program.2
theorem collision_accepted : Backend.AbiWorld.PublicCompilerTotal.ProgOk [] collisionProgram := by
  exact .cons (.declSome _ _ (.unop _ _ _ (.local _)))
    (.cons (.declSome _ _ (.unop _ _ _ (.binop _ _ _ (.lit _ _) (.local _))))
      (.cons (.assignLocal _ (.local _)) .nil))
#print axioms collision_accepted
/-- The quoted output has the capture adapter's shape, not an in-place
arithmetic assignment. This is kernel equality of the quoted syntax only. -/
theorem ordinary_capture_shape : ∃ unsignedName signedName first second,
    ordinaryProgram = Correctness.Lowering.Sim.UncheckedV2.ProducerNegation.captures
      unsignedName signedName .here first second := by
  exact ⟨_, _, _, _, rfl⟩
theorem alias_capture_shape : ∃ unsignedName signedName first second,
    aliasProgram = Correctness.Lowering.Sim.UncheckedV2.ProducerNegation.captures
      unsignedName signedName (.there .here) first second := by
  exact ⟨_, _, _, _, rfl⟩
#print axioms ordinary_capture_shape
#print axioms alias_capture_shape
private def start (x : Int) (hx : PrimTy.int.inRange x = true) : State C Γ :=
  ((State.init C).push (t := .val .int) ⟨x, hx⟩).push (t := .val .int) ⟨0, by decide⟩
/-- All target fields survive; both temporary values remain in the final context. -/
private def finish (target : State C Γ) (out : Idx Γ (.val .int))
    (u : PrimTy.uint.Denote) (v : PrimTy.int.Denote) : Out C target.H Δ :=
  ⟨((target.setLocal out v).push (t := .val .uint) u).push (t := .val .int) v,
    List.prefix_refl _⟩
theorem ordinary_state (fuel : Nat) :
    ordinaryProgram.runF fuel (start 7 (by decide)) =
      .ok (finish (start 7 (by decide)) .here ⟨7, by decide⟩ ⟨-7, by decide⟩) := by
  have result := Correctness.Lowering.Sim.UncheckedV2.ProducerNegation.captures_wrapped_run
    (.fresh "se" 0) (.fresh "se" 1) .here (start 7 (by decide)) 8 (by decide)
    (.simple (.local (.there .here))) 7 (by decide) rfl fuel
  have u : Source.IntTy.u256.wrap 7 = 7 := by decide +kernel
  have v : (Solidity.Lowering.V07.SignedWidthCasts.ty 8 (by decide)).wrap (-7) = -7 := by decide +kernel
  simpa only [u, v] using result
theorem minimum_state (fuel : Nat) :
    ordinaryProgram.runF fuel (start (-128) (by decide)) =
      .ok (finish (start (-128) (by decide)) .here
        ⟨115792089237316195423570985008687907853269984665640564039457584007913129639808, by decide⟩ ⟨-128, by decide⟩) := by
  change ordinaryProgram.run (start (-128) _) = _
  rfl
theorem alias_state (fuel : Nat) :
    aliasProgram.runF fuel (start 7 (by decide)) =
      .ok (finish (start 7 (by decide)) (.there .here) ⟨7, by decide⟩ ⟨-7, by decide⟩) := by
  change aliasProgram.run (start 7 _) = _
  rfl
theorem alias_minimum_state (fuel : Nat) :
    aliasProgram.runF fuel (start (-128) (by decide)) =
      .ok (finish (start (-128) (by decide)) (.there .here)
        ⟨115792089237316195423570985008687907853269984665640564039457584007913129639808, by decide⟩ ⟨-128, by decide⟩) := by
  have result := Correctness.Lowering.Sim.UncheckedV2.ProducerNegation.captures_wrapped_run
    (.fresh "se" 0) (.fresh "se" 1) (.there .here) (start (-128) (by decide))
    8 (by decide) (.simple (.local (.there .here))) (-128) (by decide) rfl fuel
  have u : Source.IntTy.u256.wrap (-128) =
      115792089237316195423570985008687907853269984665640564039457584007913129639808 := by decide +kernel
  have v : (Solidity.Lowering.V07.SignedWidthCasts.ty 8 (by decide)).wrap (-(-128)) = -128 := by decide +kernel
  simpa only [u, v] using result
#print axioms ordinary_state
#print axioms minimum_state
#print axioms alias_state
#print axioms alias_minimum_state
/-- The noncanonical name se01 aliases the generated se1 in NCtx. The
original caller local remains 7, although Source negation requires -7. -/
theorem collision_state (fuel : Nat) :
    collisionProgram.runF fuel (start 7 (by decide)) =
      .ok (⟨((start 7 (by decide)).push (t := .val .uint) ⟨7, by decide⟩).push
        (t := .val .int) ⟨-7, by decide⟩, List.prefix_refl _⟩ : Out C [] Δ) := by
  change collisionProgram.run (start 7 _) = _
  rfl
#print axioms collision_state
private def collisionFinal : State C Δ :=
  ((start 7 (by decide)).push (t := .val .uint) ⟨7, by decide⟩).push
    (t := .val .int) ⟨-7, by decide⟩

private theorem collision_tail (i : Idx [.val .uint, .val .int, .val .int] (.val .int)) :
    (TEnv.get i ((start 7 (by decide)).push (t := .val .uint) ⟨7, by decide⟩).env).val ≠ -7 := by
  cases i with
  | there i => cases i with
    | here => decide
    | there i => cases i with
      | here => decide
      | there i => cases i

/-- No order-preserving placement of caller locals can conceal the miswrite. -/
theorem collision_no_embedding (emb : Thin Γ Δ) :
    (TEnv.get ((Idx.there Idx.here).wk emb) collisionFinal.env).val ≠ -7 := by
  cases emb with
  | keep h => exact collision_tail (Idx.here.wk h)
  | drop h => exact collision_tail ((Idx.there Idx.here).wk h)

private def fullSigned := Solidity.Lowering.V07.SignedWidthCasts.ty 256 (by decide)
theorem collision_locals_supported :
    Correctness.Lowering.Total.Decode.locals (fixtureLocals 2) =
      some [("z", .int fullSigned), ("se01", .int fullSigned)] := rfl

theorem collision_name_alias :
    letI : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"
    Var.ofName "se01" = Var.ofName "se1" := rfl

private def collisionTyped (Q : Source.Ctx) :=
  Correctness.Lowering.Sim.UncheckedV2.ProducerNegation.sourceTyping Q
    [("z", .int fullSigned), ("se01", .int fullSigned)] 256 (by decide)
    "se01" "se01" 1 1 rfl rfl rfl rfl
private def collisionSource {E : Source.Env} (st : Source.St E) :
    Source.EMState E [.int fullSigned, .int fullSigned] :=
  (.cons (.int 0 (by decide)) (.cons (.int 7 (by decide)) .nil), st)

/-- The actual spelling's typing derivation writes -7 to the original Source
local, with the complete remaining Source state unchanged. -/
theorem collision_source (Q : Source.Ctx) (G : Source.Glob Q.env) (F : Source.Fr)
    (nps : Nat) (ph : Option (Source.Ph Q.env)) (st : Source.St Q.env) :
    (Source.execS G F 8 nps ph (collisionTyped Q).toR (collisionSource st).1).run (.nil, st) =
      (.ok (.normal (.cons (.int 0 (by decide)) (.cons (.int (-7) (by decide)) .nil))),
        (.nil, st)) := by
  exact Correctness.Lowering.Sim.UncheckedV2.negation_source G F 0 nps ph
    (collisionSource st) 256 (by decide) (.there .here) (.there .here)
    (.inl (Correctness.Lowering.Sim.UncheckedV2.ProducerNegation.integer_identity Q.env _))
    7 (by decide) rfl
#print axioms collision_no_embedding
#print axioms collision_source

private def observe (result : TRes (Out C [] Δ)) : Option (Int × Int) :=
  match result with
  | .error _ => none
  | .ok out => some
      ((TEnv.get (.there (.there .here)) out.st.env).val,
       (TEnv.get (.there (.there (.there .here))) out.st.env).val)
theorem ordinary_result :
    observe (Prog.runF 1 ordinaryProgram (start 7 (by decide))) = some (-7, 7) := by
  rw [Prog.runF_eq]
  decide +kernel
theorem minimum_result :
    observe (Prog.runF 1 ordinaryProgram (start (-128) (by decide))) = some (-128, -128) := by
  rw [Prog.runF_eq]
  decide +kernel
theorem alias_result :
    observe (Prog.runF 1 aliasProgram (start 7 (by decide))) = some (0, -7) := by
  rw [Prog.runF_eq]
  decide +kernel
theorem alias_minimum_result :
    observe (Prog.runF 1 aliasProgram (start (-128) (by decide))) = some (0, -128) := by
  rw [Prog.runF_eq]
  decide +kernel
#print axioms ordinary_result
#print axioms minimum_result
#print axioms alias_result
#print axioms alias_minimum_result
/-- The raw spelling `se01` selects its own signed slot despite the earlier
parsed-name collision `se1` of a different type. Mapping is a conclusion. -/
theorem collision_slot_mapped (E : Source.Env) :
    ∃ input : Idx [.val .int, .val .uint, .val .int] (.val .int),
      UncheckedNegationProducerV2.rawFind
        [("z", .val .int 256), ("se1", .val .uint 256), ("se01", .val .int 256)] "se01" =
          some ⟨.val .int 256,input⟩ ∧
      (Correctness.Lowering.Total.Simulation.primitiveMap [.int,.uint,.int]).slot
        (.there (.there .here)) = ⟨.val .int,input⟩ :=
  Correctness.Lowering.Sim.UncheckedV2.ProducerNegation.raw_local_mapped E
    ["z","se1","se01"] none
    [("z", .val .int 256), ("se1", .val .uint 256), ("se01", .val .int 256)]
    (Correctness.Lowering.Total.Simulation.primitiveMap [.int,.uint,.int])
    (Correctness.Lowering.Sim.aligned_primitiveMap [.int,.uint,.int]) rfl
    (.there (.there .here)) "se01" rfl 256 [] rfl

#print axioms collision_slot_mapped

open Solidity.Lowering.V07 Correctness.Lowering.Sim.UncheckedV2.ProducerNegation in
/-- The actual outer conversion widens the operand-width wrapped result,
retaining every local and global field of the interpreter state. -/
theorem widening_ordinary_state {E : Source.Env} {srcΓ : Source.RCtx}
    (F : Source.Fr) (fuel : Nat) (src : Source.EMState E srcΓ) :
    (Source.convRV F fuel (.int (SignedWidthCasts.ty 16 (by decide)))
      (.val (Source.intWrap (SignedWidthCasts.ty 8 (by decide)) (-7)))).run src =
      (.ok (.val (.int (-7) (by decide))),src) := by
  have wrapped : (SignedWidthCasts.ty 8 (by decide)).wrap (-7) = -7 := by decide +kernel
  have run := widening_negation_conversion F fuel src 8 16 (by decide) (by decide) (by decide) 7
  dsimp only at run
  simpa only [wrapped] using run

open Solidity.Lowering.V07 Correctness.Lowering.Sim.UncheckedV2.ProducerNegation in
/-- Minimum negation wraps at int8 before widening to int16; it remains -128. -/
theorem widening_minimum_state {E : Source.Env} {srcΓ : Source.RCtx}
    (F : Source.Fr) (fuel : Nat) (src : Source.EMState E srcΓ) :
    (Source.convRV F fuel (.int (SignedWidthCasts.ty 16 (by decide)))
      (.val (Source.intWrap (SignedWidthCasts.ty 8 (by decide)) (-(-128))))).run src =
      (.ok (.val (.int (-128) (by decide))),src) := by
  have wrapped : (SignedWidthCasts.ty 8 (by decide)).wrap (-(-128)) = -128 := by decide +kernel
  have run := widening_negation_conversion F fuel src 8 16 (by decide) (by decide) (by decide) (-128)
  dsimp only at run
  simpa only [wrapped] using run

#print axioms widening_ordinary_state
#print axioms widening_minimum_state

end Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerNegation
