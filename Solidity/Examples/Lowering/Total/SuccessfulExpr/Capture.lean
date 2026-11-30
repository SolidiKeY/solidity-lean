import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture

/-! Producer and Source inference checks. These are model checks, not external
EVM tests or a proof of producer completeness. Frozen-table refusal is not an
exclusion from the successful producer domain. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture

open Solidity.Correctness.Lowering.Total.Decode
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source

private def C : Contract := { vars := [] }
private def S : Source.Ctx := { env := (Syn.unit .nil).env, scope := none, locals := [] }
private def marked : ECtx := [("a", .val .uint 256 [("#address", 20)])]
private def doubled : LocalTy := .val .uint 256 [("#address", 20), ("#address", 20)]

/-- Observe the actual capture's residual expression, local types and counter. -/
private def result (e : RawExpr) (locals : ECtx) :
    Except String (RawExpr × ECtx × Nat) :=
  ((captureExpr C e).runFrom { funs := [] } (locals, 1)).map fun (out, locals, n) =>
    (out.2, locals, n)

-- A successful address capture retains and repeats its address marker.
#guard match result (.name "a") marked with
  | .ok (.name "se1", locals, 2) => locals == ("se1", doubled) :: marked
  | _ => false
-- The child's local type is accepted; the actual captured type is refused.
example : localTyA (.val .uint 256 [("#address", 20)]) = some (.address false) := rfl
/-- The doubled address metadata has no type in any of these four frozen tables. -/
theorem doubled_refused : localTy doubled = none ∧ localTyW doubled = none ∧
    localTyA doubled = none ∧ localTyB doubled = none := ⟨rfl, rfl, rfl, rfl⟩

-- Literal passthrough and narrow scalar capture do not lose locals or width.
#guard match result (.num 7) marked with
  | .ok (.num 7, locals, 1) => locals == marked
  | _ => false
#guard match result (.name "n") [("n", .val .uint 8)] with
  | .ok (.name "se1", locals, 2) => locals == [("se1", .val .uint 8), ("n", .val .uint 8)]
  | _ => false
-- Successful synthesis erases width validity; capture copies even seven bits.
-- This is a boundary of unconditional Source integer reconstruction, not an
-- exclusion from the successful-producer theorem.
#guard match result (.name "n") [("n", .val .uint 7)] with
  | .ok (.name "se1", locals, 2) => locals == [("se1", .val .uint 7), ("n", .val .uint 7)]
  | _ => false

/-- No Source integer can represent the preserved seven-bit width. -/
theorem no_seven_bit_source_integer (t : Source.IntTy) : t.bits ≠ 7 := by
  intro h
  have lower := t.valid.2.1
  omega

-- A fresh capture already in scope remains untouched.
#guard match result (.name "se0") [("se0", .val .uint 8)] with
  | .ok (.name "se0", locals, 1) => locals == [("se0", .val .uint 8)]
  | _ => false
-- Allocation collisions and absent metadata targets keep their refusal boundary.
#guard (match result (.name "a") (("se1", .val .bool) :: marked) with
  | .error _ => true | .ok _ => false)
#guard (match (declareShape "absent" [("#bytes", 4)]).runFrom { funs := [] } ([], 1) with
  | .error _ => true | .ok _ => false)

/-- Source reads the new address capture before an older integer of that name. -/
theorem source_shadowed_capture : ∃ d, Typed.inferN 1
    (S.at [("se1", .address false), ("se1", .int IntTy.u256)]) (.ident "se1") =
      some ⟨.address false, d⟩ := infer_capture S [("se1", .int IntTy.u256)] "se1" _ 0

private def sourceLocals : List (String × STy) := [("a", .address false)]
private def addressDecl : Syn .simple :=
  .declVar (.varDecl (.elem .address) none "se1") (.some (.ident "a"))
/-- The Source address declaration extends the actual inferred context. -/
theorem source_address_decl : ∃ d, StmtD.inferSimple S (k := .body)
    sourceLocals addressDecl = some ⟨("se1", .address false) :: sourceLocals, d⟩ :=
  ⟨_, infer_declInit S sourceLocals "se1" (d := .loc rfl rfl) rfl rfl rfl rfl⟩

private def narrow : ECtx := [("n", .val .uint 8)]
private def narrowVal : Val C narrow.toNCtx.ctx .uint := .simple (.local .here)
/-- The narrow scalar outcome feeds the integer bridge and Source inference.
The concrete producer run is checked separately above. -/
theorem source_uint8_decl (T : Tables) (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) : ∃ d,
    StmtD.inferSimple S (k := .body) [("n", .int IntTy.u8)]
      (.declVar (.varDecl (.elem (.int false 8 (by decide))) none "se1") (.some (.ident "n"))) =
      some ⟨[("se1", .int IntTy.u8), ("n", .int IntTy.u8)], d⟩ := by
  have h := Outcome.scalar (C := C) (e := .name "n") (locals := narrow) (next := 1)
    .uint narrowVal ⟨.val .uint narrowVal, by
      simp [synth, narrow, ECtx.toNCtx, NCtx.lookupTy, NCtx.idx, NCtx.find, LocalTy.toLTy, narrowVal, Except.map] <;> rfl, rfl⟩ rfl
  have hi := integer_outcome C S [("n", .int IntTy.u8)] (T := T) (R := R)
    (i := IntTy.u8) (d := .loc rfl rfl) ⟨.name "n", rfl⟩
    (t := .val .uint narrowVal) (v := narrowVal) (by
      simp [synth, narrow, ECtx.toNCtx, NCtx.lookupTy, NCtx.idx, NCtx.find, LocalTy.toLTy, narrowVal, Except.map] <;> rfl) rfl rfl rfl h
  rcases hi with empty | ⟨x, hx, _, _, sd, hd⟩
  · cases empty
  · have name : toString x = "se1" := RawExpr.name.inj hx.symm
    have result : ∃ d, StmtD.inferSimple S (k := .body) [("n", .int IntTy.u8)]
        (.declVar (.varDecl (.elem (.int false 8 (by decide))) none (toString x))
          (.some (.ident "n"))) = some ⟨[(toString x, .int IntTy.u8), ("n", .int IntTy.u8)], d⟩ :=
      ⟨sd, hd⟩
    rw [← name]
    exact result

/-- A data-location annotation on the scalar address declaration is refused. -/
theorem source_location_refused : StmtD.inferSimple S (k := .body) sourceLocals
    (.declVar (.varDecl (.elem .address) (some .memory) "se1") (.some (.ident "a"))) = none :=
  infer_declInit_location_refused S sourceLocals "se1" _ rfl rfl

/-- Successful inference of the integer child does not admit uint-to-address conversion. -/
theorem source_conversion_refused : StmtD.inferSimple S (k := .body)
    [("a", .int IntTy.u256)] addressDecl = none :=
  infer_declInit_conversion_refused S [("a", .int IntTy.u256)] "se1"
    (d := .loc rfl rfl) rfl rfl rfl rfl

/-- The exhaustive theorem covers literal passthrough without synthesis assumptions. -/
theorem literal_outcome : Outcome C (.num 7) marked 1 ([], .num 7) marked 1 :=
  (captureExpr_success C (.num 7) { funs := [] } marked 1 {} ([], .num 7) marked 1 {} rfl).2.1

-- Concrete successful helper runs preserve the allocated locals and slot.
example : [("sp1", LocalTy.alias (.array (.prim .bool)) [])] =
    [("sp1", (LocalTy.alias (.array (.prim .bool))).withShape (exprShape C [] (.num 7)))] :=
  (captureRef_success C (base := "sp") (t := .alias (.array (.prim .bool)))
    (e := .num 7) (sc := { funs := [] }) (locals := []) (next := 1) (memo := {})
    (x := .fresh "sp" 1) (locals' := [("sp1", .alias (.array (.prim .bool)))])
    (next' := 2) (memo' := {}) rfl).1

example : ECtx.toNCtx [("se1", .val .uint 32 [("#bytes", 4)])] =
    ECtx.toNCtx [("se1", .val .uint 32)] :=
  (captureShape_success C (base := "se") (t := .val .uint 32) (ws := [("#bytes", 4)])
    (sc := { funs := [] }) (locals := []) (next := 1) (memo := {})
    (x := .fresh "se" 1) (locals' := [("se1", .val .uint 32 [("#bytes", 4)])])
    (next' := 2) (memo' := {}) rfl).2.1

example : ECtx.toNCtx [("se1", .val .uint 32 [("#bytes", 4)])] =
    [(Var.fresh "se" 1, (LocalTy.val .uint 32).toLTy)] :=
  captureShape_context C (base := "se") (by simp) (t := .val .uint 32) (ws := [("#bytes", 4)])
    (sc := { funs := [] }) (locals := []) (next := 1) (memo := {})
    (x := .fresh "se" 1) (locals' := [("se1", .val .uint 32 [("#bytes", 4)])])
    (next' := 2) (memo' := {}) rfl

end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture
