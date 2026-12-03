import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
import Solidity.Correctness.Lowering.Total.RawTypeAgreement.Leaf
import Solidity.Syntax.Elab.KnotV2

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

private theorem synth_scalar_head (p : PrimTy) (x : String) (bits : Nat)
    (ws : List (String × Nat)) :
    synth C (ECtx.toNCtx [(x, .val p bits ws)]) (.name x) =
      .ok (.val p (.simple (.local .here))) := by
  simp [synth, ECtx.toNCtx, LocalTy.toLTy, NCtx.lookupTy, NCtx.idx, NCtx.find, Except.map]
  rfl

/-- The doubled address markers participate in the checked context bridge;
they are neither normalized nor excluded by the frozen-table refusal above. -/
theorem source_address_context (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    ScalarContext (("se1", doubled) :: marked) (("se1", .address false) :: sourceLocals) := by
  have ht := synth_scalar_head .uint "a" 256 [("#address", 20)]
  have ho := Outcome.scalar (C := C) (e := .name "a") (locals := marked) (next := 1)
    .uint (.simple (.local .here)) ⟨_, ht, rfl⟩ rfl
  have hb := scalar_context_outcome C (.address false) S sourceLocals (T := T) (R := R)
    (d := .loc rfl rfl) ⟨.name "a", rfl⟩ ht rfl rfl rfl
    (.cons "a" (.ofKind (.address false) _ rfl) .nil) ho
  rcases hb with ⟨empty, _⟩ | ⟨x, hx, _, _, hc, _, _⟩
  · cases empty
  · have name : toString x = "se1" := RawExpr.name.inj hx.symm
    rw [name] at hc
    exact hc

/-- The concrete Boolean elementary declaration uses actual child inference. -/
theorem source_bool_decl : ∃ d, StmtD.inferSimple S (k := .body) [("b", .bool)]
    (.declVar (.varDecl (.elem .bool) none "se1") (.some (.ident "b"))) =
      some ⟨[("se1", .bool), ("b", .bool)], d⟩ :=
  ScalarKind.infer_decl .boolean S [("b", .bool)] "se1" (d := .loc rfl rfl) rfl

/-- The fixed-bytes declaration uses actual Source child inference. -/
theorem source_bytes_decl : ∃ d, StmtD.inferSimple S (k := .body)
    [("b", .fixedBytes 4 (by decide))]
    (.declVar (.varDecl (.elem (.fixedBytes 4 (by decide))) none "se1") (.some (.ident "b"))) =
      some ⟨[("se1", .fixedBytes 4 (by decide)), ("b", .fixedBytes 4 (by decide))], d⟩ :=
  ScalarKind.infer_decl (.bytes 4 (by decide)) S [("b", .fixedBytes 4 (by decide))] "se1"
    (d := .loc rfl rfl) rfl

example : ScalarBinding (.val .uint 32 [("#bytes", 4), ("#bytes", 4)])
    (.fixedBytes 4 (by decide)) := .ofKind (.bytes 4 (by decide)) _ rfl

/-- A bytes marker cannot repair the wrong retained bit width. -/
theorem bytes_width_refused : ¬ ScalarBinding (.val .uint 24 [("#bytes", 4)])
    (.fixedBytes 4 (by decide)) := by
  generalize ht : LocalTy.val .uint 24 [("#bytes", 4)] = t
  generalize hτ : STy.fixedBytes 4 (by decide) = τ
  intro h
  cases h with
  | ofKind k ws hm =>
    cases k with
    | boolean => cases ht
    | integer i => cases hτ
    | address p => cases p <;> cases hτ
    | bytes n hn => cases hτ; cases ht

/-- Conflicting rows deliberately do not give a unique reconstructed Source type:
the child's actual inference selects the kind whose marker is preserved. -/
example : ScalarBinding (.val .uint 256 [("#address", 20), ("#bytes", 32)]) (.address false) ∧
    ScalarBinding (.val .uint 256 [("#address", 20), ("#bytes", 32)]) (.fixedBytes 32 (by decide)) :=
  ⟨.ofKind (.address false) _ rfl, .ofKind (.bytes 32 (by decide)) _ rfl⟩

private def enumDecl : Decl := ⟨.enum, "E", none, true, .enum "E" "A" []⟩
private def enumS : Source.Ctx := { env := ⟨[enumDecl]⟩, scope := none, locals := [] }
private def enumLocals : ECtx := [("e", .val .uint 256 [("#enum", 1)])]
private def enumSource : List (String × STy) := [("e", .enum ⟨none, "E"⟩)]

-- The actual producer preserves duplicate enum markers too.
#guard match result (.name "e") enumLocals with
  | .ok (.name "se1", locals, 2) => locals ==
      ("se1", .val .uint 256 [("#enum", 1), ("#enum", 1)]) :: enumLocals
  | _ => false

/-- Actual nominal lookup and child inference feed the enum context bridge. -/
theorem source_enum_context (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    Context (("se1", .val .uint 256 [("#enum", 1), ("#enum", 1)]) :: enumLocals)
      (("se1", .enum ⟨none, "E"⟩) :: enumSource) := by
  have ht := synth_scalar_head .uint "e" 256 [("#enum", 1)]
  have ho := Outcome.scalar (C := C) (e := .name "e") (locals := enumLocals) (next := 1)
    .uint (.simple (.local .here)) ⟨_, ht, rfl⟩ rfl
  have hb := enum_context_outcome C enumS enumSource ⟨"E", []⟩ enumDecl rfl rfl
    (T := T) (R := R) (d := .loc rfl rfl) ⟨.name "e", rfl⟩ ht rfl rfl rfl
    (.cons "e" (.enumeration _ _ rfl) .nil) ho
  rcases hb with ⟨empty, _⟩ | ⟨x, hx, _, _, hc, _, _⟩
  · cases empty
  · have name : toString x = "se1" := RawExpr.name.inj hx.symm
    rw [name] at hc
    exact hc

/-- Source refuses an initializer from a different enum despite identical
producer marker spelling. Nominal identity is not inferred from that marker. -/
theorem wrong_enum_refused : StmtD.inferSimple enumS (k := .body)
    [("e", .enum ⟨none, "Other"⟩)]
    (.declVar (.varDecl (.userType ⟨"E", []⟩) none "se1") (.some (.ident "e"))) = none :=
  infer_declInit_conversion_refused enumS [("e", .enum ⟨none, "Other"⟩)] "se1"
    (d := .loc rfl rfl) rfl rfl rfl rfl

/-- The pointwise relation also keeps scalar and enum bindings in one context. -/
example : Context [("e", .val .uint 256 [("#enum", 1)]), ("b", .val .bool 256 [])]
    [("e", .enum ⟨none, "E"⟩), ("b", .bool)] :=
  .cons "e" (.enumeration _ _ rfl)
    (ScalarContext.toContext (.cons "b" (.ofKind .boolean _ rfl) .nil))

/-- A scalar capture composes in a context that already contains an enum. -/
theorem source_scalar_in_enum_context (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    Context [("se1", .val .bool 256 []), ("b", .val .bool 256 []),
      ("e", .val .uint 256 [("#enum", 1)])]
      [("se1", .bool), ("b", .bool), ("e", .enum ⟨none, "E"⟩)] := by
  let locals : ECtx := [("b", .val .bool 256 []), ("e", .val .uint 256 [("#enum", 1)])]
  let L : List (String × STy) := [("b", .bool), ("e", .enum ⟨none, "E"⟩)]
  have ht : synth C locals.toNCtx (.name "b") =
      .ok (.val .bool (.simple (.local .here))) := by
    simp [locals, synth, ECtx.toNCtx, LocalTy.toLTy, NCtx.lookupTy, NCtx.idx, NCtx.find, Except.map]
    rfl
  have ho := Outcome.scalar (C := C) (e := .name "b") (locals := locals) (next := 1)
    .bool (.simple (.local .here)) ⟨_, ht, rfl⟩ rfl
  have hb := scalar_mixed_context_outcome C .boolean enumS L (T := T) (R := R)
    (d := .loc rfl rfl) ⟨.name "b", rfl⟩ ht rfl rfl rfl
    (.cons "b" (.scalar (.ofKind .boolean _ rfl)) (.cons "e" (.enumeration _ _ rfl) .nil)) ho
  rcases hb with ⟨empty, _⟩ | ⟨x, hx, _, _, hc, _, _⟩
  · cases empty
  · have name : toString x = "se1" := RawExpr.name.inj hx.symm
    rw [name] at hc
    exact hc

private def fnParams : Syn (.list .param) :=
  .cons (.param (.elem (.int false 256 (by decide))) none none) .nil
private def fnSig : String := fnTyStr ["uint256"] [] true
private def fnRows : List (String × Nat) := [("#" ++ fnSig, 0)]
private def fnLocals : ECtx := [("f", .val .uint 256 fnRows)]
private def fnTy : STy := .fn true [.int IntTy.u256] [] none
private def fnSourceLocals : List (String × STy) := [("f", fnTy)]

private theorem fn_params_spelling : ParamSpelling ["uint256"] fnParams :=
  .cons none (.atom (.integer false 256 (by decide))) .nil
private theorem fn_rows_read : fnRow? fnRows "" = some fnSig := by
  simpa [fnRows] using Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.fnRow?_marker ""
    (Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.fnTy?_fnTyStr ["uint256"] [] true) 0 []
private theorem fn_query :
    (rawFnTyOfExpr? C fnLocals (.name "f")).orElse (fun _ => fnTyOfExpr C fnLocals (.name "f")) =
      some fnSig := by
  change (fnRow? fnRows "").orElse _ = some fnSig
  rw [fn_rows_read]
  rfl

-- The producer retains the original alias and duplicates its function marker.
#guard match result (.name "f") fnLocals with
  | .ok (.name "se1", locals, 2) =>
      locals == ("se1", .val .uint 256 (fnRows ++ fnRows)) :: fnLocals
  | _ => false

/-- Actual function child equations extend the same mixed-context interface. -/
theorem source_function_context (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    Context (("se1", .val .uint 256 (scalarShape C fnLocals (.name "f"))) :: fnLocals)
      (("se1", fnTy) :: fnSourceLocals) := by
  have ht := synth_scalar_head .uint "f" 256 fnRows
  have ho := Outcome.scalar (C := C) (e := .name "f") (locals := fnLocals) (next := 1)
    .uint (.simple (.local .here)) ⟨_, ht, rfl⟩ rfl
  have hb := function_context_outcome C S fnSourceLocals ["uint256"] [] fnParams .nil
    (some .external) none [.int IntTy.u256] [] fn_params_spelling .nil rfl rfl
    (T := T) (R := R) (d := .loc rfl rfl) ⟨.name "f", rfl⟩ ht rfl rfl fn_query
    (.cons "f" (.function S (some .external) none fn_params_spelling .nil rfl rfl fn_rows_read) .nil) ho
  rcases hb with ⟨empty, _⟩ | ⟨x, hx, _, _, hc, _, _⟩
  · cases empty
  · have name : toString x = "se1" := RawExpr.name.inj hx.symm
    rw [name] at hc
    exact hc

/-- The inferred external flag cannot be changed by capture declaration spelling. -/
theorem function_visibility_refused : StmtD.inferSimple S (k := .body) fnSourceLocals
    (.declVar (.varDecl (.fnType fnParams none none .nil) none "se1") (.some (.ident "f"))) =
      none := rfl

/-- The marker cannot supply an incompatible mutability annotation. -/
theorem function_mutability_refused : StmtD.inferSimple S (k := .body) fnSourceLocals
    (.declVar (.varDecl (.fnType fnParams (some .external) (some .pure) .nil) none "se1")
      (.some (.ident "f"))) = none := rfl

-- Both original integer aliases and nested/reference component syntax are retained.
example : TypeSpelling (.named "uint") (.elem (.int false 256 (by decide))) := .atom .uint
example : TypeSpelling (.named "int256") (.elem (.int true 256 (by decide))) :=
  .atom (.integer true 256 (by decide))
example : ParamSpelling ["bool[]calldata"]
    (.cons (.param (.array (.elem .bool) .none) (some .calldata) none) .nil) :=
  .cons (some .calldata) (.array (.atom .boolean)) .nil
example : TypeSpelling (.mapping (.named "address") (.fixed (.named "bytes") 2))
    (.mapping (.elem .address (by intro h; cases h)) none
      (.array (.elem .bytes) (.some (.lit (.num (.dec 2 0 0))))) none) :=
  .mapping (.atom (by intro h; cases h) .address) (.fixed 2 (.atom .bytes))
example : TypeSpelling (.named (fnTyStr ["uint256"] [] true))
    (.fnType fnParams (some .external) none .nil) :=
  .function (some .external) none fn_params_spelling .nil

example : ParamSpelling [fnTyStr ["uint256"] [] true]
    (.cons (.param (.fnType fnParams (some .external) none .nil) none none) .nil) :=
  .cons none (.function (some .external) none fn_params_spelling .nil) .nil
example : TypeSpelling (.named "A.B") (.userType ⟨"A", ["B"]⟩) := .nominal ⟨"A", ["B"]⟩

example : TypeSpelling (.named "ufixed") (.elem (.fixed false none)) :=
  .atom (.fixedDefault false)
example : TypeSpelling (.named "fixed128x18")
    (.elem (.fixed true (some ⟨128, 18, by decide⟩))) := by
  simpa using TypeSpelling.atom (AtomSpelling.fixed true ⟨128, 18, by decide⟩)

-- Malformed signature metadata is still a successful producer input.
#guard match result (.name "bad") [("bad", .val .uint 256 [("#function(", 0)])] with
  | .ok (.name "se1", locals, 2) => locals ==
      [("se1", .val .uint 256 [("#function(", 0), ("#function(", 0)]),
       ("bad", .val .uint 256 [("#function(", 0)])]
  | _ => false
#guard (fnParts? "function(").isNone

-- Reference captures preserve the complete selected child's rows, including duplicates.
private def nestedRows : List (String × Nat) := [("[][]", 8), ("[][]", 8)]
#guard match result (.index (.name "a") (.num 0))
    [("a", .alias (.array (.array .uint)) nestedRows)] with
  | .ok (.name "sp1", ("sp1", .alias (.array .uint) rows) :: _, 2) =>
      rows == [("[]", 8), ("[]", 8)]
  | _ => false
#guard match result (.index (.name "a") (.num 0))
    [("a", .mem (.array (.array .uint)) nestedRows)] with
  | .ok (.name "mv1", ("mv1", .mem (.array .uint) rows) :: _, 2) =>
      rows == [("[]", 8), ("[]", 8)]
  | _ => false

/-- `bool[]` shares both syntaxes and Source location from an actual leaf equation. -/
private theorem boolArrayWitness (loc : DataLoc)
    (leaf : elabTyW C (.named "bool") = .ok (.bool, [])) :
    TypeWitness C S loc (.array (.named "bool")) (.array .bool) []
      (.array (.elem .bool) .none) (.array loc .bool none) :=
  .array (.atom .boolean .boolean leaf)

/-- Composite producer metadata is derived from the child, not supplied as a premise. -/
theorem bool_array_producer (leaf : elabTyW C (.named "bool") = .ok (.bool, [])) :
    elabTyW C (.array (.named "bool")) = .ok (.array .bool, []) :=
  (boolArrayWitness .storage leaf).producer C

/-- The same array type can retain calldata without becoming a memory Source type. -/
theorem calldata_array_source (leaf : elabTyW C (.named "bool") = .ok (.bool, [])) :
    (Syn.array (.elem .bool) .none).tys S.env S.scope .calldata =
      some [.array .calldata .bool none] :=
  (boolArrayWitness .calldata leaf).source C

/-- `mapping(bytes => bool[])` derives the hash-key row and Source mapping type. -/
theorem bytes_mapping_witness (leaf : elabTyW C (.named "bool") = .ok (.bool, [])) :
    TypeWitness C S .storage (.mapping (.named "bytes") (.array (.named "bool")))
      (.mapping .uint (.array .bool)) hashKeyRows
      (.mapping (.elem .bytes (by decide)) none (.array (.elem .bool) .none) none)
      (.mapping (.bytes .memory) (.array .storage .bool none)) :=
  .bytesMapping (boolArrayWitness .storage leaf)

/-- Fixed array length is checked by actual Source interpretation. -/
example (leaf : elabTyW C (.named "bool") = .ok (.bool, [])) :
    TypeWitness C S .storage (.fixed (.named "bool") 2) (.fixed .bool 2) []
      (.array (.elem .bool) (.some (.lit (.num (.dec 2 0 0)))))
      (.array .storage .bool (some 2)) :=
  .fixed 2 rfl (.atom .boolean .boolean leaf)

-- Both location alternatives extend the pointwise context with the original location.
example (leaf : elabTyW C (.named "bool") = .ok (.bool, [])) :
    Context [("mv1", .mem (.array .bool) [])] [("mv1", .array .calldata .bool none)] :=
  .cons _ (.memory C S .calldata (Or.inr rfl) (boolArrayWitness .calldata leaf)) .nil
example (leaf : elabTyW C (.named "bool") = .ok (.bool, [])) :
    Context [("sp1", .alias (.array .bool) [])] [("sp1", .array .storage .bool none)] :=
  .cons _ (.storage C S (boolArrayWitness .storage leaf)) .nil

-- Actual Source refusals remain boundaries even where the raw producer succeeds.
#guard (elabTyW C (.fixed (.named "bool") 0)).isOk
example : (Syn.array (.elem .bool) (.some (.lit (.num (.dec 0 0 0))))).tys
    S.env S.scope .storage = none := rfl
example : (Syn.mapping (.elem .bytes (by decide)) none (.elem .bool) none).tys
    S.env S.scope .memory = none := rfl
example : (Syn.mapping (.elem .bytes (by decide)) none (.elem .bool) none).tys
    S.env S.scope .calldata = none := rfl

-- Primitive spelling alone cannot establish the producer type under enum shadowing.
#guard match elabTyW { C with enums := [("bool", ["x"])] } (.array (.named "bool")) with
  | .ok (.array .uint, rows) => rows == [("[]#enum", 1)]
  | _ => false

/-- The non-name nested index feeds the storage context bridge through actual child equations. -/
theorem source_storage_reference_context (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry)
    (leaf : elabTyW C (.named "bool") = .ok (.bool, []))
    (p : SPath C (ECtx.toNCtx [("a", .alias (.array (.array .bool)) [])]).ctx
      (.array .bool))
    (synthesis : synth C (ECtx.toNCtx [("a", .alias (.array (.array .bool)) [])])
      (.index (.name "a") (.num 0)) = .ok (.path (.array .bool) p)) :
    Context [("sp1", .alias (.array .bool) []), ("a", .alias (.array (.array .bool)) [])]
      [("sp1", .array .storage .bool none),
       ("a", .array .storage (.array .storage .bool none) none)] := by
  let L : List (String × STy) := [("a", .array .storage (.array .storage .bool none) none)]
  let a : Syn .expr := .index (.ident "a") (.some (num 0))
  obtain ⟨d, hd⟩ : ∃ d, Typed.infer (S.at L) a =
      some ⟨.array .storage .bool none, d⟩ := ⟨_, rfl⟩
  have ho := Outcome.storage (C := C) (next := 1) (.array .bool) p synthesis rfl
  have hc : Context [("a", .alias (.array (.array .bool)) [])] L :=
    .cons _ (.storage C S (.array (boolArrayWitness .storage leaf))) .nil
  have hb := storage_context_outcome C S L
    (T := T) (registry := R) (boolArrayWitness .storage leaf)
    ⟨.index (.name "a") (.num 0), hd⟩ synthesis rfl (by decide) hc ho
  rcases hb with ⟨empty, _⟩ | ⟨x, hx, _, _, ctx, _, _⟩
  · cases empty
  · have name : toString x = "sp1" := RawExpr.name.inj hx.symm
    rw [name] at ctx
    exact ctx

/-- The non-name nested index feeds the calldata context bridge through actual child equations. -/
theorem source_memory_reference_context (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry)
    (leaf : elabTyW C (.named "bool") = .ok (.bool, []))
    (p : MPath C (ECtx.toNCtx [("a", .mem (.array (.array .bool)) [])]).ctx
      (.array .bool))
    (synthesis : synth C (ECtx.toNCtx [("a", .mem (.array (.array .bool)) [])])
      (.index (.name "a") (.num 0)) = .ok (.mpath (.array .bool) p)) :
    Context [("mv1", .mem (.array .bool) []), ("a", .mem (.array (.array .bool)) [])]
      [("mv1", .array .calldata .bool none),
       ("a", .array .calldata (.array .calldata .bool none) none)] := by
  let L : List (String × STy) := [("a", .array .calldata (.array .calldata .bool none) none)]
  let a : Syn .expr := .index (.ident "a") (.some (num 0))
  obtain ⟨d, hd⟩ : ∃ d, Typed.infer (S.at L) a =
      some ⟨.array .calldata .bool none, d⟩ := ⟨_, rfl⟩
  have ho := Outcome.memory (C := C) (next := 1) (.array .bool) p synthesis rfl
  have hc : Context [("a", .mem (.array (.array .bool)) [])] L :=
    .cons _ (.memory C S .calldata (Or.inr rfl) (.array (boolArrayWitness .calldata leaf))) .nil
  have hb := memory_context_outcome C S L .calldata (Or.inr rfl)
    (T := T) (registry := R) (boolArrayWitness .calldata leaf)
    ⟨.index (.name "a") (.num 0), hd⟩ synthesis rfl (by decide) hc ho
  rcases hb with ⟨empty, _⟩ | ⟨x, hx, _, _, ctx, _, _⟩
  · cases empty
  · have name : toString x = "mv1" := RawExpr.name.inj hx.symm
    rw [name] at ctx
    exact ctx

example (leaf : elabTyW C (.named "bool") = .ok (.bool, [])) :
    TypeSpelling (.array (.named "bool")) (.array (.elem .bool) .none) :=
  (boolArrayWitness .storage leaf).spelling C

/-- `uint8 se1 = 255` reaches the actual rational initializer conversion. -/
theorem rational_uint8_boundary : ∃ d, StmtD.inferSimple S (k := .body) []
    (.declVar (.varDecl (.elem (.int false 8 (by decide))) none "se1")
      (.some (.lit (.num (.dec 255 0 0))))) = some ⟨[("se1", .int IntTy.u8)], d⟩ := by
  exact infer_rational_decl S [] "se1" IntTy.u8 (Q.ofInt 255) rfl (by decide)

/-- `uint8 se1 = 256` exceeds the accepted range. -/
example : StmtD.inferSimple S (k := .body) []
    (.declVar (.varDecl (.elem (.int false 8 (by decide))) none "se1")
      (.some (.lit (.num (.dec 256 0 0))))) = none :=
  infer_rational_decl_refused S [] "se1" IntTy.u8 (Q.ofInt 256) rfl (by decide)

/-- `uint8 se1 = 0.5` fails integrality despite lying between the bounds. -/
example : StmtD.inferSimple S (k := .body) []
    (.declVar (.varDecl (.elem (.int false 8 (by decide))) none "se1")
      (.some (.lit (.num (.dec 5 1 0))))) = none :=
  infer_rational_decl_refused S [] "se1" IntTy.u8 (NumLit.dec 5 1 0).value rfl (by decide)

/-- `uint8 se1 = -1` fails the unsigned lower bound. -/
example : StmtD.inferSimple S (k := .body) []
    (.declVar (.varDecl (.elem (.int false 8 (by decide))) none "se1")
      (.some (.unaryPrefix .neg (.lit (.num (.dec 1 0 0)))))) = none :=
  infer_rational_decl_refused S [] "se1" IntTy.u8 (Q.ofInt (-1)) rfl (by decide)

/-- An oversized literal still passes through capture and receives its exact
rational Source type, but cannot initialize the uint256 capture type. -/
theorem oversized_literal_passthrough (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    captureExpr C (.num (2 ^ 256)) { funs := [] } ([], 1) {} =
      .ok ((([], .num (2 ^ 256)), ([], 1)), {}) ∧
    (∃ d : Typed S (num (2 ^ 256)) (.rational (Q.ofInt (2 ^ 256 : Nat))),
      Typed.infer S (num (2 ^ 256)) = some ⟨_, d⟩) ∧
    StmtD.inferSimple S (k := .body) []
      (.declVar (.varDecl (.elem (.int false 256 (by decide))) none "se1")
        (.some (num (2 ^ 256)))) = none := by
  have h := capture_num_source C (2 ^ 256) { funs := [] } [] 1 {} S [] T R
  refine ⟨h.1, h.2.2, ?_⟩
  exact infer_rational_decl_refused S [] "se1" IntTy.u256
    (Q.ofInt (2 ^ 256 : Nat)) rfl (by decide)

/-- A negative literal passes through capture with its rational type, while
an unsigned declaration refuses it. No signed-range assumption limits passthrough. -/
theorem negative_literal_passthrough (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    captureExpr C (.unop .neg (.num 1)) { funs := [] } ([], 1) {} =
      .ok ((([], .unop .neg (.num 1)), ([], 1)), {}) ∧
    (∃ d : Typed S (.unaryPrefix .neg (num 1)) (.rational (Q.ofInt (-1))),
      Typed.infer S (.unaryPrefix .neg (num 1)) = some ⟨_, d⟩) ∧
    StmtD.inferSimple S (k := .body) []
      (.declVar (.varDecl (.elem (.int false 256 (by decide))) none "se1")
        (.some (.unaryPrefix .neg (num 1)))) = none := by
  have h := capture_neg_num_source C 1 { funs := [] } [] 1 {} S [] T R
  exact ⟨h.1, h.2.2, infer_rational_decl_refused S [] "se1" IntTy.u256
    (Q.ofInt (-1)) rfl (by decide)⟩

private def rationalSum : RawExpr := .binop .add (.num 1) (.num 2)
private def rationalSumSyntax : Syn .expr := .addSub .add (num 1) (num 2)

private theorem rational_sum_synth : synth C (ECtx.toNCtx []) rationalSum =
    .ok (.val .uint (.simple (.lit 3 rfl))) := by
  simp only [rationalSum, synth]
  rfl

/-- `1 + 2` is captured rather than passed through: allocation preserves the
exact uint256 width, empty metadata, fresh name, counter and memo. -/
theorem rational_sum_run : captureExpr C rationalSum { funs := [] } ([], 1) {} =
    .ok ((([.of (ECtx.toNCtx []) (.declLocal .uint (.fresh "se" 1)
      (some (.simple (.lit 3 rfl))))], .name "se1"),
      ([("se1", .val .uint 256 [])], 2)), {}) := by
  simp only [captureExpr, synthM, nctx, ctx, ElabM.lift, bind, ReaderT.bind,
    StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, ReaderT.pure,
    StateT.pure, StateT.lift, Except.bind, Except.pure, liftM, monadLift,
    MonadLift.monadLift, rational_sum_synth]
  simp only [rationalSum, RawExpr.isLit, Bool.false_or, Bool.false_eq_true, if_false,
    pure, bind, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, StateT.get,
    ElabM.lift, StateT.lift, Except.bind, Except.pure, synth]
  rfl

/-- `uint256 se1 = 1 + 2` connects the successful producer to actual rational
child inference, conversion, declaration inference and the captured identifier. -/
theorem rational_sum_correspondence (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    Context [("se1", .val .uint 256 [])] [("se1", .int IntTy.u256)] ∧
    (∃ sd, StmtD.inferSimple S (k := .body) []
      (.declVar (.varDecl (.elem (.int false 256 (by decide))) none "se1")
        (.some rationalSumSyntax)) = some ⟨[("se1", .int IntTy.u256)], sd⟩) ∧
    ∃ d, Typed.infer (S.at [("se1", .int IntTy.u256)]) (.ident "se1") =
      some ⟨.int IntTy.u256, d⟩ := by
  have ho := (captureExpr_success C rationalSum { funs := [] } [] 1 {} _ _ 2 {}
    rational_sum_run).2.1
  have hb := scalar_conversion_context_outcome C (.integer IntTy.u256) S []
    (T := T) (R := R) (σ := .rational (Q.ofInt 3))
    (d := .const rfl rfl rfl)
    ⟨.binop (op := .add) rfl (.num 1) (.num 2) rfl, rfl⟩ rfl
    (t := .val .uint (.simple (.lit 3 rfl))) rational_sum_synth rfl rfl rfl .nil ho
  rcases hb with ⟨empty, _⟩ | ⟨x, hx, _, _, ctx, decl, ident⟩
  · cases empty
  · have name : toString x = "se1" := RawExpr.name.inj hx.symm
    rw [name] at ctx decl ident
    exact ⟨ctx, decl, ident⟩

private def halfSyntax : Syn .expr := .mulDivMod .div (num 1) (num 2)
private def halfQ : Q := ⟨1, 2, by decide⟩

/-- Fractional arithmetic is refused before allocation; Source retains its
rational value, but also refuses conversion to the integer capture type. -/
theorem fractional_capture_refused :
    captureExpr C (.binop .div (.num 1) (.num 2)) { funs := [] } ([], 1) {} =
      .error "a non-integral rational constant" ∧
    (∃ d : Typed S halfSyntax (.rational halfQ),
      Typed.infer S halfSyntax = some ⟨_, d⟩) ∧
    StmtD.inferSimple S (k := .body) []
      (.declVar (.varDecl (.elem (.int false 256 (by decide))) none "se1")
        (.some halfSyntax)) = none := by
  refine ⟨?_, ⟨.const rfl rfl rfl, rfl⟩, ?_⟩
  · simp only [captureExpr, synthM, nctx, ctx, ElabM.lift, bind, ReaderT.bind,
      StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, ReaderT.pure,
      StateT.pure, StateT.lift, Except.bind, Except.pure, liftM, monadLift,
      MonadLift.monadLift, RawExpr.isLit, Bool.false_or, Bool.false_eq_true, if_false, synth]
    rfl
  · exact infer_rational_decl_refused S [] "se1" IntTy.u256 halfQ rfl (by decide)

private def signed256 : IntTy := ⟨true, 256, by decide⟩

private def rationalDifference : RawExpr := .binop .sub (.num 1) (.num 2)
private def rationalDifferenceSyntax : Syn .expr := .addSub .sub (num 1) (num 2)

private theorem rational_difference_synth : synth C (ECtx.toNCtx []) rationalDifference =
    .ok (.val .int (.simple (.lit (-1) rfl))) := by
  simp only [rationalDifference, synth]
  rfl

/-- `1 - 2` is captured rather than passed through: allocation preserves the
exact int256 width, empty metadata, fresh name, counter and memo. -/
theorem rational_difference_run : captureExpr C rationalDifference { funs := [] } ([], 1) {} =
    .ok ((([.of (ECtx.toNCtx []) (.declLocal .int (.fresh "se" 1)
      (some (.simple (.lit (-1) rfl))))], .name "se1"),
      ([("se1", .val .int 256 [])], 2)), {}) := by
  simp only [captureExpr, synthM, nctx, ctx, ElabM.lift, bind, ReaderT.bind,
    StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, ReaderT.pure,
    StateT.pure, StateT.lift, Except.bind, Except.pure, liftM, monadLift,
    MonadLift.monadLift, rational_difference_synth]
  simp only [rationalDifference, RawExpr.isLit, Bool.false_or, Bool.false_eq_true, if_false,
    pure, bind, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, StateT.get,
    ElabM.lift, StateT.lift, Except.bind, Except.pure, synth]
  rfl

/-- `int256 se1 = 1 - 2` connects the successful producer to actual rational
child inference, conversion, declaration inference and the captured identifier. -/
theorem rational_difference_correspondence (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    Context [("se1", .val .int 256 [])] [("se1", .int signed256)] ∧
    (∃ sd, StmtD.inferSimple S (k := .body) []
      (.declVar (.varDecl (.elem (.int true 256 (by decide))) none "se1")
        (.some rationalDifferenceSyntax)) = some ⟨[("se1", .int signed256)], sd⟩) ∧
    ∃ d, Typed.infer (S.at [("se1", .int signed256)]) (.ident "se1") =
      some ⟨.int signed256, d⟩ := by
  have ho := (captureExpr_success C rationalDifference { funs := [] } [] 1 {} _ _ 2 {}
    rational_difference_run).2.1
  have hb := scalar_conversion_context_outcome C (.integer signed256) S []
    (T := T) (R := R) (σ := .rational (Q.ofInt (-1)))
    (d := .const rfl rfl rfl)
    ⟨.binop (op := .sub) rfl (.num 1) (.num 2) rfl, rfl⟩ rfl
    (t := .val .int (.simple (.lit (-1) rfl))) rational_difference_synth rfl rfl rfl .nil ho
  rcases hb with ⟨empty, _⟩ | ⟨x, hx, _, _, ctx, decl, ident⟩
  · cases empty
  · have name : toString x = "se1" := RawExpr.name.inj hx.symm
    rw [name] at ctx decl ident
    exact ⟨ctx, decl, ident⟩

example (T : Tables) : (Typed.infer S rationalDifferenceSyntax).isSome = true := by
  obtain ⟨s, spelling, result⟩ :=
    (capture_rational_source C S T rationalDifference (an := -1) (ad := 1)
      rfl rational_difference_run).2.2.2
  have canonical : T.expr rationalDifference = some rationalDifferenceSyntax := rfl
  cases Option.some.inj (spelling.symm.trans canonical)
  rcases result with ⟨q, _, d, inferred⟩ | refused
  · rw [inferred]; rfl
  · have accepted : (Typed.infer S rationalDifferenceSyntax).isSome = true := rfl
    rw [refused] at accepted
    cases accepted

/-- A uint8 local initializes a uint256 declaration through actual widening. -/
example : ∃ d, StmtD.inferSimple S (k := .body) [("n", .int IntTy.u8)]
    (.declVar (.varDecl (.elem (.int false 256 (by decide))) none "se1")
      (.some (.ident "n"))) = some ⟨[("se1", .int IntTy.u256), ("n", .int IntTy.u8)], d⟩ :=
  (ScalarKind.integer IntTy.u256).infer_decl_conversion S [("n", .int IntTy.u8)] "se1"
    (d := .loc rfl rfl) rfl rfl

/-- The actual payable-address producer feeds conversion to a nonpayable
Source capture while retaining both address markers and the original local. -/
theorem payable_capture_conversion (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    Context (("se1", doubled) :: marked)
      [("se1", .address false), ("a", .address true)] := by
  have ht := synth_scalar_head .uint "a" 256 [("#address", 20)]
  have ho := (captureExpr_success C (.name "a") { funs := [] } marked 1 {}
    ([.of marked.toNCtx (.declLocal .uint (.fresh "se" 1)
      (some (.simple (.local .here))))], .name "se1")
    (("se1", doubled) :: marked) 2 {} (by
      simp only [captureExpr, synthM, nctx, ctx, ElabM.lift, bind, ReaderT.bind,
        StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, ReaderT.pure,
        StateT.pure, StateT.lift, Except.bind, Except.pure, liftM, monadLift,
        MonadLift.monadLift]
      simp only [RawExpr.isLit, show Var.ofName "a" = .user "a" from rfl,
        Bool.false_or, Bool.false_eq_true, if_false, pure, bind, ReaderT.bind, StateT.bind,
        ReaderT.pure, StateT.pure, StateT.get, ElabM.lift, StateT.lift,
        Except.bind, Except.pure, marked, ht]
      rfl)).2.1
  have hb := scalar_conversion_context_outcome C (.address false) S [("a", .address true)]
    (T := T) (R := R) (d := .loc rfl rfl) ⟨.name "a", rfl⟩ rfl ht rfl rfl rfl
    (.cons "a" (.scalar (.ofKind (.address true) _ rfl)) .nil) ho
  rcases hb with ⟨empty, _⟩ | ⟨x, hx, _, _, ctx, _, _⟩
  · cases empty
  · have name : toString x = "se1" := RawExpr.name.inj hx.symm
    rw [name] at ctx
    exact ctx

private def narrowHead : ECtx := [("se0", .val .uint 8)]
private def mutableHead : ElabScope := { funs := [], mutableFreshNames := ["se0"] }

/-- A canonical capture name is read unchanged when its scope does not mark it
mutable. Its Source identifier inference is derived by the generic bridge. -/
theorem canonical_head_passthrough (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    Outcome C (.name "se0") narrowHead 1 ([], .name "se0") narrowHead 1 ∧
    ∃ d, Typed.infer (S.at [("se0", .int IntTy.u8)]) (.ident "se0") =
      some ⟨.int IntTy.u8, d⟩ := by
  have h := capture_scalar_head_conversion C (.integer IntTy.u8) S [] T R "se0" [] []
    (.int IntTy.u8) (.scalar (.ofKind (.integer IntTy.u8) [] rfl)) .nil rfl
    { funs := [] } 1 {} ([], .name "se0") narrowHead 1 {} rfl
  refine ⟨h.2.1, ?_⟩
  rcases h.2.2.2 with ⟨_, _, child⟩ | ⟨y, _, _, bindings, _⟩
  · exact child
  · have length := congrArg List.length bindings
    cases length

/-- Marking that same canonical name mutable forces a new narrow capture. -/
theorem mutable_head_run : captureExpr C (.name "se0") mutableHead (narrowHead, 1) {} =
    .ok ((([.of narrowHead.toNCtx (.declLocal .uint (.fresh "se" 1)
      (some (.simple (.local .here))))], .name "se1"),
      (("se1", .val .uint 8) :: narrowHead, 2)), {}) := by
  simp only [captureExpr, synthM, nctx, ctx, ElabM.lift, bind, ReaderT.bind,
    StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, ReaderT.pure,
    StateT.pure, StateT.lift, Except.bind, Except.pure, liftM, monadLift,
    MonadLift.monadLift]
  simp only [RawExpr.isLit, show Var.ofName "se0" = .fresh "se" 0 from rfl,
    Bool.false_or, Bool.false_eq_true, if_false, pure, bind, ReaderT.bind, StateT.bind,
    ReaderT.pure, StateT.pure, StateT.get, ElabM.lift, StateT.lift, Except.bind,
    Except.pure, narrowHead, synth_scalar_cons]
  have force : ((C.rootType "se0").isSome || mutableHead.mutableFreshNames.contains "se0" ||
    mutableHead.inlined.any (fun r => decide (r.1 ≤ 0) && decide (0 < r.2))) = true := rfl
  simp only [read, readThe, MonadReaderOf.read, ReaderT.read, pure, StateT.pure,
    Except.pure, force, if_true, bind, ReaderT.bind, StateT.bind, ReaderT.pure,
    StateT.get, ElabM.lift, StateT.lift, Except.bind]
  rw [synth_scalar_cons C "se0" .uint 8 [] []]
  rfl

/-- Forced recapture preserves uint8, and actual Source declaration and read
inference use precisely that width rather than widening it to uint256. -/
theorem mutable_head_source (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    Context (("se1", .val .uint 8) :: narrowHead)
      [("se1", .int IntTy.u8), ("se0", .int IntTy.u8)] ∧
    (∃ sd, StmtD.inferSimple S (k := .body) [("se0", .int IntTy.u8)]
      (.declVar (.varDecl (.elem (.int false 8 (by decide))) none "se1")
        (.some (.ident "se0"))) = some ⟨[("se1", .int IntTy.u8), ("se0", .int IntTy.u8)], sd⟩) ∧
    ∃ d, Typed.infer (S.at [("se1", .int IntTy.u8), ("se0", .int IntTy.u8)])
      (.ident "se1") = some ⟨.int IntTy.u8, d⟩ := by
  have h := capture_scalar_head_conversion C (.integer IntTy.u8) S [] T R "se0" [] []
    (.int IntTy.u8) (.scalar (.ofKind (.integer IntTy.u8) [] rfl)) .nil rfl
    mutableHead 1 {} _ _ 2 {} mutable_head_run
  rcases h.2.2.2 with ⟨empty, _⟩ | ⟨y, output, _, _, ctx, decision, ident⟩
  · cases empty
  · have name : toString y = "se1" := RawExpr.name.inj output.symm
    rw [name] at ctx decision ident
    rcases decision with ⟨_, decl⟩ | ⟨refused, _⟩
    · exact ⟨ctx, decl, ident⟩
    · cases refused

private theorem address_head_run : captureExpr C (.name "a") { funs := [] } (marked, 1) {} =
    .ok ((([.of marked.toNCtx (.declLocal .uint (.fresh "se" 1)
      (some (.simple (.local .here))))], .name "se1"), (("se1", doubled) :: marked, 2)), {}) := by
  simp only [captureExpr, synthM, nctx, ctx, ElabM.lift, bind, ReaderT.bind,
    StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, ReaderT.pure,
    StateT.pure, StateT.lift, Except.bind, Except.pure, liftM, monadLift,
    MonadLift.monadLift]
  simp only [RawExpr.isLit, show Var.ofName "a" = .user "a" from rfl,
    Bool.false_or, Bool.false_eq_true, if_false, pure, bind, ReaderT.bind, StateT.bind,
    ReaderT.pure, StateT.pure, StateT.get, ElabM.lift, StateT.lift, Except.bind,
    Except.pure, marked, synth_scalar_cons]
  rfl

/-- Erased payability does not make `address payable se1 = a` valid when `a`
is nonpayable: actual capture succeeds, but actual Source declaration refuses. -/
theorem payable_head_refused (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    Outcome C (.name "a") marked 1
      ([.of marked.toNCtx (.declLocal .uint (.fresh "se" 1)
        (some (.simple (.local .here))))], .name "se1") (("se1", doubled) :: marked) 2 ∧
    StmtD.inferSimple S (k := .body) [("a", .address false)]
      (.declVar (.varDecl (.elem .addressPayable) none "se1") (.some (.ident "a"))) = none := by
  have h := capture_scalar_head_conversion C (.address true) S [] T R "a" [("#address", 20)] []
    (.address false) (.scalar (.ofKind (.address false) _ rfl)) .nil rfl
    { funs := [] } 1 {} _ _ 2 {} address_head_run
  refine ⟨h.2.1, ?_⟩
  rcases h.2.2.2 with ⟨empty, _⟩ | ⟨y, output, _, _, _, decision, _⟩
  · cases empty
  · have name : toString y = "se1" := RawExpr.name.inj output.symm
    rw [name] at decision
    rcases decision with ⟨accepted, _⟩ | ⟨_, refused⟩
    · cases accepted
    · exact refused

private def contractDecl : Decl :=
  ⟨.contract, "K", none, true, .contract false "K" .none .nil .nil⟩
private def interfaceDecl : Decl := ⟨.interface, "I", none, true, .interface "I" .nil .nil⟩
private def udvtDecl : Decl := ⟨.udvt, "W", none, true, .udvt "W" (.int false 256 (by decide))⟩
private def nominalS : Source.Ctx :=
  { env := ⟨[contractDecl, interfaceDecl, udvtDecl]⟩, scope := none, locals := [] }
private def udvtTy : STy := .udvt ⟨none, "W"⟩
private def udvtSyntax : Syn .typeName := .userType ⟨"W", []⟩
private def udvtWitness (loc : DataLoc) :
    ErasedWitness C nominalS loc (.named "uint") .uint [] udvtSyntax udvtTy :=
  .udvt ⟨"W", []⟩ "W" none true rfl .uint (.integer false 256 (by decide)) (by
    have narrow : narrowTy? "uint" = none :=
      Solidity.Correctness.Lowering.Total.RawTypeAgreement.narrowTy?_full (Or.inl rfl)
    simp only [elabTyW, valueRows?, narrow]
    rfl)

/-- Contract and interface capture types both erase to address, retaining distinct names. -/
example : ErasedWitness C nominalS .memory (.named "address") .uint addressRows
    (.userType ⟨"K", []⟩) (.contract ⟨none, "K"⟩) :=
  .contract ⟨"K", []⟩ contractDecl rfl (Or.inl rfl) rfl
example : ErasedWitness C nominalS .memory (.named "address") .uint addressRows
    (.userType ⟨"I", []⟩) (.contract ⟨none, "I"⟩) :=
  .contract ⟨"I", []⟩ interfaceDecl rfl (Or.inr rfl) rfl

/-- Erasure composes through fixed and dynamic array layers with exact underlying rows. -/
example : elabTyW C (.array (.fixed (.named "uint") 2)) =
    .ok (.array (.fixed .uint 2), []) :=
  (ErasedWitness.array (.fixed 2 rfl (udvtWitness .storage))).producer C
example : (Syn.array (.array udvtSyntax (.some (num 2))) .none).tys
    nominalS.env nominalS.scope .storage =
      some [.array .storage (.array .storage udvtTy (some 2)) none] :=
  (ErasedWitness.array (.fixed 2 rfl (udvtWitness .storage))).source C

private def udvtParams : Syn (.list .param) :=
  .cons (.param (.array udvtSyntax .none) (some .memory) none) .nil
private def erasedParam : String :=
  Solidity.Correctness.Lowering.Total.FunctionTypeRefs.Entry.key ⟨.array (.named "uint"), some .memory⟩
private def erasedFnWitness (leaf : elabTyW C (.named (fnTyStr [erasedParam] [] true)) =
    .ok (.uint, [("#" ++ fnTyStr [erasedParam] [] true, 0)])) :
    ErasedWitness C nominalS .memory (.named (fnTyStr [erasedParam] [] true)) .uint
      [("#" ++ fnTyStr [erasedParam] [] true, 0)]
      (.fnType udvtParams (some .external) none .nil)
      (.fn true [.array .memory udvtTy none] [] none) :=
  .function (some .external) none
    (.cons (some .memory) (.array ((udvtWitness .memory).spelling C)) .nil)
    .nil rfl rfl leaf

/-- Function components retain Source nominal identity and the raw underlying spelling. -/
example (leaf : elabTyW C (.named (fnTyStr [erasedParam] [] true)) =
    .ok (.uint, [("#" ++ fnTyStr [erasedParam] [] true, 0)])) :
    (Syn.fnType udvtParams (some .external) none (.nil : Syn (.list .param))).tys
      nominalS.env nominalS.scope .memory = some [.fn true [.array .memory udvtTy none] [] none] :=
  (erasedFnWitness leaf).source C
#guard match elabTyW C (.named (fnTyStr [erasedParam] [] true)) with
  | .ok (.uint, rows) => rows == [("#" ++ fnTyStr [erasedParam] [] true, 0)]
  | _ => false

/-- Actual UDVT identifier inference feeds initialized declaration inference. -/
theorem source_udvt_decl : ∃ d, StmtD.inferSimple nominalS (k := .body) [("w", udvtTy)]
    (.declVar (.varDecl udvtSyntax none "se1") (.some (.ident "w"))) =
      some ⟨[("se1", udvtTy), ("w", udvtTy)], d⟩ :=
  (udvtWitness .memory).infer_decl C [("w", udvtTy)] "se1" none rfl
    (d := .loc rfl rfl) rfl rfl rfl

/-- A different UDVT identity is refused. -/
example : StmtD.inferSimple nominalS (k := .body) [("w", .udvt ⟨none, "Other"⟩)]
    (.declVar (.varDecl udvtSyntax none "se1") (.some (.ident "w"))) = none :=
  infer_declInit_conversion_refused nominalS _ "se1" (d := .loc rfl rfl) rfl rfl rfl rfl
/-- UDVT declarations do not implicitly wrap the underlying integer. -/
example : StmtD.inferSimple nominalS (k := .body) [("w", .int IntTy.u256)]
    (.declVar (.varDecl udvtSyntax none "se1") (.some (.ident "w"))) = none :=
  infer_declInit_conversion_refused nominalS _ "se1" (d := .loc rfl rfl) rfl rfl rfl rfl
/-- Integer declarations do not implicitly unwrap a UDVT initializer. -/
example : StmtD.inferSimple nominalS (k := .body) [("w", udvtTy)]
    (.declVar (.varDecl (.elem (.int false 256 (by decide))) none "se1") (.some (.ident "w"))) = none :=
  infer_declInit_conversion_refused nominalS _ "se1" (d := .loc rfl rfl) rfl rfl rfl rfl
/-- The actual inferencer does not implement the separate UDVT wrap judgment. -/
example : Typed.infer nominalS
    (.call (.member (.ident "W") "wrap") (.positional (.cons (num 1) .nil))) = none := rfl
/-- The separate unwrap judgment likewise does not imply actual inference success. -/
example : Typed.infer (nominalS.at [("w", udvtTy)])
    (.call (.member (.ident "W") "unwrap") (.positional (.cons (.ident "w") .nil))) = none := rfl

/-- The resolved UDVT declaration refuses the wrong underlying-component premise. -/
example : nominalS.env.lookupPath nominalS.scope ⟨"W", []⟩ ≠
    [⟨.udvt, "W", none, true, .udvt "W" .bool⟩] := by
  intro h
  cases h

/-- Dynamic mapping keys compose with erased nominal values and retain hash rows. -/
example : elabTyW C (.mapping (.named "bytes") (.named "uint")) =
    .ok (.mapping .uint .uint, hashKeyRows) :=
  (ErasedWitness.bytesMapping (udvtWitness .storage)).producer C
example : (Syn.mapping (.elem .string (by decide)) none udvtSyntax none).tys
    nominalS.env nominalS.scope .storage = some [.mapping (.string .memory) udvtTy] :=
  (ErasedWitness.stringMapping (udvtWitness .storage)).source C

-- Successful integer and Boolean captures retain nonempty, non-kind rows.
#guard match result (.name "n") [("n", .val .uint 256 [("#kept", 3)])] with
  | .ok (.name "se1", ("se1", .val .uint 256 rows) :: _, 2) => rows == [("#kept", 3)]
  | _ => false
#guard match result (.name "b") [("b", .val .bool 256 [("#kept", 3)])] with
  | .ok (.name "se1", ("se1", .val .bool 256 rows) :: _, 2) => rows == [("#kept", 3)]
  | _ => false

example (leaf : elabTyW C (.named "bool") = .ok (.bool, [])) : RetainedBinding (.val .bool 256 [("#kept", 3)]) .bool :=
  .scalar C S (.existing (.atom .boolean .boolean leaf)) (by decide)

example : RetainedBinding (.val .uint 256 [("#kept", 3)]) udvtTy :=
  .scalar C nominalS (udvtWitness .memory) (by decide)

-- The actual duplicate rows from the indexed reference captures above agree
-- at each type position; a changed first width or kind marker fails these equations.
example : RetainedRows (.array .uint) [("[]", 8)] [("[]", 8), ("[]", 8)] := by decide
example : ¬ RetainedRows (.array .uint) [("[]", 8)] [("[]", 16), ("[]", 8)] := by decide
example : ¬ RetainedRows .uint [] [("#address", 20)] := by decide
example (f g : String) (hf : fnTy? f = true) (hg : fnTy? g = true) (hne : f ≠ g) :
    ¬ RetainedRows .uint [("" ++ "#" ++ f, 0), ("" ++ "#" ++ g, 0)]
      [("" ++ "#" ++ g, 0), ("" ++ "#" ++ f, 0)] := by
  intro h
  have eq := congrArg (fun obs => obs.2.2) (h "" (List.mem_singleton_self ""))
  simp only [rowObservation] at eq
  rw [Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.fnRow?_marker "" hf,
    Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.fnRow?_marker "" hg] at eq
  exact hne (Option.some.inj eq)

-- Selected type observations deliberately do not imply `sameShape`.
example : RetainedRows (.array .uint) [("[]", 8)] [("[]", 8), ("[]", 16)] := by decide
#guard !sameShape [("[]", 8)] [("[]", 8), ("[]", 16)]

private theorem marked_scalar_check (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry)
    (S : Source.Ctx) (p : PrimTy) {raw stx τ canonical} (ws : List (String × Nat))
    (witness : ErasedWitness C S .memory raw (.prim p) canonical stx τ)
    (location : Source.locOK τ none true = true)
    (conversion : τ.implicit S.isBase S.mapFree τ = true)
    (inputRows : RetainedRows (.prim p) canonical (("", 256) :: ws))
    (outputRows : RetainedRows (.prim p) canonical
      (("", 256) :: scalarShape C [("f", .val p 256 ws)] (.name "f"))) :
    RetainedContext
      [("se1", .val p 256 (scalarShape C [("f", .val p 256 ws)] (.name "f"))),
       ("f", .val p 256 ws)] [("se1", τ), ("f", τ)] := by
  have ht := synth_scalar_head p "f" 256 ws
  have ho := Outcome.scalar (C := C) (locals := [("f", .val p 256 ws)]) (next := 1)
    p (.simple (.local .here)) ⟨_, ht, rfl⟩ rfl
  have hb := scalar_retained_context_outcome C S [("f", τ)] (T := T) (registry := R)
    (d := .loc rfl rfl) witness ⟨.name "f", rfl⟩ location conversion ht rfl rfl outputRows
    (.cons _ (.scalar C S witness inputRows) .nil) ho
  rcases hb with ⟨empty, _⟩ | ⟨x, hx, _, _, ctx, _, _⟩
  · cases empty
  · have name : toString x = "se1" := RawExpr.name.inj hx.symm
    rw [name] at ctx
    exact ctx


private theorem retained_scalar_check (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry)
    (S : Source.Ctx) (p : PrimTy) {raw stx τ}
    (witness : ErasedWitness C S .memory raw (.prim p) [] stx τ)
    (location : Source.locOK τ none true = true)
    (conversion : τ.implicit S.isBase S.mapFree τ = true) :
    RetainedContext [("se1", .val p 256 [("#kept", 3)]), ("f", .val p 256 [("#kept", 3)])]
      [("se1", τ), ("f", τ)] := by
  have shape : scalarShape C [("f", .val p 256 [("#kept", 3)])] (.name "f") =
      [("#kept", 3)] := by cases p <;> rfl
  have rows : RetainedRows (.prim p) [] [("", 256), ("#kept", 3)] := by cases p <;> decide
  have ctx := marked_scalar_check T R S p [("#kept", 3)] witness location conversion rows
    (by rw [shape]; exact rows)
  rw [shape] at ctx
  exact ctx

theorem nonempty_udvt_context (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    RetainedContext [("se1", .val .uint 256 [("#kept", 3)]), ("f", .val .uint 256 [("#kept", 3)])]
      [("se1", udvtTy), ("f", udvtTy)] :=
  retained_scalar_check T R nominalS .uint (udvtWitness .memory) rfl rfl

example (T : Tables) (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry)
    (leaf : elabTyW C (.named "bool") = .ok (.bool, [])) :
    RetainedContext [("se1", .val .bool 256 [("#kept", 3)]), ("f", .val .bool 256 [("#kept", 3)])]
      [("se1", .bool), ("f", .bool)] :=
  retained_scalar_check T R S .bool (.existing (.atom .boolean .boolean leaf)) rfl rfl

private def nominalRows : List (String × Nat) := [("[][]", 256), ("[][]", 256)]
private theorem nominal_shape_under : shapeUnder nominalRows "[]" = [("[]", 256), ("[]", 256)] := by
  have pref : "[][]".startsWith "[][" = true := by
    rw [show "[][]" = String.mk ['[', ']', '[', ']'] from rfl,
      show "[][" = String.mk ['[', ']', '['] from rfl,
      Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk]
    decide
  have dropped : "[][]".drop "[]".length = "[]" :=
    Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Str.drop_mk ['[', ']', '[', ']'] 2
  simp [shapeUnder, nominalRows, List.filterMap_cons, pref, dropped]

#guard match result (.index (.name "a") (.num 0))
    [("a", .alias (.array (.array .uint)) nominalRows)] with
  | .ok (.name "sp1", ("sp1", .alias (.array .uint) rows) :: _, 2) =>
      rows == [("[]", 256), ("[]", 256)]
  | _ => false
#guard match result (.index (.name "a") (.num 0))
    [("a", .mem (.array (.array .uint)) nominalRows)] with
  | .ok (.name "mv1", ("mv1", .mem (.array .uint) rows) :: _, 2) =>
      rows == [("[]", 256), ("[]", 256)]
  | _ => false

/-- Duplicated retained reference rows and nominal elements enter the actual context bridge. -/
theorem nominal_storage_context (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry)
    (p : SPath C (ECtx.toNCtx [("a", .alias (.array (.array .uint)) nominalRows)]).ctx (.array .uint))
    (synthesis : synth C (ECtx.toNCtx [("a", .alias (.array (.array .uint)) nominalRows)])
      (.index (.name "a") (.num 0)) = .ok (.path (.array .uint) p)) :
    RetainedContext [("sp1", .alias (.array .uint) [("[]", 256), ("[]", 256)]),
      ("a", .alias (.array (.array .uint)) nominalRows)]
      [("sp1", .array .storage udvtTy none), ("a", .array .storage (.array .storage udvtTy none) none)] := by
  let L : List (String × STy) := [("a", .array .storage (.array .storage udvtTy none) none)]
  let a : Syn .expr := .index (.ident "a") (.some (num 0))
  obtain ⟨d, hd⟩ : ∃ d, Typed.infer (nominalS.at L) a =
      some ⟨.array .storage udvtTy none, d⟩ := ⟨_, rfl⟩
  have ho := Outcome.storage (C := C) (next := 1) (.array .uint) p synthesis rfl
  have hc : RetainedContext [("a", .alias (.array (.array .uint)) nominalRows)] L :=
    .cons _ (.storage C nominalS (.array (.array (udvtWitness .storage))) (by decide)) .nil
  have shape : exprShape C [("a", .alias (.array (.array .uint)) nominalRows)]
      (.index (.name "a") (.num 0)) = [("[]", 256), ("[]", 256)] := by
    simp [exprShape, placeShape, widthPath?, Semantics.lookupBy, nominal_shape_under]
  have hb := storage_retained_context_outcome C nominalS L
    (T := T) (registry := R) (.array (udvtWitness .storage))
    ⟨.index (.name "a") (.num 0), hd⟩ synthesis rfl (by decide) (by rw [shape]; decide) hc ho
  rcases hb with ⟨empty, _⟩ | ⟨x, hx, _, _, ctx, _, _⟩
  · cases empty
  · have name : toString x = "sp1" := RawExpr.name.inj hx.symm
    rw [name, shape] at ctx
    exact ctx

/-- Duplicated retained reference rows and nominal elements enter the actual context bridge. -/
theorem nominal_memory_context (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry)
    (p : MPath C (ECtx.toNCtx [("a", .mem (.array (.array .uint)) nominalRows)]).ctx (.array .uint))
    (synthesis : synth C (ECtx.toNCtx [("a", .mem (.array (.array .uint)) nominalRows)])
      (.index (.name "a") (.num 0)) = .ok (.mpath (.array .uint) p)) :
    RetainedContext [("mv1", .mem (.array .uint) [("[]", 256), ("[]", 256)]),
      ("a", .mem (.array (.array .uint)) nominalRows)]
      [("mv1", .array .calldata udvtTy none), ("a", .array .calldata (.array .calldata udvtTy none) none)] := by
  let L : List (String × STy) := [("a", .array .calldata (.array .calldata udvtTy none) none)]
  let a : Syn .expr := .index (.ident "a") (.some (num 0))
  obtain ⟨d, hd⟩ : ∃ d, Typed.infer (nominalS.at L) a =
      some ⟨.array .calldata udvtTy none, d⟩ := ⟨_, rfl⟩
  have ho := Outcome.memory (C := C) (next := 1) (.array .uint) p synthesis rfl
  have hc : RetainedContext [("a", .mem (.array (.array .uint)) nominalRows)] L :=
    .cons _ (.memory C nominalS .calldata (Or.inr rfl) (.array (.array (udvtWitness .calldata))) (by decide)) .nil
  have shape : exprShape C [("a", .mem (.array (.array .uint)) nominalRows)]
      (.index (.name "a") (.num 0)) = [("[]", 256), ("[]", 256)] := by
    simp [exprShape, placeShape, widthPath?, Semantics.lookupBy, nominal_shape_under]
  have hb := memory_retained_context_outcome C nominalS L .calldata (Or.inr rfl)
    (T := T) (registry := R) (.array (udvtWitness .calldata))
    ⟨.index (.name "a") (.num 0), hd⟩ synthesis rfl (by decide) (by rw [shape]; decide) hc ho
  rcases hb with ⟨empty, _⟩ | ⟨x, hx, _, _, ctx, _, _⟩
  · cases empty
  · have name : toString x = "mv1" := RawExpr.name.inj hx.symm
    rw [name, shape] at ctx
    exact ctx

example (T : Tables) (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry)
    (leaf : elabTyW C (.named "uint") = .ok (.uint, [])) :
    RetainedContext [("se1", .val .uint 256 [("#kept", 3)]), ("f", .val .uint 256 [("#kept", 3)])]
      [("se1", .int IntTy.u256), ("f", .int IntTy.u256)] :=
  retained_scalar_check T R S .uint
    (.existing (.atom .uint (.integer false 256 (by decide)) leaf)) rfl rfl


example (T : Tables) (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    RetainedContext [("se1", .val .uint 256 (addressRows ++ addressRows)),
      ("f", .val .uint 256 addressRows)]
      [("se1", .contract ⟨none, "K"⟩), ("f", .contract ⟨none, "K"⟩)] :=
  marked_scalar_check T R nominalS .uint addressRows
    (.contract ⟨"K", []⟩ contractDecl rfl (Or.inl rfl) rfl) rfl rfl (by decide) (by decide)

example (T : Tables) (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    RetainedContext [("se1", .val .uint 256 (addressRows ++ addressRows)),
      ("f", .val .uint 256 addressRows)]
      [("se1", .contract ⟨none, "I"⟩), ("f", .contract ⟨none, "I"⟩)] :=
  marked_scalar_check T R nominalS .uint addressRows
    (.contract ⟨"I", []⟩ interfaceDecl rfl (Or.inr rfl) rfl) rfl rfl (by decide) (by decide)

private theorem observation_double (rows : List (String × Nat)) (key : String) :
    rowObservation (rows ++ rows) key = rowObservation rows key := by
  simp [rowObservation, Solidity.Correctness.Lowering.Total.RawTypeAgreement.lookupBy_append,
    fnRow?, List.findSome?_append, Option.or_self]

private theorem observation_width (rows : List (String × Nat))
    (width : (Semantics.lookupBy "" rows).getD 256 = 256) :
    rowObservation (("", 256) :: rows) "" = rowObservation rows "" := by
  have empty : "".startsWith "#function(" = false := by decide
  simp [rowObservation, Semantics.lookupBy, fnRow?, List.findSome?, width, empty]

private def nominalFnRows : List (String × Nat) := [("#" ++ fnTyStr [erasedParam] [] true, 0)]
#guard match result (.name "f") [("f", .val .uint 256 nominalFnRows)] with
  | .ok (.name "se1", ("se1", .val .uint 256 rows) :: _, 2) => rows == nominalFnRows ++ nominalFnRows
  | _ => false

private theorem nominal_fn_shape :
    scalarShape C [("f", .val .uint 256 nominalFnRows)] (.name "f") = nominalFnRows ++ nominalFnRows := by
  have read : fnRow? nominalFnRows "" = some (fnTyStr [erasedParam] [] true) := by
    simpa [nominalFnRows] using Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.fnRow?_marker ""
      (Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.fnTy?_fnTyStr [erasedParam] [] true) 0 []
  have query : (rawFnTyOfExpr? C [("f", .val .uint 256 nominalFnRows)] (.name "f")).orElse
      (fun _ => fnTyOfExpr C [("f", .val .uint 256 nominalFnRows)] (.name "f")) =
      some (fnTyStr [erasedParam] [] true) := by
    change (fnRow? nominalFnRows "").orElse _ = _
    rw [read]
    rfl
  simp only [Option.orElse_eq_or] at query
  have bytes : bytesOf? C [("f", .val .uint 256 nominalFnRows)] (.name "f") = none := by decide
  have address : markOf? C [("f", .val .uint 256 nominalFnRows)] "#address" (.name "f") = none := by decide
  have enumeration : markOf? C [("f", .val .uint 256 nominalFnRows)] "#enum" (.name "f") = none := by decide
  simp [scalarShape, query, bytes, address, enumeration, widthPath?, localShape,
    Semantics.lookupBy, Id.run, pure]
  rfl

theorem nominal_function_context (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry)
    (leaf : elabTyW C (.named (fnTyStr [erasedParam] [] true)) = .ok (.uint, nominalFnRows))
    :
    RetainedContext [("se1", .val .uint 256 (nominalFnRows ++ nominalFnRows)),
      ("f", .val .uint 256 nominalFnRows)]
      [("se1", .fn true [.array .memory udvtTy none] [] none),
       ("f", .fn true [.array .memory udvtTy none] [] none)] := by
  have shape := nominal_fn_shape
  have inputRows : RetainedRows .uint nominalFnRows (("", 256) :: nominalFnRows) := by
    intro key hk
    have : key = "" := by simpa [metadataPositions] using hk
    subst key
    exact (observation_width _ (by decide)).symm
  have outputRows : RetainedRows .uint nominalFnRows (("", 256) :: (nominalFnRows ++ nominalFnRows)) := by
    intro key hk
    have : key = "" := by simpa [metadataPositions] using hk
    subst key
    rw [observation_width _ (by decide), observation_double]
  have ctx := marked_scalar_check T R nominalS .uint nominalFnRows (erasedFnWitness leaf) rfl rfl inputRows
    (by rw [shape]; exact outputRows)
  rw [shape] at ctx
  exact ctx

/-- The generic theorem discharges actual producer and child obligations for `1 + 2`. -/
example (T : Tables) : RationalDeclResult S [] "se1" IntTy.u256 rationalSumSyntax ∧
    RetainedContext [("se1", .val .uint 256 [])] [("se1", .int IntTy.u256)] := by
  obtain ⟨a, spelling, _, branch⟩ :=
    (capture_rational_correspondence C S [] T rationalSum (an := 3) (ad := 1)
      rfl rational_sum_run).2.2.2
  have canonical : T.expr rationalSum = some rationalSumSyntax := rfl
  cases Option.some.inj (spelling.symm.trans canonical)
  rcases branch with ⟨impossible, _, _⟩ | ⟨signed, _, bindings, _, _, ctx, _, decl⟩
  · cases impossible
  · cases signed
    · exact ⟨decl, ctx .nil⟩
    · cases bindings

/-- Signed fresh capture consumes the same general correspondence, without a child premise. -/
example (T : Tables) : RationalDeclResult S [] "se1" signed256 rationalDifferenceSyntax ∧
    RetainedContext [("se1", .val .int 256 [])] [("se1", .int signed256)] := by
  obtain ⟨a, spelling, _, branch⟩ :=
    (capture_rational_correspondence C S [] T rationalDifference (an := -1) (ad := 1)
      rfl rational_difference_run).2.2.2
  have canonical : T.expr rationalDifference = some rationalDifferenceSyntax := rfl
  cases Option.some.inj (spelling.symm.trans canonical)
  rcases branch with ⟨impossible, _, _⟩ | ⟨signed, _, bindings, _, _, ctx, _, decl⟩
  · cases impossible
  · cases signed
    · cases bindings
    · exact ⟨decl, ctx .nil⟩

-- Positive value does not imply unsigned synthesis: nested negation retains int256.
#guard match result (.unop .neg (.unop .neg (.num 1))) [] with
  | .ok (.name "se1", [("se1", .val .int 256 [])], 2) => true
  | _ => false
-- The producer can capture this int256 expression while Source refuses its initializer.
#guard match result (.unop .neg (.unop .neg (.num (2^255)))) [] with
  | .ok (.name "se1", [("se1", .val .int 256 [])], 2) => true
  | _ => false
#guard (StmtD.inferSimple S (k := .body) []
  (.declVar (.varDecl (.elem (.int true 256 (by decide))) none "se1")
    (.some (.unaryPrefix .neg (.unaryPrefix .neg (num (2^255))))))).isNone
-- Bounded Source intermediates may refuse an expression whose final raw value is zero.
#guard match result (.binop .sub (.binop .add (.num (2^4097)) (.num 0)) (.num (2^4097))) [] with
  | .ok (.name "se1", [("se1", .val .uint 256 [])], 2) => true
  | _ => false
#guard (Typed.infer S (.addSub .sub (.addSub .add (num (2^4097)) (num 0)) (num (2^4097)))).isNone


/-- Actual nonempty-metadata capture used by the Source/context consumers below. -/
private theorem metadata_head_run (p : PrimTy) (bits : Nat) :
    captureExpr C (.name "f") { funs := [] } ([("f", .val p bits [("#kept", 3)])], 1) {} =
      .ok ((([.of (ECtx.toNCtx [("f", .val p bits [("#kept", 3)])])
        (.declLocal p (.fresh "se" 1) (some (.simple (.local .here))))], .name "se1"),
        ([("se1", .val p bits (scalarShape C [("f", .val p bits [("#kept", 3)])] (.name "f"))),
          ("f", .val p bits [("#kept", 3)])], 2)), {}) := by
  simp only [captureExpr, synthM, nctx, ctx, ElabM.lift, bind, ReaderT.bind,
    StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, ReaderT.pure,
    StateT.pure, StateT.lift, Except.bind, Except.pure, liftM, monadLift,
    MonadLift.monadLift]
  simp only [RawExpr.isLit, show Var.ofName "f" = .user "f" from rfl,
    Bool.false_or, Bool.false_eq_true, if_false, pure, bind, ReaderT.bind, StateT.bind,
    ReaderT.pure, StateT.pure, StateT.get, ElabM.lift, StateT.lift, Except.bind,
    Except.pure, synth_scalar_cons]
  cases p <;> rfl

/-- Actual producer and type-leaf computations discharge the correspondence premises. -/
example (S : Source.Ctx) (T : Tables) (registry : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    RetainedContext [("se1", .val .bool 256 [("#kept", 3)]), ("f", .val .bool 256 [("#kept", 3)])]
      [("se1", .bool), ("f", .bool)] ∧
    ∃ sd, Source.StmtD.inferSimple S (k := .body) [("f", .bool)]
      (.declVar (.varDecl (.elem .bool) none "se1") (.some (.ident "f"))) =
        some ⟨[("se1", .bool), ("f", .bool)], sd⟩ := by
  have h := capture_scalar_head_retained C .boolean S [] T registry
    "f" [("#kept", 3)] [] (metadata_head_run .bool 256)
  rcases h.2.2.2.2.2 with kept | ⟨_, _, _, _, ctx, decl, _⟩
  · cases kept.1
  · have input : RetainedBinding (.val .bool 256 [("#kept", 3)]) .bool :=
      .scalar C S (.existing (.atom .boolean .boolean (by
        have narrow : narrowTy? "bool" = none := by
          rw [Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.narrowTy?_mk "bool".data]; rfl
        simp only [elabTyW, valueRows?, narrow]
        rfl))) (by decide)
    exact ⟨ctx input .nil, decl⟩

/-- Actual producer and type-leaf computations discharge the correspondence premises. -/
example (S : Source.Ctx) (T : Tables) (registry : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    RetainedContext [("se1", .val .uint 8 [("#kept", 3)]), ("f", .val .uint 8 [("#kept", 3)])]
      [("se1", .int Source.IntTy.u8), ("f", .int Source.IntTy.u8)] ∧
    ∃ sd, Source.StmtD.inferSimple S (k := .body) [("f", .int Source.IntTy.u8)]
      (.declVar (.varDecl (.elem (.int false 8 (by decide))) none "se1") (.some (.ident "f"))) =
        some ⟨[("se1", .int Source.IntTy.u8), ("f", .int Source.IntTy.u8)], sd⟩ := by
  have h := capture_scalar_head_retained C (.integer Source.IntTy.u8) S [] T registry
    "f" [("#kept", 3)] [] (metadata_head_run .uint 8)
  rcases h.2.2.2.2.2 with kept | ⟨_, _, _, _, ctx, decl, _⟩
  · cases kept.1
  · have input : RetainedBinding (.val .uint 8 [("#kept", 3)]) (.int Source.IntTy.u8) :=
      .scalar C S (.existing (.atom (.integer false 8 (by decide))
        (.integer false 8 (by decide)) (by
          change elabTyW C (.named "uint8") = .ok (.uint, [("", 8)])
          have narrow : narrowTy? "uint8" = some (.uint, 8) := by
            rw [Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.narrowTy?_mk "uint8".data]; rfl
          simp only [elabTyW, valueRows?, narrow]
          rfl))) (by decide)
    exact ⟨ctx input .nil, decl⟩
-- A canonical capture spelling keeps nonempty metadata unchanged.
#guard match result (.name "se0") [("se0", .val .bool 256 [("#kept", 3)])] with
  | .ok (.name "se0", [("se0", .val .bool 256 [("#kept", 3)])], 1) => true
  | _ => false
-- Inconsistent Boolean/address metadata still captures; decoder refusal is not Source refusal.
#guard match result (.name "b") [("b", .val .bool 256 [("#address", 20)])] with
  | .ok (.name "se1", ("se1", .val .bool 256 rows) :: _, 2) =>
      rows == [("#address", 20), ("#address", 20)]
  | _ => false
example : localTyB (.val .bool 256 [("#address", 20), ("#address", 20)]) = none := rfl
example (S : Source.Ctx) : ∃ sd, Source.StmtD.inferSimple S (k := .body) [("b", .bool)]
    (.declVar (.varDecl (.elem .bool) none "se1") (.some (.ident "b"))) =
      some ⟨[("se1", .bool), ("b", .bool)], sd⟩ := by
  obtain ⟨d, child⟩ := infer_capture S [] "b" .bool (Syn.ident "b").nodes.length
  exact ScalarKind.boolean.infer_decl_conversion S [("b", .bool)] "se1" child rfl

-- Named references preserve duplicates and unprefixed rows that shapeUnder would drop.
private def referenceHeadRows : List (String × Nat) := [("[]", 256), ("[]", 256), ("kept", 7)]
#guard match result (.name "a") [("a", .alias (.array .uint) referenceHeadRows)] with
  | .ok (.name "a", locals, 1) => locals == [("a", .alias (.array .uint) referenceHeadRows)]
  | _ => false
#guard match result (.name "a") [("a", .mem (.array .uint) referenceHeadRows)] with
  | .ok (.name "a", locals, 1) => locals == [("a", .mem (.array .uint) referenceHeadRows)]
  | _ => false
example : synth C (ECtx.toNCtx [("a", .mem (.mapping .uint .uint) referenceHeadRows)])
    (.name "a") = .error "a is a memory local of a type that holds a mapping" :=
  synth_mem_cons_refused C "a" (.mapping .uint .uint) referenceHeadRows [] rfl

-- A canonical fresh-name early return precedes memory-map refusal.
#guard match result (.name "a") [("a", .mem (.mapping .uint .uint) referenceHeadRows)] with
  | .error _ => true | .ok _ => false
#guard match result (.name "mv0") [("mv0", .mem (.mapping .uint .uint) referenceHeadRows)] with
  | .ok (.name "mv0", locals, 1) => locals == [("mv0", .mem (.mapping .uint .uint) referenceHeadRows)]
  | _ => false
#guard match (captureExpr C (.name "mv0")).runFrom
  { funs := [], mutableFreshNames := ["mv0"] }
  ([("mv0", .mem (.mapping .uint .uint) referenceHeadRows)], 1) with
  | .error _ => true | .ok _ => false

/-- The actual retained alias run supplies child inference; nominal identity stays in the context. -/
example : RetainedContext [("a", .alias (.array .uint) referenceHeadRows)]
    [("a", .array .storage udvtTy none)] ∧
    ∃ d, Typed.infer (nominalS.at [("a", .array .storage udvtTy none)]) (.ident "a") =
      some ⟨.array .storage udvtTy none, d⟩ := by
  have input : RetainedContext [("a", .alias (.array .uint) referenceHeadRows)]
      [("a", .array .storage udvtTy none)] :=
    .cons _ (.storage C nominalS (.array (udvtWitness .storage)) (by decide)) .nil
  have h := capture_alias_head_correspondence C nominalS [] "a" (.array .uint)
    referenceHeadRows [] (.array .storage udvtTy none) input { funs := [] } 1 {}
    ([], .name "a") [("a", .alias (.array .uint) referenceHeadRows)] 1 {}
    (capture_alias_head C "a" (.array .uint) referenceHeadRows [] { funs := [] } 1 {})
  exact h.2.2.2.2

/-- The actual retained mem run supplies child inference; nominal identity stays in the context. -/
example : RetainedContext [("a", .mem (.array .uint) referenceHeadRows)]
    [("a", .array .calldata udvtTy none)] ∧
    ∃ d, Typed.infer (nominalS.at [("a", .array .calldata udvtTy none)]) (.ident "a") =
      some ⟨.array .calldata udvtTy none, d⟩ := by
  have input : RetainedContext [("a", .mem (.array .uint) referenceHeadRows)]
      [("a", .array .calldata udvtTy none)] :=
    .cons _ (.memory C nominalS .calldata (Or.inr rfl) (.array (udvtWitness .calldata)) (by decide)) .nil
  have h := capture_mem_head_correspondence C nominalS [] "a" (.array .uint)
    referenceHeadRows [] (.array .calldata udvtTy none) input { funs := [] } 1 {} rfl
    ([], .name "a") [("a", .mem (.array .uint) referenceHeadRows)] 1 {}
    (capture_mem_head C "a" (.array .uint) referenceHeadRows [] { funs := [] } 1 {} rfl)
  exact h.2.2.2.2


example {out locals next memo}
    (run : captureExpr C (.name "mv0") { funs := [] }
      ([("mv0", .mem (.mapping .uint .uint) referenceHeadRows)], 1) {} =
        .ok ((out, (locals, next)), memo)) :
    out = ([], .name "mv0") ∧ locals = [("mv0", .mem (.mapping .uint .uint) referenceHeadRows)] ∧
      next = 1 ∧ memo = {} :=
  capture_mem_head_success C "mv0" (.mapping .uint .uint) referenceHeadRows [] { funs := [] } 1 {} run

/-- The indexed storage producer, synthesis child, declaration and retained context
are all discharged here; no successful child equation is an input. -/
theorem nominal_storage_capture_actual (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    ∃ prog, captureExpr C (.index (.name "a") (.num 0)) { funs := [] }
      ([("a", .alias (.array (.array .uint)) nominalRows)], 1) {} =
        .ok (((prog, .name "sp1"),
          ([("sp1", .alias (.array .uint) [("[]", 256), ("[]", 256)]),
            ("a", .alias (.array (.array .uint)) nominalRows)], 2)), {}) ∧
    RetainedContext [("sp1", .alias (.array .uint) [("[]", 256), ("[]", 256)]),
      ("a", .alias (.array (.array .uint)) nominalRows)]
      [("sp1", .array .storage udvtTy none), ("a", .array .storage (.array .storage udvtTy none) none)] ∧
    (∃ sd, Source.StmtD.inferSimple nominalS (k := .body)
      [("a", .array .storage (.array .storage udvtTy none) none)]
      (.declVar (.varDecl (.array (.userType ⟨"W", []⟩) .none) (some .storage) "sp1")
        (.some (.index (.ident "a") (.some (num 0))))) =
      some ⟨[("sp1", .array .storage udvtTy none),
        ("a", .array .storage (.array .storage udvtTy none) none)], sd⟩) ∧
    ∃ d, Typed.infer (nominalS.at [("sp1", .array .storage udvtTy none),
      ("a", .array .storage (.array .storage udvtTy none) none)]) (.ident "sp1") =
        some ⟨.array .storage udvtTy none, d⟩ := by
  refine ⟨[.of (ECtx.toNCtx [("a", .alias (.array (.array .uint)) nominalRows)])
    (.declStorage (.array .uint) (.fresh "sp" 1)
      (some (.path (.loc (.index (.arr .dyn) (.alias .here)
        (.simple (.lit 0 (by decide))))))))], ?_, nominal_storage_context T R _
    (synth_alias_index_zero C "a" (.array .uint) nominalRows []), ?_, ?_⟩
  · have shape : exprShape C [("a", .alias (.array (.array .uint)) nominalRows)]
        (.index (.name "a") (.num 0)) = [("[]", 256), ("[]", 256)] := by
      simp [exprShape, placeShape, widthPath?, Semantics.lookupBy, nominal_shape_under]
    rw [← shape]
    simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get, pure, liftM, monadLift, MonadLift.monadLift]
    simp only [RawExpr.isLit, Bool.false_or, Bool.false_eq_true, if_false,
      pure, bind, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
      StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure,
      synth_alias_index_zero]
    rfl
  · obtain ⟨d, hd⟩ : ∃ d, Typed.infer
        (nominalS.at [("a", .array .storage (.array .storage udvtTy none) none)])
        (.index (.ident "a") (.some (num 0))) = some ⟨.array .storage udvtTy none, d⟩ := ⟨_, rfl⟩
    exact (ErasedWitness.array (udvtWitness .storage)).infer_decl C _ "sp1"
      (some .storage) rfl hd rfl (by decide)
  · exact infer_capture nominalS _ "sp1" (.array .storage udvtTy none) (Syn.ident "sp1").nodes.length

/-- The memory counterpart retains the original calldata Source location. -/
theorem nominal_memory_capture_actual (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    ∃ prog, captureExpr C (.index (.name "a") (.num 0)) { funs := [] }
      ([("a", .mem (.array (.array .uint)) nominalRows)], 1) {} =
        .ok (((prog, .name "mv1"),
          ([("mv1", .mem (.array .uint) [("[]", 256), ("[]", 256)]),
            ("a", .mem (.array (.array .uint)) nominalRows)], 2)), {}) ∧
    RetainedContext [("mv1", .mem (.array .uint) [("[]", 256), ("[]", 256)]),
      ("a", .mem (.array (.array .uint)) nominalRows)]
      [("mv1", .array .calldata udvtTy none), ("a", .array .calldata (.array .calldata udvtTy none) none)] ∧
    (∃ sd, Source.StmtD.inferSimple nominalS (k := .body)
      [("a", .array .calldata (.array .calldata udvtTy none) none)]
      (.declVar (.varDecl (.array (.userType ⟨"W", []⟩) .none) (some .calldata) "mv1")
        (.some (.index (.ident "a") (.some (num 0))))) =
      some ⟨[("mv1", .array .calldata udvtTy none),
        ("a", .array .calldata (.array .calldata udvtTy none) none)], sd⟩) ∧
    ∃ d, Typed.infer (nominalS.at [("mv1", .array .calldata udvtTy none),
      ("a", .array .calldata (.array .calldata udvtTy none) none)]) (.ident "mv1") =
        some ⟨.array .calldata udvtTy none, d⟩ := by
  refine ⟨[.of (ECtx.toNCtx [("a", .mem (.array (.array .uint)) nominalRows)])
    (.declMem (.array .uint) (.fresh "mv" 1)
      (some (.alias (.loc (.index .dyn (.var .here rfl)
        (.simple (.lit 0 (by decide))))))) rfl rfl)], ?_, nominal_memory_context T R _
    (synth_mem_index_zero C "a" (.array .uint) nominalRows [] rfl), ?_, ?_⟩
  · have shape : exprShape C [("a", .mem (.array (.array .uint)) nominalRows)]
        (.index (.name "a") (.num 0)) = [("[]", 256), ("[]", 256)] := by
      simp [exprShape, placeShape, widthPath?, Semantics.lookupBy, nominal_shape_under]
    rw [← shape]
    simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get, pure, liftM, monadLift, MonadLift.monadLift]
    simp only [RawExpr.isLit, Bool.false_or, Bool.false_eq_true, if_false,
      pure, bind, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
      StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure,
      synth_mem_index_zero C "a" (.array .uint) nominalRows [] rfl]
    rfl
  · obtain ⟨d, hd⟩ : ∃ d, Typed.infer
        (nominalS.at [("a", .array .calldata (.array .calldata udvtTy none) none)])
        (.index (.ident "a") (.some (num 0))) = some ⟨.array .calldata udvtTy none, d⟩ := ⟨_, rfl⟩
    exact (ErasedWitness.array (udvtWitness .calldata)).infer_decl C _ "mv1"
      (some .calldata) rfl hd rfl (by decide)
  · exact infer_capture nominalS _ "mv1" (.array .calldata udvtTy none) (Syn.ident "mv1").nodes.length

-- A fresh declaration collision still refuses the indexed producer.
#guard match result (.index (.name "sp1") (.num 0))
    [("sp1", .alias (.array (.array .uint)) nominalRows)] with
  | .error _ => true | .ok _ => false
#guard match result (.index (.name "mv1") (.num 0))
    [("mv1", .mem (.array (.array .uint)) nominalRows)] with
  | .error _ => true | .ok _ => false

/-- Canonical mapping bypass keeps its output and reads the supplied Source head.
This does not assert a retained memory-mapping type relation. -/
example (σ : STy) {out locals next memo}
    (run : captureExpr C (.name "mv0") { funs := [] }
      ([("mv0", .mem (.mapping .uint .uint) referenceHeadRows)], 1) {} =
        .ok ((out, (locals, next)), memo)) :
    out = ([], .name "mv0") ∧
      ∃ d, Typed.infer (S.at [("mv0", σ)]) (.ident "mv0") = some ⟨σ, d⟩ := by
  have h := capture_mem_head_success_correspondence C S [] "mv0" (.mapping .uint .uint)
    referenceHeadRows [] σ { funs := [] } 1 {} run
  exact ⟨h.1, h.2.2.2.2.1⟩

/-- These controls execute the complete measured statement producer, including
both shape checks, preprocessing, hoisting and final reference rebinding. -/
private def referenceAssignment (x y : String) (left right : LocalTy) :
    Except String (SProg C × ECtx × Nat) :=
  (elabStmtPV2 (ElabV2.rank C) C (.assign (.name x) (.name y))).runFrom
    { funs := [] } ([(x, left), (y, right)], 1)

private def assignmentRows : List (String × Nat) := [("[]", 256), ("[]", 256)]

private def referenceRebind {Γ Γ'} (s : Stmt C Γ Γ') : Option (Bool × Nat × Nat) :=
  match s with
  | .rebind dst (.path (.alias src)) => some (false, dst.toNat, src.toNat)
  | .rebindMem dst (.alias (.var src _)) => some (true, dst.toNat, src.toNat)
  | _ => none

#guard match referenceAssignment "a" "b" (.alias (.array .uint) assignmentRows)
    (.alias (.array .uint) assignmentRows) with
  | .ok ([stmt], locals, next) =>
    referenceRebind stmt.s == some (false, 0, 1) && next == 1 &&
      locals == [("a", .alias (.array .uint) assignmentRows), ("b", .alias (.array .uint) assignmentRows)]
  | _ => false
#guard match referenceAssignment "a" "b" (.mem (.array .uint) assignmentRows)
    (.mem (.array .uint) assignmentRows) with
  | .ok ([stmt], locals, next) =>
    referenceRebind stmt.s == some (true, 0, 1) && next == 1 &&
      locals == [("a", .mem (.array .uint) assignmentRows), ("b", .mem (.array .uint) assignmentRows)]
  | _ => false

-- Lookup observations agree, but a conflicting duplicate still refuses assignment.
example : RetainedRows (.array .uint) assignmentRows [("[]", 256), ("[]", 8)] := by decide
#guard match referenceAssignment "a" "b" (.alias (.array .uint) assignmentRows)
    (.alias (.array .uint) [("[]", 256), ("[]", 8)]) with
  | .error _ => true | .ok _ => false
#guard match referenceAssignment "a" "b" (.mem (.array .uint) assignmentRows)
    (.mem (.array .uint) [("[]", 256), ("[]", 8)]) with
  | .error _ => true | .ok _ => false

private def assignmentV : Decl := ⟨.udvt, "V", none, true, .udvt "V" (.int false 256 (by decide))⟩
private def assignmentS : Source.Ctx := { nominalS with env := ⟨[udvtDecl, assignmentV]⟩ }

/-- Both distinct nominal interpretations have actual declaration witnesses in
this environment, despite erasing to the same intrinsic array and rows. -/
example : RetainedContext
    [("a", .alias (.array .uint) assignmentRows), ("b", .alias (.array .uint) assignmentRows)]
    [("a", .array .storage udvtTy none), ("b", .array .storage (.udvt ⟨none, "V"⟩) none)] := by
  have w := ErasedWitness.udvt (C := C) (S := assignmentS) (loc := .storage)
    ⟨"W", []⟩ "W" none true rfl .uint (.integer false 256 (by decide))
    ((udvtWitness .storage).producer C)
  have v := ErasedWitness.udvt (C := C) (S := assignmentS) (loc := .storage)
    ⟨"V", []⟩ "V" none true rfl .uint (.integer false 256 (by decide))
    ((udvtWitness .storage).producer C)
  exact .cons _ (.storage C assignmentS (.array w) (by decide))
    (.cons _ (.storage C assignmentS (.array v) (by decide)) .nil)

example : ∃ d, Typed.infer
    (assignmentS.at [("a", .array .storage udvtTy none), ("b", .array .storage udvtTy none)])
    (.assign .assign (.ident "a") (.ident "b")) = some ⟨.array .storage udvtTy none, d⟩ := ⟨_, rfl⟩
-- The same successful intrinsic assignment does not establish nominal conversion.
example : Typed.infer
    (assignmentS.at [("a", .array .storage udvtTy none),
      ("b", .array .storage (.udvt ⟨none, "V"⟩) none)])
    (.assign .assign (.ident "a") (.ident "b")) = none := rfl

-- Distinct raw spellings can select the same intrinsic slot. No injectivity is assumed.
#guard match referenceAssignment "sp1" "sp01" (.alias (.array .uint) assignmentRows)
    (.alias (.array .bool) assignmentRows) with
  | .ok ([stmt], _, next) =>
    referenceRebind stmt.s == some (false, 0, 0) && next == 1
  | _ => false
example : Typed.infer
    (S.at [("sp1", .array .storage (.int IntTy.u256) none), ("sp01", .array .storage .bool none)])
    (.assign .assign (.ident "sp1") (.ident "sp01")) = none := rfl
/-- Actual scalar UDVT capture retains metadata and nominal inference;
the same initializer refuses an underlying-integer declaration. -/
theorem nominal_scalar_capture_actual (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    ∃ prog, captureExpr C (.name "f") { funs := [] }
      ([("f", .val .uint 256 [("#kept", 3)])], 1) {} =
        .ok (((prog, .name "se1"),
          ([("se1", .val .uint 256 [("#kept", 3)]),
            ("f", .val .uint 256 [("#kept", 3)])], 2)), {}) ∧
    ErasedSpelling C nominalS (.named "uint") udvtSyntax ∧
    RetainedContext
      [("se1", .val .uint 256 [("#kept", 3)]),
       ("f", .val .uint 256 [("#kept", 3)])]
      [("se1", udvtTy), ("f", udvtTy)] ∧
    (∃ sd, StmtD.inferSimple nominalS (k := .body) [("f", udvtTy)]
      (.declVar (.varDecl udvtSyntax none "se1") (.some (.ident "f"))) =
        some ⟨[("se1", udvtTy), ("f", udvtTy)], sd⟩) ∧
    (∃ d, Typed.infer (nominalS.at [("se1", udvtTy), ("f", udvtTy)])
      (.ident "se1") = some ⟨udvtTy, d⟩) ∧
    StmtD.inferSimple nominalS (k := .body) [("f", udvtTy)]
      (.declVar (.varDecl (.elem (.int false 256 (by decide))) none "se1")
        (.some (.ident "f"))) = none := by
  obtain ⟨d, child⟩ := infer_capture nominalS [] "f" udvtTy
    (Syn.ident "f").nodes.length
  have shape :
      scalarShape C [("f", .val .uint 256 [("#kept", 3)])] (.name "f") =
        [("#kept", 3)] := rfl
  refine ⟨[.of (ECtx.toNCtx [("f", .val .uint 256 [("#kept", 3)])])
    (.declLocal .uint (.fresh "se" 1) (some (.simple (.local .here))))],
    ?_, (udvtWitness .memory).spelling C, nonempty_udvt_context T R, ?_, ?_, ?_⟩
  · simpa only [shape] using metadata_head_run .uint 256
  · exact (udvtWitness .memory).infer_decl C [("f", udvtTy)] "se1"
      none rfl child rfl rfl
  · exact infer_capture nominalS [("f", udvtTy)] "se1" udvtTy
      (Syn.ident "se1").nodes.length
  · exact infer_declInit_conversion_refused nominalS [("f", udvtTy)] "se1"
      rfl rfl child rfl

end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture
