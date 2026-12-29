import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.ProducerPower.UnsignedWriteback

/-! Execution controls for the actual transparent unsigned entry. These do not
identify opaque public selection or equate Source names with parsed slots. -/
namespace Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerPower.UnsignedEntry
open Solidity.Correctness.Lowering.Sim.UncheckedV2
open Solidity.Lowering.V07
local instance : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"
private def C : Contract := { vars := [] }

private def executeEntry (names : ECtx) (destination base exponent : String)
    (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (state : State C names.toNCtx.ctx) :
    Except String (Except String (TRes (Sigma (Out C state.H))) × (ECtx × Nat) × CallMemo) :=
  (elabStmtPWith C (elabRecCore C ())
    (.assign (.name destination) (.binop .powW (.name base) (.name exponent)))
    {scope with unchecked := true} (names, counter) memo).map
    (fun ((P, snapshot), cache) =>
      ((SProg.chain (C := C) names.toNCtx.names names.toNCtx.ctx P).map
        (fun ⟨ctx, code⟩ => (code.run state).map
          (fun output => (⟨ctx, output⟩ : Sigma (Out C state.H)))), snapshot, cache))

/-- Actual transparent-entry placement and execution wrap 20 squared to 144
at uint8, retaining all other runtime fields and the arbitrary compiler memo. -/
example (rd ra rb : List (String × Nat)) (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (state : State C []) :
    let names : ECtx := [("z", .val .uint 8 rd), ("a", .val .uint 8 ra), ("b", .val .uint 8 rb)]
    executeEntry names "z" "a" "b" scope counter memo
      (((state.push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .uint)
        ⟨20, by decide⟩).push (t := .val .uint) ⟨0, by decide⟩) =
      .ok (.ok (.ok (⟨names.toNCtx.ctx,
        ⟨((state.push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .uint)
          ⟨20, by decide⟩).push (t := .val .uint) ⟨144, by decide⟩,
          List.prefix_refl _⟩⟩ : Sigma (Out C state.H))), (names, counter), memo) := by
  dsimp only [executeEntry]
  rw [ProducerPower.unsigned_entry_execute_v2 C
    [("z", .val .uint 8 rd), ("a", .val .uint 8 ra), ("b", .val .uint 8 rb)]
    "z" "a" "b" 8 8 8 counter (by decide) ra rd rb rfl rfl rfl
    .here (.there .here) (.there (.there .here)) rfl rfl rfl rfl rfl rfl {scope with unchecked := true} memo rfl _]
  rfl

/-- All three names may coincide at any supported width: both reads use the
original value, and the complete result is the width-wrapped self power. -/
example {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (st : Source.St E)
    (width : Nat) (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (x : Int) (hx : (UnsignedNarrowing.ty width valid).lo ≤ x ∧
      x ≤ (UnsignedNarrowing.ty width valid).hi)
    (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (state : State C []) :
    let t := UnsignedNarrowing.ty width valid
    let names : ECtx := [("a", .val .uint width)]
    executeEntry names "a" "a" "a" scope counter memo
      (state.push (t := .val .uint) (integerValue t x hx)) =
      .ok (.ok (.ok (⟨names.toNCtx.ctx,
        ⟨state.push (t := .val .uint) (integerValue t (t.wrap (x^x.toNat)) (t.wrap_mem _)),
          List.prefix_refl _⟩⟩ : Sigma (Out C state.H))), (names, counter), memo) := by
  dsimp only [executeEntry]
  rw [ProducerPower.unsigned_entry_result_v2 G F st C [("a", .val .uint width)]
    "a" "a" "a" width width width counter valid [] [] [] rfl rfl rfl
    .here .here .here rfl rfl rfl rfl rfl rfl {scope with unchecked := true} memo rfl _ width valid x x hx hx rfl rfl]
  rw [ProducerPower.unsigned_power_fit C [("a", .val .uint width)] "a" "a" width width [] rfl]
  split <;> simp only [Nat.lt_irrefl, ↓reduceIte] <;> rfl

/-- The canonical destination updates its own slot and preserves the padded operand. -/
example (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (state : State C []) :
    let names : ECtx := [("se01", .val .uint 8), ("se1", .val .uint 8), ("b", .val .uint 8)]
    executeEntry names "se1" "se01" "b" scope counter memo
      (((state.push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .uint)
        ⟨5, by decide⟩).push (t := .val .uint) ⟨3, by decide⟩) =
      .ok (.ok (.ok (⟨names.toNCtx.ctx,
        ⟨((state.push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .uint)
          ⟨9, by decide⟩).push (t := .val .uint) ⟨3, by decide⟩,
          List.prefix_refl _⟩⟩ : Sigma (Out C state.H))), (names, counter), memo) := by
  dsimp only [executeEntry]
  rw [ProducerPower.unsigned_entry_execute_v2 C
    [("se01", .val .uint 8), ("se1", .val .uint 8), ("b", .val .uint 8)]
    "se1" "se01" "b" 8 8 8 counter (by decide) [] [] [] rfl rfl rfl
    (.there .here) .here (.there (.there .here)) rfl rfl rfl rfl rfl rfl {scope with unchecked := true} memo rfl _]
  rfl

/-- Fit refusal remains in the elaboration layer, before any runtime update. -/
example (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (state : State C [.val .uint, .val .uint, .val .uint]) :
    executeEntry [("z", .val .uint 8), ("a", .val .uint 16), ("b", .val .uint 8)]
      "z" "a" "b" scope counter memo state =
      .error "a uint16 where a uint8 is expected: write uint8(…)" := by
  dsimp only [executeEntry]
  rw [ProducerPower.unsigned_entry_execute_v2 C
    [("z", .val .uint 8), ("a", .val .uint 16), ("b", .val .uint 8)]
    "z" "a" "b" 16 8 8 counter (by decide) [] [] [] rfl rfl rfl
    .here (.there .here) (.there (.there .here)) rfl rfl rfl rfl rfl rfl {scope with unchecked := true} memo rfl state]
  rfl

/-- The native-width branch executes exponent zero through the actual receipt. -/
example (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (state : State C []) :
    let names : ECtx := [("z", .val .uint 256), ("a", .val .uint 256), ("b", .val .uint 8)]
    executeEntry names "z" "a" "b" scope counter memo
      (((state.push (t := .val .uint) ⟨0, by decide⟩).push (t := .val .uint)
        ⟨20, by decide⟩).push (t := .val .uint) ⟨0, by decide⟩) =
      .ok (.ok (.ok (⟨names.toNCtx.ctx,
        ⟨((state.push (t := .val .uint) ⟨0, by decide⟩).push (t := .val .uint)
          ⟨20, by decide⟩).push (t := .val .uint) ⟨1, by decide⟩,
          List.prefix_refl _⟩⟩ : Sigma (Out C state.H))), (names, counter), memo) := by
  dsimp only [executeEntry]
  rw [ProducerPower.unsigned_entry_execute_v2 C
    [("z", .val .uint 256), ("a", .val .uint 256), ("b", .val .uint 8)]
    "z" "a" "b" 256 256 8 counter (by decide) [] [] [] rfl rfl rfl
    .here (.there .here) (.there (.there .here)) rfl rfl rfl rfl rfl rfl {scope with unchecked := true} memo rfl _]
  rfl

/-- A distinct padded signed local leaves the destination's width-fit refusal intact. -/
example (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (state : State C [.val .int, .val .uint, .val .uint, .val .uint]) :
    executeEntry [("se01", .val .int 256), ("se1", .val .uint 8),
      ("a", .val .uint 16), ("b", .val .uint 8)] "se1" "a" "b" scope counter memo state =
      .error "a uint16 where a uint8 is expected: write uint8(…)" := by
  dsimp only [executeEntry]
  rw [ProducerPower.preprocess_unsigned_power_actual C
    [("se01", .val .int 256), ("se1", .val .uint 8), ("a", .val .uint 16), ("b", .val .uint 8)]
    "se1" "a" "b" 8 16 8 counter [] [] [] {scope with unchecked := true} memo rfl rfl rfl rfl]
  obtain ⟨body, pub⟩ : ∃ body, elabStmt1 C = elabStmt1With C body := ⟨_, by
    unfold elabStmt1
    dsimp only [elabRecCore, elabRecWithCallbacks]
    rw [elabStmt1ClosedWith_eq]⟩
  rw [pub, ProducerPower.unsigned_assignment_fit_error C
    [("se01", .val .int 256), ("se1", .val .uint 8), ("a", .val .uint 16), ("b", .val .uint 8)]
    "se1" "a" "b" 16 8 counter [] [] rfl rfl (by decide) (by decide)
    body {scope with unchecked := true} memo]
  rfl

#print axioms ProducerPower.unsigned_entry_execute_v2
#print axioms ProducerPower.unsigned_entry_result_v2


/-- A distinct padded signed local beside the base leaves the width-fit refusal intact. -/
example (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (state : State C [.val .int, .val .uint, .val .uint, .val .uint]) :
    executeEntry [("se01", .val .int 256), ("se1", .val .uint 16),
      ("z", .val .uint 8), ("b", .val .uint 8)] "z" "se1" "b" scope counter memo state =
      .error "a uint16 where a uint8 is expected: write uint8(…)" := by
  dsimp only [executeEntry]
  rw [ProducerPower.unsigned_entry_fit_error_v2 C
    [("se01", .val .int 256), ("se1", .val .uint 16), ("z", .val .uint 8), ("b", .val .uint 8)]
    "z" "se1" "b" 16 8 8 counter [] [] [] rfl rfl rfl (by decide) (by decide)
    {scope with unchecked := true} memo rfl]
  rfl

/-- A distinct padded signed local beside the canonical exponent leaves the width-fit refusal intact. -/
example (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (state : State C [.val .int, .val .uint, .val .uint, .val .uint]) :
    executeEntry [("sp01", .val .int 256), ("sp1", .val .uint 8),
      ("z", .val .uint 8), ("a", .val .uint 16)] "z" "a" "sp1" scope counter memo state =
      .error "a uint16 where a uint8 is expected: write uint8(…)" := by
  dsimp only [executeEntry]
  rw [ProducerPower.unsigned_entry_fit_error_v2 C
    [("sp01", .val .int 256), ("sp1", .val .uint 8), ("z", .val .uint 8), ("a", .val .uint 16)]
    "z" "a" "sp1" 16 8 8 counter [] [] [] rfl rfl rfl (by decide) (by decide)
    {scope with unchecked := true} memo rfl]
  rfl

#print axioms ProducerPower.unsigned_entry_fit_error_v2


/-- The signed checker refuses the canonical unsigned value. -/
example (width : Nat) (rows : List (String × Nat)) :
    let names := ECtx.toNCtx [("se01", .val .int 256), ("se1", .val .uint width rows)]
    check C names .int (.name "se1") = .error "a uint where a int is expected" := by
  dsimp only
  exact UncheckedQuotRemProducerV2.name_check_other C _ "se1" .int .uint
    (.there .here) rfl rfl (by decide)

#print axioms ProducerPower.unsigned_entry_signed_destination_error_v2


/-- Checking narrowed `base ** exponent` retains the actual synthesis failure. -/
private theorem checked_power_failure (names : NCtx) (base exponent : String)
    (width : Nat) (reason : String)
    (failed : synth C names (.binop .powW (.name base) (.name exponent)) = .error reason) :
    check C names .uint (lowBits width (.binop .powW (.name base) (.name exponent))) =
      .error reason := by
  have reject (op : BinOp) (a b : RawExpr)
      (hc : (RawExpr.binop op a b).constRat? = none) (hl : a.isLit = false)
      (hs : synth C names (.binop op a b) = .error reason) :
      check C names .uint (.binop op a b) = .error reason := by
    rw [check]
    simp only [hc, hl, Bool.false_and, Bool.false_eq_true, ↓reduceIte, checkVia, hs]
    rfl
  by_cases wide : 256 ≤ width
  · simp only [lowBits, wide, ↓reduceIte]
    exact reject .powW _ _ rfl rfl failed
  · simp only [lowBits, wide, ↓reduceIte]
    apply reject .mod _ _ rfl rfl
    rw [synth]
    simp [RawExpr.constRat?, RawExpr.isLit, failed, bind, Except.bind, pure, Except.pure]
    all_goals first | rfl | (intro h; cases h)

/-- The checker refuses a genuinely signed base at every narrowing width. -/
example (width : Nat) :
    let locals : ECtx := [("se01", .val .int 256), ("se1", .val .uint width),
      ("z", .val .uint width), ("b", .val .uint 8)]
    check C locals.toNCtx .uint (lowBits width (.binop .powW (.name "se01") (.name "b"))) =
      .error "operator **% does not take int" := by
  dsimp only
  have sa := UncheckedQuotRemProducerV2.name_synth C
    (ECtx.toNCtx [("se01", .val .int 256), ("se1", .val .uint width),
      ("z", .val .uint width), ("b", .val .uint 8)])
    "se01" .int .here rfl rfl
  have failed : synth C
      (ECtx.toNCtx [("se01", .val .int 256), ("se1", .val .uint width),
        ("z", .val .uint width), ("b", .val .uint 8)])
      (.binop .powW (.name "se01") (.name "b")) =
      .error "operator **% does not take int" := by
    rw [synth]
    simp [RawExpr.constRat?, RawExpr.isLit, sa, bind, Except.bind,
      pure, Except.pure, TExpr.toVal?, BinOp.accepts]
    all_goals first | rfl | (intro h; cases h)
  exact checked_power_failure _ "se01" "b" width _ failed

private def signedExponentLocals (width : Nat) : ECtx :=
  [("sp01", .val .int 256), ("sp1", .val .uint 8),
    ("z", .val .uint width), ("a", .val .uint width)]

/-- The checker refuses a genuinely signed exponent at every narrowing width. -/
example (width : Nat) :
    let locals := signedExponentLocals width
    check C locals.toNCtx .uint (lowBits width (.binop .powW (.name "a") (.name "sp01"))) =
      .error "a int where a uint is expected" := by
  dsimp only
  let names := signedExponentLocals width
  have sa := UncheckedQuotRemProducerV2.name_synth C names.toNCtx "a" .uint
    (.there (.there (.there .here))) rfl rfl
  have ca := UncheckedQuotRemProducerV2.name_check C names.toNCtx "a" .uint
    (.there (.there (.there .here))) rfl rfl
  have cb := UncheckedQuotRemProducerV2.name_check_other C names.toNCtx "sp01" .uint .int
    .here rfl rfl (by decide)
  have failed : synth C names.toNCtx (.binop .powW (.name "a") (.name "sp01")) =
      .error "a int where a uint is expected" := by
    rw [synth]
    simp [RawExpr.constRat?, RawExpr.isLit, sa, ca, cb, bind, Except.bind,
      pure, Except.pure, TExpr.toVal?, BinOp.accepts, BinOp.ret]
    all_goals first | rfl | (intro h; cases h)
  exact checked_power_failure names.toNCtx "a" "sp01" width _ failed

/-- The canonical exponent uses five and leaves the separate padded binding unchanged. -/
example (scope : ElabScope) (counter : Nat) (memo : CallMemo) (state : State C []) :
    let names : ECtx := [("sp01", .val .uint 8), ("sp1", .val .uint 8),
      ("z", .val .uint 8), ("a", .val .uint 8)]
    executeEntry names "z" "a" "sp1" scope counter memo
      ((((state.push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .uint) ⟨0, by decide⟩).push (t := .val .uint) ⟨5, by decide⟩).push (t := .val .uint) ⟨3, by decide⟩) =
      .ok (.ok (.ok (⟨names.toNCtx.ctx,
        ⟨(((state.push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .uint) ⟨32, by decide⟩).push (t := .val .uint) ⟨5, by decide⟩).push (t := .val .uint) ⟨3, by decide⟩,
          List.prefix_refl _⟩⟩ : Sigma (Out C state.H))), (names, counter), memo) := by
  dsimp only [executeEntry]
  rw [ProducerPower.unsigned_entry_checked_execute_v2 C
    [("sp01", .val .uint 8), ("sp1", .val .uint 8), ("z", .val .uint 8), ("a", .val .uint 8)]
    "z" "a" "sp1" 8 8 8 counter [] [] [] rfl rfl rfl
    .uint (.there (.there .here)) rfl rfl {scope with unchecked := true} memo rfl _]
  simp only [lowBits]
  rw [ProducerPower.unsigned_power_check C
    (ECtx.toNCtx [("sp01", .val .uint 8), ("sp1", .val .uint 8), ("z", .val .uint 8), ("a", .val .uint 8)])
    8 (by decide) "a" "sp1" (.there (.there (.there .here))) (.there .here) rfl rfl rfl rfl]
  rfl

#print axioms ProducerPower.unsigned_entry_checked_execute_v2

/-- The actual entry reads the canonical unsigned operands and preserves both signed padded slots. -/
example (scope : ElabScope) (counter : Nat) (memo : CallMemo) (state : State C []) :
    let names : ECtx := [("se01", .val .int 256), ("se1", .val .uint 8),
      ("sp01", .val .int 256), ("sp1", .val .uint 8)]
    let suffix := ((state.push (t := .val .uint) ⟨2, by decide⟩).push
      (t := .val .int) ⟨-4, by decide⟩)
    let before := (suffix.push (t := .val .uint) ⟨3, by decide⟩).push
      (t := .val .int) ⟨-5, by decide⟩
    let after := (suffix.push (t := .val .uint) ⟨9, by decide⟩).push
      (t := .val .int) ⟨-5, by decide⟩
    executeEntry names "se1" "se1" "sp1" scope counter memo before =
      .ok (.ok (.ok (⟨names.toNCtx.ctx, ⟨after, List.prefix_refl _⟩⟩ :
        Sigma (Out C state.H))), (names, counter), memo) := by
  dsimp only [executeEntry]
  rw [ProducerPower.unsigned_entry_execute_v2 C
    [("se01", .val .int 256), ("se1", .val .uint 8),
      ("sp01", .val .int 256), ("sp1", .val .uint 8)]
    "se1" "se1" "sp1" 8 8 8 counter (by decide) [] [] [] rfl rfl rfl
    (.there .here) (.there .here) (.there (.there (.there .here)))
    rfl rfl rfl rfl rfl rfl {scope with unchecked := true} memo rfl _]
  rfl

/-- Distinct destination and base spellings preserve the counter for any completed entry. -/
example (scope : ElabScope) (counter : Nat) (memo cache : CallMemo)
    (state : State C [.val .uint, .val .uint, .val .uint])
    (final : Sigma (Out C state.H)) :
    let names : ECtx := [("se01", .val .uint 8), ("se1", .val .uint 8), ("b", .val .uint 8)]
    executeEntry names "se1" "se01" "b" scope counter memo state ≠
      .ok (.ok (.ok final), (names, counter + 1), cache) := by
  dsimp only
  intro completed
  have facts := ProducerPower.unsigned_entry_completed_v2 C
    [("se01", .val .uint 8), ("se1", .val .uint 8), ("b", .val .uint 8)]
    "se1" "se01" "b" 8 8 8 counter [] [] [] rfl rfl rfl
    .uint (.there .here) rfl rfl {scope with unchecked := true} memo rfl state final
    ([("se01", .val .uint 8), ("se1", .val .uint 8), ("b", .val .uint 8)], counter + 1)
    cache completed
  rcases facts with ⟨_, value, _, result, _, _, snapshot, _, _⟩
  have bad := congrArg Prod.snd snapshot
  omega

/-- With all three names aliased, a completed unchecked power cannot replace
an arbitrary prior memo by a different cache, at any raw width. -/
example (width : Nat) (scope : ElabScope) (counter : Nat) (memo cache : CallMemo)
    (different : cache ≠ memo) (state : State C [.val .uint])
    (final : Sigma (Out C state.H)) :
    executeEntry [("a", .val .uint width)] "a" "a" "a" scope counter memo state ≠
      .ok (.ok (.ok final), ([("a", .val .uint width)], counter), cache) := by
  intro completed
  have facts := ProducerPower.unsigned_entry_completed_v2 C [("a", .val .uint width)]
    "a" "a" "a" width width width counter [] [] [] rfl rfl rfl
    .uint .here rfl rfl {scope with unchecked := true} memo rfl state final
    ([("a", .val .uint width)], counter) cache completed
  rcases facts with ⟨_, value, _, result, _, _, _, same, _⟩
  exact different same

#print axioms ProducerPower.unsigned_entry_completed_v2

end Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerPower.UnsignedEntry
