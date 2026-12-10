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

/-- A parsed destination alias updates the selected head, preserving the
separate exact-name binding and every other runtime field. -/
example (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (state : State C []) :
    let names : ECtx := [("se01", .val .uint 8), ("se1", .val .uint 8), ("b", .val .uint 8)]
    executeEntry names "se1" "se01" "b" scope counter memo
      (((state.push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .uint)
        ⟨5, by decide⟩).push (t := .val .uint) ⟨3, by decide⟩) =
      .ok (.ok (.ok (⟨names.toNCtx.ctx,
        ⟨((state.push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .uint)
          ⟨5, by decide⟩).push (t := .val .uint) ⟨9, by decide⟩,
          List.prefix_refl _⟩⟩ : Sigma (Out C state.H))), (names, counter), memo) := by
  dsimp only [executeEntry]
  rw [ProducerPower.unsigned_entry_execute_v2 C
    [("se01", .val .uint 8), ("se1", .val .uint 8), ("b", .val .uint 8)]
    "se1" "se01" "b" 8 8 8 counter (by decide) [] [] [] rfl rfl rfl
    .here .here (.there (.there .here)) rfl rfl rfl rfl rfl rfl {scope with unchecked := true} memo rfl _]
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

/-- A signed parsed destination collision does not mask the earlier unsigned
fit refusal. No successful parsed destination lookup is assumed. -/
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


/-- A signed parsed base collision cannot mask the earlier uint16-to-uint8
fit error. The raw base is unsigned although its parsed slot is signed. -/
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

/-- A signed parsed exponent collision also loses to the earlier unsigned
fit refusal; no successful parsed exponent check or execution is assumed. -/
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


/-- At every width, a fitting raw unsigned destination that resolves to a
signed local receives the exact parsed-type refusal. Metadata, exponent width,
compiler state and runtime state are arbitrary; no assignment is executed. -/
example (width exponentWidth : Nat) (rd ra rb : List (String × Nat))
    (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (state : State C [.val .int, .val .uint, .val .uint, .val .uint]) :
    executeEntry [("se01", .val .int 256), ("se1", .val .uint width rd),
      ("a", .val .uint width ra), ("b", .val .uint exponentWidth rb)]
      "se1" "a" "b" scope counter memo state =
      .error "a uint where a int is expected" := by
  dsimp only [executeEntry]
  rw [ProducerPower.unsigned_entry_signed_destination_error_v2 C
    [("se01", .val .int 256), ("se1", .val .uint width rd),
      ("a", .val .uint width ra), ("b", .val .uint exponentWidth rb)]
    "se1" "a" "b" width width exponentWidth counter ra rd rb rfl rfl rfl
    .here (.there (.there .here)) (.there (.there (.there .here)))
    rfl rfl rfl rfl rfl rfl {scope with unchecked := true} memo rfl]
  rw [ProducerPower.unsigned_power_fit C _ "a" "b" width width ra rfl]
  split <;> (try simp only [Nat.lt_irrefl, ↓reduceIte]) <;> rfl

#print axioms ProducerPower.unsigned_entry_signed_destination_error_v2

end Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerPower.UnsignedEntry
