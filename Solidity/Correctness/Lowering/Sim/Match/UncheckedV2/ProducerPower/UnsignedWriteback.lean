import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.ProducerPower
import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.ProducerRing
import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.PowerCaptureTransport.Unsigned
/-! Unsigned assignment fit checking and emission after actual power preprocessing.
Public producer selection and Source-to-slot correspondence remain separate. -/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerPower
open Solidity.Lowering.G16.Arithmetic
open Solidity.Lowering.V07
open UncheckedQuotRemProducerV2

private theorem unsigned_post [FreshNames] (K : Contract) (names : ECtx)
    (destination base exponent : String) (width destinationWidth counter : Nat)
    (rows destinationRows : List (String × Nat))
    (rawBase : Semantics.lookupBy base names = some (.val .uint width rows))
    (rawDestination : Semantics.lookupBy destination names =
      some (.val .uint destinationWidth destinationRows)) (scope : ElabScope) (memo : CallMemo) :
    narrowPost K (.name destination)
      (lowBits width (.binop .powW (.name base) (.name exponent)))
      scope (names, counter) memo = (do
        fitCheck K names .uint destinationWidth
          (lowBits width (.binop .powW (.name base) (.name exponent)))
        pure (([], (names, counter)), memo)) := by
  have tb := raw_name_type K names base .uint width rows rawBase
  have td := raw_name_type K names destination .uint destinationWidth destinationRows rawDestination
  have hc {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) scope (names, counter) memo =
        f names scope (names, counter) memo := rfl
  have typed : intTyOf K names (.binop .powW (.name base) (.name exponent)) =
      some (.uint, width) := tb
  have tr : intTyOf K names (lowBits width (.binop .powW (.name base) (.name exponent))) =
      some (.uint, width) := by
    unfold lowBits
    split
    · exact typed
    · change joinIT (intTyOf K names (.binop .powW (.name base) (.name exponent))) none = _
      rw [typed]
      rfl
  have cn : checkedNarrow? K names
      (lowBits width (.binop .powW (.name base) (.name exponent))) = none := by
    by_cases wide : 256 ≤ width
    · simp only [lowBits, wide, ↓reduceIte] at tr ⊢
      simp only [checkedNarrow?, tr]
      simp
    · simp only [lowBits, wide, ↓reduceIte] at tr ⊢
      simp only [checkedNarrow?, tr]
      simp
  unfold narrowPost
  simp only [hc, td, cn, tr]
  cases fitCheck K names .uint destinationWidth
    (lowBits width (.binop .powW (.name base) (.name exponent))) <;> rfl

/-- The actual unsigned preprocessing and assignment arm execute the destination
fit check before emitting TypedPower. Every raw width and parsed alias is retained;
this is not selection by public elabStmtP or a Source-to-slot correspondence. -/
theorem unsigned_assignment_preprocess [FreshNames] (K : Contract) (names : ECtx)
    (destination base exponent : String) (width destinationWidth counter : Nat)
    (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (rows destinationRows : List (String × Nat))
    (rawBase : Semantics.lookupBy base names = some (.val .uint width rows))
    (rawDestination : Semantics.lookupBy destination names =
      some (.val .uint destinationWidth destinationRows))
    (out input power : Idx names.toNCtx.ctx (.val .uint))
    (destinationType : names.toNCtx.lookupTy (Var.ofName destination) = some (.val .uint))
    (destinationIndex : names.toNCtx.idx (Var.ofName destination) (.val .uint) = .ok out)
    (baseType : names.toNCtx.lookupTy (Var.ofName base) = some (.val .uint))
    (baseIndex : names.toNCtx.idx (Var.ofName base) (.val .uint) = .ok input)
    (exponentType : names.toNCtx.lookupTy (Var.ofName exponent) = some (.val .uint))
    (exponentIndex : names.toNCtx.idx (Var.ofName exponent) (.val .uint) = .ok power)
    (rc : ElabRec K) (scope : ElabScope) (memo : CallMemo) :
    (do
      let rhs ← narrowPure K true names (.binop .powW (.name base) (.name exponent))
      elabStmt1With K rc (.assign (.name destination) rhs) scope (names, counter) memo) =
    (do
      fitCheck K names .uint destinationWidth
        (lowBits width (.binop .powW (.name base) (.name exponent)))
      pure (([SStmt.of names.toNCtx (.assignLocal out
        (TypedPower.value (UnsignedNarrowing.ty width valid)
          (.simple (.local input)) (.simple (.local power))))], (names, counter)), memo)) := by
  have typed : intTyOf K names (.binop .powW (.name base) (.name exponent)) =
      some (.uint, width) := raw_name_type K names base .uint width rows rawBase
  have narrowed : narrowPure K true names (.binop .powW (.name base) (.name exponent)) =
      .ok (lowBits width (.binop .powW (.name base) (.name exponent))) := by
    by_cases wide : 256 ≤ width <;>
      simp [lowBits, narrowPure, narrowWrapNode, typed, wide,
        pure, Except.pure, bind, Except.bind]
  have checked := unsigned_power_preprocess_check K names width valid rows base exponent rawBase
    input power baseType baseIndex exponentType exponentIndex
  rw [narrowed] at checked ⊢
  have run_bind {α β : Type} (x : ElabM α) (f : α → ElabM β) :
      (x >>= f) scope (names, counter) memo =
        (do let ((v, st), m) ← x scope (names, counter) memo; f v scope st m) := rfl
  have bind_ok {α β : Type} (x : α) (f : α → Except String β) :
      (Except.ok x >>= f) = f x := rfl
  have hg : (get : ElabM (ECtx × Nat)) scope (names, counter) memo =
      .ok (((names, counter), (names, counter)), memo) := rfl
  have hp {α : Type} (x : α) : (pure x : ElabM α) scope (names, counter) memo =
      .ok ((x, (names, counter)), memo) := rfl
  have lift_ok {α : Type} (x : α) : ElabM.lift (.ok x) = (pure x : ElabM α) := rfl
  have post := unsigned_post K names destination base exponent width destinationWidth counter
    rows destinationRows rawBase rawDestination scope memo
  have hs := name_synth K names.toNCtx destination .uint out destinationType destinationIndex
  simp only [bind_ok] at checked ⊢
  cases hf : fitCheck K names .uint destinationWidth
    (lowBits width (.binop .powW (.name base) (.name exponent)))
  all_goals simp only [hf, bind, Except.bind, pure, Except.pure] at post
  all_goals by_cases wide : 256 ≤ width
  all_goals simp only [lowBits, wide, ↓reduceIte] at post checked hf ⊢
  all_goals unfold elabStmt1With
  all_goals simp only [run_bind, post, hf, bind_ok]
  all_goals first
    | rfl
    | simp only [synthM, nctx, pure_bind, run_bind, hg, bind_ok, hs, lift_ok, hp, checkIn,
        checked]; rfl

/-- The actual unsigned assignment fit check has exactly the declared-width
refusal below. Raw base metadata and all aliases are retained; destination widths
at or above the native word width follow the existing early-success branch. -/
theorem unsigned_power_fit [FreshNames] (K : Contract) (names : ECtx)
    (base exponent : String) (width destinationWidth : Nat) (rows : List (String × Nat))
    (rawBase : Semantics.lookupBy base names = some (.val .uint width rows)) :
    fitCheck K names .uint destinationWidth
      (lowBits width (.binop .powW (.name base) (.name exponent))) =
      if 256 ≤ destinationWidth then .ok ()
      else if destinationWidth < width then
        .error s!"a {tyName .uint width} where a {tyName .uint destinationWidth} is expected: write {tyName .uint destinationWidth}(…)"
      else .ok () := by
  have typed : intTyOf K names (.binop .powW (.name base) (.name exponent)) =
      some (.uint, width) := raw_name_type K names base .uint width rows rawBase
  have tr : intTyOf K names (lowBits width (.binop .powW (.name base) (.name exponent))) =
      some (.uint, width) := by
    unfold lowBits
    split
    · exact typed
    · change joinIT (intTyOf K names (.binop .powW (.name base) (.name exponent))) none = _
      rw [typed]
      rfl
  have nonlit : (lowBits width (.binop .powW (.name base) (.name exponent))).litVal? = none := by
    unfold lowBits
    split <;> rfl
  by_cases wide : 256 ≤ destinationWidth <;> simp [fitCheck, wide, nonlit, tr] <;> rfl

/-- Actual unsigned preprocessing/emission is placed and executed without a
program-equality premise. Fit errors precede placement and runtime; successful
execution retains the full output state and complete compiler snapshot. -/
theorem unsigned_assignment_execute [FreshNames] (K : Contract) (names : ECtx)
    (destination base exponent : String) (width destinationWidth counter : Nat)
    (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (rows destinationRows : List (String × Nat))
    (rawBase : Semantics.lookupBy base names = some (.val .uint width rows))
    (rawDestination : Semantics.lookupBy destination names =
      some (.val .uint destinationWidth destinationRows))
    (out input power : Idx names.toNCtx.ctx (.val .uint))
    (destinationType : names.toNCtx.lookupTy (Var.ofName destination) = some (.val .uint))
    (destinationIndex : names.toNCtx.idx (Var.ofName destination) (.val .uint) = .ok out)
    (baseType : names.toNCtx.lookupTy (Var.ofName base) = some (.val .uint))
    (baseIndex : names.toNCtx.idx (Var.ofName base) (.val .uint) = .ok input)
    (exponentType : names.toNCtx.lookupTy (Var.ofName exponent) = some (.val .uint))
    (exponentIndex : names.toNCtx.idx (Var.ofName exponent) (.val .uint) = .ok power)
    (rc : ElabRec K) (scope : ElabScope) (memo : CallMemo)
    (state : State K names.toNCtx.ctx) :
    let execute := fun (P : SProg K) =>
      (SProg.chain names.toNCtx.names names.toNCtx.ctx P).map
        (fun ⟨ctx, code⟩ => (code.run state).map
          (fun output => (⟨ctx, output⟩ : Sigma (Out K state.H))))
    (do
      let rhs ← narrowPure K true names (.binop .powW (.name base) (.name exponent))
      elabStmt1With K rc (.assign (.name destination) rhs) scope (names, counter) memo :
        Except String ((SProg K × (ECtx × Nat)) × CallMemo)).map
        (fun ((P, snapshot), cache) => (execute P, snapshot, cache)) = (do
      fitCheck K names .uint destinationWidth
        (lowBits width (.binop .powW (.name base) (.name exponent)))
      let executed : TRes (Sigma (Out K state.H)) := do
        let value ← (TypedPower.value (UnsignedNarrowing.ty width valid)
          (.simple (.local input)) (.simple (.local power))).evalT state
        pure ⟨names.toNCtx.ctx, ⟨state.setLocal out value, List.prefix_refl _⟩⟩
      pure (.ok executed, (names, counter), memo)) := by
  dsimp only
  rw [unsigned_assignment_preprocess K names destination base exponent width destinationWidth
    counter valid rows destinationRows rawBase rawDestination out input power
    destinationType destinationIndex baseType baseIndex exponentType exponentIndex rc scope memo]
  have runtime := PowerCaptureTransport.Unsigned.program_run state width out
    (.simple (.local input)) (.simple (.local power))
  simp only [PowerCaptureTransport.Unsigned.program,
    PowerCaptureTransport.Unsigned.value_typed width valid] at runtime
  cases fit : fitCheck K names .uint destinationWidth
    (lowBits width (.binop .powW (.name base) (.name exponent))) with
  | error err => rfl
  | ok success =>
    cases success
    simp only [bind, Except.bind, pure, Except.pure, Except.map]
    rw [ProducerRing.chain_assignment]
    simp only [Except.map]
    rw [runtime]
    cases (TypedPower.value (UnsignedNarrowing.ty width valid)
      (.simple (.local input)) (.simple (.local power))).evalT state <;> rfl

/-- For `unchecked { destination = base ** exponent; }`, the actual unsigned
preprocessing/assignment receipt returns the wrapped mathematical power after
placement and execution. Operand reads concern parsed slots, not Source-name
correspondence; every destination alias and complete prior state is retained. -/
theorem unsigned_assignment_result [FreshNames] {E : Source.Env}
    (G : Source.Glob E) (F : Source.Fr) (st : Source.St E) (K : Contract) (names : ECtx)
    (destination base exponent : String) (width destinationWidth counter : Nat)
    (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (rows destinationRows : List (String × Nat))
    (rawBase : Semantics.lookupBy base names = some (.val .uint width rows))
    (rawDestination : Semantics.lookupBy destination names =
      some (.val .uint destinationWidth destinationRows))
    (out input power : Idx names.toNCtx.ctx (.val .uint))
    (destinationType : names.toNCtx.lookupTy (Var.ofName destination) = some (.val .uint))
    (destinationIndex : names.toNCtx.idx (Var.ofName destination) (.val .uint) = .ok out)
    (baseType : names.toNCtx.lookupTy (Var.ofName base) = some (.val .uint))
    (baseIndex : names.toNCtx.idx (Var.ofName base) (.val .uint) = .ok input)
    (exponentType : names.toNCtx.lookupTy (Var.ofName exponent) = some (.val .uint))
    (exponentIndex : names.toNCtx.idx (Var.ofName exponent) (.val .uint) = .ok power)
    (rc : ElabRec K) (scope : ElabScope) (memo : CallMemo)
    (state : State K names.toNCtx.ctx) (bits : Nat)
    (exponentValid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) (x y : Int)
    (hx : (UnsignedNarrowing.ty width valid).lo ≤ x ∧
      x ≤ (UnsignedNarrowing.ty width valid).hi)
    (hy : (UnsignedNarrowing.ty bits exponentValid).lo ≤ y ∧
      y ≤ (UnsignedNarrowing.ty bits exponentValid).hi)
    (readBase : TEnv.get input state.env = integerValue (UnsignedNarrowing.ty width valid) x hx)
    (readExponent : TEnv.get power state.env =
      integerValue (UnsignedNarrowing.ty bits exponentValid) y hy) :
    let execute := fun (P : SProg K) =>
      (SProg.chain names.toNCtx.names names.toNCtx.ctx P).map
        (fun ⟨ctx, code⟩ => (code.run state).map
          (fun output => (⟨ctx, output⟩ : Sigma (Out K state.H))))
    (do
      let rhs ← narrowPure K true names (.binop .powW (.name base) (.name exponent))
      elabStmt1With K rc (.assign (.name destination) rhs) scope (names, counter) memo :
        Except String ((SProg K × (ECtx × Nat)) × CallMemo)).map
        (fun ((P, snapshot), cache) => (execute P, snapshot, cache)) = (do
      fitCheck K names .uint destinationWidth
        (lowBits width (.binop .powW (.name base) (.name exponent)))
      let t := UnsignedNarrowing.ty width valid
      pure (.ok (.ok (⟨names.toNCtx.ctx,
        ⟨state.setLocal out (integerValue t (t.wrap (x^y.toNat)) (t.wrap_mem _)),
          List.prefix_refl _⟩⟩ : Sigma (Out K state.H))), (names, counter), memo)) := by
  dsimp only
  rw [unsigned_assignment_preprocess K names destination base exponent width destinationWidth
    counter valid rows destinationRows rawBase rawDestination out input power
    destinationType destinationIndex baseType baseIndex exponentType exponentIndex rc scope memo]
  have runtime := PowerCaptureTransport.Unsigned.power_run G F st state width valid bits
    exponentValid out input power x y hx hy readBase readExponent
  simp only [PowerCaptureTransport.Unsigned.program,
    PowerCaptureTransport.Unsigned.value_typed width valid] at runtime
  cases fit : fitCheck K names .uint destinationWidth
    (lowBits width (.binop .powW (.name base) (.name exponent))) with
  | error err => rfl
  | ok success =>
    cases success
    simp only [bind, Except.bind, pure, Except.pure, Except.map]
    rw [ProducerRing.chain_assignment]
    simp only [Except.map]
    rw [runtime]

/-- In `unchecked { destination = base ** exponent; }`, an undersized unsigned
destination is refused before parsed destination/operand checking. The exact
fit diagnostic therefore needs no successful parsed lookup or exponent lookup. -/
theorem unsigned_assignment_fit_error [FreshNames] (K : Contract) (names : ECtx)
    (destination base exponent : String) (width destinationWidth counter : Nat)
    (rows destinationRows : List (String × Nat))
    (rawBase : Semantics.lookupBy base names = some (.val .uint width rows))
    (rawDestination : Semantics.lookupBy destination names =
      some (.val .uint destinationWidth destinationRows))
    (belowWord : destinationWidth < 256) (tooNarrow : destinationWidth < width)
    (rc : ElabRec K) (scope : ElabScope) (memo : CallMemo) :
    (do
      let rhs ← narrowPure K true names (.binop .powW (.name base) (.name exponent))
      elabStmt1With K rc (.assign (.name destination) rhs) scope (names, counter) memo) =
      .error s!"a {tyName .uint width} where a {tyName .uint destinationWidth} is expected: write {tyName .uint destinationWidth}(…)" := by
  have typed : intTyOf K names (.binop .powW (.name base) (.name exponent)) =
      some (.uint, width) := raw_name_type K names base .uint width rows rawBase
  have narrowed : narrowPure K true names (.binop .powW (.name base) (.name exponent)) =
      .ok (lowBits width (.binop .powW (.name base) (.name exponent))) := by
    by_cases wide : 256 ≤ width <;>
      simp [lowBits, narrowPure, narrowWrapNode, typed, wide,
        pure, Except.pure, bind, Except.bind]
  have fit := unsigned_power_fit K names base exponent width destinationWidth rows rawBase
  simp only [Nat.not_le_of_lt belowWord, tooNarrow, ↓reduceIte] at fit
  have post := unsigned_post K names destination base exponent width destinationWidth counter
    rows destinationRows rawBase rawDestination scope memo
  rw [fit] at post
  simp only [bind, Except.bind] at post
  have run_bind {α β : Type} (x : ElabM α) (f : α → ElabM β) :
      (x >>= f) scope (names, counter) memo =
        (do let ((v, st), m) ← x scope (names, counter) memo; f v scope st m) := rfl
  rw [narrowed]
  simp only [bind, Except.bind]
  by_cases wide : 256 ≤ width
  all_goals simp only [lowBits, wide, ↓reduceIte] at post ⊢
  all_goals unfold elabStmt1With
  all_goals simp only [run_bind, post]
  all_goals rfl

/-- The actual public hoister between unsigned preprocessing and assignment
elaboration preserves the entire receipt, including errors and both state
layers. This does not identify the opaque public statement entry. -/
theorem unsigned_assignment_hoisted [FreshNames] (K : Contract) (names : ECtx)
    (destination base exponent : String) (width counter : Nat)
    (rows : List (String × Nat))
    (rawBase : Semantics.lookupBy base names = some (.val .uint width rows))
    (rc : ElabRec K) (scope : ElabScope) (memo : CallMemo) :
    (do
      let rhs ← narrowPure K true names (.binop .powW (.name base) (.name exponent))
      (do
        let (pre, stmt) ← hoistStmt K (.assign (.name destination) rhs)
        let code ← elabStmt1With K rc stmt
        pure (pre ++ code) : ElabM (SProg K)) scope (names, counter) memo) =
    (do
      let rhs ← narrowPure K true names (.binop .powW (.name base) (.name exponent))
      elabStmt1With K rc (.assign (.name destination) rhs) scope (names, counter) memo) := by
  have typed : intTyOf K names (.binop .powW (.name base) (.name exponent)) =
      some (.uint, width) := raw_name_type K names base .uint width rows rawBase
  have narrowed : narrowPure K true names (.binop .powW (.name base) (.name exponent)) =
      .ok (lowBits width (.binop .powW (.name base) (.name exponent))) := by
    by_cases wide : 256 ≤ width <;>
      simp [lowBits, narrowPure, narrowWrapNode, typed, wide,
        pure, Except.pure, bind, Except.bind]
  rw [narrowed]
  simp only [bind, Except.bind, ReaderT.bind, StateT.bind,
    hoist_unsigned_assignment, pure, ReaderT.pure, StateT.pure, Except.pure, List.nil_append]
  cases elabStmt1With K rc (.assign (.name destination)
    (lowBits width (.binop .powW (.name base) (.name exponent)))) scope (names, counter) memo <;> rfl

end Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerPower
