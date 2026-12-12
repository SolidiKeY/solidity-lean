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

private theorem order_power_assignment (fs : List (Name × FunDecl)) (d a b : String) :
    (RawStmt.assign (.name d) (.binop .powW (.name a) (.name b))).mapExprsM
      (RawExpr.orderNamed fs) = .ok (.assign (.name d) (.binop .powW (.name a) (.name b))) := by
  have fuel (e : RawExpr) : ∃ q, RawExpr.mapMSlack + e.fuel = (q + 1) + 1 := by
    refine ⟨RawExpr.mapMSlack + e.fuel - 2, ?_⟩
    unfold RawExpr.mapMSlack
    omega
  have on (fs : List (Name × FunDecl)) (x : String) :
      RawExpr.orderNamed fs (.name x) = .ok (.name x) := by
    unfold RawExpr.orderNamed RawExpr.mapM
    obtain ⟨q, hq⟩ := fuel (.name x)
    rw [hq]; rfl
  have ou (fs : List (Name × FunDecl)) :
      RawExpr.orderNamed fs (.binop .powW (.name a) (.name b)) = .ok (.binop .powW (.name a) (.name b)) := by
    unfold RawExpr.orderNamed RawExpr.mapM
    obtain ⟨q,hq⟩ := fuel (.binop .powW (.name a) (.name b))
    rw [hq]; rfl
  simp only [RawStmt.mapExprsM, on, ou]
  rfl

/-- The actual transparent statement body preprocesses local unsigned wrapping
power to its width-dependent low-bit tree, retaining the entire post-hoist
continuation. No hoist result, shape success or emitted program is assumed. -/
theorem preprocess_unsigned_power [FreshNames] (C : Contract) (rc : ElabRec C) (Γ : ECtx) (d a b : String) (m n bits : Nat)
    (rd ra rb : List (String × Nat))
    (k : Nat) (sc : ElabScope) (memo : CallMemo)
    (unc : sc.unchecked = true)
    (hd : Semantics.lookupBy d Γ = some (.val .uint m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .uint n ra))
    (hb : Semantics.lookupBy b Γ = some (.val .uint bits rb)) :
    elabStmtPWith C rc (.assign (.name d) (.binop .powW (.name a) (.name b))) sc (Γ, k) memo =
      (do
        let (P, s) ← rc.hoistStmt (.assign (.name d)
          (lowBits n (.binop .powW (.name a) (.name b))))
        let Γ' ← ctx
        match s with
        | .declStorage T _ (some e) | .declMemory T _ (some e) =>
          ElabM.lift (shapeCheck C Γ' (← ElabM.lift (elabTyW C T)).2 e)
        | .assign l r =>
          if (widthPath? C Γ' l).any (fun (entry : List (String × Nat) × String × Ty) =>
              match entry with | (_,_,t) => t matches .ref _) then
            match synth C Γ'.toNCtx l with
            | .ok (.path (.ref _) (.loc _)) => ElabM.lift (storageCopyShape C Γ' (placeShape C Γ' l) r)
            | _ => ElabM.lift (shapeCheck C Γ' (placeShape C Γ' l) r)
        | _ => pure ()
        let P ← pure (P ++ (← rc.elabStmt1 s))
        match s with
        | .declStorage T x _ | .declMemory T x _ | .declStoragePush T x _ =>
          declareShape x (← ElabM.lift (elabTyW C T)).2
        | _ => pure ()
        pure P) sc (Γ, k) memo := by
  let raw := RawStmt.assign (.name d)
    (.binop .powW (.name a) (.name b))
  have ordered (fs : List (Name × FunDecl)) : raw.mapExprsM (RawExpr.orderNamed fs) = .ok raw :=
    order_power_assignment fs d a b
  have functions : raw.mapExprsM (fnPure C Γ) = .ok raw := by
    simp [raw, RawStmt.mapExprsM, fnPure_binop, fnPure_other]
    rfl
  have bytes : bytesStmt C Γ raw = .ok raw := by
    simp only [raw, bytesStmt, RawStmt.mapExprsM, bytesPure_binop, bytesPure_other]
    change (do
      let r ← toBytesAt? C Γ (bytesOf? C Γ (.name d))
        (.binop .powW (.name a) (.name b)) (.binop .powW (.name a) (.name b))
      pure (RawStmt.assign (.name d) r)) = _
    cases bytesOf? C Γ (.name d) <;> rfl
  have typed : intTyOf C Γ (.binop .powW (.name a) (.name b)) =
      some (.uint, n) := raw_name_type C Γ a .uint n ra ha
  have narrow : narrowPure C true Γ (.binop .powW (.name a) (.name b)) =
      .ok (lowBits n (.binop .powW (.name a) (.name b))) := by
    by_cases wide : 256 ≤ n <;>
      simp [lowBits, narrowPure, narrowWrapNode, typed, wide,
        pure, Except.pure, bind, Except.bind]
  let rewritten := RawStmt.assign (.name d)
    (lowBits n (.binop .powW (.name a) (.name b)))
  have narrowed : raw.mapExprsM (narrowPure C sc.unchecked Γ) = .ok rewritten := by
    simp only [raw,rewritten,RawStmt.mapExprsM,unc,narrowPure_other,
      narrow,pure_bind]
    rfl
  have wp (x : String) (v : Nat) (rs : List (String × Nat))
      (hx : Semantics.lookupBy x Γ = some (.val .uint v rs)) :
      widthPath? C Γ (.name x) = none := by simp [widthPath?, hx]
  have wd := wp d m rd hd
  have ua : narrowWhole C Γ (.name a) = false := by simp [narrowWhole, placeShape, wp a n ra ha]
  have wb : widthPath? C Γ (.name b) = none := by simp [widthPath?, hb]
  have ub : narrowWhole C Γ (.name b) = false := by simp [narrowWhole, placeShape, wb]
  have ud : narrowWhole C Γ (.name d) = false := by simp [narrowWhole, placeShape, wd]
  have read_run {α : Type} (f : ElabScope → ElabM α) :
      ((read : ElabM ElabScope) >>= f) sc (Γ, k) memo = f sc sc (Γ, k) memo := rfl
  have ctx_run {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) sc (Γ, k) memo = f Γ sc (Γ, k) memo := rfl
  have lift_ok {α : Type} (x : α) : ElabM.lift (.ok x) = (pure x : ElabM α) := rfl
  change elabStmtPWith C rc raw sc (Γ, k) memo = _
  unfold elabStmtPWith
  simp only [raw, pure_bind, Bool.false_eq_true, ↓reduceIte]
  dsimp only [raw] at ordered functions bytes narrowed
  simp only [read_run, ordered, lift_ok, pure_bind]
  simp only [read_run, ctx_run, pure_bind, functions, bytes, lift_ok, ite_self]
  simp only [Bool.false_eq_true, ↓reduceIte, ctx_run, wd, Option.any]
  simp only [RawStmt.exprs, List.map_cons, List.map_nil, List.forIn_cons,
    List.forIn_nil, Bool.false_eq_true, ↓reduceIte, narrowWholeUse?_name,
    narrowWholeUse?_binop, ud, ua, ub, Option.orElse, pure_bind,
    read_run, ctx_run, narrowed, lift_ok, bind_pure_comp]
  apply congrArg (fun action : ElabM (SProg C) => action sc (Γ,k) memo)
  apply congrArg (fun f => rc.hoistStmt rewritten >>= f)
  funext out
  rcases out with ⟨P,s⟩
  apply congrArg (fun f => ctx >>= f)
  funext next
  cases s <;> try rfl
  case declStorage T x init => cases init <;> rfl
  case declMemory T x init => cases init <;> rfl
  case assign l r =>
    dsimp only
    cases h : widthPath? C next l with
    | none => rfl
    | some row =>
      rcases row with ⟨rows,key,t⟩
      cases t <;> try rfl
      case ref R =>
        cases hs : synth C next.toNCtx l with
        | error e => rfl
        | ok e =>
          cases e <;> try rfl
          case path t path =>
            cases t <;> try rfl
            case ref R => cases path <;> rfl

/-- Actual recursive callbacks compose transparent unsigned preprocessing with
its accepted hoisting receipt. The opaque public statement entry is not equated
with this transparent body; raw names are not identified with parsed slots. -/
theorem preprocess_unsigned_power_actual [FreshNames] (C : Contract) (Γ : ECtx)
    (d a b : String) (m n bits k : Nat) (rd ra rb : List (String × Nat))
    (sc : ElabScope) (memo : CallMemo) (unc : sc.unchecked = true)
    (hd : Semantics.lookupBy d Γ = some (.val .uint m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .uint n ra))
    (hb : Semantics.lookupBy b Γ = some (.val .uint bits rb)) :
    elabStmtPWith C (elabRecCore C ())
        (.assign (.name d) (.binop .powW (.name a) (.name b))) sc (Γ, k) memo =
      (do
        let rhs ← narrowPure C true Γ (.binop .powW (.name a) (.name b))
        elabStmt1 C (.assign (.name d) rhs) sc (Γ, k) memo) := by
  obtain ⟨body, pub⟩ : ∃ body, elabStmt1 C = elabStmt1With C body := ⟨_, by
    unfold elabStmt1
    dsimp only [elabRecCore, elabRecWithCallbacks]
    rw [elabStmt1ClosedWith_eq]⟩
  have receipt := unsigned_assignment_hoisted C Γ d a b n k ra ha body sc memo
  rw [← pub] at receipt
  rw [← receipt, preprocess_unsigned_power C (elabRecCore C ()) Γ d a b m n bits
    rd ra rb k sc memo unc hd ha hb]
  have typed : intTyOf C Γ (.binop .powW (.name a) (.name b)) =
      some (.uint, n) := raw_name_type C Γ a .uint n ra ha
  have narrowed : narrowPure C true Γ (.binop .powW (.name a) (.name b)) =
      .ok (lowBits n (.binop .powW (.name a) (.name b))) := by
    by_cases wide : 256 ≤ n <;>
      simp [lowBits, narrowPure, narrowWrapNode, typed, wide,
        pure, Except.pure, bind, Except.bind]
  have hoister : (elabRecCore C ()).hoistStmt
      (.assign (.name d) (lowBits n (.binop .powW (.name a) (.name b)))) =
      hoistStmt C (.assign (.name d) (lowBits n (.binop .powW (.name a) (.name b)))) := by
    unfold lowBits
    split <;> rfl
  have wd : widthPath? C Γ (.name d) = none := by simp [widthPath?, hd]
  have get_run : (get : ElabM (ECtx × Nat)) sc (Γ, k) memo =
      .ok (((Γ, k), (Γ, k)), memo) := rfl
  rw [narrowed, hoister]
  simp only [ReaderT.bind, StateT.bind, hoist_unsigned_assignment,
    pure, ReaderT.pure, StateT.pure, Except.pure, bind, Except.bind,
    ctx, get_run, wd, Option.any, Bool.false_eq_true, ↓reduceIte, List.nil_append]
  rfl

/-- The versioned unsigned transparent entry composes actual recursive callbacks
with placement and execution. Raw metadata and parsed intrinsic lookups remain
separate; no opaque public selection or Source-slot equality is assumed. -/
theorem unsigned_entry_execute_v2 [FreshNames] (K : Contract) (names : ECtx)
    (destination base exponent : String) (width destinationWidth exponentWidth counter : Nat)
    (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (rows destinationRows exponentRows : List (String × Nat))
    (rawBase : Semantics.lookupBy base names = some (.val .uint width rows))
    (rawDestination : Semantics.lookupBy destination names =
      some (.val .uint destinationWidth destinationRows))
    (rawExponent : Semantics.lookupBy exponent names =
      some (.val .uint exponentWidth exponentRows))
    (out input power : Idx names.toNCtx.ctx (.val .uint))
    (destinationType : names.toNCtx.lookupTy (Var.ofName destination) = some (.val .uint))
    (destinationIndex : names.toNCtx.idx (Var.ofName destination) (.val .uint) = .ok out)
    (baseType : names.toNCtx.lookupTy (Var.ofName base) = some (.val .uint))
    (baseIndex : names.toNCtx.idx (Var.ofName base) (.val .uint) = .ok input)
    (exponentType : names.toNCtx.lookupTy (Var.ofName exponent) = some (.val .uint))
    (exponentIndex : names.toNCtx.idx (Var.ofName exponent) (.val .uint) = .ok power)
    (scope : ElabScope) (memo : CallMemo) (unchecked : scope.unchecked = true)
    (state : State K names.toNCtx.ctx) :
    let execute := fun (P : SProg K) =>
      (SProg.chain names.toNCtx.names names.toNCtx.ctx P).map
        (fun ⟨ctx, code⟩ => (code.run state).map
          (fun output => (⟨ctx, output⟩ : Sigma (Out K state.H))))
    (elabStmtPWith K (elabRecCore K ())
      (.assign (.name destination) (.binop .powW (.name base) (.name exponent)))
      scope (names, counter) memo :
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
  rw [preprocess_unsigned_power_actual K names destination base exponent
    destinationWidth width exponentWidth counter destinationRows rows exponentRows
    scope memo unchecked rawDestination rawBase rawExponent]
  obtain ⟨body, pub⟩ : ∃ body, elabStmt1 K = elabStmt1With K body := ⟨_, by
    unfold elabStmt1
    dsimp only [elabRecCore, elabRecWithCallbacks]
    rw [elabStmt1ClosedWith_eq]⟩
  rw [pub]
  exact unsigned_assignment_execute K names destination base exponent width destinationWidth
    counter valid rows destinationRows rawBase rawDestination out input power
    destinationType destinationIndex baseType baseIndex exponentType exponentIndex
    body scope memo state

/-- Actual transparent-entry execution returns wrapped power under the existing
operand-read facts. These parsed-slot reads do not assert Source-name agreement;
every destination alias and complete prior state is retained. -/
theorem unsigned_entry_result_v2 [FreshNames] {E : Source.Env}
    (G : Source.Glob E) (F : Source.Fr) (st : Source.St E) (K : Contract) (names : ECtx)
    (destination base exponent : String) (width destinationWidth exponentWidth counter : Nat)
    (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (rows destinationRows exponentRows : List (String × Nat))
    (rawBase : Semantics.lookupBy base names = some (.val .uint width rows))
    (rawDestination : Semantics.lookupBy destination names =
      some (.val .uint destinationWidth destinationRows))
    (rawExponent : Semantics.lookupBy exponent names =
      some (.val .uint exponentWidth exponentRows))
    (out input power : Idx names.toNCtx.ctx (.val .uint))
    (destinationType : names.toNCtx.lookupTy (Var.ofName destination) = some (.val .uint))
    (destinationIndex : names.toNCtx.idx (Var.ofName destination) (.val .uint) = .ok out)
    (baseType : names.toNCtx.lookupTy (Var.ofName base) = some (.val .uint))
    (baseIndex : names.toNCtx.idx (Var.ofName base) (.val .uint) = .ok input)
    (exponentType : names.toNCtx.lookupTy (Var.ofName exponent) = some (.val .uint))
    (exponentIndex : names.toNCtx.idx (Var.ofName exponent) (.val .uint) = .ok power)
    (scope : ElabScope) (memo : CallMemo) (unchecked : scope.unchecked = true)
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
    (elabStmtPWith K (elabRecCore K ())
      (.assign (.name destination) (.binop .powW (.name base) (.name exponent)))
      scope (names, counter) memo :
        Except String ((SProg K × (ECtx × Nat)) × CallMemo)).map
        (fun ((P, snapshot), cache) => (execute P, snapshot, cache)) = (do
      fitCheck K names .uint destinationWidth
        (lowBits width (.binop .powW (.name base) (.name exponent)))
      let t := UnsignedNarrowing.ty width valid
      pure (.ok (.ok (⟨names.toNCtx.ctx,
        ⟨state.setLocal out (integerValue t (t.wrap (x^y.toNat)) (t.wrap_mem _)),
          List.prefix_refl _⟩⟩ : Sigma (Out K state.H))), (names, counter), memo)) := by
  dsimp only
  rw [preprocess_unsigned_power_actual K names destination base exponent
    destinationWidth width exponentWidth counter destinationRows rows exponentRows
    scope memo unchecked rawDestination rawBase rawExponent]
  obtain ⟨body, pub⟩ : ∃ body, elabStmt1 K = elabStmt1With K body := ⟨_, by
    unfold elabStmt1
    dsimp only [elabRecCore, elabRecWithCallbacks]
    rw [elabStmt1ClosedWith_eq]⟩
  rw [pub]
  exact unsigned_assignment_result G F st K names destination base exponent width destinationWidth
    counter valid rows destinationRows rawBase rawDestination out input power
    destinationType destinationIndex baseType baseIndex exponentType exponentIndex
    body scope memo state bits exponentValid x y hx hy readBase readExponent


/-- The actual transparent unsigned entry refuses an undersized destination
before parsed operand or destination checking. Raw metadata and the whole
compiler state are arbitrary; no successful parsed lookup is required. -/
theorem unsigned_entry_fit_error_v2 [FreshNames] (K : Contract) (names : ECtx)
    (destination base exponent : String) (width destinationWidth exponentWidth counter : Nat)
    (rows destinationRows exponentRows : List (String × Nat))
    (rawBase : Semantics.lookupBy base names = some (.val .uint width rows))
    (rawDestination : Semantics.lookupBy destination names =
      some (.val .uint destinationWidth destinationRows))
    (rawExponent : Semantics.lookupBy exponent names =
      some (.val .uint exponentWidth exponentRows))
    (belowWord : destinationWidth < 256) (tooNarrow : destinationWidth < width)
    (scope : ElabScope) (memo : CallMemo) (unchecked : scope.unchecked = true) :
    elabStmtPWith K (elabRecCore K ())
      (.assign (.name destination) (.binop .powW (.name base) (.name exponent)))
      scope (names, counter) memo =
      .error s!"a {tyName .uint width} where a {tyName .uint destinationWidth} is expected: write {tyName .uint destinationWidth}(…)" := by
  rw [preprocess_unsigned_power_actual K names destination base exponent
    destinationWidth width exponentWidth counter destinationRows rows exponentRows
    scope memo unchecked rawDestination rawBase rawExponent]
  obtain ⟨body, pub⟩ : ∃ body, elabStmt1 K = elabStmt1With K body := ⟨_, by
    unfold elabStmt1
    dsimp only [elabRecCore, elabRecWithCallbacks]
    rw [elabStmt1ClosedWith_eq]⟩
  rw [pub]
  exact unsigned_assignment_fit_error K names destination base exponent width destinationWidth
    counter rows destinationRows rawBase rawDestination belowWord tooNarrow body scope memo


private theorem unsigned_power_signed_check_error [FreshNames] (K : Contract) (names : NCtx)
    (width : Nat) (base exponent : String) (input power : Idx names.ctx (.val .uint))
    (baseType : names.lookupTy (Var.ofName base) = some (.val .uint))
    (baseIndex : names.idx (Var.ofName base) (.val .uint) = .ok input)
    (exponentType : names.lookupTy (Var.ofName exponent) = some (.val .uint))
    (exponentIndex : names.idx (Var.ofName exponent) (.val .uint) = .ok power) :
    check K names .int (lowBits width (.binop .powW (.name base) (.name exponent))) =
      .error "a uint where a int is expected" := by
  have reject (op : BinOp) (a b : RawExpr) (v : Val K names.ctx .uint)
      (hc : (RawExpr.binop op a b).constRat? = none) (hl : a.isLit = false)
      (hs : synth K names (.binop op a b) = .ok (.val .uint v)) :
      check K names .int (.binop op a b) = .error "a uint where a int is expected" := by
    rw [check]
    simp only [hc, hl, Bool.false_and, Bool.false_eq_true, ↓reduceIte, checkVia, hs]
    rfl
  have checked := word_power_checks K names base exponent input power
    baseType baseIndex exponentType exponentIndex
  by_cases narrow : width < 256
  · have hs := synth_uint_literal_op K names .mod
      (.binop .powW (.name base) (.name exponent)) _ (2^width)
      (UnsignedNarrowing.modulus_range width narrow) rfl (Or.inr (Or.inl rfl))
      rfl rfl checked.1 checked.2
    simp only [lowBits, show ¬256 ≤ width by omega, ↓reduceIte]
    exact reject .mod _ _ _ rfl rfl hs
  · simp only [lowBits, show 256 ≤ width by omega, ↓reduceIte]
    exact reject .powW _ _ _ rfl rfl checked.1

/-- The actual transparent unsigned entry keeps width checking before a signed
parsed destination refusal. Raw metadata and parsed lookups remain separate;
no successful fit check, emitted program or Source-slot equality is assumed. -/
theorem unsigned_entry_signed_destination_error_v2 [FreshNames] (K : Contract) (names : ECtx)
    (destination base exponent : String) (width destinationWidth exponentWidth counter : Nat)
    (rows destinationRows exponentRows : List (String × Nat))
    (rawBase : Semantics.lookupBy base names = some (.val .uint width rows))
    (rawDestination : Semantics.lookupBy destination names =
      some (.val .uint destinationWidth destinationRows))
    (rawExponent : Semantics.lookupBy exponent names =
      some (.val .uint exponentWidth exponentRows))
    (out : Idx names.toNCtx.ctx (.val .int)) (input power : Idx names.toNCtx.ctx (.val .uint))
    (destinationType : names.toNCtx.lookupTy (Var.ofName destination) = some (.val .int))
    (destinationIndex : names.toNCtx.idx (Var.ofName destination) (.val .int) = .ok out)
    (baseType : names.toNCtx.lookupTy (Var.ofName base) = some (.val .uint))
    (baseIndex : names.toNCtx.idx (Var.ofName base) (.val .uint) = .ok input)
    (exponentType : names.toNCtx.lookupTy (Var.ofName exponent) = some (.val .uint))
    (exponentIndex : names.toNCtx.idx (Var.ofName exponent) (.val .uint) = .ok power)
    (scope : ElabScope) (memo : CallMemo) (unchecked : scope.unchecked = true) :
    elabStmtPWith K (elabRecCore K ())
      (.assign (.name destination) (.binop .powW (.name base) (.name exponent)))
      scope (names, counter) memo = (do
        fitCheck K names .uint destinationWidth
          (lowBits width (.binop .powW (.name base) (.name exponent)))
        .error "a uint where a int is expected") := by
  rw [preprocess_unsigned_power_actual K names destination base exponent
    destinationWidth width exponentWidth counter destinationRows rows exponentRows
    scope memo unchecked rawDestination rawBase rawExponent]
  obtain ⟨body, pub⟩ : ∃ body, elabStmt1 K = elabStmt1With K body := ⟨_, by
    unfold elabStmt1
    dsimp only [elabRecCore, elabRecWithCallbacks]
    rw [elabStmt1ClosedWith_eq]⟩
  rw [pub]
  have typed : intTyOf K names (.binop .powW (.name base) (.name exponent)) =
      some (.uint, width) := raw_name_type K names base .uint width rows rawBase
  have narrowed : narrowPure K true names (.binop .powW (.name base) (.name exponent)) =
      .ok (lowBits width (.binop .powW (.name base) (.name exponent))) := by
    by_cases wide : 256 ≤ width <;>
      simp [lowBits, narrowPure, narrowWrapNode, typed, wide,
        pure, Except.pure, bind, Except.bind]
  rw [narrowed]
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
  have hs := name_synth K names.toNCtx destination .int out destinationType destinationIndex
  have checked := unsigned_power_signed_check_error K names.toNCtx width base exponent input power
    baseType baseIndex exponentType exponentIndex
  simp only [bind_ok]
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


private theorem unsigned_entry_checked_receipt [FreshNames] (K : Contract) (names : ECtx)
    (destination base exponent : String) (width destinationWidth exponentWidth counter : Nat)
    (rows destinationRows exponentRows : List (String × Nat))
    (rawBase : Semantics.lookupBy base names = some (.val .uint width rows))
    (rawDestination : Semantics.lookupBy destination names =
      some (.val .uint destinationWidth destinationRows))
    (rawExponent : Semantics.lookupBy exponent names =
      some (.val .uint exponentWidth exponentRows))
    (p : PrimTy) (out : Idx names.toNCtx.ctx (.val p))
    (destinationType : names.toNCtx.lookupTy (Var.ofName destination) = some (.val p))
    (destinationIndex : names.toNCtx.idx (Var.ofName destination) (.val p) = .ok out)
    (scope : ElabScope) (memo : CallMemo) (unchecked : scope.unchecked = true) :
    elabStmtPWith K (elabRecCore K ())
      (.assign (.name destination) (.binop .powW (.name base) (.name exponent)))
      scope (names, counter) memo = (do
        fitCheck K names .uint destinationWidth
          (lowBits width (.binop .powW (.name base) (.name exponent)))
        let value ← check K names.toNCtx p
          (lowBits width (.binop .powW (.name base) (.name exponent)))
        pure (([SStmt.of names.toNCtx (.assignLocal out value)], (names, counter)), memo)) := by
  rw [preprocess_unsigned_power_actual K names destination base exponent
    destinationWidth width exponentWidth counter destinationRows rows exponentRows
    scope memo unchecked rawDestination rawBase rawExponent]
  obtain ⟨body, pub⟩ : ∃ body, elabStmt1 K = elabStmt1With K body := ⟨_, by
    unfold elabStmt1
    dsimp only [elabRecCore, elabRecWithCallbacks]
    rw [elabStmt1ClosedWith_eq]⟩
  rw [pub]
  have typed : intTyOf K names (.binop .powW (.name base) (.name exponent)) =
      some (.uint, width) := raw_name_type K names base .uint width rows rawBase
  have narrowed : narrowPure K true names (.binop .powW (.name base) (.name exponent)) =
      .ok (lowBits width (.binop .powW (.name base) (.name exponent))) := by
    by_cases wide : 256 ≤ width <;>
      simp [lowBits, narrowPure, narrowWrapNode, typed, wide,
        pure, Except.pure, bind, Except.bind]
  rw [narrowed]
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
  have hs := name_synth K names.toNCtx destination p out destinationType destinationIndex
  simp only [bind_ok]
  cases hf : fitCheck K names .uint destinationWidth
    (lowBits width (.binop .powW (.name base) (.name exponent)))
  all_goals simp only [hf, bind, Except.bind, pure, Except.pure] at post
  all_goals by_cases wide : 256 ≤ width
  all_goals simp only [lowBits, wide, ↓reduceIte] at post hf ⊢
  all_goals unfold elabStmt1With
  all_goals simp only [run_bind, post, bind_ok]
  all_goals first
    | rfl
    | simp only [synthM, nctx, pure_bind, run_bind, hg, bind_ok, hs, lift_ok, hp, checkIn]
      cases hc : check K names.toNCtx p
        (lowBits width (.binop .powW (.name base) (.name exponent))) <;>
        simp_all only [lowBits, ↓reduceIte] <;> rfl

/-- Actual transparent-entry execution retains the operand checker itself.
No parsed operand success, emitted program or runtime result is assumed. Width
and checker errors remain elaboration errors, before placement and execution. -/
theorem unsigned_entry_checked_execute_v2 [FreshNames] (K : Contract) (names : ECtx)
    (destination base exponent : String) (width destinationWidth exponentWidth counter : Nat)
    (rows destinationRows exponentRows : List (String × Nat))
    (rawBase : Semantics.lookupBy base names = some (.val .uint width rows))
    (rawDestination : Semantics.lookupBy destination names =
      some (.val .uint destinationWidth destinationRows))
    (rawExponent : Semantics.lookupBy exponent names =
      some (.val .uint exponentWidth exponentRows))
    (p : PrimTy) (out : Idx names.toNCtx.ctx (.val p))
    (destinationType : names.toNCtx.lookupTy (Var.ofName destination) = some (.val p))
    (destinationIndex : names.toNCtx.idx (Var.ofName destination) (.val p) = .ok out)
    (scope : ElabScope) (memo : CallMemo) (unchecked : scope.unchecked = true)
    (state : State K names.toNCtx.ctx) :
    let execute := fun (P : SProg K) =>
      (SProg.chain names.toNCtx.names names.toNCtx.ctx P).map
        (fun ⟨ctx, code⟩ => (code.run state).map
          (fun output => (⟨ctx, output⟩ : Sigma (Out K state.H))))
    (elabStmtPWith K (elabRecCore K ())
      (.assign (.name destination) (.binop .powW (.name base) (.name exponent)))
      scope (names, counter) memo :
        Except String ((SProg K × (ECtx × Nat)) × CallMemo)).map
        (fun ((P, snapshot), cache) => (execute P, snapshot, cache)) = (do
      fitCheck K names .uint destinationWidth
        (lowBits width (.binop .powW (.name base) (.name exponent)))
      let value ← check K names.toNCtx p
        (lowBits width (.binop .powW (.name base) (.name exponent)))
      let executed := (value.evalT state).map (fun result =>
        (⟨names.toNCtx.ctx, ⟨state.setLocal out result, List.prefix_refl _⟩⟩ : Sigma (Out K state.H)))
      pure (.ok executed, (names, counter), memo)) := by
  dsimp only
  rw [unsigned_entry_checked_receipt K names destination base exponent width destinationWidth
    exponentWidth counter rows destinationRows exponentRows rawBase rawDestination rawExponent
    p out destinationType destinationIndex scope memo unchecked]
  cases hf : fitCheck K names .uint destinationWidth
    (lowBits width (.binop .powW (.name base) (.name exponent))) with
  | error err => rfl
  | ok success =>
    cases success
    simp only [bind, Except.bind]
    cases hc : check K names.toNCtx p
      (lowBits width (.binop .powW (.name base) (.name exponent))) with
    | error err => rfl
    | ok value =>
      simp only [bind, Except.bind, pure, Except.pure, Except.map]
      rw [ProducerRing.chain_assignment]
      have runtime : (Prog.cons (.assignLocal out value) .nil).run state =
          ((value.evalT state).map fun result =>
            (⟨state.setLocal out result, List.prefix_refl _⟩ : Out K state.H names.toNCtx.ctx)) := by
        change TRun.seq (TRun.assignLocal out value) TRun.nil state = _
        cases h : value.evalT state <;>
          simp only [TRun.seq, TRun.assignLocal, h, bind, Except.bind, pure, Except.pure] <;> rfl
      simp only [Except.map, runtime]
      cases value.evalT state <;> rfl

/-- A completed transparent `destination = base ** exponent;` entry in unchecked
scope exposes its actual fit check, checked value and evaluation. The snapshot and
memo are unchanged, and the complete returned state is one local write. -/
theorem unsigned_entry_completed_v2 [FreshNames] (K : Contract) (names : ECtx)
    (destination base exponent : String) (width destinationWidth exponentWidth counter : Nat)
    (rows destinationRows exponentRows : List (String × Nat))
    (rawBase : Semantics.lookupBy base names = some (.val .uint width rows))
    (rawDestination : Semantics.lookupBy destination names =
      some (.val .uint destinationWidth destinationRows))
    (rawExponent : Semantics.lookupBy exponent names =
      some (.val .uint exponentWidth exponentRows))
    (p : PrimTy) (out : Idx names.toNCtx.ctx (.val p))
    (destinationType : names.toNCtx.lookupTy (Var.ofName destination) = some (.val p))
    (destinationIndex : names.toNCtx.idx (Var.ofName destination) (.val p) = .ok out)
    (scope : ElabScope) (memo : CallMemo) (unchecked : scope.unchecked = true)
    (state : State K names.toNCtx.ctx)
    (final : Sigma (Out K state.H)) (snapshot : ECtx × Nat) (cache : CallMemo)
    (completed :
    let execute := fun (P : SProg K) =>
      (SProg.chain names.toNCtx.names names.toNCtx.ctx P).map
        (fun ⟨ctx, code⟩ => (code.run state).map
          (fun output => (⟨ctx, output⟩ : Sigma (Out K state.H))))
    (elabStmtPWith K (elabRecCore K ())
      (.assign (.name destination) (.binop .powW (.name base) (.name exponent)))
      scope (names, counter) memo :
        Except String ((SProg K × (ECtx × Nat)) × CallMemo)).map
        (fun ((P, snapshot), cache) => (execute P, snapshot, cache)) = .ok (.ok (.ok final), snapshot, cache)) :
    fitCheck K names .uint destinationWidth
      (lowBits width (.binop .powW (.name base) (.name exponent))) = .ok () ∧
    ∃ value : Val K names.toNCtx.ctx p,
      check K names.toNCtx p
        (lowBits width (.binop .powW (.name base) (.name exponent))) = .ok value ∧
      ∃ result : p.Denote,
        value.evalT state = .ok result ∧
        final = (⟨names.toNCtx.ctx,
          ⟨state.setLocal out result, List.prefix_refl _⟩⟩ : Sigma (Out K state.H)) ∧
        snapshot = (names, counter) ∧ cache = memo ∧
        TGFrame .pure state final.2.st := by
  dsimp only at completed
  rw [unsigned_entry_checked_execute_v2 K names destination base exponent width
    destinationWidth exponentWidth counter rows destinationRows exponentRows
    rawBase rawDestination rawExponent p out destinationType destinationIndex
    scope memo unchecked state] at completed
  cases hf : fitCheck K names .uint destinationWidth
    (lowBits width (.binop .powW (.name base) (.name exponent))) with
  | error err => simp only [hf, bind, Except.bind] at completed; cases completed
  | ok success =>
    cases success
    simp only [hf, bind, Except.bind] at completed
    cases hc : check K names.toNCtx p
      (lowBits width (.binop .powW (.name base) (.name exponent))) with
    | error err => simp only [hc, bind, Except.bind] at completed; cases completed
    | ok value =>
      simp only [hc, bind, Except.bind, pure, Except.pure] at completed
      cases hv : value.evalT state with
      | error err => simp only [hv, Except.map] at completed; cases completed
      | ok result =>
        simp only [hv, Except.map, Except.ok.injEq, Prod.mk.injEq] at completed
        rcases completed with ⟨hfinal, hsnapshot, hcache⟩
        subst final snapshot cache
        exact ⟨rfl, value, rfl, result, hv, rfl, rfl, rfl, TGFrame.setLocal state out result⟩

end Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerPower
