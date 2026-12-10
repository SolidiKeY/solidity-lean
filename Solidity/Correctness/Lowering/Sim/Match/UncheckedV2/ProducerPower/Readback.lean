import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.ProducerPower

/-! Checked signed readback after an explicit word capture, including parsed-name aliases.
This does not establish that the public producer selects or performs the capture. -/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerPower
open Solidity.Lowering.G16.Arithmetic
open Solidity.Lowering.V07

open UncheckedQuotRemProducerV2 in
/-- After a word capture, actual signed-readback checking evaluates either the
new head as exponent or the shifted caller slot, according to parsed-name lookup.
Both branches remain supported; this does not assert public capture selection. -/
theorem signed_readback_after_word [FreshNames] {E : Source.Env}
    (G : Source.Glob E) (F : Source.Fr) (st : Source.St E)
    (K : Contract) (names : ECtx) (exponent : String) (counter width bits : Nat)
    (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (exponentValid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (power : Idx names.toNCtx.ctx (.val .uint))
    (exponentType : names.toNCtx.lookupTy (Var.ofName exponent) = some (.val .uint))
    (exponentIndex : names.toNCtx.idx (Var.ofName exponent) (.val .uint) = .ok power)
    (state : State K names.toNCtx.ctx) (word y : Int)
    (hw : Source.IntTy.u256.lo ≤ word ∧ word ≤ Source.IntTy.u256.hi)
    (hy : (UnsignedNarrowing.ty bits exponentValid).lo ≤ y ∧
      y ≤ (UnsignedNarrowing.ty bits exponentValid).hi)
    (readExponent : TEnv.get power state.env =
      integerValue (UnsignedNarrowing.ty bits exponentValid) y hy) :
    let name := toString (Var.fresh "se" counter)
    let after : ECtx := (name, .val .uint 256) :: names
    let reached : State K after.toNCtx.ctx := state.push (t := .val .uint)
      (integerValue .u256 word hw)
    let selected := if Var.ofName name = Var.ofName exponent then word else y
    (check K after.toNCtx .int
      (signedAt width (.binop .powW (.name name) (.name exponent)))).map
      (fun value => value.evalT reached) =
      .ok (.ok (integerValue (SignedWidthCasts.ty width valid)
        ((SignedWidthCasts.ty width valid).wrap (word^selected.toNat))
        ((SignedWidthCasts.ty width valid).wrap_mem (word^selected.toNat)))) := by
  dsimp only
  let name := toString (Var.fresh "se" counter)
  have baseType : (ECtx.toNCtx ((name, .val .uint 256) :: names)).lookupTy
      (Var.ofName name) = some (.val .uint) := by
    rw [scalar_capture_lookup]
    simp only [↓reduceIte]
  have exponentType' : (ECtx.toNCtx ((name, .val .uint 256) :: names)).lookupTy
      (Var.ofName exponent) = some (.val .uint) := by
    rw [scalar_capture_lookup, exponentType]
    split <;> rfl
  by_cases same : Var.ofName name = Var.ofName exponent
  · dsimp only [name] at same
    simp only [same, ↓reduceIte]
    exact signed_power_check_result G F st K
      (ECtx.toNCtx ((name, .val .uint 256) :: names)) name exponent width valid 256 (by decide)
      .here .here baseType (scalar_capture_idx_same names name name .uint 256 rfl)
      exponentType' (scalar_capture_idx_same names name exponent .uint 256 same)
      _ word word hw hw rfl rfl
  · dsimp only [name] at same
    have shifted : (ECtx.toNCtx ((name, .val .uint 256) :: names)).idx
        (Var.ofName exponent) (.val .uint) = .ok (.there power) := by
      rw [scalar_capture_idx_ne names name exponent .uint .uint 256 same, exponentIndex]
      rfl
    simp only [same, ↓reduceIte]
    exact signed_power_check_result G F st K
      (ECtx.toNCtx ((name, .val .uint 256) :: names)) name exponent width valid bits exponentValid
      .here (.there power) baseType (scalar_capture_idx_same names name name .uint 256 rfl)
      exponentType' shifted _ word y hw hy rfl readExponent

/-- Actual signed-to-word evaluation feeds checked readback after an explicit
push. A parsed-equal exponent reads the converted word; otherwise it reads the
shifted caller slot. This does not assert public capture or Source-slot selection. -/
theorem signed_conversion_readback [FreshNames] {E : Source.Env}
    (G : Source.Glob E) (F : Source.Fr) (st : Source.St E)
    (K : Contract) (names : ECtx) (exponent : String) (counter width bits : Nat)
    (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (exponentValid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (input : Idx names.toNCtx.ctx (.val .int))
    (power : Idx names.toNCtx.ctx (.val .uint))
    (exponentType : names.toNCtx.lookupTy (Var.ofName exponent) = some (.val .uint))
    (exponentIndex : names.toNCtx.idx (Var.ofName exponent) (.val .uint) = .ok power)
    (state : State K names.toNCtx.ctx) (x y : Int)
    (hx : (SignedWidthCasts.ty width valid).lo ≤ x ∧
      x ≤ (SignedWidthCasts.ty width valid).hi)
    (hy : (UnsignedNarrowing.ty bits exponentValid).lo ≤ y ∧
      y ≤ (UnsignedNarrowing.ty bits exponentValid).hi)
    (readBase : TEnv.get input state.env = integerValue (SignedWidthCasts.ty width valid) x hx)
    (readExponent : TEnv.get power state.env =
      integerValue (UnsignedNarrowing.ty bits exponentValid) y hy) :
    let name := toString (Var.fresh "se" counter)
    let after : ECtx := (name, .val .uint 256) :: names
    let selected := if Var.ofName name = Var.ofName exponent then Source.IntTy.u256.wrap x else y
    ((Val.unop .toUint rfl rfl (.simple (.local input))).evalT state).map
      (fun word =>
        (check K after.toNCtx .int
          (signedAt width (.binop .powW (.name name) (.name exponent)))).map
          (fun value => value.evalT (state.push (t := .val .uint) word))) =
      .ok (.ok (.ok (integerValue (SignedWidthCasts.ty width valid)
        ((SignedWidthCasts.ty width valid).wrap (x^selected.toNat))
        ((SignedWidthCasts.ty width valid).wrap_mem (x^selected.toNat))))) := by
  dsimp only
  rw [WordCasts.to_uint_run state (.simple (.local input)) x
    (SignedWidthCasts.word_range width valid x hx)
    (congrArg Except.ok readBase)]
  have checked := signed_readback_after_word G F st K names exponent counter width bits
    valid exponentValid power exponentType exponentIndex state (Source.IntTy.u256.wrap x) y
    (Source.IntTy.u256.wrap_mem x) hy readExponent
  exact congrArg Except.ok (checked.trans
    (congrArg Except.ok (congrArg Except.ok (Subtype.ext
      (signed_power_conversion width valid x _)))))


/-- Execute the actual primitive capture/writeback receipt. Elaboration, placement
and runtime failures remain separate; successful runs retain the full state and
elaborator snapshot, including newest-capture destination aliases. -/
theorem capture_writeback_execute [FreshNames] (K : Contract) (names : ECtx)
    (destination base exponent : String) (width destinationWidth counter : Nat)
    (baseRows destinationRows : List (String × Nat))
    (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (rawBase : Semantics.lookupBy base names = some (.val .int width baseRows))
    (rawDestination : Semantics.lookupBy destination names = some (.val .int destinationWidth destinationRows))
    (input out : Idx names.toNCtx.ctx (.val .int))
    (baseType : names.toNCtx.lookupTy (Var.ofName base) = some (.val .int))
    (baseIndex : names.toNCtx.idx (Var.ofName base) (.val .int) = .ok input)
    (destinationType : names.toNCtx.lookupTy (Var.ofName destination) = some (.val .int))
    (destinationIndex : names.toNCtx.idx (Var.ofName destination) (.val .int) = .ok out)
    (power : Idx names.toNCtx.ctx (.val .uint))
    (exponentType : names.toNCtx.lookupTy (Var.ofName exponent) = some (.val .uint))
    (exponentIndex : names.toNCtx.idx (Var.ofName exponent) (.val .uint) = .ok power)
    (rc : ElabRec K) (scope : ElabScope) (memo : CallMemo)
    (state : State K names.toNCtx.ctx) :
    let x := toString (Var.fresh "se" counter)
    let y := toString (Var.fresh "se" (counter + 1))
    let first : ECtx := (x, .val .uint 256) :: names
    let after : ECtx := (y, .val .int width) :: first
    let selected : Idx first.toNCtx.ctx (.val .uint) :=
      if Var.ofName x = Var.ofName exponent then .here else .there power
    let execute := fun (P : SProg K) =>
      (SProg.chain names.toNCtx.names names.toNCtx.ctx P).map
        (fun ⟨ctx, code⟩ => (code.run state).map
          (fun output => (⟨ctx, output⟩ : Sigma (Out K state.H))))
    ((do
      let (captures, result) ← (do
        let (P, word) ← castCapture K "uint" (.name base)
        let (Q, result) ← castCapture K (tyName .int width)
          (.binop .powW word (.name exponent))
        pure (P ++ Q, result) : ElabM (SProg K × RawExpr))
      let writeback ← elabStmt1With K rc (.assign (.name destination) result)
      pure (captures ++ writeback) : ElabM (SProg K)) scope (names, counter) memo).map
        (fun ((P, snapshot), cache) => (execute P, snapshot, cache)) = (do
      checkFresh K names x
      checkFresh K first y
      fitCheck K after .int destinationWidth (.name y)
      if Var.ofName y ≠ Var.ofName destination ∧ Var.ofName x = Var.ofName destination then
        .error "a int where a uint is expected"
      else
        let executed : TRes (Sigma (Out K state.H)) := do
          let word ← (Val.unop .toUint rfl rfl (.simple (.local input))).evalT state
          let value ← (PowerCaptureTransport.signedReadback width (.binop .powW rfl rfl
            (.simple (.local .here)) (.simple (.local selected)))).evalT
              (state.push (t := .val .uint) word)
          let final := if Var.ofName y = Var.ofName destination then
            (state.push (t := .val .uint) word).push (t := .val .int) value
          else ((state.setLocal out value).push (t := .val .uint) word).push
            (t := .val .int) value
          pure ⟨.val .int :: .val .uint :: names.toNCtx.ctx,
            ⟨final, by dsimp only [final]; split <;> exact List.prefix_refl _⟩⟩
        pure (.ok executed, (after, counter + 1 + 1), memo)) := by
  dsimp only
  rw [capture_writeback_run K names destination base exponent width destinationWidth counter
    baseRows destinationRows valid rawBase rawDestination input out baseType baseIndex
    destinationType destinationIndex power exponentType exponentIndex rc scope memo]
  cases fresh₁ : checkFresh K names (toString (Var.fresh "se" counter)) with
  | error err => rfl
  | ok success =>
    cases success
    cases fresh₂ : checkFresh K
        ((toString (Var.fresh "se" counter), .val .uint 256) :: names)
        (toString (Var.fresh "se" (counter + 1))) with
    | error err => rfl
    | ok success =>
      cases success
      cases fit : fitCheck K
          ((toString (Var.fresh "se" (counter + 1)), .val .int width) ::
            (toString (Var.fresh "se" counter), .val .uint 256) :: names)
          .int destinationWidth (.name (toString (Var.fresh "se" (counter + 1)))) with
      | error err => rfl
      | ok success =>
        cases success
        simp only [bind, Except.bind, pure, Except.pure]
        by_cases latest : Var.ofName (toString (Var.fresh "se" (counter + 1))) =
            Var.ofName destination
        · simp only [latest, ne_eq, not_true_eq_false, false_and, eq_self, ↓reduceIte, Except.map]
          simp only [List.cons_append, List.nil_append]
          rw [capture_writeback_chain]
          change _ = _
          cases firstRun : (Val.unop .toUint rfl rfl (.simple (.local input))).evalT state with
          | error err => simp only [Prog.run, Prog.runR_eq, Prog.runC, Stmt.runC, TRun.seq, TRun.declLocal, firstRun]; rfl
          | ok word =>
            cases secondRun : (PowerCaptureTransport.signedReadback width (.binop .powW rfl rfl
              (.simple (.local .here)) (.simple (.local
                (if Var.ofName (toString (Var.fresh "se" counter)) = Var.ofName exponent then
                  .here else .there power))))).evalT (state.push (t := .val .uint) word) with
            | error err => simp only [Prog.run, Prog.runR_eq, Prog.runC, Stmt.runC, TRun.seq, TRun.declLocal, firstRun, secondRun, bind, Except.bind, pure, Except.pure]; rfl
            | ok value => simp only [Prog.run, Prog.runR_eq, Prog.runC, Stmt.runC, TRun.seq, TRun.declLocal, firstRun, secondRun, bind, Except.bind, pure, Except.pure]; rfl
        · by_cases earlier : Var.ofName (toString (Var.fresh "se" counter)) = Var.ofName destination
          · simp only [ne_eq, latest, earlier, ↓reduceIte, not_false_eq_true, and_self, Except.map]
          · simp only [ne_eq, latest, earlier, ↓reduceIte, and_false, Except.map]
            simp only [List.cons_append, List.nil_append]
            rw [capture_writeback_chain]
            simp only [Except.map]
            have run := PowerCaptureTransport.signedPrefix_run state width
              (.fresh "se" counter) (.fresh "se" (counter + 1)) out (.simple (.local input))
              (.simple (.local (if Var.ofName (toString (Var.fresh "se" counter)) =
                Var.ofName exponent then .here else .there power)))
            unfold PowerCaptureTransport.signedPrefix at run
            rw [run]
            cases firstRun : (Val.unop .toUint rfl rfl (.simple (.local input))).evalT state with
            | error err => rfl
            | ok word =>
              simp only [bind, Except.bind, pure, Except.pure]
              cases (PowerCaptureTransport.signedReadback width (.binop .powW rfl rfl
                (.simple (.local .here)) (.simple (.local
                  (if Var.ofName (toString (Var.fresh "se" counter)) = Var.ofName exponent then
                    .here else .there power))))).evalT (state.push (t := .val .uint) word) <;> rfl

open UncheckedQuotRemProducerV2 in
/-- Runtime signed readback of the actual converted base, retaining the parsed
exponent choice. This consumes checked readback, not a Source-slot equality. -/
private theorem captured_signed_power_run [FreshNames] {E : Source.Env}
    (G : Source.Glob E) (F : Source.Fr) (st : Source.St E)
    (K : Contract) (names : ECtx) (exponent : String) (counter width bits : Nat)
    (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (exponentValid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (input : Idx names.toNCtx.ctx (.val .int))
    (power : Idx names.toNCtx.ctx (.val .uint))
    (exponentType : names.toNCtx.lookupTy (Var.ofName exponent) = some (.val .uint))
    (exponentIndex : names.toNCtx.idx (Var.ofName exponent) (.val .uint) = .ok power)
    (state : State K names.toNCtx.ctx) (x y : Int)
    (hx : (SignedWidthCasts.ty width valid).lo ≤ x ∧
      x ≤ (SignedWidthCasts.ty width valid).hi)
    (hy : (UnsignedNarrowing.ty bits exponentValid).lo ≤ y ∧
      y ≤ (UnsignedNarrowing.ty bits exponentValid).hi)
    (readBase : TEnv.get input state.env = integerValue (SignedWidthCasts.ty width valid) x hx)
    (readExponent : TEnv.get power state.env =
      integerValue (UnsignedNarrowing.ty bits exponentValid) y hy) :
    let name := toString (Var.fresh "se" counter)
    let first : ECtx := (name, .val .uint 256) :: names
    let selected : Idx first.toNCtx.ctx (.val .uint) :=
      if Var.ofName name = Var.ofName exponent then .here else .there power
    let word := integerValue .u256 (Source.IntTy.u256.wrap x) (Source.IntTy.u256.wrap_mem x)
    let n := if Var.ofName name = Var.ofName exponent then Source.IntTy.u256.wrap x else y
    (PowerCaptureTransport.signedReadback width (.binop .powW rfl rfl
      (.simple (.local .here)) (.simple (.local selected)))).evalT
        (state.push (t := .val .uint) word) =
      .ok (integerValue (SignedWidthCasts.ty width valid)
        ((SignedWidthCasts.ty width valid).wrap (x^n.toNat))
        ((SignedWidthCasts.ty width valid).wrap_mem (x^n.toNat))) := by
  dsimp only
  let name := toString (Var.fresh "se" counter)
  let first : ECtx := (name, .val .uint 256) :: names
  have baseType : first.toNCtx.lookupTy (Var.ofName name) = some (.val .uint) := by
    rw [scalar_capture_lookup]
    simp only [↓reduceIte]
  have exponentType' : first.toNCtx.lookupTy (Var.ofName exponent) = some (.val .uint) := by
    rw [scalar_capture_lookup, exponentType]
    split <;> rfl
  have exponentIndex' : first.toNCtx.idx (Var.ofName exponent) (.val .uint) =
      .ok (if Var.ofName name = Var.ofName exponent then .here else .there power) := by
    by_cases same : Var.ofName name = Var.ofName exponent
    · rw [if_pos same]
      exact scalar_capture_idx_same names name exponent .uint 256 same
    · rw [if_neg same, scalar_capture_idx_ne names name exponent .uint .uint 256 same,
        exponentIndex]
      rfl
  have spelling := signed_power_check K first.toNCtx name exponent width .here
    (if Var.ofName name = Var.ofName exponent then .here else .there power)
    baseType (scalar_capture_idx_same names name name .uint 256 rfl)
    exponentType' exponentIndex'
  have checked := signed_conversion_readback G F st K names exponent counter width bits valid
    exponentValid input power exponentType exponentIndex state x y hx hy readBase readExponent
  dsimp only at checked
  rw [WordCasts.to_uint_run state (.simple (.local input)) x
    (SignedWidthCasts.word_range width valid x hx) (congrArg Except.ok readBase), spelling] at checked
  exact Except.ok.inj (Except.ok.inj checked)

/-- Actual operand reads determine the complete primitive capture/writeback
result at every supported signed width. Freshness and fit refusals still run;
parsed aliases select the converted exponent and destination exactly as emitted. -/
theorem capture_writeback_result [FreshNames] {E : Source.Env}
    (G : Source.Glob E) (F : Source.Fr) (st : Source.St E) (K : Contract) (names : ECtx)
    (destination base exponent : String) (width destinationWidth counter : Nat)
    (baseRows destinationRows : List (String × Nat))
    (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (rawBase : Semantics.lookupBy base names = some (.val .int width baseRows))
    (rawDestination : Semantics.lookupBy destination names = some (.val .int destinationWidth destinationRows))
    (input out : Idx names.toNCtx.ctx (.val .int))
    (baseType : names.toNCtx.lookupTy (Var.ofName base) = some (.val .int))
    (baseIndex : names.toNCtx.idx (Var.ofName base) (.val .int) = .ok input)
    (destinationType : names.toNCtx.lookupTy (Var.ofName destination) = some (.val .int))
    (destinationIndex : names.toNCtx.idx (Var.ofName destination) (.val .int) = .ok out)
    (power : Idx names.toNCtx.ctx (.val .uint))
    (exponentType : names.toNCtx.lookupTy (Var.ofName exponent) = some (.val .uint))
    (exponentIndex : names.toNCtx.idx (Var.ofName exponent) (.val .uint) = .ok power)
    (rc : ElabRec K) (scope : ElabScope) (memo : CallMemo)
    (state : State K names.toNCtx.ctx) (bits : Nat)
    (exponentValid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) (u v : Int)
    (hu : (SignedWidthCasts.ty width valid).lo ≤ u ∧ u ≤ (SignedWidthCasts.ty width valid).hi)
    (hv : (UnsignedNarrowing.ty bits exponentValid).lo ≤ v ∧
      v ≤ (UnsignedNarrowing.ty bits exponentValid).hi)
    (readBase : TEnv.get input state.env = integerValue (SignedWidthCasts.ty width valid) u hu)
    (readExponent : TEnv.get power state.env =
      integerValue (UnsignedNarrowing.ty bits exponentValid) v hv) :
    let x := toString (Var.fresh "se" counter)
    let y := toString (Var.fresh "se" (counter + 1))
    let first : ECtx := (x, .val .uint 256) :: names
    let after : ECtx := (y, .val .int width) :: first
    let selected := if Var.ofName x = Var.ofName exponent then Source.IntTy.u256.wrap u else v
    let word := integerValue .u256 (Source.IntTy.u256.wrap u) (Source.IntTy.u256.wrap_mem u)
    let value := integerValue (SignedWidthCasts.ty width valid)
      ((SignedWidthCasts.ty width valid).wrap (u^selected.toNat))
      ((SignedWidthCasts.ty width valid).wrap_mem (u^selected.toNat))
    let execute := fun (P : SProg K) =>
      (SProg.chain names.toNCtx.names names.toNCtx.ctx P).map
        (fun ⟨ctx, code⟩ => (code.run state).map
          (fun output => (⟨ctx, output⟩ : Sigma (Out K state.H))))
    ((do
      let (captures, result) ← (do
        let (P, word) ← castCapture K "uint" (.name base)
        let (Q, result) ← castCapture K (tyName .int width)
          (.binop .powW word (.name exponent))
        pure (P ++ Q, result) : ElabM (SProg K × RawExpr))
      let writeback ← elabStmt1With K rc (.assign (.name destination) result)
      pure (captures ++ writeback) : ElabM (SProg K)) scope (names, counter) memo).map
        (fun ((P, snapshot), cache) => (execute P, snapshot, cache)) = (do
      checkFresh K names x
      checkFresh K first y
      fitCheck K after .int destinationWidth (.name y)
      if Var.ofName y ≠ Var.ofName destination ∧ Var.ofName x = Var.ofName destination then
        .error "a int where a uint is expected"
      else
        let final := if Var.ofName y = Var.ofName destination then
            (state.push (t := .val .uint) word).push (t := .val .int) value
          else ((state.setLocal out value).push (t := .val .uint) word).push
            (t := .val .int) value
        pure (.ok (.ok (⟨.val .int :: .val .uint :: names.toNCtx.ctx,
          ⟨final, by dsimp only [final]; split <;> exact List.prefix_refl _⟩⟩ : Sigma (Out K state.H))),
          (after, counter + 1 + 1), memo)) := by
  dsimp only
  rw [capture_writeback_execute K names destination base exponent width destinationWidth counter
    baseRows destinationRows valid rawBase rawDestination input out baseType baseIndex
    destinationType destinationIndex power exponentType exponentIndex rc scope memo state]
  have conversion := WordCasts.to_uint_run state (.simple (.local input)) u
    (SignedWidthCasts.word_range width valid u hu) (congrArg Except.ok readBase)
  have readback := captured_signed_power_run G F st K names exponent counter width bits valid
    exponentValid input power exponentType exponentIndex state u v hu hv readBase readExponent
  dsimp only at readback
  simp only [conversion, bind, Except.bind, pure, Except.pure, readback]

end Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerPower
