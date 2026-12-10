import Solidity.Syntax.Elab.Lower
import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.ProducerRing

/-! Exact raw-input lowering boundaries for quotient and remainder.
These equations do not assert elaboration success or a Source simulation. -/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerQuotRem

/-- One unchecked local quotient/remainder assignment. All names may alias. -/
def raw (rem : Bool) (dest left right : String) : List RawStmt :=
  [.unchecked [.assign (.name dest)
    (.binop (if rem then .mod else .div) (.name left) (.name right))]]

/-- Loop lowering retains the exact input and both complete state layers,
for either operator and every fresh-name implementation and return context. -/
theorem raw_lower [FreshNames] (rem : Bool) (dest left right : String)
    (rs : Option (List String)) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (((lowerLoops rs (raw rem dest left right)).run sc).run st).run memo =
      .ok ((raw rem dest left right, st), memo) := by
  simp only [raw, lowerLoops, LowerKernel.fixed.1, LowerKernel.listStep,
    LowerKernel.fixed.2.1, LowerKernel.stmtStep, LowerKernel.stmtOutside,
    LowerKernel.stmtInside]
  rfl

/-- Callee-side return lowering preserves this unchecked assignment for every
return-slot list, including aliased names. It does not establish caller-tail effects. -/
theorem raw_lower_returns (rem : Bool) (dest left right : String) (rs : List String) :
    lowerReturns rs (raw rem dest left right) = .ok (raw rem dest left right) := by
  have leaf := lowerReturns_leaf (r := rs) (ss := [])
    (.assign (.name dest) (.binop (if rem then .mod else .div) (.name left) (.name right))) rfl
  simp [raw, lowerReturns_unchecked, leaf, lowerReturns_nil]
  rfl

/-- The consecutive loop/return lowering actions used inside callee preparation
preserve this body and the complete snapshot. Renaming and later caller stages are separate. -/
theorem raw_callee_lowering [FreshNames] (rem : Bool) (dest left right : String)
    (rs : List String) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (do let body ← lowerLoops (some rs) (raw rem dest left right)
        ElabM.lift (lowerReturns rs body)) sc st memo =
      .ok ((raw rem dest left right, st), memo) := by
  have lowered := raw_lower rem dest left right (some rs) sc st memo
  simp only [ReaderT.run, StateT.run] at lowered
  simp [Bind.bind, ReaderT.bind, StateT.bind, Except.bind, StateT.lift, lowered, raw_lower_returns, ElabM.lift]
  rfl


/-- Actual renaming retains the opaque expression traversal and the full snapshot. -/
theorem raw_rename [FreshNames] (ρ : List (String × String)) (rem : Bool)
    (dest left right : String) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    renameStmts ρ (raw rem dest left right) sc st memo =
      .ok (([.unchecked [.assign ((RawExpr.name dest).rename ρ)
        ((RawExpr.binop (if rem then .mod else .div) (.name left) (.name right)).rename ρ)]], st), memo) := by
  simp only [raw, renameStmts_unchecked, renameStmts_leaf _ _ (.assign _ _) rfl,
    renameStmts_nil, pure_bind]
  rfl
/-- The actual renamed expressions pass through the next two callee lowering stages. -/
theorem raw_renamed_callee_lowering [FreshNames] (ρ : List (String × String))
    (rem : Bool) (dest left right : String) (rs : List String)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (do let body ← renameStmts ρ (raw rem dest left right)
        let body ← lowerLoops (some rs) body
        ElabM.lift (lowerReturns rs body)) sc st memo =
      .ok (([.unchecked [.assign ((RawExpr.name dest).rename ρ)
        ((RawExpr.binop (if rem then .mod else .div) (.name left) (.name right)).rename ρ)]], st), memo) := by
  have leaf := lowerReturns_leaf (r := rs) (ss := [])
    (.assign ((RawExpr.name dest).rename ρ)
      ((RawExpr.binop (if rem then .mod else .div) (.name left) (.name right)).rename ρ)) rfl
  have lowered : lowerLoops (some rs)
      [.unchecked [.assign ((RawExpr.name dest).rename ρ)
        ((RawExpr.binop (if rem then .mod else .div) (.name left) (.name right)).rename ρ)]] sc st memo =
      .ok (([.unchecked [.assign ((RawExpr.name dest).rename ρ)
        ((RawExpr.binop (if rem then .mod else .div) (.name left) (.name right)).rename ρ)]], st), memo) := by
    simp only [lowerLoops, LowerKernel.fixed.1, LowerKernel.listStep, LowerKernel.fixed.2.1,
      LowerKernel.stmtStep, LowerKernel.stmtOutside, LowerKernel.stmtInside]
    rfl
  simp [Bind.bind, ReaderT.bind, StateT.bind, Except.bind, StateT.lift, raw_rename,
    lowered, ElabM.lift, lowerReturns_unchecked, leaf, lowerReturns_nil]
  rfl

open Solidity.Goals.Shrink.Lowering

/-- The Source syntax spelled by the original unchecked quotient/remainder input. -/
def sourceItems (rem : Bool) (dest left right : String) :
    Source.Syn (.list (.item .body)) :=
  .cons (.uncheckedItem (.block (.cons (.stmtItem (.simpleStmt (.exprStmt
    (.assign .assign (.ident dest)
      (.mulDivMod (if rem then .mod else .div) (.ident left) (.ident right)))))) .nil))) .nil

/-- Actual raw spelling for either operator, independent of decoder tables. -/
theorem source_spelling (tables : Total.Decode.Tables) (rem : Bool)
    (dest left right : String) :
    Total.Spells.ItemsT tables .body (raw rem dest left right)
      (sourceItems rem dest left right) := by
  cases rem <;> exact .unchecked
    (.stmt (.simple (.assign (.name dest)
      (.binop rfl (.name left) (.name right) rfl))) .nil) .nil

/-- Same-type primitive locals reuse the existing name/slot membership contract.
Names and slots may alias; neither production nor Source success is assumed. -/
abbrev LocalQuotRem := ProducerRing.LocalRing

/-- Name resolution and typed slots derive the actual unchecked Source assignment. -/
def LocalQuotRem.derivation {C L t dest left right}
    (member : LocalQuotRem C L t dest left right) (rem : Bool) :
    Source.ItemsD C L (sourceItems rem dest left right) L := by
  have ha : Source.Typed (C.at L) (.ident left) (.int t) :=
    .loc member.leftName member.leftType
  have hb : Source.Typed (C.at L) (.ident right) (.int t) :=
    .loc member.rightName member.rightType
  have common : Source.STy.common? (C.at L).isBase (C.at L).mapFree (.int t) (.int t) = some (.int t) := by
    simp only [Source.STy.common?, Source.STy.isConstTy, Bool.false_and,
      Bool.false_eq_true, if_false, Source.STy.mobile, ProducerRing.integer_implicit, if_true]
  cases rem <;> exact .unchecked (.stmt (.expr
    (.assign (.loc member.destName member.destType)
      (.arith rfl ha hb common rfl rfl) (ProducerRing.integer_implicit _ _) rfl)
      (by cases C.inModifier <;> rfl)) .nil) .nil

/-- Resolution retains all three typed conversions in the frozen arithmetic block. -/
theorem LocalQuotRem.resolved {C L t dest left right}
    (member : LocalQuotRem C L t dest left right) (rem : Bool) :
    Source.RStmt.block (member.derivation rem).toR =
      quotientBlock (R := C.rets) (M := C.inModifier) t rem
        (Source.Idx.ofGet? _ member.destIndex member.destType)
        (Source.Idx.ofGet? _ member.leftIndex member.leftType)
        (Source.Idx.ofGet? _ member.rightIndex member.rightType)
        (.inl (ProducerRing.integer_implicit C t)) := by
  cases rem <;> rfl

/-- The original request spells this derived Source block with complete contexts. -/
theorem LocalQuotRem.spells_request {C L t dest left right}
    (member : LocalQuotRem C L t dest left right) (rem : Bool)
    (tables : Total.Decode.Tables) (r : Total.Request)
    (plain : Total.Decode.plain r = true)
    (context : tables.context r = some C)
    (locals : tables.locals r.input.before.locals.1 = some L)
    (input : r.input.raw = raw rem dest left right) :
    Total.SpellsT tables r
      ⟨C.env, C.rets, C.inModifier, .body, Source.tysOf L, Source.tysOf L,
        (member.derivation rem).toR⟩ := by
  refine ⟨plain, C, L, sourceItems rem dest left right, L, member.derivation rem,
    context, locals, ?_, rfl⟩
  rw [input]
  exact source_spelling tables rem dest left right

open Solidity.Lowering.G16.Arithmetic

/-- The two signed divisor tests agree on every complete intrinsic state. -/
theorem signed_divisor_condition {C : Contract} {Γ : Ctx}
    (target : State C Γ) (b : Idx Γ (.val .int)) :
    (Val.binop .neB rfl rfl (.simple (.local b))
      (.simple (.lit 0 (by decide)))).evalT target =
    (Val.ternary (.binop .eqB rfl rfl (.simple (.local b))
      (.simple (.lit 0 (by decide)))) (.simple (.bool false))
      (.simple (.bool true))).evalT target := by
  change Except.ok (!decide ((TEnv.get b target.env).val = 0)) =
    (if decide ((TEnv.get b target.env).val = 0) then Except.ok false else Except.ok true)
  cases h : decide ((TEnv.get b target.env).val = 0) <;> rfl

/-- Guard normalization preserves complete outcomes, including exact panic data. -/
theorem signed_divisor_guard_runF {C : Contract} {Γ : Ctx}
    (target : State C Γ) (b : Idx Γ (.val .int)) (fuel : Nat) :
    (panicStmt 0x12 (.binop .neB rfl rfl (.simple (.local b))
      (.simple (.lit 0 (by decide))))).runF fuel target =
    (panicStmt 0x12 (.ternary (.binop .eqB rfl rfl (.simple (.local b))
      (.simple (.lit 0 (by decide)))) (.simple (.bool false))
      (.simple (.bool true)))).runF fuel target := by
  change TRun.ite _ _ _ _ _ target = TRun.ite _ _ _ _ _ target
  simp only [TRun.ite, signed_divisor_condition]

/-- The canonical guarded signed remainder agrees with the frozen operand at
all fuels and complete states. This operational adapter makes no emission claim. -/
theorem signed_remainder_runF {C : Contract} {Γ : Ctx}
    (target : State C Γ) (out a b : Idx Γ (.val .int)) (fuel bits : Nat)
    (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) :
    (Prog.cons (panicStmt 0x12 (.binop .neB rfl rfl (.simple (.local b))
      (.simple (.lit 0 (by decide)))))
      (.cons (.assignLocal out (.binop .mod rfl rfl
        (.simple (.local a)) (.simple (.local b)))) .nil)).runF fuel target =
    ((SignedQuotRem.operand bits valid true false a b).code.join
      (.cons (.assignLocal out (SignedQuotRem.value bits valid true
        (.simple (.local a)) (.simple (.local b)))) .nil)).runF fuel target := by
  let rest : Prog C Γ Γ := .cons (.assignLocal out (.binop .mod rfl rfl
    (.simple (.local a)) (.simple (.local b)))) .nil
  change TRun.seq ((panicStmt 0x12 (.binop .neB rfl rfl (.simple (.local b))
    (.simple (.lit 0 (by decide))))).runF fuel) (rest.runF fuel) target =
    TRun.seq ((panicStmt 0x12 (.ternary (.binop .eqB rfl rfl (.simple (.local b))
      (.simple (.lit 0 (by decide)))) (.simple (.bool false))
      (.simple (.bool true)))).runF fuel) (rest.runF fuel) target
  simp only [TRun.seq, signed_divisor_guard_runF]

open Solidity.Lowering.V07

/-- A narrow signed quotient fits the intrinsic signed word before narrowing,
including the narrow minimum divided by negative one. Zero is handled by the guard. -/
theorem signed_narrow_quotient_range (bits : Nat)
    (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) (narrow : bits < 256)
    (x y : Int)
    (hx : (SignedWidthCasts.ty bits valid).lo ≤ x ∧
      x ≤ (SignedWidthCasts.ty bits valid).hi) (nonzero : y ≠ 0) :
    WordCasts.signed.lo ≤ x.tdiv y ∧ x.tdiv y ≤ WordCasts.signed.hi := by
  have power : ((2 ^ (bits - 1) : Nat) : Int) < ((2 ^ 255 : Nat) : Int) := by
    exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : bits - 1 < 255)
  have strict : -((2 ^ 255 : Nat) : Int) < x := by
    change -((2 ^ (bits - 1) : Nat) : Int) ≤ x ∧ _ at hx
    omega
  have word := SignedWidthCasts.word_range bits valid x hx
  have positive : (0 : Int) < ((2 ^ 255 : Nat) : Int) := by
    exact_mod_cast Source.two_pow_pos 255
  have bounded : -((2 ^ 255 : Nat) : Int) ≤ x ∧ x < ((2 ^ 255 : Nat) : Int) := by
    change -((2 ^ 255 : Nat) : Int) ≤ x ∧ x ≤ ((2 ^ 255 : Nat) : Int) - 1 at word
    omega
  exact (Checked.div_int_exact positive bounded nonzero).mp (by omega)

/-- The narrow quotient's existing cast formula produces the wrapped quotient.
This success-branch leaf includes minimum divided by negative one; it does not
assert producer emission or remove the separate zero-divisor branch. -/
theorem signed_narrow_quotient_value {C : Contract} {Γ : Ctx}
    (target : State C Γ) (bits : Nat)
    (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) (narrow : bits < 256)
    (a b : Val C Γ .int) (x y : Int)
    (hx : (SignedWidthCasts.ty bits valid).lo ≤ x ∧ x ≤ (SignedWidthCasts.ty bits valid).hi)
    (hy : (SignedWidthCasts.ty bits valid).lo ≤ y ∧ y ≤ (SignedWidthCasts.ty bits valid).hi)
    (readA : a.evalT target = .ok (integerValue (SignedWidthCasts.ty bits valid) x hx))
    (readB : b.evalT target = .ok (integerValue (SignedWidthCasts.ty bits valid) y hy))
    (nonzero : y ≠ 0) :
    (ProducerRing.signedAtValue bits (.unop .toUint rfl rfl (.binop .div rfl rfl a b))).evalT target =
      .ok (integerValue (SignedWidthCasts.ty bits valid)
        ((SignedWidthCasts.ty bits valid).wrap (x.tdiv y))
        ((SignedWidthCasts.ty bits valid).wrap_mem (x.tdiv y))) := by
  have bound := signed_narrow_quotient_range bits valid narrow x y hx nonzero
  have range : PrimTy.int.inRange (x.tdiv y) = true := integer_range WordCasts.signed _ bound
  have quotient : (Val.binop .div rfl rfl a b).evalT target =
      .ok (integerValue WordCasts.signed (x.tdiv y) bound) := by
    rw [Val.evalT, readA]
    change (do let v ← b.evalT target
               TRes.ofOpt (BinOp.evalT .div rfl _ v)) = _
    rw [readB]
    change TRes.ofOpt ((if y = 0 then none else some (x.tdiv y)).bind PrimTy.int.ofInt?) = _
    simp only [if_neg nonzero, Option.bind_some, PrimTy.ofInt?, dif_pos range]
    rfl
  have converted := WordCasts.to_uint_run target (.binop .div rfl rfl a b)
    (x.tdiv y) bound quotient
  have casted := ProducerRing.signedAtValue_run target bits valid
    (.unop .toUint rfl rfl (.binop .div rfl rfl a b))
    (Source.IntTy.u256.wrap (x.tdiv y)) (Source.IntTy.u256.wrap_mem _) converted
  have residue : (SignedWidthCasts.ty bits valid).wrap (Source.IntTy.u256.wrap (x.tdiv y)) =
      (SignedWidthCasts.ty bits valid).wrap (x.tdiv y) := by
    calc
      _ = (SignedWidthCasts.ty bits valid).wrap
          (WordCasts.signed.wrap (Source.IntTy.u256.wrap (x.tdiv y))) :=
        (SignedNarrowing.wrap_word bits valid _).symm
      _ = (SignedWidthCasts.ty bits valid).wrap (WordCasts.signed.wrap (x.tdiv y)) :=
        congrArg _ (SignedWordSubtraction.wrap_word (x.tdiv y))
      _ = _ := SignedNarrowing.wrap_word bits valid _
  simpa only [residue] using casted

/-- Intrinsic guarded quotient tail after operand capture. The existing cast
formula and panic statements are reused; this definition makes no emission claim. -/
def signedNarrowTail {C : Contract} {Γ : Ctx} (bits : Nat) (narrow : bits < 256)
    (result : Var) (dest a b : Idx Γ (.val .int)) : Prog C Γ (.val .int :: Γ) :=
  .cons (panicStmt 0x12 (.binop .neB rfl rfl (.simple (.local b))
    (.simple (.lit 0 (by decide)))))
    (.cons (panicStmt 0x12 (.binop .neB rfl rfl
      (.simple (.lit ((2^bits : Nat) : Int) (UnsignedNarrowing.modulus_range bits narrow)))
      (.simple (.lit 0 (by decide)))))
      (.cons (.declLocal .int result (some (ProducerRing.signedAtValue bits
        (.unop .toUint rfl rfl (.binop .div rfl rfl (.simple (.local a)) (.simple (.local b)))))))
        (.cons (.assignLocal (.there dest) (.simple (.local .here))) .nil)))

/-- Complete tail outcomes retain exact zero panic data and all successful state
fields, including the result capture. No alias or minimum divided by negative one case is excluded. -/
theorem signedNarrowTail_run {C : Contract} {Γ : Ctx} (target : State C Γ)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) (narrow : bits < 256)
    (result : Var) (dest a b : Idx Γ (.val .int)) (fuel : Nat) (x y : Int)
    (hx : (SignedWidthCasts.ty bits valid).lo ≤ x ∧ x ≤ (SignedWidthCasts.ty bits valid).hi)
    (hy : (SignedWidthCasts.ty bits valid).lo ≤ y ∧ y ≤ (SignedWidthCasts.ty bits valid).hi)
    (readA : TEnv.get a target.env = integerValue (SignedWidthCasts.ty bits valid) x hx)
    (readB : TEnv.get b target.env = integerValue (SignedWidthCasts.ty bits valid) y hy) :
    let t := SignedWidthCasts.ty bits valid
    let z := integerValue t (t.wrap (x.tdiv y)) (t.wrap_mem (x.tdiv y))
    (signedNarrowTail bits narrow result dest a b).runF fuel target =
      if y = 0 then .error (THalt.ofData (Source.panicData .divZero))
      else .ok ⟨(target.setLocal dest z).push (t := .val .int) z, List.prefix_refl _⟩ := by
  let t := SignedWidthCasts.ty bits valid
  let z := integerValue t (t.wrap (x.tdiv y)) (t.wrap_mem (x.tdiv y))
  let g1 : Val C Γ .bool := .binop .neB rfl rfl (.simple (.local b))
    (.simple (.lit 0 (by decide)))
  let g2 : Val C Γ .bool := .binop .neB rfl rfl
    (.simple (.lit ((2^bits : Nat) : Int) (UnsignedNarrowing.modulus_range bits narrow)))
    (.simple (.lit 0 (by decide)))
  have test1 : g1.evalT target = .ok (decide (y ≠ 0)) := by
    change Except.ok (!decide ((TEnv.get b target.env).val = 0)) = _
    rw [readB]
    change Except.ok (!decide (y = 0)) = _
    simp only [decide_not]
  have test2 : g2.evalT target = .ok true := by
    have positive : (0 : Int) < ((2^bits : Nat) : Int) := by
      exact_mod_cast Source.two_pow_pos bits
    change Except.ok (!decide (((2^bits : Nat) : Int) = 0)) = _
    simp only [show ((2^bits : Nat) : Int) ≠ 0 by omega, decide_false, Bool.not_false]
  have guard1 := Solidity.Lowering.G16.PanicGuard.run target .divZero g1 _ test1
  have guard2 := Solidity.Lowering.G16.PanicGuard.run target .divZero g2 true test2
  simp only [ite_true] at guard2
  change (signedNarrowTail bits narrow result dest a b).run target = _
  by_cases zero : y = 0
  · simp only [zero, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false] at guard1
    change TRun.seq (Solidity.Lowering.G16.PanicGuard.code .divZero g1).runR _ target = _
    simp only [TRun.seq, show (Solidity.Lowering.G16.PanicGuard.code .divZero g1).runR target =
      .error (THalt.ofData (Source.panicData .divZero)) from guard1, if_pos zero]
  · simp only [zero, ne_eq, not_false_eq_true, decide_true, if_true] at guard1
    have value := signed_narrow_quotient_value target bits valid narrow
      (.simple (.local a)) (.simple (.local b)) x y hx hy
      (congrArg Except.ok readA) (congrArg Except.ok readB) zero
    have capture : (Stmt.declLocal .int result (some (ProducerRing.signedAtValue bits
        (.unop .toUint rfl rfl (.binop .div rfl rfl (.simple (.local a)) (.simple (.local b))))))).run target =
        .ok (⟨target.push (t := .val .int) z, List.prefix_refl _⟩ : Out C target.H _) := by
      change (do let v ← _; pure (⟨target.push (t := .val .int) v, List.prefix_refl _⟩ : Out C target.H _)) = _
      rw [value]
      rfl
    dsimp only [Solidity.Lowering.G16.PanicGuard.code, Source.PanicCode.code, g1, g2] at guard1 guard2
    unfold signedNarrowTail
    rw [Prog.run_cons_ok guard1, Prog.run_cons_ok guard2, Prog.run_cons_ok capture]
    simp only [if_neg zero]
    rfl

/-- Both operand schedules followed by the guarded tail. Capture names and old
slots remain arbitrary; production and freshness are separate receipt obligations. -/
def signedNarrowCaptures {C : Contract} {Γ : Ctx} (bits : Nat) (narrow : bits < 256)
    (ltr : Bool) (first second result : Var) (dest a b : Idx Γ (.val .int)) :
    Prog C Γ (.val .int :: .val .int :: .val .int :: Γ) :=
  .cons (.declLocal .int first (some (.simple (.local (if ltr then a else b)))))
    (.cons (.declLocal .int second (some (.simple (.local (.there (if ltr then b else a))))))
      (signedNarrowTail bits narrow result (.there (.there dest))
        (if ltr then .there .here else .here) (if ltr then .here else .there .here)))

/-- Complete execution of both capture orders, with exact zero failure and all
three retained capture values on success. Old slots may alias without restriction. -/
theorem signedNarrowCaptures_run {C : Contract} {Γ : Ctx} (target : State C Γ)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) (narrow : bits < 256)
    (ltr : Bool) (first second result : Var) (dest a b : Idx Γ (.val .int))
    (fuel : Nat) (x y : Int)
    (hx : (SignedWidthCasts.ty bits valid).lo ≤ x ∧ x ≤ (SignedWidthCasts.ty bits valid).hi)
    (hy : (SignedWidthCasts.ty bits valid).lo ≤ y ∧ y ≤ (SignedWidthCasts.ty bits valid).hi)
    (readA : TEnv.get a target.env = integerValue (SignedWidthCasts.ty bits valid) x hx)
    (readB : TEnv.get b target.env = integerValue (SignedWidthCasts.ty bits valid) y hy) :
    let t := SignedWidthCasts.ty bits valid
    let va := integerValue t x hx
    let vb := integerValue t y hy
    let z := integerValue t (t.wrap (x.tdiv y)) (t.wrap_mem (x.tdiv y))
    (signedNarrowCaptures bits narrow ltr first second result dest a b).runF fuel target =
      if y = 0 then .error (THalt.ofData (Source.panicData .divZero))
      else .ok ⟨(((target.setLocal dest z).push (t := .val .int)
        (if ltr then va else vb)).push (t := .val .int)
        (if ltr then vb else va)).push (t := .val .int) z, List.prefix_refl _⟩ := by
  let t := SignedWidthCasts.ty bits valid
  let va := integerValue t x hx
  let vb := integerValue t y hy
  let vf := if ltr then va else vb
  let vs := if ltr then vb else va
  let middle := (target.push (t := .val .int) vf).push (t := .val .int) vs
  let ia : Idx (.val .int :: .val .int :: Γ) (.val .int) := if ltr then .there .here else .here
  let ib : Idx (.val .int :: .val .int :: Γ) (.val .int) := if ltr then .here else .there .here
  have captureFirst : (Stmt.declLocal .int first
      (some (.simple (.local (if ltr then a else b))))).run target =
      .ok (⟨target.push (t := .val .int) vf, List.prefix_refl _⟩ : Out C target.H _) := by
    cases ltr <;> simp only [Bool.false_eq_true, if_false, if_true, Stmt.run, Stmt.runR,
      TRun.declLocal, Val.evalT, Simple.evalT, readA, readB] <;> rfl
  have captureSecond : (Stmt.declLocal .int second
      (some (.simple (.local (.there (if ltr then b else a)))))).run
      (target.push (t := .val .int) vf) =
      .ok (⟨middle, List.prefix_refl _⟩ : Out C target.H _) := by
    cases ltr <;> simp only [Bool.false_eq_true, if_false, if_true, Stmt.run, Stmt.runR,
      TRun.declLocal, Val.evalT, Simple.evalT, State.push, TEnv.get, readA, readB] <;> rfl
  have readLeft : TEnv.get ia middle.env = va := by cases ltr <;> rfl
  have readRight : TEnv.get ib middle.env = vb := by cases ltr <;> rfl
  have tailRun := signedNarrowTail_run middle bits valid narrow result (.there (.there dest))
    ia ib fuel x y hx hy readLeft readRight
  change (signedNarrowCaptures bits narrow ltr first second result dest a b).run target = _
  change (signedNarrowTail bits narrow result (.there (.there dest)) ia ib).run middle = _ at tailRun
  unfold signedNarrowCaptures
  rw [Prog.run_cons_ok captureFirst, Prog.run_cons_ok captureSecond, tailRun]
  by_cases zero : y = 0 <;> simp only [zero, if_true, if_false] <;> rfl

/-- The successful old-slot write and three signed captures preserve the full
representation and frame. The first two captured values are unrestricted. -/
theorem signedNarrowCaptures_matching {E : Source.Env} {srcΓ : Source.RCtx}
    {C : Contract} {Γ : Ctx} (G : Source.Glob E) (F : Source.Fr)
    (src : Source.EMState E srcΓ) (target : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 target.env)
    (glob : diagramV3.globRel src.2 target) (frame : FrameRel G F target)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (dest : Source.Idx srcΓ (.int (SignedWidthCasts.ty bits valid)))
    (out : Idx Γ (.val .int)) (mapped : m.slot dest = ⟨.val .int, out⟩)
    (z : Int) (hz : (SignedWidthCasts.ty bits valid).lo ≤ z ∧ z ≤ (SignedWidthCasts.ty bits valid).hi)
    (first second : PrimTy.int.Denote) :
    let value := integerValue (SignedWidthCasts.ty bits valid) z hz
    let post := (((target.setLocal out value).push (t := .val .int) first).push
      (t := .val .int) second).push (t := .val .int) value
    (m.wk (.drop (.drop (.drop .refl)))).Related (fun τ u => diagramV3.valRel τ u)
      (src.1.set dest (.int z hz)) post.env ∧
      diagramV3.globRel src.2 post ∧ FrameRel G F post := by
  dsimp only
  refine ⟨?_, glob, frame⟩
  have written : m.Related (fun τ u => diagramV3.valRel τ u)
      (src.1.set dest (.int z hz))
      (TEnv.set out (integerValue (SignedWidthCasts.ty bits valid) z hz) target.env) :=
    m.related_write (fun τ u => diagramV3.valRel τ u) src.1 target.env
    related dest out mapped (.int z hz) (integerValue (SignedWidthCasts.ty bits valid) z hz)
    ⟨rfl, integer_related (SignedWidthCasts.ty bits valid) z hz⟩
  intro τ i
  exact m.related_wk (target.setLocal out (integerValue (SignedWidthCasts.ty bits valid) z hz))
    (fun τ u => diagramV3.valRel τ u) (src.1.set dest (.int z hz)) written
    (.drop (.drop (.drop .refl)) : Thin Γ (.val .int :: .val .int :: .val .int :: Γ))
    (integerValue (SignedWidthCasts.ty bits valid) z hz, second, first,
      (target.setLocal out (integerValue (SignedWidthCasts.ty bits valid) z hz)).env) i

/-- Final agreement lifts through retained signed captures, preserving errors
unchanged and every Source outcome rather than projecting only a return value. -/
theorem final_signedCaptures {E : Source.Env} {srcΓ : Source.RCtx} {C : Contract}
    {Γ : Ctx} {H : HTy} (m : ContextMap srcΓ Γ)
    (src : Except Source.Halt (Source.Out E.layout srcΓ srcΓ) ×
      (Source.Locals E.layout [] × Source.St E)) (target : TRes (Out C H Γ))
    (first second result : PrimTy.int.Denote)
    (matched : diagramV3.Final m .refl src target) :
    diagramV3.Final m (.drop (.drop (.drop .refl))) src
      (target.map (fun o => ⟨((o.st.push (t := .val .int) first).push
        (t := .val .int) second).push (t := .val .int) result, o.ext⟩)) := by
  cases target with
  | error err =>
    cases h : src.1 with
    | error e => simpa only [Diagram.Final, h, Except.map] using matched
    | ok out => cases out <;> simpa only [Diagram.Final, h, Except.map] using matched
  | ok out =>
    obtain ⟨st, ext⟩ := out
    have lift (ls : Source.Locals E.layout srcΓ)
        (related : m.Related (fun τ u => diagramV3.valRel τ u) ls st.env) :
        (m.wk (.drop (.drop (.drop .refl)))).Related (fun τ u => diagramV3.valRel τ u) ls
          (((st.push (t := .val .int) first).push (t := .val .int) second).push
            (t := .val .int) result).env := by
      intro τ i
      exact m.related_wk st (fun τ u => diagramV3.valRel τ u) ls related
        (.drop (.drop (.drop .refl))) (result, second, first, st.env) i
    cases h : src.1 with
    | error e => simp only [Diagram.Final, h] at matched
    | ok out =>
      cases out <;> simp only [Diagram.Final, h, Except.map, ContextMap.wk_identity] at matched ⊢
      all_goals first | exact ⟨lift _ matched.1, matched.2⟩ | exact matched

/-- Reuse primitive operand storage for a same-context prefix, without a
spurious scope drop. All prefix failures and complete successful states remain. -/
theorem assignment_same_context {C : Contract} {Γ : Ctx} {p : PrimTy}
    (target : State C Γ) (steps : Prog C Γ Γ) (value : Val C Γ p) (out : Idx Γ (.val p)) :
    (steps.join (.cons (.assignLocal out value) .nil)).run target =
      (DeferredSource.Operand.run ⟨Γ, steps, .val value⟩ target).map
        (fun q => (⟨q.1.st.setLocal out q.2.view, q.1.ext⟩ : Out C target.H Γ)) := by
  have stored := Solidity.Lowering.G17.storePrimitiveOperand_run out ⟨Γ, steps, .val value⟩ target
  unfold Solidity.Lowering.G17.storePrimitiveOperand at stored
  rw [Ext.eq_of_depth steps.ext Ext.refl] at stored
  change TRun.block (steps.join (.cons (.assignLocal out value) .nil)).ext
    (steps.join (.cons (.assignLocal out value) .nil)).runR target = _ at stored
  rw [Ext.eq_of_depth (steps.join (.cons (.assignLocal out value) .nil)).ext Ext.refl] at stored
  unfold TRun.block at stored
  cases operandRun : (DeferredSource.Operand.run ⟨Γ, steps, .val value⟩ target) with
  | error err =>
    cases h : (steps.join (.cons (.assignLocal out value) .nil)).runR target <;>
      simpa only [Prog.run, h, operandRun, Except.map, State.drop, TEnv.drop] using stored
  | ok pair =>
    obtain ⟨reached, v⟩ := pair
    cases v
    cases h : (steps.join (.cons (.assignLocal out value) .nil)).runR target <;>
      simpa only [Prog.run, h, operandRun, Except.map, SVal.view, State.drop, TEnv.drop] using stored

/-- Consume the frozen signed simulation export for both narrow capture orders.
All Source conversions, completed-result directions and exact halts are retained;
this intrinsic program theorem does not assert producer selection. -/
theorem signedNarrowCaptures_simulates {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx} {ι : Type}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) (narrow : bits < 256)
    (si : ι → Source.Idx srcΓ (.int (SignedWidthCasts.ty bits valid)))
    (ti : ι → Idx Γ (.val .int)) (mapped : ∀ k, m.slot (si k) = ⟨.val .int, ti k⟩)
    (dest : Source.Idx srcΓ (.int (SignedWidthCasts.ty bits valid))) (out : Idx Γ (.val .int))
    (destMap : m.slot dest = ⟨.val .int, out⟩) (a b : ι) (x y : Int)
    (hx : (SignedWidthCasts.ty bits valid).lo ≤ x ∧ x ≤ (SignedWidthCasts.ty bits valid).hi)
    (hy : (SignedWidthCasts.ty bits valid).lo ≤ y ∧ y ≤ (SignedWidthCasts.ty bits valid).hi)
    (readA : src.1.get (si a) = .int x hx) (readB : src.1.get (si b) = .int y hy)
    (h : Source.Conv E.isBase E.mapFree (.int (SignedWidthCasts.ty bits valid))
      (.int (SignedWidthCasts.ty bits valid)))
    (ltr : Bool) (first second result : Var) :
    let run := fun n => (Source.execS G F n nps ph
      (quotientBlock (R := R) (M := M) (SignedWidthCasts.ty bits valid) false dest (si a) (si b) h)
      src.1).run (.nil, src.2)
    let program := signedNarrowCaptures (C := C) bits narrow ltr first second result out (ti a) (ti b)
    let thin : Thin Γ (.val .int :: .val .int :: .val .int :: Γ) := .drop (.drop (.drop .refl))
    (∀ n, (run n).1 ≠ .error .timeout →
      diagramV3.Final m thin (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge →
      ∃ j, diagramV3.Final m thin (run j) (program.runF n tgt)) ∧
    (∀ n post, program.runF n tgt = .ok post → FrameRel G F post.st) := by
  let t := SignedWidthCasts.ty bits valid
  let z := integerValue t (t.wrap (x.tdiv y)) (t.wrap_mem (x.tdiv y))
  let va := integerValue t x hx
  let vb := integerValue t y hy
  let model : Prog C Γ Γ := (SignedQuotRem.operand bits valid false false (ti a) (ti b)).code.join
    (.cons (.assignLocal out (SignedQuotRem.value bits valid false
      (.simple (.local (ti a))) (.simple (.local (ti b))))) .nil)
  have base := signed_quotrem_simulates (R := R) (M := M) G F nps ph src tgt m
    related glob frame bits valid si ti mapped dest out destMap false a b x y hx hy readA readB h model rfl
  have family := integerFamily m src.1 tgt.env related t si ti mapped
  have arithmetic := SignedQuotRem.transport G {F with checked := false} 0 src tgt
    bits valid false si ti family a b x y hx hy readA readB
  simp only [Bool.false_eq_true, false_and, if_false] at arithmetic
  have modelRun (n : Nat) : model.runF n tgt =
      if y = 0 then .error (THalt.ofData (Source.panicData .divZero))
      else .ok (⟨tgt.setLocal out z, List.prefix_refl _⟩ : Out C tgt.H Γ) := by
    change model.run tgt = _
    dsimp only [model]
    rw [assignment_same_context]
    change ((SignedQuotRem.operand bits valid false false (ti a) (ti b)).run tgt).map
      (fun q => (⟨q.1.st.setLocal out q.2.view, q.1.ext⟩ : Out C tgt.H Γ)) = _
    by_cases zero : y = 0
    · rw [if_pos zero] at arithmetic ⊢
      rw [arithmetic.2]
      rfl
    · rw [if_neg zero] at arithmetic ⊢
      rw [arithmetic.2.1]
      rfl
  have captured (n : Nat) :
      (signedNarrowCaptures bits narrow ltr first second result out (ti a) (ti b)).runF n tgt =
      (model.runF n tgt).map (fun q =>
        ⟨((q.st.push (t := .val .int) (if ltr then va else vb)).push
          (t := .val .int) (if ltr then vb else va)).push (t := .val .int) z, q.ext⟩) := by
    rw [modelRun, signedNarrowCaptures_run tgt bits valid narrow ltr first second result out
      (ti a) (ti b) n x y hx hy (family.read a x hx readA) (family.read b y hy readB)]
    by_cases zero : y = 0 <;> simp only [zero, if_true, if_false, Except.map] <;> rfl
  refine ⟨?_, base.2.1, ?_, ?_⟩
  · intro n done
    rw [captured]
    exact final_signedCaptures m _ _ (if ltr then va else vb) (if ltr then vb else va) z (base.1 n done)
  · intro n completed
    have modelDone : model.runF n tgt ≠ .error .diverge := by
      intro bad
      rw [captured, bad] at completed
      exact completed rfl
    obtain ⟨j, agreed⟩ := base.2.2.1 n modelDone
    refine ⟨j, ?_⟩
    rw [captured]
    exact final_signedCaptures m _ _ (if ltr then va else vb) (if ltr then vb else va) z agreed
  · intro n post ran
    rw [signedNarrowCaptures_run tgt bits valid narrow ltr first second result out
      (ti a) (ti b) n x y hx hy (family.read a x hx readA) (family.read b y hy readB)] at ran
    by_cases zero : y = 0
    · simp only [if_pos zero] at ran
      cases ran
    · simp only [if_neg zero] at ran
      cases ran
      exact frame

/-- The nonzero-guard remainder program inherits the frozen signed simulation
at every supported width. Production selection remains a separate obligation. -/
theorem signed_remainder_simulates {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx} {ι : Type}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (si : ι → Source.Idx srcΓ (.int (SignedWidthCasts.ty bits valid)))
    (ti : ι → Idx Γ (.val .int)) (mapped : ∀ k, m.slot (si k) = ⟨.val .int, ti k⟩)
    (dest : Source.Idx srcΓ (.int (SignedWidthCasts.ty bits valid))) (out : Idx Γ (.val .int))
    (destMap : m.slot dest = ⟨.val .int, out⟩) (a b : ι) (x y : Int)
    (hx : (SignedWidthCasts.ty bits valid).lo ≤ x ∧ x ≤ (SignedWidthCasts.ty bits valid).hi)
    (hy : (SignedWidthCasts.ty bits valid).lo ≤ y ∧ y ≤ (SignedWidthCasts.ty bits valid).hi)
    (readA : src.1.get (si a) = .int x hx) (readB : src.1.get (si b) = .int y hy)
    (h : Source.Conv E.isBase E.mapFree (.int (SignedWidthCasts.ty bits valid))
      (.int (SignedWidthCasts.ty bits valid))) :
    let run := fun n => (Source.execS G F n nps ph
      (quotientBlock (R := R) (M := M) (SignedWidthCasts.ty bits valid) true dest (si a) (si b) h)
      src.1).run (.nil, src.2)
    let program : Prog C Γ Γ := .cons (panicStmt 0x12 (.binop .neB rfl rfl
      (.simple (.local (ti b))) (.simple (.lit 0 (by decide)))))
      (.cons (.assignLocal out (.binop .mod rfl rfl
        (.simple (.local (ti a))) (.simple (.local (ti b))))) .nil)
    (∀ n, (run n).1 ≠ .error .timeout →
      diagramV3.Final m .refl (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge →
      ∃ j, diagramV3.Final m .refl (run j) (program.runF n tgt)) ∧
    (∀ n post, program.runF n tgt = .ok post → FrameRel G F post.st) := by
  let model : Prog C Γ Γ := (SignedQuotRem.operand bits valid true false (ti a) (ti b)).code.join
    (.cons (.assignLocal out (SignedQuotRem.value bits valid true
      (.simple (.local (ti a))) (.simple (.local (ti b))))) .nil)
  have base := signed_quotrem_simulates (R := R) (M := M) G F nps ph src tgt m
    related glob frame bits valid si ti mapped dest out destMap true a b x y hx hy readA readB h model rfl
  have same (n : Nat) := signed_remainder_runF tgt out (ti a) (ti b) n bits valid
  refine ⟨?_, base.2.1, ?_, ?_⟩
  · intro n done
    rw [same]
    exact base.1 n done
  · intro n completed
    rw [same] at completed ⊢
    exact base.2.2.1 n completed
  · intro n post ran
    rw [same] at ran
    change model.run tgt = .ok post at ran
    dsimp only [model] at ran
    rw [assignment_same_context] at ran
    change ((SignedQuotRem.operand bits valid true false (ti a) (ti b)).run tgt).map
      (fun q => (⟨q.1.st.setLocal out q.2.view, q.1.ext⟩ : Out C tgt.H Γ)) = .ok post at ran
    have family := integerFamily m src.1 tgt.env related (SignedWidthCasts.ty bits valid) si ti mapped
    have arithmetic := SignedQuotRem.transport G {F with checked := false} 0 src tgt
      bits valid true si ti family a b x y hx hy readA readB
    simp only [Bool.false_eq_true, false_and, if_false] at arithmetic
    by_cases zero : y = 0
    · rw [if_pos zero] at arithmetic
      rw [arithmetic.2] at ran
      cases ran
    · rw [if_neg zero] at arithmetic
      rw [arithmetic.2.1] at ran
      cases ran
      exact frame

/-- Replacing a minus-one divisor by its negation makes intrinsic signed
word division safe, even for the minimum numerator. Zero is a separate guard case. -/
theorem fullwidth_adjusted_quotient_range (x y : Int)
    (hx : WordCasts.signed.lo ≤ x ∧ x ≤ WordCasts.signed.hi) (nonzero : y ≠ 0) :
    WordCasts.signed.lo ≤ x.tdiv (if y = -1 then -y else y) ∧
      x.tdiv (if y = -1 then -y else y) ≤ WordCasts.signed.hi := by
  let divisor := if y = -1 then -y else y
  have nz : divisor ≠ 0 := by by_cases h : y = -1 <;> simp [divisor, h, nonzero]
  have safe : divisor ≠ -1 := by by_cases h : y = -1 <;> simp [divisor, h]
  have positive : (0 : Int) < ((2^255 : Nat) : Int) := by
    exact_mod_cast Source.two_pow_pos 255
  have bound : -((2^255 : Nat) : Int) ≤ x ∧ x < ((2^255 : Nat) : Int) := by
    change -((2^255 : Nat) : Int) ≤ x ∧ x ≤ ((2^255 : Nat) : Int)-1 at hx
    omega
  exact (Checked.div_int_exact positive bound nz).mp (by intro bad; exact safe bad.2)

/-- The compensating sign factor recovers the original mathematical quotient.
This identity includes zero and has no production or runtime-success premise. -/
theorem fullwidth_adjusted_quotient_sign (x y : Int) :
    x.tdiv (if y = -1 then -y else y) * (if y = -1 then -1 else 1) = x.tdiv y := by
  by_cases h : y = -1 <;> simp [h, Int.tdiv_neg]

#print axioms fullwidth_adjusted_quotient_range
#print axioms fullwidth_adjusted_quotient_sign

#print axioms signed_remainder_simulates

#print axioms signedNarrowCaptures_simulates

#print axioms assignment_same_context

#print axioms final_signedCaptures

#print axioms signedNarrowCaptures_matching

#print axioms signedNarrowCaptures_run

#print axioms signedNarrowTail_run

#print axioms signed_narrow_quotient_value

#print axioms signed_narrow_quotient_range

#print axioms signed_divisor_guard_runF
#print axioms signed_remainder_runF

#print axioms source_spelling
#print axioms LocalQuotRem.resolved
#print axioms LocalQuotRem.spells_request

#print axioms raw_rename
#print axioms raw_renamed_callee_lowering

#print axioms raw_lower
#print axioms raw_lower_returns
#print axioms raw_callee_lowering
end Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerQuotRem
