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
