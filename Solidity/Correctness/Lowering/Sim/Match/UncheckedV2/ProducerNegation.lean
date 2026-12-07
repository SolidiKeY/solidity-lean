import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.Arithmetic
import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.NegationCastTransport

/-! Capture-preserving adapters for the unchecked signed-negation producer.
These equations retain both producer temporaries and the complete target state.
The receipt-derived producer equation and Source simulation are separate obligations.
-/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerNegation

variable {C : Contract} {Γ : Ctx}

/-- The two captures precede the destination write, including when it aliases
an operand. The second expression reads the context extended by the first. -/
def captures (unsignedName signedName : Var) (out : Idx Γ (.val .int))
    (first : Val C Γ .uint) (second : Val C (.val .uint :: Γ) .int) :
    Prog C Γ (.val .int :: .val .uint :: Γ) :=
  .cons (.declLocal .uint unsignedName (some first))
    (.cons (.declLocal .int signedName (some second))
      (.cons (.assignLocal (.there (.there out)) (.simple (.local .here))) .nil))

/-- Exact execution, including the first failing cast, with no projection of
successful states and no removal of either capture. -/
theorem captures_run (unsignedName signedName : Var) (out : Idx Γ (.val .int))
    (first : Val C Γ .uint) (second : Val C (.val .uint :: Γ) .int)
    (target : State C Γ) (fuel : Nat) :
    (captures unsignedName signedName out first second).runF fuel target = (do
      let u ← first.evalT target
      let v ← second.evalT (target.push (t := .val .uint) u)
      pure (⟨((target.setLocal out v).push (t := .val .uint) u).push (t := .val .int) v,
        List.prefix_refl _⟩ : Out C target.H (.val .int :: .val .uint :: Γ))) := by
  change (captures unsignedName signedName out first second).run target = _
  change TRun.seq (TRun.declLocal .uint (some first))
    (TRun.seq (TRun.declLocal .int (some second))
      (TRun.seq (TRun.assignLocal (.there (.there out)) (.simple (.local .here))) TRun.nil)) target = _
  unfold TRun.seq TRun.declLocal TRun.assignLocal TRun.nil
  dsimp only
  cases hfirst : first.evalT target with
  | error err => rfl
  | ok u =>
    simp only [bind, Except.bind, pure, Except.pure]
    cases hsecond : second.evalT (target.push (t := .val .uint) u) with
    | error err => rfl
    | ok v => rfl


open Solidity.Lowering.V07 in
/-- The reviewed arithmetic transport with arbitrary capture names and both
scratch bindings retained. This is typed-index execution, not producer name
selection: the canonical read must still come from representation linkage. -/
theorem captures_wrapped_run (unsignedName signedName : Var) (out : Idx Γ (.val .int))
    (target : State C Γ) (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (operand : Val C Γ .int) (x : Int)
    (hx : (SignedWidthCasts.ty bits valid).lo ≤ x ∧
      x ≤ (SignedWidthCasts.ty bits valid).hi)
    (read : operand.evalT target = .ok (integerValue
      (SignedWidthCasts.ty bits valid) x hx)) (fuel : Nat) :
    let u := integerValue .u256 (Source.IntTy.u256.wrap x)
      (Source.IntTy.u256.wrap_mem x)
    let t := SignedWidthCasts.ty bits valid
    let v := integerValue t (t.wrap (-x)) (t.wrap_mem (-x))
    (captures unsignedName signedName out (.unop .toUint rfl rfl operand)
      (UncheckedEntryV2.signedWord bits (.binop .subW rfl rfl
        (.simple (.lit 0 (by decide))) (.simple (.local .here))))).runF fuel target =
      .ok (⟨((target.setLocal out v).push (t := .val .uint) u).push (t := .val .int) v,
        List.prefix_refl _⟩ : Out C target.H (.val .int :: .val .uint :: Γ)) := by
  dsimp only
  have first := WordCasts.to_uint_run target operand x
    (SignedWidthCasts.word_range bits valid x hx) read
  have restored := NegationCastTransport.wrapped_run target bits valid out operand x hx read fuel
  rw [NegationCastTransport.program_run, first] at restored
  rw [captures_run, first]
  dsimp only [bind, Except.bind, pure, Except.pure] at restored ⊢
  cases second : (UncheckedEntryV2.signedWord bits (.binop .subW rfl rfl
      (.simple (.lit 0 (by decide))) (.simple (.local .here)))).evalT
      (target.push (t := .val .uint) (integerValue .u256
        (Source.IntTy.u256.wrap x) (Source.IntTy.u256.wrap_mem x))) with
  | error e =>
    simp only [second, bind, Except.bind] at restored
    cases restored
  | ok z =>
    simp only [second, bind, Except.bind, pure, Except.pure] at restored ⊢
    have value := congrArg (fun o : Out C target.H Γ => (TEnv.get out o.st.env).val)
      (Except.ok.inj restored)
    simp only [State.setLocal, State.withEnv, TEnv.get_set] at value
    have same := Subtype.ext value
    rw [same]

#print axioms captures_wrapped_run

/-- The actual Source spelling of one primitive local negation assignment. -/
def sourceExpr (dest operand : String) : Source.Syn .expr :=
  .assign .assign (.ident dest) (.unaryPrefix .neg (.ident operand))

def raw (dest operand : String) : List RawStmt :=
  [.unchecked [.assign (.name dest) (.unop .neg (.name operand))]]

/-- Lowering preserves this exact block and every state layer for arbitrary
names, return slots, reader scope, fresh counter and memo. -/
theorem raw_lower [FreshNames] (dest operand : String) (rs : Option (List String))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (((lowerLoops rs (raw dest operand)).run sc).run st).run memo =
      .ok ((raw dest operand, st), memo) := by
  simp only [raw, lowerLoops, LowerKernel.fixed.1, LowerKernel.listStep,
    LowerKernel.fixed.2.1, LowerKernel.stmtStep, LowerKernel.stmtOutside,
    LowerKernel.stmtInside]
  rfl

#print axioms raw_lower

def sourceItems (dest operand : String) : Source.Syn (.list (.item .body)) :=
  .cons (.uncheckedItem (.block
    (.cons (.stmtItem (.simpleStmt (.exprStmt (sourceExpr dest operand)))) .nil))) .nil

def sourceSyntax (dest operand : String) : Source.Syn (.stmt .body) :=
  .blockStmt (.block (sourceItems dest operand))

/-- The published spelling relation connects the exact raw input to this block. -/
theorem source_spelled (T : Solidity.Correctness.Lowering.Total.Decode.Tables)
    (dest operand : String) :
    Solidity.Correctness.Lowering.Total.Spells.ItemsT T .body
      (raw dest operand) (sourceItems dest operand) :=
  .unchecked (.stmt (.simple (.assign (.name dest) (.neg (.name operand)))) .nil) .nil


/-- The assignment conversion is derived, rather than required as an extra
assumption. The operand of unary negation needs no conversion. -/
theorem integer_identity (E : Source.Env) (t : Source.IntTy) :
    (Source.STy.int t).implicit E.isBase E.mapFree (.int t) = true := by
  change Source.IntTy.implicit t t = true
  simp only [Source.IntTy.implicit, beq_self_eq_true, Nat.le_refl,
    decide_true, Bool.and_true, Bool.true_or]

/-- Construct the ordinary published typing derivation from name resolution.
There is no distinctness requirement on names or indices. -/
def sourceTyping (Q : Source.Ctx) (L : List (String × Source.STy))
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (dest operand : String) (di ai : Nat)
    (dr : (Q.at L).resolve dest = some (.loc di))
    (ar : (Q.at L).resolve operand = some (.loc ai))
    (dt : (Q.at L).tys[di]? = some (.int (Solidity.Lowering.V07.SignedWidthCasts.ty bits valid)))
    (ah : (Q.at L).tys[ai]? = some (.int (Solidity.Lowering.V07.SignedWidthCasts.ty bits valid))) :
    Source.StmtD Q L (sourceSyntax dest operand) L :=
  .block (.unchecked (.stmt (.expr
    (.assign (.loc dr dt) (.neg (.loc ar ah) rfl)
      (integer_identity Q.env _) rfl)
      (by simp only [sourceExpr, Source.Syn.isUnderscore, Bool.and_false])) .nil) .nil)

/-- Resolution retains exactly the unchecked block and assignment conversion
used by the published local simulation theorem. This is a typing link, not an
elaboration receipt or a producer-program equality. -/
theorem source_resolved (Q : Source.Ctx) (L : List (String × Source.STy))
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (dest operand : String) (di ai : Nat)
    (dr : (Q.at L).resolve dest = some (.loc di))
    (ar : (Q.at L).resolve operand = some (.loc ai))
    (dt : (Q.at L).tys[di]? = some (.int (Solidity.Lowering.V07.SignedWidthCasts.ty bits valid)))
    (ah : (Q.at L).tys[ai]? = some (.int (Solidity.Lowering.V07.SignedWidthCasts.ty bits valid))) :
    (sourceTyping Q L bits valid dest operand di ai dr ar dt ah).toR =
      negationBlock (R := Q.rets) (M := Q.inModifier)
        (Solidity.Lowering.V07.SignedWidthCasts.ty bits valid)
        (Source.Idx.ofGet? _ di dt) (Source.Idx.ofGet? _ ai ah)
        (.inl (integer_identity Q.env _)) := rfl

#print axioms integer_identity
#print axioms source_spelled
#print axioms source_resolved

#print axioms captures_run
end Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerNegation
