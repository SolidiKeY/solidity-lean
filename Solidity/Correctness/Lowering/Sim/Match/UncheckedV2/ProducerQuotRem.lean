import Solidity.Syntax.Elab.Lower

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

#print axioms raw_rename
#print axioms raw_renamed_callee_lowering

#print axioms raw_lower
#print axioms raw_lower_returns
#print axioms raw_callee_lowering
end Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerQuotRem
