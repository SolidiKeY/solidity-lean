import Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr

/-! Additive external-call assembly over the published typed annotation interface.
No raw producer or normalization correspondence is asserted here. -/
namespace Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr
open Source Source.EM
variable {E : Source.Env}

/-- Assemble the actual external call, retaining its signature and all three mode subtrees. -/
def Expr.externalCall {Γ dn ps rs} (checked : Bool) (target : Expr E Γ (.contract dn))
    (d : Decl) (signature : d.fnSig E = some (ps, rs))
    (value : Expr E Γ (.int IntTy.u256)) (args : ConvArgs E Γ ps) : Expr E Γ (STy.ret rs) :=
  ⟨.extCall target.term d signature value.term args.term,
    Mode.node checked (fun i => if i = 0 then target.mode else if i = 1 then value.mode else args.mode)⟩

/-- The receiver and value slots retain their complete independently chosen annotations. -/
theorem Expr.externalCall_children {Γ dn ps rs} (checked : Bool) (target : Expr E Γ (.contract dn))
    (d : Decl) (signature : d.fnSig E = some (ps, rs))
    (value : Expr E Γ (.int IntTy.u256)) (args : ConvArgs E Γ ps) :
    (Expr.externalCall checked target d signature value args).at [0] = some ⟨.contract dn, target⟩ ∧
    (Expr.externalCall checked target d signature value args).at [1] = some ⟨.int IntTy.u256, value⟩ :=
  ⟨rfl, rfl⟩

/-- Converted arguments occupy a real helper slot, with the original helper mode. -/
theorem Expr.externalCall_args {Γ dn ps rs} (checked : Bool) (target : Expr E Γ (.contract dn))
    (d : Decl) (signature : d.fnSig E = some (ps, rs))
    (value : Expr E Γ (.int IntTy.u256)) (args : ConvArgs E Γ ps) :
    (Term.expr (Expr.externalCall checked target d signature value args).term).at [2] =
      some (.convArgs args.term) ∧
    (Expr.externalCall checked target d signature value args).mode.child 2 = args.mode := ⟨rfl, rfl⟩

/-- Every nested argument path, including helper tails and conversions, is preserved exactly. -/
theorem Expr.externalCall_at {Γ dn ps rs} (checked : Bool) (target : Expr E Γ (.contract dn))
    (d : Decl) (signature : d.fnSig E = some (ps, rs))
    (value : Expr E Γ (.int IntTy.u256)) (args : ConvArgs E Γ ps) (path : List Nat) :
    (Expr.externalCall checked target d signature value args).at (2 :: path) = args.at path := rfl

/-- The entire EM action: receiver, value, converted arguments, encoding, code check,
call and return decoding. Every helper receives the actual predecessor fuel. -/
theorem Expr.eval_externalCall {Γ dn ps rs} (G : Glob E) (F : Fr) (n : Nat)
    (checked : Bool) (target : Expr E Γ (.contract dn)) (d : Decl)
    (signature : d.fnSig E = some (ps, rs)) (value : Expr E Γ (.int IntTy.u256))
    (args : ConvArgs E Γ ps) (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.externalCall checked target d signature value args).eval G F (n + 1) p known =
      withLibraryCalldata known (STy.ret rs) (do
        let frame := {F with checked := checked}
        let a ← match ← getV (← target.eval G frame n p known) with
          | .contract x => pure x
        let v ← match ← getV (← value.eval G frame n p known) with
          | .int x _ => pure x
        let vs ← args.eval G frame n p known
        let input := G.selector (sigOf E.layout d.name ps) ++ (← encodeVals frame n false vs.toR)
        if (← instanceAt G a).isNone && !G.hasCode (← st).events a then halt (.revert [])
        let (out, _) ← sub (L0 E) (callAddr (plan := p) G frame n a
          ⟨v.toNat % 2 ^ 256, Nat.mod_lt _ (by decide)⟩ input
          (d.fnMut == some .view || d.fnMut == some .pure))
        extReturn rs out) := by
  simp only [Expr.externalCall, Expr.eval, Expr.erase, evalE, Mode.node_root,
    Mode.child_node, ConvArgs.eval, signature]
  rfl

/-- At zero fuel no child, encoding or external call runs. -/
theorem Expr.eval_externalCall_zero {Γ dn ps rs} (G : Glob E) (F : Fr)
    (checked : Bool) (target : Expr E Γ (.contract dn)) (d : Decl)
    (signature : d.fnSig E = some (ps, rs)) (value : Expr E Γ (.int IntTy.u256))
    (args : ConvArgs E Γ ps) (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.externalCall checked target d signature value args).eval G F 0 p known = halt .timeout := rfl
end Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr
