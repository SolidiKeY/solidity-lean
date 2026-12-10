import Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr

/-! Additive member, payable and balance assembly over the published carrier.
These equations describe whole EM actions; they do not discharge producer
provenance, normalization, or the parent lowering correctness obligation. -/
namespace Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr
open Source Source.EM
variable {E : Source.Env}

/-- Preserve the actual receiver location, declaration, field index and typing evidence. -/
def Expr.member {Γ l dn τ} (checked : Bool) (a : Expr E Γ (.struct l dn))
    (i : Nat) (field : E.fieldTy? dn l i = some τ) : Expr E Γ τ :=
  ⟨.member a.term i field, Mode.node checked (fun _ => a.mode)⟩
/-- Payable accepts the complete existing resolved domain, including failing conversions. -/
def Expr.payable {Γ σ} (checked : Bool) (a : Expr E Γ σ) : Expr E Γ (.address true) :=
  ⟨.payable a.term, Mode.node checked (fun _ => a.mode)⟩
/-- Both payable and nonpayable addresses retain their actual child annotation. -/
def Expr.balance {Γ p} (checked : Bool) (a : Expr E Γ (.address p)) :
    Expr E Γ (.int IntTy.u256) :=
  ⟨.balance a.term, Mode.node checked (fun _ => a.mode)⟩

theorem Expr.member_child {Γ l dn τ} (checked : Bool) (a : Expr E Γ (.struct l dn))
    (i : Nat) (field : E.fieldTy? dn l i = some τ) :
    (Expr.member checked a i field).at [0] = some ⟨.struct l dn, a⟩ := rfl
theorem Expr.payable_child {Γ σ} (checked : Bool) (a : Expr E Γ σ) :
    (Expr.payable checked a).at [0] = some ⟨σ, a⟩ := rfl
theorem Expr.balance_child {Γ p} (checked : Bool) (a : Expr E Γ (.address p)) :
    (Expr.balance checked a).at [0] = some ⟨.address p, a⟩ := rfl

/-- The actual structural edge list has exactly one child; no other slot is fabricated. -/
theorem Expr.member_parts {Γ l dn τ} (checked : Bool) (a : Expr E Γ (.struct l dn))
    (i : Nat) (field : E.fieldTy? dn l i = some τ) :
    (Term.expr (Expr.member checked a i field).term).parts = [.expr a.term] := rfl
theorem Expr.payable_parts {Γ σ} (checked : Bool) (a : Expr E Γ σ) :
    (Term.expr (Expr.payable checked a).term).parts = [.expr a.term] := rfl
theorem Expr.balance_parts {Γ p} (checked : Bool) (a : Expr E Γ (.address p)) :
    (Term.expr (Expr.balance checked a).term).parts = [.expr a.term] := rfl

/-- Arbitrary descendant occurrence queries retain the child's entire mode subtree. -/
theorem Expr.member_at {Γ l dn τ} (checked : Bool) (a : Expr E Γ (.struct l dn))
    (i : Nat) (field : E.fieldTy? dn l i = some τ) (path : List Nat) :
    (Expr.member checked a i field).at (0 :: path) = a.at path := rfl
theorem Expr.payable_at {Γ σ} (checked : Bool) (a : Expr E Γ σ) (path : List Nat) :
    (Expr.payable checked a).at (0 :: path) = a.at path := rfl
theorem Expr.balance_at {Γ p} (checked : Bool) (a : Expr E Γ (.address p)) (path : List Nat) :
    (Expr.balance checked a).at (0 :: path) = a.at path := rfl

theorem Expr.member_modes {Γ l dn τ} (checked : Bool) (a : Expr E Γ (.struct l dn))
    (i : Nat) (field : E.fieldTy? dn l i = some τ) :
    (Expr.member checked a i field).mode [] = checked ∧
      (Expr.member checked a i field).mode.child 0 = a.mode := ⟨rfl, rfl⟩
theorem Expr.payable_modes {Γ σ} (checked : Bool) (a : Expr E Γ σ) :
    (Expr.payable checked a).mode [] = checked ∧
      (Expr.payable checked a).mode.child 0 = a.mode := ⟨rfl, rfl⟩
theorem Expr.balance_modes {Γ p} (checked : Bool) (a : Expr E Γ (.address p)) :
    (Expr.balance checked a).mode [] = checked ∧
      (Expr.balance checked a).mode.child 0 = a.mode := ⟨rfl, rfl⟩

/-- Storage field paths and memory field coordinates use the unchanged Source reads.
Calldata retains the existing failure, and the child runs at actual predecessor fuel. -/
theorem Expr.eval_member {Γ l dn τ} (G : Glob E) (F : Fr) (n : Nat)
    (checked : Bool) (a : Expr E Γ (.struct l dn)) (i : Nat)
    (field : E.fieldTy? dn l i = some τ) (plan : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.member checked a i field).eval G F (n + 1) plan known =
      withLibraryCalldata known τ (do
        match ← getV (← a.eval G F n plan known) with
        | .storRef _ p => pure (.val (← readLoc {F with checked := checked}
            (Source.Loc.stor (τ := τ) (p.go (.field i)))))
        | .memRef _ addr => pure (.val (← readLoc {F with checked := checked}
            (Source.Loc.mem (τ := τ) addr i)))
        | _ => halt (.stuck "member of calldata")) := by
  simp only [Expr.member, Expr.eval, Expr.erase, evalE, Mode.node_root,
    Mode.child_node, evalE_checked]
  rfl

/-- Address and contract extraction and all other failures are exactly the existing action. -/
theorem Expr.eval_payable {Γ σ} (G : Glob E) (F : Fr) (n : Nat)
    (checked : Bool) (a : Expr E Γ σ) (plan : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.payable checked a).eval G F (n + 1) plan known =
      withLibraryCalldata known (.address true) (do
        match ← getV (← a.eval G F n plan known) with
        | .address x | .contract x => pure (.val (.address x))
        | _ => halt (.stuck "payable")) := by
  simp only [Expr.payable, Expr.eval, Expr.erase, evalE, Mode.node_root,
    Mode.child_node, evalE_checked]
  congr 1
  congr 1
  funext rv
  congr 1
  funext v
  cases v <;> rfl

/-- The state after receiver evaluation selects account balance versus the event ledger. -/
theorem Expr.eval_balance {Γ p} (G : Glob E) (F : Fr) (n : Nat)
    (checked : Bool) (a : Expr E Γ (.address p)) (plan : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.balance checked a).eval G F (n + 1) plan known =
      withLibraryCalldata known (.int IntTy.u256) (do
        match ← getV (← a.eval G F n plan known) with
        | .address x =>
          let s ← st
          let w := match (s.ex.world.accounts x).code with
            | some _ => Monetary.wordView (s.ex.world.accounts x).balance
            | none => G.fixed.ledger G.balance0 s.events x
          pure (.val (intWrap IntTy.u256 w.val))) := by
  simp only [Expr.balance, Expr.eval, Expr.erase, evalE, Mode.node_root,
    Mode.child_node, evalE_checked]
  rfl
end Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr
