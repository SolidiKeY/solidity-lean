import Solidity.Stipend.Rule

/-!
# Mutation kills: the call stipend rule

Facts about the definitions of `Stipend/Rule.lean` that a small change of a definition
breaks, where that file and `Semantics/Nondeterminism/ForkStipend.lean` still checked.
The docstrings name the changes.  Costs are the rule's own units, not measured gas.
-/

namespace Solidity.MutationKillsStipendRule

open Solidity.Stipend
open Solidity.Roadmap.Evm (pinned)

variable {C : Contract} {Γ : Ctx}

/-- A literal, of cost 1. -/
def one : Val C Γ .uint := .simple (.lit 1 rfl)

/-- `1 + 1`, of cost 7. -/
def sum : Val C Γ .uint := .binop .add rfl rfl one one

/-- `true`, of cost 1. -/
def yes : Val C Γ .bool := .simple (.bool true)

/-- `!true`, of cost 2. -/
def no : Val C Γ .bool := .unop .not rfl rfl yes

/-- `payable(msg.sender).transfer(1);`, which the rule refuses. -/
def pay : Prog C Γ Γ := .cons (.transfer (.simple (.env .msgSender rfl)) one) .nil

/-! ## Values -/

/-- Two branches cost the dearer one, in either order.
Mutants: `maxC` as the minimum, the first, the second or the sum. -/
theorem maxC_dearer : maxC (some 1) (some 3) = some 3 ∧ maxC (some 3) (some 1) = some 3 :=
  ⟨rfl, rfl⟩

/-- A refused branch refuses the choice, on either side.
Mutants: `maxC` reads a refused branch as cost 0. -/
theorem maxC_refused (a : Option Nat) : maxC none a = none ∧ maxC a none = none :=
  ⟨rfl, by cases a <;> rfl⟩

/-- Wrapping power is refused; `1 * 1`, wrapping, is not.
Mutants: only `.pow` is refused; `.mulW` is refused too. -/
theorem powW_refused_mulW_not :
    (∀ a b : Val C Γ .uint, valCost (.binop .powW rfl rfl a b : Val C Γ .uint) = none) ∧
      valCost (.binop .mulW rfl rfl one one : Val C Γ .uint) = some 3 :=
  ⟨fun _ _ => rfl, rfl⟩

/-- `!true` costs the operator and its operand.
Mutants: the operator is free; the operand is ignored. -/
theorem unop_cost : valCost (no : Val C Γ .bool) = some 2 := rfl

/-- `!true ? 1 : 1 + 1`, or with the branches exchanged, costs its condition and its dearer branch.
Mutants: the ternary is free; its condition, `then` or `else` is ignored; its branches add up. -/
theorem ternary_cost :
    valCost (.ternary no one sum : Val C Γ .uint) = some 10 ∧
      valCost (.ternary no sum one : Val C Γ .uint) = some 10 :=
  ⟨rfl, rfl⟩

/-- `addmod(1, 1 + 1, 1)` (or `mulmod`) costs all three operands.
Mutants: the operator is free; one of the operands is ignored. -/
theorem modular_cost (op : ModOp) :
    valCost (.modular op one sum one : Val C Γ .uint) = some 10 := rfl

/-- Reading a storage or a memory array's length is refused.  Mutants: either costs 1. -/
theorem lengths_refused {E : Ty} :
    (∀ b : SPath C Γ (.array E), valCost (.len b rfl) = none) ∧
      ∀ b : MPath C Γ (.array E), valCost (.mlen b rfl) = none :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-! ## Calls and revert data -/

/-- A storage or memory argument is refused.  Mutants: the argument is passed for free. -/
theorem reference_args_refused {ps : Ctx} (as : Args C Γ ps) (R : RefTy) (x : Var) :
    (∀ e : SPath C Γ (.ref R), argsCost (.snocStorage as R x e) = none) ∧
      ∀ e : MPath C Γ (.ref R), argsCost (.snocMemory as R x e) = none :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- `f(1, 1 + 1);` with body `revert();` costs the call, both arguments and the nested body.
Mutants: the call is free; its arguments, the first argument or the nested body is ignored; no
arguments cost 1; a call returning nothing is refused; the branches on the return are swapped. -/
theorem call_cost (f : Name) (x y : Var) :
    stmtCost (.call f (.snoc (.snoc .nil .uint x one) .uint y sum) .none (.cons .revert .nil) :
      Stmt C Γ Γ) = some 10 := rfl

/-- A call returning one value, without arguments and with an empty body, costs 1; one returning a
tuple, a memory object or a storage
alias is refused, whatever its arguments and body.  Mutants: `retOk` refuses a value, accepts one of the other shapes or all of
them; `stmtCost` ignores `retOk`. -/
theorem call_returns {ps rs Γf : Ctx} (f : Name) (args : Args C Γ ps) (R : RefTy) (r : Var) :
    stmtCost (.call f .nil (.val .uint r none) .nil : Stmt C Γ Γ) = some 1 ∧
      (∀ bs (body : Prog C (rs ++ ps) Γf), stmtCost (.call f args (.rets bs) body) = none) ∧
      (∀ hd hm (body : Prog C ([.mem R] ++ ps) Γf),
        stmtCost (.call f args (.mem R r hd hm) body) = none) ∧
      ∀ body : Prog C ([.alias R] ++ ps) Γf, stmtCost (.call f args (.storage R r) body) = none :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩

/-- 31 bytes of revert data cost 1 and 32 cost 2.
Mutants: the word size is 31 or 33; the length is ignored; the partial word is free. -/
theorem revert_bytes_cost :
    revPartCost (.bytes (List.replicate 31 0) : RevPart C Γ) = some 1 ∧
      revPartCost (.bytes (List.replicate 32 0) : RevPart C Γ) = some 2 :=
  ⟨rfl, rfl⟩

/-- `revert E(1 + 1);` costs the statement, the selector and the word; no data costs nothing.
Mutants: the statement, its data, the selector or the word is free; the first part or the rest is
ignored; no data costs 1. -/
theorem revert_data_cost (sig : String) :
    stmtCost (.revertData [.sel sig, .word sum] : Stmt C Γ Γ) = some 9 ∧
      stmtCost (.revertData [] : Stmt C Γ Γ) = some 1 :=
  ⟨rfl, rfl⟩

/-! ## Statements -/

/-- `x = 1 + 1;`, `uint x = 1 + 1;` and `assert(!true);` cost one more than their value; `uint x;`,
`revert();` and `assume(false);` cost 1.
Mutants: the statement is free; the value of an assignment or an `assert` is ignored. -/
theorem scalar_statements_cost (i : Idx Γ (.val .uint)) (x : Var) :
    stmtCost (.assignLocal i sum : Stmt C Γ Γ) = some 8 ∧
      stmtCost (.declLocal .uint x (some sum) : Stmt C Γ (.val .uint :: Γ)) = some 8 ∧
      stmtCost (.declLocal .uint x none : Stmt C Γ (.val .uint :: Γ)) = some 1 ∧
      stmtCost (.assert no : Stmt C Γ Γ) = some 3 ∧
      stmtCost (.revert : Stmt C Γ Γ) = some 1 ∧
      stmtCost (.assumeFalse : Stmt C Γ Γ) = some 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `if (!true) { … } else { … }` costs its condition and its dearer branch.
Mutants: the `if` is free; its condition or a branch is ignored; its branches add up. -/
theorem ite_cost :
    stmtCost (.ite no (.cons (.assert no) .nil) (.cons .revert .nil) : Stmt C Γ Γ) = some 6 ∧
      stmtCost (.ite no (.cons .revert .nil) (.cons (.assert no) .nil) : Stmt C Γ Γ) = some 6 :=
  ⟨rfl, rfl⟩

/-- The rule admits a receiver that reverts in one branch, and refuses it once either branch
pays.  Mutants: `if` ignores a branch; `maxC` ignores a refused one. -/
theorem branch_receivers :
    (rule C).fits ⟨.cons (.ite yes (.cons .revert .nil) .nil) .nil⟩ ∧
      ¬(rule C).fits ⟨.cons (.ite yes pay .nil) .nil⟩ ∧
      ¬(rule C).fits ⟨.cons (.ite yes .nil pay) .nil⟩ :=
  ⟨(fits_iff _).2 ⟨3, rfl, by decide⟩, not_fits_cons _ _ rfl, not_fits_cons _ _ rfl⟩

/-- A receiver that pays inside a block or an internal call is refused; the same shapes around a
`revert();` are admitted.  Mutants: a block is free; the body of a nested call is ignored. -/
theorem nested_receivers (f : Name) :
    (rule C).fits ⟨.cons (.block (.cons .revert .nil)) .nil⟩ ∧
      ¬(rule C).fits ⟨.cons (.block pay) .nil⟩ ∧
      (rule C).fits ⟨.cons (.call f .nil .none (.cons .revert .nil)) .nil⟩ ∧
      ¬(rule C).fits ⟨.cons (.call f .nil .none pay) .nil⟩ :=
  ⟨(fits_iff _).2 ⟨1, rfl, by decide⟩, not_fits_cons _ _ rfl,
    (fits_iff _).2 ⟨2, rfl, by decide⟩, not_fits_cons _ _ rfl⟩

/-- Storage aliases, pushes, pops and deletes are refused, and so is every update in place
(`x += e`, `x++`), of a local too.  Mutants: one of them costs 1. -/
theorem storage_statements_refused {R : RefTy} {p : PrimTy} {E T : Ty} :
    (∀ i r, stmtCost (.rebind (R := R) i r : Stmt C Γ Γ) = none) ∧
      (∀ x r, stmtCost (.declStorage R x r : Stmt C Γ (.alias R :: Γ)) = none) ∧
      (∀ op h hp l r, stmtCost (.opAssign (p := p) op h hp l r : Stmt C Γ Γ) = none) ∧
      (∀ op hp l, stmtCost (.incDec (p := p) op hp l : Stmt C Γ Γ) = none) ∧
      (∀ i op hp l hs, stmtCost (.assignIncDec (p := p) i op hp l hs : Stmt C Γ Γ) = none) ∧
      (∀ i b, stmtCost (.assignLocalPush (p := p) i b : Stmt C Γ Γ) = none) ∧
      (∀ b v h, stmtCost (.push (E := E) b v h : Stmt C Γ Γ) = none) ∧
      (∀ b, stmtCost (.pop (E := E) b : Stmt C Γ Γ) = none) ∧
      (∀ l, stmtCost (.delete (T := T) l : Stmt C Γ Γ) = none) ∧
      (∀ op h hp b r, stmtCost (.pushOpAssign (p := p) op h hp b r : Stmt C Γ Γ) = none) ∧
      ∀ op hp b, stmtCost (.pushIncDec (p := p) op hp b : Stmt C Γ Γ) = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl

/-- Statements on memory objects are refused.  Mutants: one of them costs 1. -/
theorem memory_statements_refused {R : RefTy} {T : Ty} :
    (∀ x r hd hm, stmtCost (.declMem R x r hd hm : Stmt C Γ (.mem R :: Γ)) = none) ∧
      (∀ i r, stmtCost (.rebindMem (R := R) i r : Stmt C Γ Γ) = none) ∧
      (∀ l p, stmtCost (.assignFromMem (R := R) l p : Stmt C Γ Γ) = none) ∧
      (∀ l r, stmtCost (.assignMem (T := T) l r : Stmt C Γ Γ) = none) ∧
      (∀ p h, stmtCost (.deleteMem (T := T) p h : Stmt C Γ Γ) = none) ∧
      ∀ l n h, stmtCost (.assignNew (R := R) l n h : Stmt C Γ Γ) = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl

/-- `send`, `try` and a `catch` that names its data are refused.
Mutants: one of them costs 1. -/
theorem external_calls_refused {ρ κ ps Γf Γ₁ Γ₂ Γ₃ Γ₄ : Ctx} (call : ExtCall C Γ)
    (rets : Binders ρ) (sargs : Args C Γ ps) (sbody : Prog C (ρ ++ ps) Γf) (self : Bool) :
    (∀ i r a full, stmtCost (.send i r a full : Stmt C Γ Γ) = none) ∧
      (∀ (ok : Prog C (ρ ++ Γ) Γ₁) (err : Prog C Γ Γ₂) (code : CodeBinder κ)
        (panic : Prog C (κ ++ Γ) Γ₃) (other : Prog C Γ Γ₄),
        stmtCost (.tryCall call rets ok err code panic other sargs sbody self) = none) ∧
      ∀ kind x (body : Prog C (.mem bytesR :: Γ) Γ₁),
        stmtCost (.catchData call rets sargs sbody self kind x body) = none :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- A call of a recursive function and a push or pop on a call's result are refused.
Mutants: one of them costs 1. -/
theorem receiver_and_recursive_calls_refused {ps rs Γ' Γf Γv : Ctx} {E : Ty} (f : Name)
    (args : Args C Γ ps) (r : Var) (body : Prog C ([.alias (.array E)] ++ ps) Γf) :
    (∀ op, stmtCost (.callReceiver f args r body op) = none) ∧
      (∀ (code : Prog C Γ Γv) v, stmtCost (.callReceiverPush f args r body code v) = none) ∧
      ∀ d (ret : CallRet Γ rs Γ') rec, stmtCost (.callRec f d args ret rec) = none :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## The obligation and the example receivers -/

/-- The compiler owes both halves: an admitted body stays below the stipend, and a refused one
fails.  Mutants: `Enforced` without its negation, its premise or its conclusion; `Obligation`
without one half, or as a disjunction. -/
theorem obligation_iff (gasUsed : Body C → Nat) (fails : Body C → Prop) :
    Obligation C gasUsed fails ↔
      (∀ b, (rule C).fits b → gasUsed b < pinned.stipend) ∧ ∀ b, ¬(rule C).fits b → fails b :=
  Iff.rfl

/-- One `require` of the repeated receiver is the receiver `requireValue`.
Mutants: either one tests `==`, or compares with 1. -/
theorem requires_one : (requires 1 : Prog C [] []) = requireValue := rfl

end Solidity.MutationKillsStipendRule

/-- info: 'Solidity.MutationKillsStipendRule.maxC_dearer' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStipendRule.maxC_dearer
/-- info: 'Solidity.MutationKillsStipendRule.maxC_refused' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStipendRule.maxC_refused
/-- info: 'Solidity.MutationKillsStipendRule.powW_refused_mulW_not' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStipendRule.powW_refused_mulW_not
/-- info: 'Solidity.MutationKillsStipendRule.unop_cost' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStipendRule.unop_cost
/-- info: 'Solidity.MutationKillsStipendRule.ternary_cost' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStipendRule.ternary_cost
/-- info: 'Solidity.MutationKillsStipendRule.modular_cost' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStipendRule.modular_cost
/-- info: 'Solidity.MutationKillsStipendRule.lengths_refused' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStipendRule.lengths_refused
/-- info: 'Solidity.MutationKillsStipendRule.reference_args_refused' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStipendRule.reference_args_refused
/-- info: 'Solidity.MutationKillsStipendRule.call_cost' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStipendRule.call_cost
/-- info: 'Solidity.MutationKillsStipendRule.call_returns' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStipendRule.call_returns
/-- info: 'Solidity.MutationKillsStipendRule.revert_bytes_cost' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStipendRule.revert_bytes_cost
/-- info: 'Solidity.MutationKillsStipendRule.revert_data_cost' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStipendRule.revert_data_cost
/-- info: 'Solidity.MutationKillsStipendRule.scalar_statements_cost' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStipendRule.scalar_statements_cost
/-- info: 'Solidity.MutationKillsStipendRule.ite_cost' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStipendRule.ite_cost
/-- info: 'Solidity.MutationKillsStipendRule.branch_receivers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStipendRule.branch_receivers
/-- info: 'Solidity.MutationKillsStipendRule.nested_receivers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStipendRule.nested_receivers
/-- info: 'Solidity.MutationKillsStipendRule.storage_statements_refused' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStipendRule.storage_statements_refused
/-- info: 'Solidity.MutationKillsStipendRule.memory_statements_refused' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStipendRule.memory_statements_refused
/-- info: 'Solidity.MutationKillsStipendRule.external_calls_refused' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStipendRule.external_calls_refused
/-- info: 'Solidity.MutationKillsStipendRule.receiver_and_recursive_calls_refused' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStipendRule.receiver_and_recursive_calls_refused
/-- info: 'Solidity.MutationKillsStipendRule.obligation_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStipendRule.obligation_iff
/-- info: 'Solidity.MutationKillsStipendRule.requires_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStipendRule.requires_one
