import Solidity.Correctness.Elab.KnotStable.DeclaredCallValue.Witness

/-! Controls for the Call arm at a declared `#callValue`. The contract declares a
function of that name, which no source identifier has. The runs use the production
callbacks and compare the full arm with the arm cut at the parent's own rank, at the
witness potential `callPot`. They test elaboration only, no EVM execution, and prove
nothing about the potential of `Goals.elabKernelTotal`. The parent scope has
`top = false`, so there the scope component does not fall and `callPot` decides. -/
namespace Solidity.Examples.ElabTotal.DeclaredCallValue
open Solidity Semantics ElabV2 ElabAgree ElabKnotLaws.CallArm ElabKnotLaws.CallArm.DeclaredCallValue

local instance : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"

private def echo : FunDecl :=
  { params := [("x", .prim .uint)], rets := [("r", .prim .uint)], body := [.ret (some (.name "x"))] }

private def sample : Contract :=
  { vars := [], funs := [("echo", echo),
    ("words", { echo with rets := [("r", .ref bytesR)], retMem := true, body := [] }),
    (callValueName, { params := [], body := [.eval []] })] }

private def scope : ElabScope := { funs := sample.funs, top := false }
/-- The production callbacks. -/
private def full : Knot Call (Call.Res sample)
  | .hoist e => (elabRec sample ()).hoist e
  | .stmt s => elabStmtP sample s
  | .callRet f args res w t c rn sf => elabCallRet sample f args res w t c rn sf

private def parent (args : List RawExpr) : Call :=
  .callRet callValueName args none 256 false false false false
private def rank := ElabV3.weightedRank sample (callPot sample)

/-- The production callbacks, cut at the parent's own rank. -/
private def clipped (args : List RawExpr) : Knot Call (Call.Res sample) :=
  cut rank (rank (parent args) scope) full

/-- The full and the cut arm agree on the whole outcome, at every argument list and state. -/
example (args : List RawExpr) :
    Agree scope (knotF sample full (parent args)) (knotF sample (clipped args) (parent args)) :=
  callValue_cut_agree sample scope args none 256 false false false (callPot sample) full
    fun h rest he _ => by subst he; exact callPot_bounds sample h rest none 256 _ _ _ scope

-- `DeclaredCallValue` itself, at the measured knot of the witness.
example : ElabKnotLaws.RankCompose.DeclaredCallValue sample (callPot sample) :=
  declaredCallValue_of_bounds sample fun h rest res w rn sf sc _ =>
    callPot_bounds sample h rest res w false rn sf sc

/-- The refusal, or the number of statements, the counter and the numbered callees. -/
private def run (k : Knot Call (Call.Res sample)) (args : List RawExpr) (Γ : ECtx) :
    String ⊕ (Nat × Nat × List Nat) :=
  match knotF sample k (parent args) scope (Γ, 7) {} with
  | .ok (((P, _, _), (_, n)), m) => .inr (P.length, n, m.starts.map (·.2))
  | .error e => .inl e

private def fnVar (ty : String) : ECtx := [("h", .val .uint 256 [("#" ++ ty, 0)])]
/-- A callee that is no name: `(true ? h : h)`. -/
private def pointer : RawExpr := .ternary (.bool true) (.name "h") (.name "h")

/-! Through a function value, `(true ? h : h)(7);`: the callee is captured and called. -/
private def valueArgs : List RawExpr := [pointer, .num 7]
private def scalar : ECtx := fnVar "function(uint)returns(uint)"
#guard run full valueArgs scalar == .inr (3, 11, [9, 7])
#guard run (clipped valueArgs) valueArgs scalar == run full valueArgs scalar

/-! Through a parenthesised name, `(echo)(7);`: the same call without its first
argument. The declared `#callValue` is itself such a name. -/
private def namedArgs : List RawExpr := [.name "echo", .num 7]
#guard run full namedArgs [] == .inr (1, 9, [7, 7])
#guard run (clipped namedArgs) namedArgs [] == run full namedArgs []
#guard run (clipped (.name callValueName :: namedArgs)) (.name callValueName :: namedArgs) [] ==
  run full namedArgs []

/-! The memory dispatch: a function value that returns `uint[] memory`, one
candidate, `words`. -/
private def memory : ECtx := fnVar "function(uint)returns(uint[]memory)"
#guard run full valueArgs memory == .inr (4, 12, [7])
#guard run (clipped valueArgs) valueArgs memory == run full valueArgs memory

/-! The knot that refuses every callback: these three runs need one, and without a
callee the arm refuses before any. -/
private def refuse : Knot Call (Call.Res sample) := fun _ => throw "cut"
#guard [run refuse valueArgs scalar, run refuse namedArgs [], run refuse valueArgs memory].all
  (· == .inl "cut")
#guard run refuse [] [] == .inl "internal: a call through a value with no callee"

/-- info: 'Solidity.ElabKnotLaws.CallArm.elabCallRetCore_callValue_no_fnDispatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms elabCallRetCore_callValue_no_fnDispatch

/-- info: 'Solidity.ElabKnotLaws.CallArm.declaredCallValue_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declaredCallValue_of_bounds

/-- info: 'Solidity.ElabKnotLaws.CallArm.DeclaredCallValue.no_conflict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms no_conflict

end Solidity.Examples.ElabTotal.DeclaredCallValue
