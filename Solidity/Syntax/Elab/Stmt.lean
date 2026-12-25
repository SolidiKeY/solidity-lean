import Solidity.Syntax.Elab.Production.Arms

/-!
# The elaborator's recursion

The `mutual` block that ties `ElabRec`'s arms (`elabRec`) and elaborates
statements, calls and blocks.

A piece of `Syntax/Elab.lean`, whose docstring describes the whole.
-/

namespace Solidity

open Semantics

variable {C : Contract}

variable [FreshNames]

section Elab

variable (C)

/-- `ElabRec`'s default, as `Syntax/Elab/Arms.lean` states it. -/
local instance {α : Type} : Inhabited (ElabM α) := ⟨fun _ _ => .error ""⟩

mutual

/-- Call expansion, with structural children handled by `hoistWithCallbacks`. -/
private partial def hoistCallCore (s0 : RawExpr) : ElabM (SProg C × RawExpr) :=
  hoistWith C (elabRecWithProducers C (elabRecWithCallbacks C (hoistWithCallbacks C hoistCallCore elabStmtP @elabCallRet) elabStmtP @elabCallRet) (panicProducerWithCallbacks C elabStmtP @elabCallRet)) s0

/-- A statement, as a block: its narrow rewrites (`narrowPure`), its captures
(`hoistStmt`), then the statement,
whose compound target may need a capture of its own. -/
partial def elabStmtP (s : RawStmt) : ElabM (SProg C) :=
  elabStmtPClosedWith C (elabRecWithProducers C (elabRecWithCallbacks C (hoistWithCallbacks C hoistCallCore elabStmtP @elabCallRet) elabStmtP @elabCallRet) (panicProducerWithCallbacks C elabStmtP @elabCallRet)) s

/-- `elabCall`, and the fresh return variable of a callee that returns a
memory reference, with its type and the caller's context: the call's frame
declares it (a fresh default object, `CallRet.mem`) and leaves it to the
caller, which binds it after the call (`elabMemCall`).  With `targets`, the
call is a tuple assignment's right-hand side (`elabTuple`), KeyTaclets'
`FunctionBodyStatement` with targets: it returns every return value
(`CallRet.rets`, one or several), which the caller reads after the call —
their fresh variables, types and widths.  A callee of several returns called
as a statement (`f(a);`, KeY's `InternalCall`) declares them at the head of
its body and returns nothing.  With `resNew`, the local `res` is declared by
the statement before the call (`uint y = f(a);` is `uint y; y = f(a);`):
the call is read in the context it pushes, its arguments where `res` is not
yet in scope. -/
partial def elabCallRet (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat := 256) (targets : Bool := false) (ctor : Bool := false) (resNew : Bool := false)
    (selfFrame : Bool := false) :
    ElabM (SProg C × Option (NCtx × RefTy × Var × Bool) × List (Var × LocalTy)) :=
  elabCallRetWith C (elabRecWithProducers C (elabRecWithCallbacks C (hoistWithCallbacks C hoistCallCore elabStmtP @elabCallRet) elabStmtP @elabCallRet) (panicProducerWithCallbacks C elabStmtP @elabCallRet)) f args res resW targets ctor resNew selfFrame

end

/-- **Captures before a statement**: an `++`/`−−` inside an expression, and a
conditional of references, are evaluated before the statement that holds
them, in the contract's order (an assignment's right-hand side before its target, a
binary operator's right operand first by default, its left under `.viaIR`, an index's base before the
index: an operand read before an effect is captured with `captureExpr`),
into fresh locals (KeY's captures): `values[i++] = 1;`
is `uint se1; se1 = i++; values[se1] = 1;`, and
`Person storage p = c ? alice : bob;` is
`Person storage sp1; if (c) { sp1 = alice; } else { sp1 = bob; }
Person storage p = sp1;`, the alias declared before the branches, which are
scopes.  A memory one is `Person memory mv1 = mx;
if (c) { mv1 = mx; } else { mv1 = my; }`: declared bound to a branch that
indexes nothing (`MPath.indexFree`, a read that cannot revert on a set
local; an unset one, which only a hidden binder holds (decision 17'),
reverts there where solc reads the other branch), or, when both index, to
a fresh default object (`Person memory mv1;`, an object nothing reaches),
and rebound in each branch.  Under the right
operand of `&&`/`||` or in a branch of a conditional, an effect, a call or a
narrow check is captured where solc evaluates it, under a test of its own: `a
&& b` is `bool se = a; if (se) { se = b; }`, and `c ? a : b` is
`uint se; if (c) { se = a; } else { se = b; }`. -/
def hoist (s0 : RawExpr) : ElabM (SProg C × RawExpr) :=
  hoistWithCallbacks C (hoistCallCore C) (elabStmtP C) (@elabCallRet C _) s0

/-- Public producer record, built from the recursive callbacks. -/
def panicProducerRec (_ : Unit) : PanicProducerRec C :=
  panicProducerWithCallbacks C (elabStmtP C) (@elabCallRet C _)

/-- Public helper record, built without recursive record construction. -/
def elabRecCore (_ : Unit) : ElabRec C :=
  elabRecWithCallbacks C (hoist C) (elabStmtP C) (@elabCallRet C _)

/-- A statement whose expressions have no effect left. -/
def elabStmt1 (s0 : RawStmt) : ElabM (SProg C) :=
  (elabRecCore C ()).elabStmt1 s0

/-- The captures a statement's own expressions need (`hoist`), and the
statement left: a right-hand side before the left-hand side, as the
interpreter evaluates them, a receiver before an argument.  A branch's statements are elaborated on their
own. -/
def hoistStmt (s0 : RawStmt) : ElabM (SProg C × RawStmt) :=
  hoistStmtWith C (elabRecWithProducers C (elabRecCore C ()) (panicProducerRec C ())) s0

/-- `abi.encode(…)` (`std`) or `abi.encodePacked(…)`/`bytes.concat(…)`/
`string.concat(…)` (`strs`: byte strings only) of the hoisted arguments: a
fresh memory `bytes` of solc's layout (`AbiKind`). -/
def abiEncode (std strs : Bool) (args : List RawExpr) (marks : List (Option AbiKind))
    (sel : Option RawExpr := none) : ElabM (SProg C × RawExpr) :=
  abiEncodeWith C (elabRecWithProducers C (elabRecCore C ()) (panicProducerRec C ())) std strs args marks sel

/-- Elaborate a tuple using the public recursion callbacks. -/
def elabTuple (ts : List (Option RawExpr)) (rhs : RawExpr) (direct : Bool := false) :
    ElabM (SProg C) :=
  elabTupleWith C (elabRecWithProducers C (elabRecCore C ()) (panicProducerRec C ())) (panicProducerRec C ()) ts rhs direct

/-- Public call helper with the knot callbacks. -/
def extDispatch (h ty : String) (ps rs : List String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (resW : Nat) (resNew : Bool) : ElabM (SProg C) :=
  extDispatchWith C (elabBranchWith C (elabStmtP C)) h ty ps rs args res resW resNew
/-- Public call helper with the knot callbacks. -/
def callValue (h : RawExpr) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat) (resNew : Bool) : ElabM (SProg C) :=
  callValueWith C (elabBranchWith C (elabStmtP C)) (panicProducerRec C ()) h args res resW resNew
/-- Public call helper with the knot callbacks. -/
def elabCall (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat := 256) (resNew : Bool := false) : ElabM (SProg C) :=
  elabCallWith C (panicProducerRec C ()) f args res resW resNew
/-- Public call helper with the knot callbacks. -/
def elabMemCall (f : String) (args : List RawExpr) (R : RefTy)
    (bind : (Γ : NCtx) → Var → (Ty.ref R).mapFree = true → Except String (SStmt C)) :
    ElabM (SProg C) :=
  elabMemCallWith C (panicProducerRec C ()) f args R bind
/-- Public call helper with the knot callbacks. -/
def elabStorageCall (f : String) (args : List RawExpr) (R : RefTy)
    (bind : (Γ : NCtx) → Var → Except String (SStmt C)) : ElabM (SProg C) :=
  elabStorageCallWith C (panicProducerRec C ()) f args R bind
/-- Public call helper with the knot callbacks. -/
def elabCallReceiver (f : String) (args : List RawExpr)
    (op : (Γ : NCtx) → (E : Ty) → ElabM (ReceiverOp C Γ.ctx E)) :
    ElabM (SProg C) :=
  elabCallReceiverWith C (panicProducerRec C ()) f args op
/-- Public call helper with the knot callbacks. -/
def elabCallReceiverPush (f : String) (args : List RawExpr) (a : RawExpr) :
    ElabM (SProg C) :=
  elabCallReceiverPushWith C (panicProducerRec C ()) (hoist C) f args a
/-- Public call helper with the knot callbacks. -/
def elabValueCall (Γ : NCtx) (ix : Idx Γ.ctx (.val .bool)) (okName : RawExpr)
    (e a : RawExpr) : ElabM (SProg C) :=
  elabValueCallWith C (panicProducerRec C ()) Γ ix okName e a
/-- Public call helper with the knot callbacks. -/
def elabCtor (args : List RawExpr) : ElabM (SProg C) :=
  elabCtorWith C (panicProducerRec C ()) args

/-- Read a loop expression after checking that hoisting emits no statements. -/
def loopExpr (Γ : NCtx) (p : PrimTy) (e : RawExpr) (what : String) : ElabM (Val C Γ.ctx p) :=
  loopExprWith C (hoist C) Γ p e what

/-- Read an invariant, preserving its quantified local contexts. -/
def loopQ (Γ : NCtx) : RawInv → ElabM (LoopQ C Γ.ctx) :=
  loopQWith C (loopExpr C) Γ

/-- Elaborate a branch with declarations scoped inside it and deployment disabled. -/
def elabBranch (ss : List RawStmt) : ElabM (SProg C) :=
  elabBranchWith C (elabStmtP C) ss

/-- Chain the branch into a block with the supplied local context. -/
def elabScope (Γ : NCtx) (ss : List RawStmt) : ElabM (Blk C Γ.ctx) :=
  elabScopeWith C (elabBranch C) Γ ss

/-- Two operands in the contract's evaluation order. -/
def hoistPair (first last : RawExpr) : ElabM (SProg C × RawExpr × RawExpr) :=
  hoistPairWith C (hoist C) first last

/-- Binary operands hoisted in the contract's evaluation order. -/
def hoistBinop (op : BinOp) (a b : RawExpr) : ElabM (SProg C × RawExpr) :=
  hoistBinopWith C (hoist C) op a b

/-- Hoist an expression, leaving a top-level operation to its statement. -/
def hoistTop (e : RawExpr) : ElabM (SProg C × RawExpr) :=
  hoistTopWith C (hoist C) e

/-- Hoist an assignment's right-hand side and then its target. -/
def hoistAssign (l r : RawExpr) : ElabM (SProg C × RawStmt) :=
  hoistAssignWith C (hoist C) l r

/-- Hoist call arguments from left to right. -/
def hoistArgs : List RawExpr → ElabM (SProg C × List RawExpr) :=
  hoistArgsWith C (hoist C)

/-- A byte string captured as a memory local. -/
def abiMemBytes (a : RawExpr) : ElabM (SProg C × String) :=
  abiMemBytesWith C (elabStmtP C) a

/-- Decode a dynamic byte string from the ABI head and tail. -/
def abiDecodeBytes (T : String) (d : ByteSrc) (h n : Nat) : ElabM (SProg C × String) :=
  abiDecodeBytesWith C (elabStmtP C) T d h n

/-- Hoist and capture call arguments at their parameter types. -/
def hoistCallArgs (f : String) (args : List RawExpr) : ElabM (SProg C × List RawExpr) :=
  hoistCallArgsWith C (hoist C) (elabStmtP C) f args

/-- A block (`elabStmtsPWith` at the knot's `elabStmtP`): the same term
the recursive arms and both records use. -/
def elabStmtsP : List RawStmt → ElabM (SProg C) :=
  elabStmtsPWith C (elabStmtP C)

/-- The empty block's equation. -/
theorem elabStmtsP_nil : elabStmtsP C [] = pure [] := rfl

/-- A block's head statement, then its rest, their programs concatenated. -/
theorem elabStmtsP_cons (s : RawStmt) (ss : List RawStmt) :
    elabStmtsP C (s :: ss) = (do
      let P ← elabStmtP C s
      let Q ← elabStmtsP C ss
      pure (P ++ Q)) := rfl

/-- The public recursion record exposes its panic producers definitionally. -/
def elabRec (_ : Unit) : ElabRec C :=
  elabRecWithProducers C (elabRecCore C ()) (panicProducerRec C ())

/-- Public producer equation, with recursion supplied by the elaborator knot. -/
def fnDispatch (h ty : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat) (resNew : Bool) : ElabM (SProg C) :=
  fnDispatchWith C (panicProducerRec C ()) h ty args res resW resNew

/-- Public producer equation, with recursion supplied by the elaborator knot. -/
def fnMemoryDispatch (h : RawExpr) (ty : String) (args : List RawExpr) :
    ElabM (SProg C × RawExpr) :=
  fnMemoryDispatchWith C (panicProducerRec C ()) h ty args

/-- Public producer equation, with recursion supplied by the elaborator knot. -/
def trySelfBody (g : String) {Γ : NCtx} (args : List (ExtArg C Γ.ctx)) (ρ : Ctx) :
    ElabM (Option ((ps : Ctx) × (Γf : Ctx) × Args C Γ.ctx ps × Prog C (ρ ++ ps) Γf)) :=
  trySelfBodyWith C (panicProducerRec C ()) g (Γ := Γ) args ρ

/-- Public producer equation, with recursion supplied by the elaborator knot. -/
def receiveSelfBody {Γ : NCtx} (v : RawExpr) :
    ElabM (Option ((ps : Ctx) × (Γf : Ctx) × Args C Γ.ctx ps × Prog C ([] ++ ps) Γf)) :=
  receiveSelfBodyWith C (panicProducerRec C ()) (Γ := Γ) v

/-- Public producer equation, with recursion supplied by the elaborator knot. -/
def fnTupleDispatch (ts : List (Option RawExpr)) (h ty : String) (args : List RawExpr) :
    ElabM (SProg C) :=
  fnTupleDispatchWith C (panicProducerRec C ()) ts h ty args

-- Keep the large producer bodies folded while checking the wiring equations.
attribute [local irreducible] fnDispatchWith fnMemoryDispatchWith

/-- Unfold the public scalar producer without reducing its recursive hooks. -/
theorem fnDispatch_eq (h ty : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat) (resNew : Bool) :
    fnDispatch C h ty args res resW resNew =
      fnDispatchWith C (panicProducerRec C ()) h ty args res resW resNew := rfl

/-- The public memory producer's equation. -/
theorem fnMemoryDispatch_eq (h : RawExpr) (ty : String) (args : List RawExpr) :
    fnMemoryDispatch C h ty args = fnMemoryDispatchWith C (panicProducerRec C ()) h ty args := rfl

/-- The public tuple producer's equation. -/
theorem fnTupleDispatch_eq (ts : List (Option RawExpr)) (h ty : String) (args : List RawExpr) :
    fnTupleDispatch C ts h ty args = fnTupleDispatchWith C (panicProducerRec C ()) ts h ty args := rfl

/-- The public self-call producer's equation, including its dependent context. -/
theorem trySelfBody_eq (g : String) {Γ : NCtx} (args : List (ExtArg C Γ.ctx)) (ρ : Ctx) :
    trySelfBody C g args ρ = trySelfBodyWith C (panicProducerRec C ()) g args ρ := rfl

/-- The public receive producer's equation, including its dependent context. -/
theorem receiveSelfBody_eq {Γ : NCtx} (v : RawExpr) :
    receiveSelfBody C (Γ := Γ) v = receiveSelfBodyWith C (panicProducerRec C ()) (Γ := Γ) v := rfl

/-- The callback used by the arms is the public scalar producer. -/
theorem elabRec_fnDispatch (h ty : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat) (resNew : Bool) :
    (elabRec C ()).fnDispatch h ty args res resW resNew =
      fnDispatch C h ty args res resW resNew := rfl

/-- The callback used by the arms is the public memory producer. -/
theorem elabRec_fnMemoryDispatch (h : RawExpr) (ty : String) (args : List RawExpr) :
    (elabRec C ()).fnMemoryDispatch h ty args = fnMemoryDispatch C h ty args := rfl

/-- The callback used by the arms is the public self-call producer. -/
theorem elabRec_trySelfBody (g : String) {Γ : NCtx} (args : List (ExtArg C Γ.ctx)) (ρ : Ctx) :
    (elabRec C ()).trySelfBody g args ρ = trySelfBody C g args ρ := rfl

/-- The actual arms callback exposes the total producer through the public equations. -/
example (h ty : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat) (resNew : Bool) :
    (elabRec C ()).fnDispatch h ty args res resW resNew =
      fnDispatchWith C (panicProducerRec C ()) h ty args res resW resNew :=
  (elabRec_fnDispatch C h ty args res resW resNew).trans
    (fnDispatch_eq C h ty args res resW resNew)

/-- Executing the memory callback preserves the result and final elaboration state. -/
example (h : RawExpr) (ty : String) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) :
    ((elabRec C ()).fnMemoryDispatch h ty args).runFrom sc st =
      (fnMemoryDispatchWith C (panicProducerRec C ()) h ty args).runFrom sc st :=
  congrArg (fun p => ElabM.runFrom p sc st)
    ((elabRec_fnMemoryDispatch C h ty args).trans (fnMemoryDispatch_eq C h ty args))

/-- The self-call equation is usable with its dependent context at the callback boundary. -/
example (g : String) {Γ : NCtx} (args : List (ExtArg C Γ.ctx)) (ρ : Ctx)
    (sc : ElabScope) (st : ECtx × Nat) :
    ((elabRec C ()).trySelfBody g args ρ).runFrom sc st =
      (trySelfBodyWith C (panicProducerRec C ()) g args ρ).runFrom sc st :=
  congrArg (fun p => ElabM.runFrom p sc st)
    ((elabRec_trySelfBody C g args ρ).trans (trySelfBody_eq C g args ρ))

/-- Tuple dispatch's public equation lifted through `runFrom`. -/
example (ts : List (Option RawExpr)) (h ty : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) :
    (fnTupleDispatch C ts h ty args).runFrom sc st =
      (fnTupleDispatchWith C (panicProducerRec C ()) ts h ty args).runFrom sc st :=
  congrArg (fun p => ElabM.runFrom p sc st) (fnTupleDispatch_eq C ts h ty args)

/-- Receive execution's public equation lifted through `runFrom`. -/
example {Γ : NCtx} (v : RawExpr) (sc : ElabScope) (st : ECtx × Nat) :
    (receiveSelfBody C (Γ := Γ) v).runFrom sc st =
      (receiveSelfBodyWith C (panicProducerRec C ()) (Γ := Γ) v).runFrom sc st :=
  congrArg (fun p => ElabM.runFrom p sc st) (receiveSelfBody_eq C (Γ := Γ) v)

-- Standard-only dependencies inherited from dispatchCaptures.
/-- info: 'Solidity.fnDispatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fnDispatch

/-- info: 'Solidity.fnMemoryDispatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fnMemoryDispatch

/-- info: 'Solidity.fnTupleDispatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fnTupleDispatch

/-- info: 'Solidity.elabRec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms elabRec

end Elab

end Solidity
