import Solidity.Syntax.Elab.CallFrameIntegrationV2
/-! Executable checks of traced call integration. These exercise Lean's model,
not an external EVM or the public partial elaborator. -/
namespace Solidity.Examples.ElabTotal.CallFrameIntegrationV2
open Solidity ElabCallTrace Semantics
local instance : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"
private def declaration : FunDecl :=
  { params := [], body := [.decl (.named "uint") "temp" none, .call (.name "f") []] }
private def contract : Contract := { vars := [], funs := [("padding", { params := [], body := [] }), ("f", declaration)] }
private def selected : FunDecl := { declaration with payable := true }
private def scope : ElabScope := { funs := [("f", selected)] }
private def memo : CallMemo := { starts := [("caller", 3)] }
private def callbacks : ElabRec contract :=
  { (default : ElabRec contract) with
    elabStmtsP := fun _ => fun sc st m =>
      if sc.top || sc.recs.isEmpty || !m.starts.isEmpty then .error "wrong frame setup"
      else .ok (([], (st.1, st.2 + 2)), { starts := [("frame", 9)], bodies := m.bodies }) }
/- A fresh recursive call retains the actual declaration, lowering boundaries,
checked frame state and frame-local memo; only its fresh counter escapes. -/
#guard match elabCallRetWithTraceV2 contract callbacks "f" [] none 256 false false false false scope ([], 7) memo with
  | .ok (((_, some e), st), m) =>
      e.alias == "f" && reprStr e.declaration == reprStr selected &&
      e.callerIndex == 0 && e.contractIndex == 1 &&
      decide (e.beforeLower.1 = ([], 7)) && e.beforeLower.2.starts == memo.starts &&
      e.beforeLower.2.bodies.isEmpty &&
      e.afterLower.1.2 == e.frameInput.afterLowerCounter &&
      e.afterLower.1.2 > e.beforeLower.1.2 && e.frameInput.start == 7 &&
      e.frameOutput.afterLocals.2 == st.2 &&
      e.frameOutput.afterMemo.starts == [("frame", 9)] &&
      m.starts == memo.starts && decide (st.1 = [])
  | _ => false
private def replacingCallbacks : ElabRec contract :=
  { callbacks with
    elabStmtsP := fun _ => fun sc st m =>
      if sc.top || sc.recs.isEmpty || !m.starts.isEmpty then .error "wrong frame setup"
      else .ok (([], ([("frameLocal", .val .uint)], st.2 + 2)),
        { starts := [("frame", 9)], bodies := m.bodies }) }
/- A callback may replace its local context; only its fresh counter escapes.
The caller context is nonempty and differs from the observed frame output. -/
#guard
  let caller : ECtx := [("callerLocal", .val .bool)]
  match elabCallRetWithTraceV2 contract replacingCallbacks "f" [] none
      256 false false false false scope (caller, 7) memo with
  | .ok (((_, some e), st), m) =>
      decide (e.beforeLower.1.1 = caller) &&
      decide (e.frameOutput.afterLocals.1 = [("frameLocal", .val .uint)]) &&
      decide (st.1 = caller) && st.2 == e.afterLower.1.2 + 2 &&
      e.frameOutput.afterMemo.starts == [("frame", 9)] &&
      m.starts == memo.starts && m.bodies.isEmpty
  | _ => false

private def reused : RecFrame :=
  { name := "f", params := [], rets := [], depth := 4,
    below := ⟨contract, [], fun _ => Prog.recBase⟩ }
/- A reused frame performs no callback or lowering and produces no new event. -/
#guard match elabCallRetCoreTraceV2 contract
    { callbacks with elabStmtsP := fun _ => throw "must not run" }
    "f" [] none 256 false false false false { scope with recs := [reused] } ([], 7) memo with
  | .ok (((_, none), st), m) => decide (st = ([], 7)) && m.starts == memo.starts
  | _ => false
/- Failure of the one eagerly checked frame propagates unchanged. -/
#guard match elabCallRetWithTraceV2 contract
    { callbacks with elabStmtsP := fun _ => throw "checked frame failure" }
    "f" [] none 256 false false false false scope ([], 7) memo with
  | .error e => e == "checked frame failure"
  | _ => false

/- Declaration and argument validation still precede frame construction. -/
#guard match elabCallRetCoreTraceV2 contract
    { callbacks with elabStmtsP := fun _ => throw "must not run before refusal" }
    "missing" [] none 256 false false false false scope ([], 7) memo with
  | .error e => e == "missing is not a function declared before this one"
  | _ => false

#guard match elabCallRetCoreTraceV2 contract
    { callbacks with elabStmtsP := fun _ => throw "must not run before refusal" }
    "f" [.num 1] none 256 false false false false scope ([], 7) memo with
  | .error e => e == "f takes 0 arguments, not 1"
  | _ => false

/- A reused frame with the wrong intrinsic context is rejected before the callback. -/
#guard match elabCallRetCoreTraceV2 contract
    { callbacks with elabStmtsP := fun _ => throw "must not run before refusal" }
    "f" [] none
    256 false false false false
    { scope with recs := [{ reused with below := ⟨contract, [.val .bool], fun _ => Prog.recBase⟩ }] }
    ([], 7) memo with
  | .error e => e == "internal: f's recursive frame has another context"
  | _ => false

private def scalarDecl : FunDecl :=
  { params := [("x", .prim .uint)], rets := [("y", .prim .uint)],
    body := [.call (.name "f") [.name "x"]] }
private def scalar : Contract := { vars := [], funs := [("f", scalarDecl)] }
private def scalarCallbacks : ElabRec scalar := { (default : ElabRec scalar) with elabStmtsP := fun _ => pure [] }

/- Scalar parameter and return slots are captured in order in the fresh frame. -/
#guard match elabCallRetCoreTraceV2 scalar scalarCallbacks "f" [.num 2] none
    256 false false false false { funs := scalar.funs } ([], 7) memo with
  | .ok (((_, some e), _), _) =>
      e.parameterNames == [Var.fresh "se" 7] && e.returnNames == [Var.fresh "se" 8] &&
      e.frameContext == [.val .uint, .val .uint]
  | _ => false

/- The corresponding reused scalar frame consumes neither fresh slot. -/
#guard match elabCallRetCoreTraceV2 scalar scalarCallbacks "f" [.num 2] none
    256 false false false false
    { funs := scalar.funs, recs := [
      { name := "f", params := [.ofName "arg"], rets := [.ofName "ret"], depth := 4,
        below := ⟨scalar, [.val .uint, .val .uint], fun _ => Prog.recBase⟩ }] }
    ([], 7) memo with
  | .ok (((_, none), st), _) => st.2 == 7
  | _ => false

/- Whole-core erasure is also callback-parametric, including refusals and
both mutable state layers, rather than only successful event projections. -/
example (C : Contract) (rc : ElabRec C) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (targets ctor fresh self : Bool) :
    Prod.fst <$> elabCallRetCoreTraceV2 C rc f args res w targets ctor fresh self =
      elabCallRetCore C rc f args res w targets ctor fresh self :=
  elabCallRetCoreTraceV2_erase C rc f args res w targets ctor fresh self

/- The exported erasure applies without any callback or state precondition. -/
example (rc : ElabRec contract) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (targets ctor fresh self : Bool) :
    Prod.fst <$> elabCallRetWithTraceV2 contract rc f args res w targets ctor fresh self =
      elabCallRetWith contract rc f args res w targets ctor fresh self :=
  elabCallRetWithTraceV2_erase contract rc f args res w targets ctor fresh self

/-- A nonrecursive shared callee, with no parameter or return allocation. -/
private def sharedContract : Contract :=
  { vars := [], funs := [("plain", { params := [], body := [] })] }
private def sharedCallbacks : ElabRec sharedContract :=
  { (default : ElabRec sharedContract) with
    elabStmtsP := fun _ => fun sc st m =>
      if sc.top || st.2 != 7 then .error "wrong shared entry"
      else .ok (([], (st.1, st.2 + 2)), m) }

/- First entry records the start; repeated entry reuses it but restores the
later caller counter on exit. Neither call manufactures a recursive event.
This checks the observable memo protocol, not compiled cache hit identity. -/
#guard
  let sc : ElabScope := { funs := sharedContract.funs }
  let key := calleeKey "plain" false sc
  match elabCallRetWithTraceV2 sharedContract sharedCallbacks "plain" [] none
      256 false false false false sc ([], 7) memo with
  | .ok (((_, none), st), m) =>
      st.2 == 9 && m.starts == (key, 7) :: memo.starts &&
      (match elabCallRetWithTraceV2 sharedContract sharedCallbacks "plain" [] none
          256 false false false false sc ([], 20) m with
       | .ok (((_, none), final), finalMemo) =>
           decide (final = ([], 20)) && finalMemo.starts == m.starts
       | _ => false)
  | _ => false

/- Re-entry must retain fresh indices allocated by the body even when its
final counter exceeds the returning caller's counter. This complements the
higher-caller case above and exercises the other arm of memo leave's maximum. -/
#guard
  let sc : ElabScope := { funs := sharedContract.funs }
  match elabCallRetWithTraceV2 sharedContract sharedCallbacks "plain" [] none
      256 false false false false sc ([], 7) memo with
  | .ok (((_, none), _), m) =>
      (match elabCallRetWithTraceV2 sharedContract sharedCallbacks "plain" [] none
          256 false false false false sc ([], 8) m with
       | .ok (((_, none), final), finalMemo) =>
           decide (final = ([], 9)) && finalMemo.starts == m.starts
       | _ => false)
  | _ => false

/- An occurrence consumer starts with an original wrapper execution, obtains an
actual trace witness, decomposes its memo protocol, and transfers the resulting
core execution back through erasure. No event header is supplied as a premise. -/
example (rc : ElabRec contract) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (targets ctor fresh self : Bool)
    (sc : ElabScope) (st finalSt : ECtx × Nat) (memo finalMemo : CallMemo)
    (out : CallResult contract)
    (h : elabCallRetWith contract rc f args res w targets ctor fresh self sc st memo =
      .ok ((out, finalSt), finalMemo)) :
    ∃ (entry : Option Nat × Nat) (inside : ECtx × Nat) (entered : CallMemo)
        (coreSt : ECtx × Nat) (coreMemo : CallMemo),
      CallMemo.enter
        (!ctor && !targets && sc.recs.all (·.name != f) && !isRecursiveC contract f &&
          ((sc.funs.find? (·.1 == f)).map (·.2.endsWithCall)).getD false)
        f (self || sc.selfFrame) sc st memo = .ok ((entry, inside), entered) ∧
      elabCallRetCore contract rc f args res w targets ctor fresh self sc inside entered =
        .ok ((out, coreSt), coreMemo) ∧
      CallMemo.leave entry sc coreSt coreMemo = .ok (((), finalSt), finalMemo) := by
  obtain ⟨event, traced⟩ :=
    (elabCallRetWith_eq_ok_iff_traceV2 contract rc f args res w targets ctor fresh self
      sc st finalSt memo finalMemo out).mp h
  obtain ⟨entry, inside, entered, coreSt, coreMemo, enter, core, leave⟩ :=
    (elabCallRetWithTraceV2_eq_ok_iff contract rc f args res w targets ctor fresh self
      sc st finalSt memo finalMemo (out, event)).mp traced
  exact ⟨entry, inside, entered, coreSt, coreMemo, enter,
    (elabCallRetCore_eq_ok_iff_traceV2 contract rc f args res w targets ctor fresh self
      sc inside coreSt entered coreMemo out).mpr ⟨event, core⟩, leave⟩
end Solidity.Examples.ElabTotal.CallFrameIntegrationV2
