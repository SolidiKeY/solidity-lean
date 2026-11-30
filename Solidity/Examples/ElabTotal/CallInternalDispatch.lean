import Solidity.Correctness.Elab.CallInternalDispatch

/-! # Internal scalar-dispatch checks
Executable fallback, refusal, candidate-order and callback-effect checks,
plus kernel proofs of captures and callback agreement. The executable checks
exercise compiled elaboration; none claims external EVM validation. -/
namespace Solidity.Examples.ElabTotal.CallInternalDispatch

open Solidity ElabAgree Semantics

private def empty : Contract := { vars := [] }
private def unitFun : FunDecl := { params := [], body := [] }
private def one : Contract := { vars := [], funs := [("g", unitFun)] }

private def callbacks (C : Contract) (stmt : RawStmt → ElabM (SProg C)) :
    PanicProducerRec C :=
  panicProducerWithCallbacks C stmt (fun _ _ _ _ _ _ _ _ => throw "unused callRet")

private def fallbackStmt (data : Bool) : {Γ Δ : Ctx} → Stmt empty Γ Δ → Bool
  | _, _, .revert => !data
  | _, _, .revertData [.bytes bs] => data && bs == encodePanic 0x51
  | _, _, _ => false

/-- Execute all fallback modes, inspecting the exact Panic bytes and state. -/
private def fallback (self keep : Bool) : Bool :=
  match fnDispatchWith empty (callbacks empty (fun _ => throw "unused statement"))
      "h" "function()" [] none 256 false
      { funs := [], selfFrame := self, retainFailureData := keep }
      ([], 7) { starts := [("seed", 2)] } with
  | .ok (([p], st), m) =>
      decide (st = ([], 7)) && m.starts == [("seed", 2)] && m.bodies.isEmpty &&
      p.Γ.isEmpty && fallbackStmt (self || keep) p.s
  | _ => false

#guard fallback false false
#guard fallback true false
#guard fallback false true
#guard fallback true true

private def ordered : Contract := {
  vars := []
  funs := [("first", unitFun),
    ("different", { params := [("b", .prim .bool)], body := [] }),
    ("last", unitFun)] }

/- Scope order does not reorder source tags, and a different signature is
filtered without renumbering the later eligible candidate. -/
#guard match internalDispatchCandidates ordered { funs := ordered.funs.reverse }
    "h" "function()" { funs := [] } ([], 7) {} with
  | .ok ((cs, st), m) => cs == [("first", 1), ("last", 3)] &&
      decide (st = ([], 7)) && m.starts.isEmpty && m.bodies.isEmpty
  | _ => false

private def taken : Contract := { one with inits := [("x", .name "g")] }

/- A taken but unavailable candidate is refused before callbacks or capture
allocation, even if the statement callback would otherwise succeed. -/
#guard match fnDispatchWith taken (callbacks taken (fun _ => pure []))
    "h" "function()" [] none 256 false { funs := [] } ([], 7) {} with
  | .error e => e == "h(…) may call g, which is not declared before this function: declare the functions of type function() first"
  | _ => false

/- `h(1)` is refused for the zero-argument type before any callback. -/
#guard match fnDispatchWith one (callbacks one (fun _ => throw "callback"))
    "h" "function()" [.num 1] none 256 false { funs := [] } ([], 7) {} with
  | .error e => e == "h takes 0 arguments, not 1"
  | _ => false

private def probe : RawStmt → ElabM (SProg one)
  | .call (.name "g") [] => fun sc (Γ, k) m =>
      if sc.top then .error "candidate was top-level"
      else .ok (([], (("scratch", .val .bool) :: Γ, k + 3)),
        { m with starts := ("probe", k) :: m.starts })
  | _ => throw "wrong candidate call"

private def initial : ECtx × Nat := ([("h", .val .uint)], 7)

/- The singleton callback sees `top := false`; branch and dispatch restore
locals, retain the advanced counter, and preserve the callback's memo write. -/
#guard match fnDispatchWith one (callbacks one probe) "h" "function()" [] none 256 false
    { funs := one.funs, top := true } initial { starts := [("seed", 2)] } with
  | .ok ((_, st), m) => decide (st = (initial.1, 10)) &&
      m.starts == [("probe", 7), ("seed", 2)] && m.bodies.isEmpty
  | _ => false

private def resultProbe : RawStmt → ElabM (SProg one)
  | .assign (.name "r") (.call "g" []) => fun sc st m =>
      match sc.top, st.1 with
      | false, ("r", .val .uint 32 []) :: _ =>
          .ok (([], (st.1, st.2 + 2)), m)
      | _, _ => .error "result declaration missing or wrong scope"
  | _ => throw "wrong result call"

/- `resNew` declares the result at the requested width before the singleton
assignment callback, then removes that declaration while retaining freshness. -/
#guard match fnDispatchWith one (callbacks one resultProbe) "h" "function()" []
    (some (.ofName "r", .uint)) 32 true
    { funs := one.funs, top := true } initial { starts := [("seed", 2)] } with
  | .ok ((_, st), m) => decide (st = (initial.1, 9)) &&
      m.starts == [("seed", 2)] && m.bodies.isEmpty
  | _ => false

/-- Source-order capture allocates the callee first, then each argument once
in its formal type, without changing the existing context or memo. -/
example (st : ECtx × Nat) (m : CallMemo) :
    dispatchCaptures { empty with evalOrder := .viaIR } (.name "h")
      "function(uint,bool)" ["uint", "bool"] [.num 2, .bool true]
      { funs := [] } st m =
      .ok ((([.decl (.named "function(uint,bool)") (toString (Var.fresh "se" st.2)) (some (.name "h")),
        .decl (.named "uint") (toString (Var.fresh "se" (st.2 + 1))) (some (.num 2)),
        .decl (.named "bool") (toString (Var.fresh "se" (st.2 + 2))) (some (.bool true))],
        .name (toString (Var.fresh "se" st.2)),
        [.name (toString (Var.fresh "se" (st.2 + 1))), .name (toString (Var.fresh "se" (st.2 + 2)))]),
        (st.1, st.2 + 3)), m) := by
  rfl

/-- The internal branch permits distinct call-return callbacks, even for
arbitrary effectful statement callbacks; this is full-result kernel agreement. -/
example (C : Contract) (stmt : RawStmt → ElabM (SProg C))
    (sc : ElabScope) (h ty : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (new : Bool) (ps rs : List String)
    (parts : fnParts? ty = some (ps, rs, false)) :
    Agree sc
      (fnDispatchWith C (panicProducerWithCallbacks C stmt
        (fun _ _ _ _ _ _ _ _ => throw "left callRet")) h ty args res w new)
      (fnDispatchWith C (panicProducerWithCallbacks C stmt
        (fun _ _ _ _ _ _ _ _ => throw "right callRet")) h ty args res w new) := by
  apply fnDispatchWith_internal_agree C stmt stmt _ _ sc h ty args res w new ps rs parts
  · intros; exact agree_refl _ _
  · intros; exact agree_refl _ _

/-- info: 'Solidity.ElabAgree.fnDispatchWith_internal_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.ElabAgree.fnDispatchWith_internal_agree

end Solidity.Examples.ElabTotal.CallInternalDispatch
