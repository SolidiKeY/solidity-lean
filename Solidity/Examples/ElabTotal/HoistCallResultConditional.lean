import Solidity.Correctness.Elab.KnotStable.HoistCallResultConditional

/-! Controls for the declared-call result helper: each return kind, lookup and return
refusals, the exact reached entry and what removing its decrease changes. They
make no claim about execution of the elaborated program. -/
namespace Solidity.Examples.ElabTotal.HoistCallResultConditional
open Solidity Semantics ElabAgree ElabAgree.HoistCallResult

local instance : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"

private def C : Contract := { vars := [] }
private def words : RefTy := .array (.prim .uint)
private def sc : ElabScope := { top := false, funs := [
  ("scalar", { params := [], rets := [("r", .prim .uint)], body := [], widths := [("r", 8)] }),
  ("alias", { params := [], rets := [("r", .ref words)], retStorage := true, body := [] }),
  ("copy", { params := [], rets := [("r", .ref words)], retMem := true, body := [] }),
  ("silent", { params := [], body := [] }),
  ("pair", { params := [], rets := [("a", .prim .uint), ("b", .prim .bool)], body := [] })] }

/-- Answers only the three entries the result part may reach; with observable outputs
and selected counter and memo changes. -/
private def marker : DecodeKnot C
  | .callRet "scalar" [.num 4] (some (x, .uint)) 8 false false true false => do
    unless x == .fresh "se" 5 do throw "wrong fresh result name"
    modify fun (Γ, n) => (Γ, n + 10)
    modifyThe CallMemo fun memo => { memo with starts := ("scalar", 1) :: memo.starts }
    pure ([], none, [])
  | .callRet "alias" [] none 256 false false false false => do
    let Γ ← nctx
    modifyThe CallMemo fun memo => { memo with starts := ("alias", 2) :: memo.starts }
    pure ([], some ⟨Γ, words, .fresh "ret" 0, true⟩, [])
  | .callRet "copy" [] none 256 false false false false => do
    let Γ ← nctx
    pure ([], some ⟨Γ, words, .fresh "ret" 0, false⟩, [])
  | .callRet .. => throw "unexpected call entry"
  | _ => throw "unexpected recursive entry"

/-- Only a `callRet` entry is below the cutoff `1`. -/
private def rank (i : ElabV2.Call) (_ : ElabScope) : Nat :=
  match i with
  | .callRet .. => 0
  | _ => 1

/-- Any knot, callee, arguments, scope and state: with the call entries below
the cutoff, the result part agrees, although no other entry is. -/
example (k : DecodeKnot C) (f : String) (P : SProg C) (args : List RawExpr)
    (scope : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (ordinary : (f == callValueName) = false) :
    declaredCallResult C k f P args scope st memo =
      declaredCallResult C (ElabV2.cut rank 1 k) f P args scope st memo :=
  declaredCallResult_cut_run C rank 1 k f P args scope st memo ordinary
    (fun _ _ _ _ _ _ => Nat.zero_lt_succ 0) (fun _ _ _ _ _ _ => Nat.zero_lt_succ 0)

/-- The refusals reach no callback: they agree under the empty cut. -/
example (f : String) (declared : f = "silent" ∨ f = "pair" ∨ f = "missing")
    (P : SProg C) (st : ECtx × Nat) (memo : CallMemo) :
    declaredCallResult C marker f P [] sc st memo =
      declaredCallResult C (ElabV2.cut rank 0 marker) f P [] sc st memo := by
  apply declaredCallResult_cut_run C rank 0 marker f P [] sc st memo
  · rcases declared with rfl | rfl | rfl <;> decide
  · rcases declared with rfl | rfl | rfl <;> intro g d r p found ret <;>
      simp [sc, List.find?] at found <;> (obtain ⟨-, rfl⟩ := found; cases ret)
  · rcases declared with rfl | rfl | rfl <;> intro g d r R found ret <;>
      simp [sc, List.find?] at found <;> (obtain ⟨-, rfl⟩ := found; cases ret)

/-- The composed arm, with argument preparation supplied as the named
hypotheses of the call-arguments helper. -/
example (k : DecodeKnot C) (f : String) (args : List RawExpr)
    (scope : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (ordinary : (f == callValueName) = false)
    (arguments_cut_run : (callBodyRec C k).hoistCallArgs f args scope st memo =
      (callBodyRec C (ElabV2.cut rank 1 k)).hoistCallArgs f args scope st memo) :
    declaredCall C k f args scope st memo =
      declaredCall C (ElabV2.cut rank 1 k) f args scope st memo :=
  declaredCall_cut_run C rank 1 k f args scope st memo ordinary arguments_cut_run
    (fun _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_lt_succ 0)
    (fun _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_lt_succ 0)

/- Primitive return: the fresh name, the declared width, the counter and memo
left by the callback, and the `declLocal` prefix after the prepared program. -/
#guard match declaredCallResult C (ElabV2.cut rank 1 marker) "scalar"
    [.of [] (.declLocal .bool (.fresh "ie" 0) none)] [.num 4] sc ([], 5)
    { starts := [("seed", 0)] } with
  | .ok ((([⟨_, _, .declLocal .bool _ none⟩, ⟨_, _, .declLocal .uint (.fresh "se" 5) none⟩],
      .name x), (Γ, counter)), memo) =>
    x == "se5" && counter == 16 &&
      Γ.map (·.1) == ["se5"] && memo.starts == [("scalar", 1), ("seed", 0)]
  | _ => false

/- Storage-reference return: a fresh `sp` alias bound by `declStorage`. -/
#guard match declaredCallResult C (ElabV2.cut rank 1 marker) "alias" [] [] sc ([], 5) {} with
  | .ok ((([⟨_, _, .declStorage ..⟩], .name x), (Γ, counter)), memo) =>
    x == "sp5" && counter == 6 &&
      Γ.map (·.1) == ["sp5"] && memo.starts == [("alias", 2)]
  | _ => false

/- Memory-reference return: a fresh `mv` reference bound by `declMem`. -/
#guard match declaredCallResult C (ElabV2.cut rank 1 marker) "copy" [] [] sc ([], 5) {} with
  | .ok ((([⟨_, _, .declMem ..⟩], .name x), (Γ, counter)), memo) =>
    x == "mv5" && counter == 6 && Γ.map (·.1) == ["mv5"] && memo.starts == []
  | _ => false

/- The refusals, exactly, under the empty cut. -/
#guard match declaredCallResult C (ElabV2.cut rank 0 marker) "missing" [] [] sc ([], 5) {} with
  | .error msg => msg == "missing is not a function declared before this one"
  | .ok _ => false
#guard match declaredCallResult C (ElabV2.cut rank 0 marker) "silent" [] [] sc ([], 5) {} with
  | .error msg => msg == "silent returns no value"
  | .ok _ => false
#guard match declaredCallResult C (ElabV2.cut rank 0 marker) "pair" [] [] sc ([], 5) {} with
  | .error msg => msg == "pair returns 2 values, which a tuple assignment takes"
  | .ok _ => false

/- Removing the reached decrease changes the result: the hypothesis is used. -/
#guard match declaredCallResult C (ElabV2.cut rank 0 marker) "scalar" [] [.num 4] sc ([], 5) {} with
  | .error msg => msg == ""
  | .ok _ => false

/- Production-entry controls compare selected outputs with the extracted arm.
The conditional theorems above compare complete results; these executable
checks pin dispatch and observable outputs for the concrete callees. -/
#guard match knotF C marker (.hoist (.call "scalar" [.num 4])) sc ([], 5) {},
    declaredCall C marker "scalar" [.num 4] sc ([], 5) {} with
  | .ok (((p, .name x), (Γ, counter)), memo), .ok (((q, .name y), (Δ, counter')), memo') =>
    x == y && x == "se5" && p.length == q.length && counter == counter' && counter == 16 &&
      Γ.map (·.1) == Δ.map (·.1) && memo.starts == memo'.starts
  | _, _ => false
#guard match knotF C marker (.hoist (.call "missing" [])) sc ([], 5) {},
    declaredCall C marker "missing" [] sc ([], 5) {} with
  | .error msg, .error msg' => msg == msg' && msg == "missing is not a function declared before this one"
  | _, _ => false

/- The same for the storage, memory and refusing callees. -/
#guard match knotF C marker (.hoist (.call "alias" [])) sc ([], 5) {},
    declaredCall C marker "alias" [] sc ([], 5) {} with
  | .ok ((([⟨_, _, .declStorage ..⟩], .name x), (Γ, 6)), memo),
      .ok ((([⟨_, _, .declStorage ..⟩], .name y), (Δ, 6)), memo') =>
    x == y && x == "sp5" && Γ.map (·.1) == Δ.map (·.1) && memo.starts == memo'.starts
  | _, _ => false
#guard match knotF C marker (.hoist (.call "copy" [])) sc ([], 5) {},
    declaredCall C marker "copy" [] sc ([], 5) {} with
  | .ok ((([⟨_, _, .declMem ..⟩], .name x), (Γ, 6)), _),
      .ok ((([⟨_, _, .declMem ..⟩], .name y), (Δ, 6)), _) =>
    x == y && x == "mv5" && Γ.map (·.1) == Δ.map (·.1)
  | _, _ => false
#guard ["silent", "pair"].all fun f =>
  match knotF C marker (.hoist (.call f [])) sc ([], 5) {}, declaredCall C marker f [] sc ([], 5) {} with
  | .error msg, .error msg' => msg == msg'
  | _, _ => false

/-- The arm's trace composes a supplied argument trace: with every recorded
site below the cutoff, the complete arm agrees. -/
example (k : DecodeKnot C) (f : String) (args : List RawExpr)
    (scope : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (ordinary : (f == callValueName) = false)
    (arguments_trace : ∃ sites, DecodeTrace C k
      (fun K => (callBodyRec C K).hoistCallArgs f args) scope st memo sites) :
    declaredCall C k f args scope st memo =
      declaredCall C (ElabV2.cut (fun _ _ => 0) 1 k) f args scope st memo := by
  obtain ⟨sites, traced⟩ := declaredCall_trace C k f args scope st memo ordinary arguments_trace
  exact traced.cut_run (fun _ _ => 0) 1 (fun _ _ => Nat.zero_lt_succ 0)

end Solidity.Examples.ElabTotal.HoistCallResultConditional
