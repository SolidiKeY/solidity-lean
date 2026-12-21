import Solidity.Correctness.Lowering.Total.Production
import Solidity.Goals.ElabTotal
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings

/-! Executable controls of the production `hoistWith` arm with instrumented
recursive callbacks. These check dispatch and refusal routing, not whole-run
induction for the partial knot. `#guard` execution is separate from the kernel
proofs in the correctness module and the consumer examples below. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistCallValue

open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

private def C (ty : String) : Contract :=
  { vars := [], widths := [("f#" ++ ty, 0)] }

private def callbacks (C : Contract) : ElabRec C :=
  { (default : ElabRec C) with
    hoist := fun e =>
      if (match e with | .call "f" [.num 7] => true | _ => false) then throw "named: exact" else throw "named: wrong"
    elabCall := fun f args res w new => do
      let st ← get
      if f == callValueName && (match args with | [.name "f", .num 7] => true | _ => false) &&
          res == some (.fresh "se" 4, .uint) && w == 8 && new && st.2 == 5 then
        throw "scalar: exact"
      else throw "scalar: wrong"
    fnMemoryDispatch := fun h ty args =>
      if (match h with | .name "f" => true | _ => false) && ty == "function(uint)returns(bytesmemory)" && (match args with | [.num 7] => true | _ => false) then
        throw "memory: exact"
      else throw "memory: wrong" }

private def observed (ty : String) (args : List RawExpr) (funs : List (Name × FunDecl) := []) : String :=
  match run (hoistWith (C ty) (callbacks (C ty)) (.call callValueName args))
      { funs := funs } ([], 4) {} with
  | .error msg => msg
  | .ok _ => "unexpected success"

#guard observed "function(uint)returns(uint8)" [.name "f", .num 7] == "scalar: exact"
#guard observed "function(uint)returns(bytesmemory)" [.name "f", .num 7] == "memory: exact"
#guard observed "" [.name "f", .num 7] [("f", { params := [], body := [] })] == "named: exact"
#guard observed "" [] == "internal: a call through a value with no callee"
#guard observed "" [.name "f"] == "f(…): the callee is not a function value"
#guard observed "function(" [.name "f"] == "f(…) returns one value where a value stands"
#guard observed "function()" [.name "f"] == "f(…) returns one value where a value stands"
#guard observed "function()returns(uint,uint)" [.name "f"] ==
  "f(…) returns one value where a value stands"
#guard observed "function()returns(Unsupported)" [.name "f"] ==
  "f(…) returns a Unsupported, not a value type"

private def probeC : Contract := { vars := [] }
private def probeCtx : ECtx :=
  [("receiver", .mem (.struct "Box{push:function()returns(uint8)}")),
   ("mem", .mem (.array (.prim .uint))),
   ("memRef", .mem (.array (.ref (.array (.prim .uint))))),
   ("array", .alias (.array (.prim .uint))),
   ("struct", .alias (.struct "Other{v:uint}")),
   ("fixed", .alias (.fixed (.prim .uint) 2)),
   ("mapping", .alias (.mapping .uint (.prim .uint))),
   ("refArray", .alias (.array (.ref (.array (.prim .uint)))))]

private def probeClass (e : RawExpr) : String :=
  match synth probeC probeCtx.toNCtx e with
  | .error _ => "error"
  | .ok (.val ..) => "val"
  | .ok (.mpath (.prim _) _) => "mprim"
  | .ok (.mpath (.ref _) _) => "mref"
  | .ok (.path (.prim _) _) => "sprim"
  | .ok (.path (.ref (.array (.prim _))) _) => "array"
  | .ok (.path (.ref (.array (.ref _))) _) => "owned"
  | .ok (.path (.ref (.struct _)) _) => "struct"
  | .ok (.path (.ref (.fixed ..)) _) => "fixed"
  | .ok (.path (.ref (.mapping ..)) _) => "mapping"

/-- The receiver changes locals, counter and memo before a failed probe. The
continuation must use those changes but pass the original callee to dispatch. -/
private def probeObserved (replacement : RawExpr) : String := Id.run do
  let rc : ElabRec probeC := { (default : ElabRec probeC) with
    hoist := fun e => do
      unless (match e with | .name "receiver" => true | _ => false) do
        throw "wrong receiver"
      set (probeCtx, 11)
      modifyThe CallMemo fun _ => { starts := [("probe", 11)] }
      pure ([], replacement)
    elabStmtsP := fun _ => throw "storage-owned"
    elabCall := fun f args res w new => do
      let sc ← read
      let st ← get
      let mm ← getThe CallMemo
      unless f == callValueName &&
          (match args with | [.field (.name "receiver") "push"] => true | _ => false) &&
          res == some (.fresh "se" 11, .uint) && w == 8 && new &&
          st.2 == 12 && decide (st.1 = probeCtx) &&
          mm.starts == [("probe", 11)] && mm.bodies.isEmpty &&
          sc.unchecked && sc.selfFrame && !sc.top do throw "wrong continuation state"
      pure [] }
  match run (hoistWith probeC rc (.call callValueName [.field (.name "receiver") "push"]))
      { funs := [], top := false, unchecked := true, selfFrame := true } ([], 4) {} with
  | .error msg => return msg
  | .ok (((P, result), (Γ, k)), mm) =>
    let declaration := match P with
      | [step] => decide (step.Γ = probeCtx.toNCtx) &&
        (match step.Γ', step.s with | _, .declLocal .uint (.fresh "se" 11) none => true | _, _ => false)
      | _ => false
    return if declaration && (match result with | .name "se11" => true | _ => false) &&
      k == 12 && decide (Γ = ("se11", .val .uint 8) :: probeCtx) &&
      mm.starts == [("probe", 11)] && mm.bodies.isEmpty then "ok" else "wrong final state"

private def misses : List (RawExpr × String) :=
  [(.name "missing", "error"), (.num 0, "val"),
   (.index (.name "mem") (.num 0), "mprim"), (.name "memRef", "mref"),
   (.index (.name "array") (.num 0), "sprim"), (.name "array", "array"),
   (.name "struct", "struct"), (.name "fixed", "fixed"), (.name "mapping", "mapping")]
#guard misses.all fun (e, kind) => probeClass e == kind && probeObserved e == "ok"
-- Boundary control only: the successful probe belongs to the storage-push lane.
#guard probeClass (.name "refArray") == "owned" && probeObserved (.name "refArray") == "storage-owned"

private def memoryState : Bool := Id.run do
  let c := C "function(uint)returns(bytesmemory)"
  let rc := { callbacks c with fnMemoryDispatch := fun _ _ _ => do
    set (([("kept", .val .bool)], 19) : ECtx × Nat)
    modifyThe CallMemo fun _ => { starts := [("memory", 19)] }
    pure ([], .name "memoryResult") }
  match run (hoistWith c rc (.call callValueName [.name "f", .num 7])) { funs := [] } ([], 4) {} with
  | .error _ => return false
  | .ok (((P, result), st), mm) =>
    return P.isEmpty && (match result with | .name "memoryResult" => true | _ => false) &&
      decide (st = ([("kept", .val .bool)], 19)) && mm.starts == [("memory", 19)] && mm.bodies.isEmpty
#guard memoryState

/-- Kernel controls also instantiate the exported floors with concrete callbacks;
the executable controls above independently observe their production routing. -/
private def floorCallbacks (c : Contract) : ElabRec c :=
  { (default : ElabRec c) with
    hoist := fun _ => pure ([], .num 0)
    elabCall := fun _ _ _ _ _ => pure []
    fnMemoryDispatch := fun h _ _ => pure ([], h) }

private theorem floorObligations [FreshNames] (c : Contract) (n : Nat)
    (h : RawExpr) (args : List RawExpr) : CallValueFloors c n (floorCallbacks c) h args :=
  { named := fun _ _ => above_pure _ _
    memory := fun _ _ _ _ _ _ _ _ => above_pure _ _
    scalar := fun _ _ _ _ _ _ _ _ _ _ _ _ => above_pure _ _ }

example [FreshNames] (n : Nat) (ty : String) :
    Above n (hoistWith (C ty) (floorCallbacks (C ty)) (.call callValueName [])) :=
  hoistWith_callValue_empty_above _ _ _ rfl rfl

example [FreshNames] (n : Nat) (ty : String) :
    Above n (hoistWith (C ty) (floorCallbacks (C ty))
      (.call callValueName [.name "f", .num 7])) :=
  hoistWith_callValue_noProbe_above _ _ _ _ _ (floorObligations _ _ _ _)
    (by intro b h; cases h) rfl rfl

example [FreshNames] (n k : Nat) (sc : ElabScope) (m : CallMemo)
    (hn : n ≤ k) :
    ∀ out st' m', run (hoistWith probeC (floorCallbacks probeC)
      (.call callValueName [.field (.name "receiver") "push"])) sc (probeCtx, k) m =
      .ok ((out, st'), m') → n ≤ st'.2 := by
  apply hoistWith_callValue_probeMiss_floor _ _ _ _ (above_pure _ _)
    (floorObligations _ _ _ _) rfl sc (probeCtx, k) m (by
      have hs : probeC.structFields callValueName = [] := rfl
      simp only [hs, List.isEmpty_nil, Bool.not_true, Bool.and_false]) hn
  intro P b' st1 m1 hr R p hs
  cases hr
  cases he : litAt probeC probeCtx.toNCtx .uint 0 <;>
    simp only [synth, he] at hs <;> cases hs

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistCallValue
