import Solidity.Correctness.Elab.KnotStable.HoistCallArgumentsConditional

/-! Controls for the production argument-preparation route. The hooks model
elaborator callbacks, not execution of the emitted program or EVM bytecode. -/
namespace Solidity.Examples.ElabTotal.HoistCallArgumentsConditional
open Solidity Semantics ElabAgree

private def R : RefTy := .array (.prim .uint)
private def contract (late : Bool) : Contract :=
  { vars := [("input", .ref R)], evalOrder := { binaryLeftToRight := late } }
private def declaration (loc : ParamLoc) : FunDecl :=
  { params := [("a", .ref R), ("b", .prim .uint)],
    paramLocs := [("a", loc)], body := [] }
private def scope (d : FunDecl) : ElabScope := { funs := [("f", d)], unchecked := true }
private def arguments : List RawExpr := [.name "input", .call "touch" []]

private def hook (C : Contract) : DecodeKnot C := fun i => match i with
  | .hoist (.call "touch" []) => do
    let n := (← get).2
    modify fun (Γ, n) => (Γ, n + 10)
    modifyThe CallMemo fun m => {m with starts := ("touch", n) :: m.starts}
    pure ([], .num 7)
  | .hoist _ => throw "unexpected hoist request"
  | .stmt (.declMemory (.array (.named "uint")) "mv4" (some (.name "sp3"))) => do
    unless (← read).unchecked && (← get).2 == 15 do throw "wrong copy site"
    unless (← getThe CallMemo).starts == [("touch", 5)] do throw "wrong copy memo"
    modify fun (Γ, n) => (("mv4", .mem R) :: Γ, n + 7)
    modifyThe CallMemo fun m => {m with starts := ("copy", 15) :: m.starts}
    pure []
  | .stmt _ => throw "unexpected copy request"
  | .callRet _ _ _ _ _ _ _ _ => throw "unexpected call return"

private def prepare (late : Bool) :=
  (callBodyRec (contract late) (hook (contract late))).hoistCallArgs "f" arguments

-- Immediate preparation captures memory before the later argument callback.
#guard match prepare false (scope (declaration .memory)) ([], 3) {} with
  | .ok (((P, [.name "mv3", .num 7]), (Γ, 14)), memo) =>
    P.length == 1 && Γ == [("mv3", .mem R)] && memo.starts == [("touch", 4)]
  | _ => false

-- Deferred preparation retains the alias, runs the later argument, then
-- reaches the exact generated statement at its updated scope/state/memo.
#guard match prepare true (scope (declaration .memory)) ([], 3) {} with
  | .ok (((P, [.name "mv4", .num 7]), (Γ, 22)), memo) =>
    P.length == 1 && Γ == [("mv4", .mem R), ("sp3", .alias R)] &&
      memo.starts == [("copy", 15), ("touch", 5)]
  | _ => false

-- Calldata preparation shares the memory-copy route in both schedules.
#guard match prepare false (scope (declaration .calldata)) ([], 3) {} with
  | .ok (((P, [.name "mv3", .num 7]), (Γ, 14)), memo) =>
    P.length == 1 && Γ == [("mv3", .mem R)] && memo.starts == [("touch", 4)]
  | _ => false
#guard match prepare true (scope (declaration .calldata)) ([], 3) {} with
  | .ok (((P, [.name "mv4", .num 7]), (Γ, 22)), memo) =>
    P.length == 1 && Γ == [("mv4", .mem R), ("sp3", .alias R)] &&
      memo.starts == [("copy", 15), ("touch", 5)]
  | _ => false

-- Storage parameters retain aliases without any deferred statement callback.
#guard [false, true].all fun late =>
  match prepare late (scope (declaration .storage)) ([], 3) {} with
  | .ok (((P, [.name "sp3", .num 7]), (Γ, 14)), memo) =>
    P.length == 1 && Γ == [("sp3", .alias R)] && memo.starts == [("touch", 4)]
  | _ => false

private def callbackRank (i : ElabV2.Call) (_ : ElabScope) : Nat :=
  match i with | .hoist _ => 0 | _ => 1

-- Removing the deferred statement's decrease changes the whole result.
#guard match (callBodyRec (contract true)
    (ElabV2.cut callbackRank 1 (hook (contract true)))).hoistCallArgs "f" arguments
    (scope (declaration .memory)) ([], 3) {} with
  | .error "" => true
  | _ => false
-- The same cut permits the immediate route: no statement request is reached.
#guard match (callBodyRec (contract false)
    (ElabV2.cut callbackRank 1 (hook (contract false)))).hoistCallArgs "f" arguments
    (scope (declaration .memory)) ([], 3) {} with
  | .ok (((P, [.name "mv3", .num 7]), (Γ, 14)), memo) =>
    P.length == 1 && Γ == [("mv3", .mem R)] && memo.starts == [("touch", 4)]
  | _ => false

private def fail (C : Contract) : DecodeKnot C := fun _ => throw "callback reached"
private def C0 : Contract := { vars := [] }
private def fpCtx : ECtx := [("fp", .val .uint 256 [("#function(uint)", 0)])]

-- Function-value routes defer their entire argument list, even a failing call.
#guard match (callBodyRec C0 (fail C0)).hoistCallArgs "fp" [.call "touch" []]
    {funs := []} (fpCtx, 9) {} with
  | .ok ((([], [.call "touch" []]), (Γ, 9)), memo) => Γ == fpCtx && memo.starts.isEmpty
  | _ => false
#guard match (callBodyRec C0 (fail C0)).hoistCallArgs callValueName
    [.name "fp", .call "touch" []] {funs := []} (fpCtx, 9) {} with
  | .ok ((([], [.name "fp", .call "touch" []]), (Γ, 9)), memo) =>
    Γ == fpCtx && memo.starts.isEmpty
  | _ => false

private def ctor : Contract := { contract false with ctor := some (declaration .storage) }
-- Constructors select the contract declaration even without a scoped callee.
#guard match (callBodyRec ctor (hook ctor)).hoistCallArgs "constructor" arguments
    {funs := []} ([], 3) {} with
  | .ok (((P, [.name "sp3", .num 7]), (Γ, 14)), memo) =>
    P.length == 1 && Γ == [("sp3", .alias R)] && memo.starts == [("touch", 4)]
  | _ => false

private def errorOf {β : Type} (x : ElabM β) (sc : ElabScope) (Γ : ECtx := []) : Option String :=
  match x sc (Γ, 3) {} with | .error e => some e | .ok _ => none

-- The arity refusal precedes every argument callback.
#guard errorOf ((callBodyRec (contract false) (fail (contract false))).hoistCallArgs
    "f" [.call "touch" []]) (scope (declaration .memory)) == some "f takes 2 arguments, not 1"
-- Missing reference locations and locations on value parameters are preserved.
#guard errorOf (prepare false)
    (scope {declaration .memory with paramLocs := []}) ==
      some "f: reference parameter a needs a data location"
#guard errorOf (prepare false)
    (scope {declaration .storage with paramLocs := [("a", .storage), ("b", .memory)]}) ==
      some "f: data location on value parameter b"
-- The primitive fit refusal runs after the earlier reference capture.
#guard errorOf (prepare false)
    (scope {declaration .storage with widths := [("b", 2)]}) == some "7 does not fit uint2"
-- Shape refusal occurs before hoisting the first reference operand.
private def narrow : FunDecl := {declaration .storage with widths := [("a[]", 8)]}
#guard match errorOf ((callBodyRec (contract false) (fail (contract false))).hoistCallArgs
    "f" arguments) (scope narrow) with
  | some e => e != "callback reached" && e.startsWith "input has narrow positions"
  | none => false
-- An incompatible storage path and memory source retain their own refusals.
#guard errorOf ((callBodyRec (contract false) (fail (contract false))).hoistCallArgs
    "f" [.num 1, .num 2]) (scope (declaration .storage)) ==
      some "a value where a storage reference is expected"
#guard errorOf ((callBodyRec (contract false) (fail (contract false))).hoistCallArgs
    "f" [.num 1, .num 2]) (scope (declaration .memory)) ==
      some "a value where a memory reference is expected"

-- A stable fresh memory reference needs neither a capture nor a copy.
#guard [false, true].all fun late =>
  match (callBodyRec (contract late) (fail (contract late))).hoistCallArgs "f"
      [.name "mv1", .num 2] (scope (declaration .memory)) ([("mv1", .mem R)], 3) {} with
  | .ok ((([], [.name "mv1", .num 2]), (Γ, 3)), memo) =>
    Γ == [("mv1", .mem R)] && memo.starts.isEmpty
  | _ => false

-- Fresh aliases are stable unless the actual scope marks them mutable.
#guard match (callBodyRec (contract false) (fail (contract false))).hoistCallArgs "f"
    [.name "sp1", .num 2] (scope (declaration .storage)) ([("sp1", .alias R)], 3) {} with
  | .ok ((([], [.name "sp1", .num 2]), (Γ, 3)), memo) =>
    Γ == [("sp1", .alias R)] && memo.starts.isEmpty
  | _ => false
#guard match (callBodyRec (contract false) (fail (contract false))).hoistCallArgs "f"
    [.name "sp1", .num 2] {scope (declaration .storage) with mutableFreshNames := ["sp1"]}
    ([("sp1", .alias R)], 3) {} with
  | .ok (((P, [.name "sp3", .num 2]), (Γ, 4)), memo) =>
    P.length == 1 && Γ == [("sp3", .alias R), ("sp1", .alias R)] && memo.starts.isEmpty
  | _ => false

-- Both no-declaration and scalar-only routes use ordinary argument hoisting.
#guard [([] : List (String × FunDecl)), [("f", {params := [("x", .prim .uint)], body := []})]].all
    fun fs => match (callBodyRec C0 (hook C0)).hoistCallArgs "f" [.call "touch" []]
      {funs := fs} ([], 3) {} with
    | .ok ((([], [.num 7]), ([], 13)), memo) => memo.starts == [("touch", 3)]
    | _ => false

private def changedShape : DecodeKnot (contract false) := fun i => match i with
  | .hoist (.call "changed" []) => do
    modify fun (Γ, n) => (("narrow", .alias R [("[]", 8)]) :: Γ, n)
    pure ([], .name "narrow")
  | _ => throw "unexpected shape callback"
-- The second shape check sees the actual post-hoist expression and context.
#guard match errorOf ((callBodyRec (contract false) changedShape).hoistCallArgs "f"
    [.call "changed" [], .num 2]) (scope (declaration .storage)) with
  | some e => e.startsWith "narrow has narrow positions"
  | none => false

/-- A uniformly strict cut preserves complete results at every input store;
this consumes the constructed production trace rather than callback agreement. -/
theorem allSitesBelow_cut_run [FreshNames] (C : Contract) (k : DecodeKnot C) (f : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (callBodyRec C k).hoistCallArgs f args sc st memo =
      (callBodyRec C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 k)).hoistCallArgs f args sc st memo := by
  apply HoistArgumentTrace.callBodyHoistCallArgs_cut_run
  intro site reached
  exact Nat.zero_lt_succ 0

/-- info: 'Solidity.ElabAgree.HoistArgumentTrace.callBodyHoistCallArgs_cut_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HoistArgumentTrace.callBodyHoistCallArgs_cut_run

end Solidity.Examples.ElabTotal.HoistCallArgumentsConditional
