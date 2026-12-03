import Solidity.Correctness.Elab.KnotStable.HoistDecodeConditional

/-! Controls exercise actual decoder producers, with observable state and memo
changes. They make no claim about execution of the generated EVM program. -/
namespace Solidity.Examples.ElabTotal.HoistDecodeConditional
open Solidity Semantics ElabAgree

private def C0 : Contract := { vars := [] }
private def full : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C0) :=
  fun i => match i with
  | .hoist e => do
    match e with
    | .call f [.name "input", .name "bytes", .num 0, .num 1] =>
      if f != abiDecodeName then throw "wrong generated callee"
    | _ => throw "wrong generated request"
    modify fun (Γ, n) => (("kept", .val .uint) :: Γ, n + 7)
    modifyThe CallMemo fun m => {m with starts := ("decoded", 19) :: m.starts}
    pure ([], .name "result")
  | .stmt _ => throw "first statement failed"
  | .callRet _ _ _ _ _ _ _ _ => throw "unexpected call"
private def rank (i : ElabV2.Call) (_ : ElabScope) : Nat :=
  match i with
  | .hoist _ => 0
  | .stmt (.eval []) => 0
  | _ => 1
private def below := ElabV2.cut rank 1 full

/- `abi.decode(input,bytes)` retains callback context, numbering and memo. -/
#guard match hoistDecode C0 below "abi.decode" [.name "input", .name "bytes"] {funs := []} ([], 3) {} with
  | .ok ((([], .name "result"), ([("kept", .val .uint)], 10)), memo) =>
    memo.starts == [("decoded", 19)]
  | _ => false

/- Removing the sole reached decrease changes the public result. -/
#guard match hoistDecode C0 (ElabV2.cut rank 0 full) "abi.decode"
    [.name "input", .name "bytes"] {funs := []} ([], 3) {} with
  | .error "" => true
  | _ => false

/-- The public tuple refusal reaches no callback, even with an empty cut. -/
example (sc : ElabScope) :
    Agree sc (hoistDecode C0 full "abi.decode" [.name "input", .tuple []])
      (hoistDecode C0 (ElabV2.cut rank 0 full) "abi.decode" [.name "input", .tuple []]) := by
  apply hoistDecode_public_cut_agree
  intro h
  cases h

/-- A failing first generated statement does not require the second decrease. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    elabStmtsPWith C0 (fun s => full (.stmt s)) [.eval [], .revert] sc st memo =
      elabStmtsPWith C0 (fun s => below (.stmt s)) [.eval [], .revert] sc st memo := by
  apply decodeStmts_cut_run C0 rank 1 full
  intro s next nextMemo h
  rcases h with ⟨rfl, _, _⟩ | ⟨P, st', memo', he, _⟩
  · exact Nat.zero_lt_succ 0
  · cases he

private def shortBytes : ByteSrc := ByteSrc.mk "input" none (some (.num 0))
private def byteHook : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C0) :=
  fun i => match i with
  | .stmt (.require (.binop .ge (.num 0) (.num 32))) => do
    if (← get).2 != 9 then throw "wrong allocation state"
    throw "dynamic length requirement"
  | .stmt _ => throw "wrong generated statement"
  | .hoist _ => throw "unexpected byte hoist"
  | .callRet _ _ _ _ _ _ _ _ => throw "unexpected byte call"
private def byteRank (i : ElabV2.Call) (_ : ElabScope) : Nat :=
  match i with
  | .stmt (.require (.binop .ge (.num 0) (.num 32))) => 0
  | _ => 1

/- A zero-length dynamic view still emits the original requirement. Its
callback sees exactly four allocations and fails before all later statements. -/
#guard match abiDecodeBytesWith C0 (fun s => ElabV2.cut byteRank 1 byteHook (.stmt s))
    "bytes" shortBytes 0 1 {funs := []} ([], 5) {} with
  | .error "dynamic length requirement" => true
  | _ => false

/-- The dynamic-byte helper needs no decrease for its unreachable copy loop. -/
example :
    abiDecodeBytesWith C0 (fun s => byteHook (.stmt s)) "bytes" shortBytes 0 1 {funs := []} ([], 5) {} =
      abiDecodeBytesWith C0 (fun s => ElabV2.cut byteRank 1 byteHook (.stmt s))
        "bytes" shortBytes 0 1 {funs := []} ([], 5) {} := by
  apply decodeBytes_cut_run C0 byteRank 1 byteHook
  intro s next nextMemo h
  rcases h with ⟨rfl, _, _⟩ | ⟨P, st', memo', he, _⟩
  · exact Nat.zero_lt_succ 0
  · cases he

/-- Empty argument lists refuse at either dispatch name without any decrease. -/
example (f : String) (sc : ElabScope) :
    Agree sc (hoistDecode C0 full f [])
      (hoistDecode C0 (ElabV2.cut rank 0 full) f []) := by
  apply hoistDecode_refusal_cut_agree
  · intro _ b ty h
    cases h
  · intro _ b ty i n h
    cases h

private def memoryCtx : ECtx := [("input", .mem (.array (.prim .uint)))]

/-- An existing memory path bypasses allocation and all knot callbacks. -/
example (sc : ElabScope) (q : Nat) (memo : CallMemo) :
    abiMemBytesWith C0 (fun s => full (.stmt s)) (.name "input") sc (memoryCtx, q) memo =
      abiMemBytesWith C0 (fun s => ElabV2.cut rank 0 full (.stmt s))
        (.name "input") sc (memoryCtx, q) memo := by
  apply decodeMemBytes_cut_run
  intro impossible
  have found : synth C0 memoryCtx.toNCtx (.name "input") =
      .ok (.mpath (.ref (.array (.prim .uint))) (.var .here rfl)) := by
    rw [synth]
    rfl
  simp only [found] at impossible
  cases impossible

private def copyHook : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C0) :=
  fun i => match i with
  | .stmt (.declMemory (.named "bytes") x (some (.name "transformed"))) => do
    if x != toString (Var.fresh "mv" 5) then throw "wrong copy name"
    if (← get).2 != 6 then throw "wrong copy state"
    modify fun (Γ, n) => (("copy-marker", .val .bool) :: Γ, n + 10)
    modifyThe CallMemo fun m => {m with starts := ("copy", 31) :: m.starts}
    pure []
  | .stmt _ => throw "wrong transformed input"
  | .hoist _ => throw "unexpected memory hoist"
  | .callRet _ _ _ _ _ _ _ _ => throw "unexpected memory call"
private def copyRank (_ : ElabV2.Call) (_ : ElabScope) : Nat := 0

/- The copy callback receives the transformed expression, exact fresh name and
post-allocation counter; its context, counter and memo effects survive. -/
#guard match abiMemBytesWith C0 (fun s => ElabV2.cut copyRank 1 copyHook (.stmt s))
    (.name "transformed") {funs := []} ([], 5) {} with
  | .ok ((([], x), ([("copy-marker", .val .bool)], 16)), memo) =>
    x == toString (Var.fresh "mv" 5) && memo.starts == [("copy", 31)]
  | _ => false

/-- Memory lookup and copying retain complete results from arbitrary inputs. -/
example (e : RawExpr) (sc : ElabScope) (Γ : ECtx) (q : Nat) (memo : CallMemo) :
    abiMemBytesWith C0 (fun s => copyHook (.stmt s)) e sc (Γ, q) memo =
      abiMemBytesWith C0 (fun s => ElabV2.cut copyRank 1 copyHook (.stmt s)) e sc (Γ, q) memo := by
  apply decodeMemBytes_cut_run
  intro _
  exact Nat.zero_lt_succ 0

/-- The trace uses the changed reader at the callback, preserving state/memo. -/
example (k : DecodeKnot C0) (i : ElabV2.Call) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (μ : ElabV2.Call → ElabScope → Nat) (a : Nat)
    (callback_lt : μ i {sc with top := false} < a) :
    withReader (fun s => {s with top := false}) (k i) sc st memo =
      withReader (fun s => {s with top := false}) (ElabV2.cut μ a k i) sc st memo := by
  apply DecodeTrace.cut_run (.reader (fun s => {s with top := false})
    (.call i {sc with top := false} st memo)) μ a
  intro site reached
  have same := List.mem_singleton.mp reached
  subst site
  exact callback_lt

/-- Actual block trace existence is proved, including arbitrary callback failures. -/
example (k : DecodeKnot C0) (ss : List RawStmt) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) :
    elabStmtsPWith C0 (fun s => k (.stmt s)) ss sc st memo =
      elabStmtsPWith C0 (fun s => ElabV2.cut copyRank 1 k (.stmt s)) ss sc st memo := by
  apply decodeStmts_trace_cut_run C0 copyRank 1 k
  intro site _
  exact Nat.zero_lt_succ 0

/-- A trace stops at a failing callback; the cut excludes the later revert. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    elabStmtsPWith C0 (fun s => full (.stmt s)) [.eval [], .revert] sc st memo =
      elabStmtsPWith C0 (fun s => below (.stmt s)) [.eval [], .revert] sc st memo := by
  have traced : DecodeTrace C0 full
      (fun K => elabStmtsPWith C0 (fun s => K (.stmt s)) [.eval [], .revert])
      sc st memo [⟨.stmt (.eval []), sc, st, memo⟩] :=
    .bindError (.call (.stmt (.eval [])) sc st memo) rfl
  apply traced.cut_run rank 1
  intro site reached
  have same := List.mem_singleton.mp reached
  subst site
  exact Nat.zero_lt_succ 0

/-- Concrete knot callbacks admit traces through every argument capture. -/
example (k : DecodeKnot C0) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C0 k (fun K => hoistArgsWith C0 (fun e => K (.hoist e)) args) sc st memo sites :=
  decodeHoistArgs_trace C0 k (fun K e => K (.hoist e)) args sc st memo
    (fun e _ st memo => ⟨_, .call (.hoist e) sc st memo⟩)

/-- Eager arguments have concrete traces without any child equality premise. -/
example (k : DecodeKnot C0) (args : List RawExpr) (discard : Bool)
    (expected : List (Option PrimTy)) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C0 k
      (fun K => eagerArgsWith C0 (fun e => K (.hoist e)) args discard expected) sc st memo sites :=
  decodeEagerArgs_trace C0 k (fun K e => K (.hoist e)) args discard expected sc st memo
    (fun e _ st memo => ⟨_, .call (.hoist e) sc st memo⟩)

/-- An effectful compound-assignment target has an empty trace even with arbitrary knot fields. -/
example (k : DecodeKnot C0) (R : DecodeKnot C0 → ElabRec C0)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    DecodeTrace C0 k
      (fun K => hoistWith C0 (R K)
        (.opAssign .add (.assign (.name "x") (.num 0)) (.num 1))) sc st memo [] := by
  unfold hoistWith
  have hfold : (liftM (RawExpr.opAssign .add (.assign (.name "x") (.num 0))
      (.num 1)).foldConst : ElabM RawExpr) =
      pure (.opAssign .add (.assign (.name "x") (.num 0)) (.num 1)) := rfl
  rw [hfold]
  simp -zeta only [pure_bind]
  split
  · exact .bindError (.constant _ sc st memo) rfl
  · rename_i h
    exact False.elim (h (by simp [RawExpr.hasIncDec, RawExpr.any]))

/-- A direct arm traces its real child; typed suffix failure needs no further callback. -/
example (k : DecodeKnot C0) (R : DecodeKnot C0 → ElabRec C0)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C0 k
      (fun K => hoistWith C0 {R K with hoist := fun e => K (.hoist e)}
        (.field (.name "rows") "length")) sc st memo sites := by
  apply decodeHoistDirect_trace C0 k R (fun K e => K (.hoist e))
    _ (.field (.name "rows") "length") rfl trivial sc st memo
  intro e next nextMemo
  exact ⟨_, .call (.hoist e) sc next nextMemo⟩

/-- Both evaluation orders trace actual operands and intervening captures. -/
example (C : Contract) [FreshNames] (k : DecodeKnot C) (op : BinOp) (a b : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C k
      (fun K => hoistBinopWith C (fun e => K (.hoist e)) op a b) sc st memo sites :=
  decodeHoistBinop_trace C k (fun K e => K (.hoist e)) op a b sc st memo
    (fun st memo => ⟨_, .call (.hoist a) sc st memo⟩)
    (fun st memo => ⟨_, .call (.hoist b) sc st memo⟩)

/-- The assignment's generated block is traced after the captured RHS. -/
example (k : DecodeKnot C0) (R : DecodeKnot C0 → ElabRec C0) (l r : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C0 k
      (fun K => hoistWith C0 {R K with
        hoist := (fun e => K (.hoist e))
        elabStmtsP := elabStmtsPWith C0 (fun s => K (.stmt s))} (.assign l r)) sc st memo sites := by
  apply decodeHoistAssign_trace C0 k R _ _ _ l r rfl sc st memo
    ⟨_, .call (.hoist r) sc st memo⟩
  intro value next nextMemo
  exact decodeStmts_trace C0 k sc _ next nextMemo

/-- Compound writes use the same concrete block trace, only when the target permits it. -/
example (k : DecodeKnot C0) (R : DecodeKnot C0 → ElabRec C0) (op : BinOp) (l r : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C0 k
      (fun K => hoistWith C0 {R K with
        elabStmtsP := elabStmtsPWith C0 (fun s => K (.stmt s))} (.opAssign op l r)) sc st memo sites := by
  apply decodeHoistOpAssign_trace C0 k R _ _ l r op rfl sc st memo
  intro _
  exact decodeStmts_trace C0 k sc _ st memo

/-- Index checking traces the base and only the actually selected index path. -/
example (k : DecodeKnot C0) (R : DecodeKnot C0 → ElabRec C0) (base index : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C0 k
      (fun K => hoistWith C0 {R K with hoist := fun e => K (.hoist e)} (.index base index))
      sc st memo sites := by
  apply decodeHoistIndex_trace C0 k R _ _ base index rfl sc st memo
    ⟨_, .call (.hoist base) sc st memo⟩
  exact fun st memo => ⟨_, .call (.hoist index) sc st memo⟩

/-- A tuple refusal agrees with an empty cut without any callback decrease. -/
example (k : DecodeKnot C0) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (es : List RawExpr) :
    hoistWith C0 (callBodyRec C0 k) (.tuple es) sc st memo =
      hoistWith C0 (callBodyRec C0 (ElabV2.cut rank 0 k)) (.tuple es) sc st memo := by
  apply (decodeHoistTerminal_trace C0 k (callBodyRec C0) _ (.tuple es) rfl trivial sc st memo).cut_run
  intro site reached
  simp at reached

/-- A fractional constant fails before dispatch with no callback decrease. -/
example (k : DecodeKnot C0) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hoistWith C0 (callBodyRec C0 k) (.binop .div (.num 1) (.num 2)) sc st memo =
      hoistWith C0 (callBodyRec C0 (ElabV2.cut rank 0 k))
        (.binop .div (.num 1) (.num 2)) sc st memo := by
  apply (decodeHoistFoldError_trace C0 k (callBodyRec C0) _
    "a non-integral rational constant" rfl sc st memo).cut_run
  intro site reached
  simp at reached

/-- Modular tracing supplies concrete child traces for either contract schedule. -/
example (C : Contract) [FreshNames] (k : DecodeKnot C) (R : DecodeKnot C → ElabRec C)
    (op : ModOp) (a b m : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C k
      (fun K => hoistWith C {R K with
        hoist := fun e => K (.hoist e)
        hoistArgs := hoistArgsWith C (fun e => K (.hoist e))} (.modular op a b m)) sc st memo sites := by
  apply decodeHoistModular_trace C k R _ _ a b m op rfl sc st memo
  exact fun e st memo => ⟨_, .call (.hoist e) sc st memo⟩

/-- Named requests use the checked reordered call; non-named inputs use direct fallback. -/
example (k : DecodeKnot C0) (e : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C0 k
      (fun K => ElabHoist.namedClosure C0 (callBodyRec C0 K) (fun e => K (.hoist e)) e)
      sc st memo sites :=
  decodeNamedClosure_trace C0 k (callBodyRec C0) (fun K e => K (.hoist e)) e sc st memo
    (fun e => ⟨_, .call (.hoist e) sc st memo⟩)

/- A zero modulus refuses before the empty cut can return its callback error. -/
#guard match hoistWith C0 (callBodyRec C0 (ElabV2.cut rank 0 full))
    (.modular .addmod (.name "a") (.name "b") (.num 0)) {funs := []} ([], 7) {} with
  | .error "addmod: arithmetic modulo zero" => true
  | _ => false

/-- Every structural arm is covered with actual knot children and concrete block traces. -/
example (k : DecodeKnot C0) (e : RawExpr) (hs : ElabHoist.structural e = true)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C0 k
      (fun K => hoistWith C0 {callBodyRec C0 K with
        hoist := fun e => K (.hoist e)
        elabStmtsP := elabStmtsPWith C0 (fun s => K (.stmt s))
        hoistArgs := hoistArgsWith C0 (fun e => K (.hoist e))
        hoistBinop := hoistBinopWith C0 (fun e => K (.hoist e))} e) sc st memo sites := by
  apply decodeHoistStructuralStep_trace C0 k (callBodyRec C0) _ _ e hs sc st memo
  · exact fun e st memo => ⟨_, .call (.hoist e) sc st memo⟩
  · exact fun ss st memo => decodeStmts_trace C0 k sc ss st memo

private def typedProbe (_ : RawExpr) : ElabM (SProg C0 × RawExpr) := do
  modify fun (_, q) => ([("temporary", .val .bool)], q + 20)
  modifyThe CallMemo fun m => {m with starts := ("temporary", 99) :: m.starts}
  pure ([], .num 2)

/- Type probing restores context, fresh counter and memo before the generated block. -/
#guard match decodeTernaryTyped C0 typedProbe (fun _ => pure []) [] (.bool true)
    (.call "f" []) (.num 1) {funs := []} ([], 7) {starts := [("kept", 3)]} with
  | .ok ((([], .name x), ([], 8)), memo) =>
    x == toString (Var.fresh "se" 7) && memo.starts == [("kept", 3)]
  | _ => false

/-- Actual recursive structural closure needs no abstract child-trace premise. -/
example (k : DecodeKnot C0) (e : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (callBodyRec C0 k).hoist e sc st memo =
      (callBodyRec C0 (ElabV2.cut copyRank 1 k)).hoist e sc st memo := by
  apply decodeActualHoist_cut_run
  intro site _
  exact Nat.zero_lt_succ 0

/-- The complete public/internal theorem is usable with arbitrary initial state and memo. -/
example (C : Contract) [FreshNames] (k : DecodeKnot C) (f : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hoistDecode C k f args sc st memo =
      hoistDecode C (ElabV2.cut copyRank 1 k) f args sc st memo := by
  apply hoistDecode_cut_run
  intro site _
  exact Nat.zero_lt_succ 0

private def view (len : Nat) : RawExpr :=
  .call sliceViewName [.name "input", .num 0, .num len]

/- Internal dynamic bytes bypass source hoisting and retain four fresh allocations,
including the dynamic requirement rather than the static short-input revert. -/
#guard match hoistDecode C0 (ElabV2.cut byteRank 1 byteHook) abiDecodeName
    [view 0, .name "bytes", .num 0, .num 1] {funs := []} ([], 5) {} with
  | .error "dynamic length requirement" => true
  | _ => false

private def shortHook : DecodeKnot C0 := fun i => match i with
  | .stmt .revert => throw "short static input"
  | .stmt _ => throw "unreached static statement"
  | .hoist _ => throw "unreached source hoist"
  | .callRet _ _ _ _ _ _ _ _ => throw "unreached call"
private def shortRank (i : ElabV2.Call) (_ : ElabScope) : Nat :=
  match i with | .stmt .revert => 0 | _ => 1

/- A failing short-input revert callback excludes later word-read callbacks. -/
#guard match hoistDecode C0 (ElabV2.cut shortRank 1 shortHook) abiDecodeName
    [view 0, .name "uint", .num 0, .num 1] {funs := []} ([], 5) {} with
  | .error "short static input" => true
  | _ => false
#guard match hoistDecode C0 (ElabV2.cut shortRank 0 shortHook) abiDecodeName
    [view 0, .name "uint", .num 0, .num 1] {funs := []} ([], 5) {} with
  | .error "" => true
  | _ => false

private def recording (C : Contract) : DecodeKnot C := fun i => match i with
  | .stmt s => do
    let tag := match s with
      | .declMemory _ _ _ => "memory"
      | .whileLoop _ _ _ => "loop"
      | .decl _ _ _ => "decl"
      | .require _ => "require"
      | _ => "other"
    modify fun (Γ, q) => ((tag, .val .bool) :: Γ, q + 1)
    let q := (← get).2
    modifyThe CallMemo fun m => {m with starts := (tag, q) :: m.starts}
    pure []
  | .hoist _ => throw "unexpected source hoist"
  | .callRet _ _ _ _ _ _ _ _ => throw "unexpected call"

/- Scalar generation emits the length check, all 32 byte-assembly statements and final binding;
callback context/counter/memo changes survive in full, after both fresh names. -/
#guard match hoistDecode C0 (ElabV2.cut copyRank 1 (recording C0)) abiDecodeName
    [view 32, .name "uint", .num 0, .num 1] {funs := []} ([], 3) {starts := [("kept", 2)]} with
  | .ok ((([], .name x), (Γ, q)), memo) =>
    x == toString (Var.fresh "se" 4) && q == 39 && Γ.length == 34 &&
      memo.starts.length == 35 && memo.starts.head? == some ("decl", 39) &&
      memo.starts.getLast? == some ("kept", 2)
  | _ => false

private def enumC : Contract := {vars := [], enums := [("E", ["A", "B"])]}
/- Enum decoding retains its 31 padding checks, byte read, bound check and cast. -/
#guard match hoistDecode enumC (ElabV2.cut copyRank 1 (recording enumC)) abiDecodeName
    [view 32, .name "E", .num 0, .num 1] {funs := []} ([], 3) {} with
  | .ok ((([], .name x), (Γ, q)), memo) =>
    x == toString (Var.fresh "se" 4) && q == 40 && Γ.length == 35 &&
      memo.starts.length == 35 && memo.starts.head? == some ("decl", 40)
  | _ => false

/- Supported nested dynamic aggregates reach their generated memory and loop blocks. -/
#guard match hoistDecode C0 (ElabV2.cut copyRank 1 (recording C0)) abiDecodeName
    [view 256, .name "uint[][]", .num 0, .num 1] {funs := []} ([], 3) {} with
  | .ok ((([], .name _), (Γ, q)), memo) =>
    q > 3 && Γ.length == memo.starts.length &&
      memo.starts.any (fun x => x.1 == "memory") && memo.starts.any (fun x => x.1 == "loop")
  | _ => false

private def transformed : DecodeKnot C0 := fun i => match i with
  | .hoist (.call "fetch" []) => do
    modify fun (_, q) => (memoryCtx, q + 2)
    modifyThe CallMemo fun m => {m with starts := ("hoisted", 1) :: m.starts}
    pure ([], .name "input")
  | .stmt (.declMemory _ _ _) => throw "unexpected memory copy"
  | other => recording C0 other

/- The ordinary source is transformed before memory-path lookup in the updated context. -/
#guard match hoistDecode C0 (ElabV2.cut copyRank 1 transformed) abiDecodeName
    [.call "fetch" [], .name "uint", .num 0, .num 1] {funs := []} ([], 3) {} with
  | .ok ((([], .name x), (Γ, q)), memo) =>
    x == toString (Var.fresh "se" 6) && q == 41 && Γ.length == 35 &&
      memo.starts.getLast? == some ("hoisted", 1)
  | _ => false

/- Unsupported types refuse after the callback-free view, even with no decreases. -/
#guard match hoistDecode C0 (ElabV2.cut rank 0 full) abiDecodeName
    [view 32, .name "mapping", .num 0, .num 1] {funs := []} ([], 3) {} with
  | .error "abi.decode at mapping: a value type, a byte string, an array or a struct" => true
  | _ => false

/- A malformed view base is an ordinary expression: its reached hoist failure
wins over later decoder checks, whose decreases are deliberately unavailable. -/
#guard match hoistDecode C0 below abiDecodeName
    [.call sliceViewName [.num 7, .num 0, .num 32], .name "uint", .num 0, .num 1]
    {funs := []} ([], 3) {} with
  | .error "wrong generated request" => true
  | _ => false

/- Fixed aggregates keep both component word-read sequences and memory allocation. -/
#guard match hoistDecode C0 (ElabV2.cut copyRank 1 (recording C0)) abiDecodeName
    [view 64, .index (.name "uint") (.num 2), .num 0, .num 2] {funs := []} ([], 3) {} with
  | .ok ((([], .name x), (Γ, q)), memo) =>
    x == toString (Var.fresh "mv" 3) && q == 74 && Γ.length == 68 &&
      memo.starts.length == 68 && memo.starts.any (fun x => x.1 == "memory")
  | _ => false

end Solidity.Examples.ElabTotal.HoistDecodeConditional
