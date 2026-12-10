import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistBuiltinCalls

/-! # Builtin floor controls

The universal helpers are kernel proofs. These executable controls run the
actual `hoistWith` dispatch with explicit allocating callback stubs, not the
recursive elaborator knot or an external EVM. They check success, refusal,
callback order and counters without asserting recursive callback discharge.
-/
namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistBuiltinCalls
open Semantics
open Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

private def sample : Contract :=
  { vars := [], enums := [("E", ["A", "B"])],
    funs := [("f", { params := [], body := [], sourceDecl := some { callable := .getter 11 } })] }
private def tick {α : Type} (tag : String) (a : α) : ElabM α := do
  let st ← get
  modifyThe CallMemo fun m => { m with starts := (tag, st.2) :: m.starts }
  let _ ← freshCapture "se"
  pure a
private def callbacks : ElabRec sample := { (default : ElabRec sample) with
  hoist := fun e => tick "hoist" ([], e)
  hoistArgs := fun es => tick "args" ([], es)
  abiMemBytes := fun _ => tick "bytes" ([], "payload")
  abiEncode := fun _ _ _ _ _ => tick "encode" ([], .num 0)
  elabStmtsP := fun _ => tick "stmts" [] }
private def initial : ECtx := [("h", .val .uint 256 [("#function()external", 0)])]
private def outcome (f : String) (args : List RawExpr) : Except String Nat :=
  (run (hoistWith sample callbacks (.call f args)) { funs := [] } (initial, 7) {}).map
    (fun r => r.1.2.2)
private def bytes : RawExpr := .call bytesLitName [.num 65]

-- Every family has a successful production dispatch; counters include all
-- callback ticks and the production arm's own captures.
private def successCases : List (String × List RawExpr × Nat) := [
  (bytesLitName, [.num 65], 9),
  ("#bytesPrefix1", [bytes], 12),
  ("erc7201", [.name "input"], 8),
  ("keccak256", [.name "input"], 11),
  ("sha256", [.name "input"], 11),
  ("ripemd160", [.name "input"], 11),
  ("ecrecover", [.num 0, .num 0, .num 0, .num 0], 11),
  ("abi.encode", [.num 1], 9),
  ("abi.encodePacked", [.num 1], 9),
  ("string.concat", [bytes], 9),
  ("bytes.concat", [bytes], 9),
  ("abi.encodeWithSelector", [.num 0, .num 1], 10),
  ("abi.encodeWithSignature", [.name "signature", .num 1], 10),
  ("abi.encodeCall", [.name "h", .tuple []], 10),
  ("abi.encodeCall", [.field (.binop .add (.num 0) (.num 0)) "f", .tuple []], 12),
  ("abi.decode", [.name "payload", .name "uint"], 8),
  ("address", [.num 1], 8),
  ("E", [.num 0], 9),
  ("uint8", [.num 1], 9)]
#guard successCases.all fun (f, args, expected) => (outcome f args).toOption == some expected

-- Refusals must occur before any unavailable recursive result is assumed.
private def refusalCases : List (String × List RawExpr) := [
  ("#bytesPrefix0", []), ("#bytesPrefix33", []), ("#bytesPrefixx", []),
  ("#bytesPrefix1", [.num 1]), ("erc7201", []), ("keccak256", []),
  ("ecrecover", [.num 0]), ("abi.encodeWithSelector", []),
  ("abi.encodeWithSignature", []), ("abi.encodeCall", [.num 0, .tuple []]),
  ("abi.decode", []), ("abi.decode", [.name "payload", .tuple []]),
  ("address", []), ("E", []), ("uint8", [])]
#guard refusalCases.all fun (f, args) => !(outcome f args).isOk

private def failing : ElabRec sample := { callbacks with
  hoist := fun _ => throw "callback"
  hoistArgs := fun _ => throw "callback"
  abiMemBytes := fun _ => throw "callback"
  abiEncode := fun _ _ _ _ _ => throw "callback"
  elabStmtsP := fun _ => throw "callback" }
#guard successCases.all fun (f, args, _) =>
  match run (hoistWith sample failing (.call f args)) { funs := [] } (initial, 7) {} with
  | .error msg => msg == "callback"
  | .ok _ => false

-- The callback ticks expose production order, including the real capture
-- between the computed receiver and selector in encodeCall.
private def traceRun (f : String) (args : List RawExpr) :=
  (run (hoistWith sample callbacks (.call f args)) { funs := [] } (initial, 7)
    { starts := [("seed", 3)] }).toOption.map fun r => (r.1.1.1.length, r.1.2.2, r.2.starts)
#guard traceRun "#bytesPrefix1" [bytes] ==
  some (0, 12, [("hoist", 11), ("stmts", 10), ("bytes", 8), ("hoist", 7), ("seed", 3)])
#guard traceRun "abi.encodeCall" [.field (.binop .add (.num 0) (.num 0)) "f", .tuple []] ==
  some (1, 12, [("encode", 11), ("args", 10), ("hoist", 9), ("hoist", 7), ("seed", 3)])

-- Dropping the callback-floor premise really permits a smaller counter.
private def resets : ElabRec sample := { callbacks with hoist := fun _ => do
  modify fun (Γ, _) => (Γ, 0)
  pure ([], .num 0) }
#guard ((run (hoistWith sample resets (.call "abi.decode" [.name "payload", .name "uint"]))
  { funs := [] } (initial, 7) {}).toOption.map fun r => r.1.2.2) == some 0

-- A literal ERC namespace never invokes the deliberately failing callbacks.
#guard ((run (hoistWith sample failing (.call "erc7201" [bytes]))
  { funs := [] } (initial, 7) {}).toOption.map fun r => r.1.2.2) == some 7
-- Shadowing selects the unimplemented user-call callback, not the encoder.
#guard match run (hoistWith sample callbacks (.call "abi.encode" []))
  { funs := [("abi.encode", { params := [], body := [] })] } (initial, 7) {} with
  | .error msg => msg == ""
  | .ok _ => false

private theorem tick_above (n : Nat) (tag : String) {α : Type} (a : α) : Above n (tick tag a) := by
  unfold tick
  refine above_get fun st _ => above_bind (above_modifyMemo _) fun _ => ?_
  exact above_bind (above_of_keeps (keeps_freshCapture _) n) fun _ => above_pure n a

/-- Kernel-checked instantiation for the actual allocating byte-literal arm. -/
example : Above 7 (hoistWith sample callbacks (.call bytesLitName [.num 65])) :=
  hoistWith_bytesLiteral_above sample 7 callbacks (fun ss => tick_above 7 "stmts" [])
    _ bytesLitName [.num 65] [65] rfl rfl

-- Each public dispatch helper is also instantiated with proved callback floors.
private abbrev scopedCall (f : String) (args : List RawExpr) :=
  withReader (fun _ => ({ funs := [] } : ElabScope)) (hoistWith sample callbacks (.call f args))
example : Above 7 (scopedCall "erc7201" [.name "input"]) :=
  hoistWith_erc7201_above sample 7 callbacks (fun e => tick_above 7 "hoist" ([], e))
    _ _ _ rfl rfl
example : Above 7 (scopedCall "keccak256" [.name "input"]) :=
  hoistWith_hash_above sample 7 callbacks (fun e => tick_above 7 "hoist" ([], e))
    (fun _ => tick_above 7 "bytes" ([], "payload")) (fun _ => tick_above 7 "stmts" [])
    .keccak _ _ _ rfl rfl
example : Above 7 (scopedCall "abi.decode" [.name "payload", .name "uint"]) :=
  hoistWith_decode_above sample 7 callbacks (fun e => tick_above 7 "hoist" ([], e))
    _ _ _ rfl rfl
example : Above 7 (scopedCall "abi.encode" [.num 1]) :=
  hoistWith_encoding_above sample 7 callbacks (fun es => tick_above 7 "args" ([], es))
    (fun _ _ _ _ _ => tick_above (α := SProg sample × RawExpr) 7 "encode" ([], .num 0)) { funs := [] }
    (.call "abi.encode" [.num 1]) "abi.encode" [.num 1] (Or.inl rfl) rfl rfl
example : Above 7 (scopedCall "abi.encodeWithSelector" [.num 0, .num 1]) :=
  hoistWith_selector_above sample 7 callbacks (fun e => tick_above 7 "hoist" ([], e))
    (fun es => tick_above 7 "args" ([], es))
    (fun _ _ _ _ _ => tick_above (α := SProg sample × RawExpr) 7 "encode" ([], .num 0)) { funs := [] }
    (.call "abi.encodeWithSelector" [.num 0, .num 1]) "abi.encodeWithSelector"
    [.num 0, .num 1] (Or.inl rfl) rfl rfl
example : Above 7 (scopedCall "#bytesPrefix1" [bytes]) :=
  hoistWith_bytesPrefix_above sample 7 callbacks (fun e => tick_above 7 "hoist" ([], e))
    (fun _ => tick_above 7 "bytes" ([], "payload")) (fun _ => tick_above 7 "stmts" [])
    _ _ _ _ rfl (by
      exact (Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk
        "#bytesPrefix1".data "#bytesPrefix".data).trans (by decide)) rfl
example : Above 7 (scopedCall "address" [.num 1]) :=
  hoistWith_conversion_above sample 7 callbacks (fun e => tick_above 7 "hoist" ([], e))
    _ _ _ _ .address rfl (by decide)

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistBuiltinCalls
