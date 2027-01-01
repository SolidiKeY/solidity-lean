import Solidity.Backend.AbiEntry.GetterRoutes
import Solidity.Backend.AbiEntry.SingleWordGate
import Solidity.Examples.RedTeam.Source.Run
import Solidity.Semantics.AbiEntryChecks

/-!
# ABI entry hunt: malformed calldata at the public entry

"solc" below is the pinned solc 0.8.38 (`6c74ffba…`), legacy and via IR, optimizer off and on, its
bytecode run on `@ethereumjs/evm` 10.1.3 (Osaka). All four agree on every case here.
"The entry" is the compiled code of `Backend/AbiEntry`: `GetterRoutes` picks a label for an ordinary
function, a getter, `receive` or `fallback`; `SingleWordGate` and `HeadGate` check the head and its word.
The pieces are attacked one by one, from a machine that holds the calldata size and the selector word
(the gates: the argument word); nothing here composes them, nor loads those words from calldata.

## Finding: a public variable that overrides an implemented function is not reached (`Override`)

**Claim.** `Solidity/Backend/AbiEntry/GetterRoutes.lean:3`: the table lists "actual exposed ordinary
rows followed by actual Source getter rows".

**Culprit.** `Glob.pickFn` (`Solidity/Source/Eval.lean:603`) keeps a base function whose signature a
public state variable of a derived contract overrides, and `dispatch` asks it before `pickGetter`. The
compiled table is built from the same two lists in the same order. `Hunt/EntryPoints.lean`
(`wrong_function`) and `Hunt/Getters.lean` show the defect in source runs.

**Outside source.** For `contract Base { function v() external view virtual returns (uint256)
{ return 1; } } contract Over is Base { uint256 public override v = 2; }`, solc's `Over` answers `v()`
with `2`. The overridden body is not reachable from outside.

**Witness.** `wrong_route`: for every hash, every program with a body for `Base.v` and any bytes after
the selector, the compiled entry of `Over`, called without value, stores the label of `Base.v`. `elaborated_body`: the premise on the body holds of
whatever the elaborator accepts. `wrong_value`: the source run returns `1`. With an interface as the
base (`interface_base`) the getter is reached. `GetterRoutes.certificate` stays true: it compares the
entry with the same source dispatcher. `compilerEndpointCorrect` does not speak of dispatch.

**Suggested fix.** Drop from `Env.exposed` a function that a public variable of a more derived
contract overrides (same name, the getter's parameter types), or refuse such a contract.

## The eight points

| Point | solc | Entry |
|---|---|---|
| 1 one to three bytes | never a selector: `fallback`, else an empty revert; not `receive` | follows: `Special.special`, `Special.short` |
| 2 head one byte short | empty revert | follows: `Head.one_short` (every parameter list), `Head.lengths` |
| 3 dirty words | empty revert unless the word is its own cleanup | follows: `Head.dirty` |
| 4 offsets | above `2^64 - 1` or past the end: empty revert; into the head: read as data | the decoding model `AbiEntry.entry` follows: `Dynamic.offsets`, `Dynamic.into_head` |
| 5 lengths | empty revert; for a memory parameter `Panic(0x41)` when the allocation passes `2^64 - 1` | as 4: `Dynamic.calldata_lengths`; `Dynamic.memory_lengths` refuses a possible panic by name |
| 6 extra bytes | ignored | follows on the suffixes tried: `Head.lengths`, `Special.value`; `Head.trailing` for the model's word load |
| 7 value | empty revert unless `payable`, before any decoding; no other target is tried | the routes follow: `Special.value`, `Special.special`; `Text` shows which error wins for one input, not the order of the checks |
| 8 no calldata, with value | `receive`; else a payable `fallback`; else an empty revert | follows: `Special.special` |

Points 4 and 5 have no complete compiled decoder to attack: the emitted `TailGuard`, `LengthCheck` and
`OffsetChecks` are guards for a nested calldata tail, proved equal to the model's checks there.
`Text` runs points 2 to 7 on source text through the source dispatcher, and compares results and the
length of revert data, not its bytes. On the inputs listed there it gives solc's answers but for one
limit: for a memory length whose allocation passes `2^64 - 1` with the length itself below `2^64`,
it reverts with no data where solc reverts with `Panic(0x41)`. The call reverts either way, and
`docs/solc-alignment.md` ("Allocation/length") leaves solc's `2^64` allocation limits out.

Already recorded, not repeated: an array getter past the end (`RedTeam/Source/GetterIndexRevert.lean`),
a struct parameter's selector (`RedTeam/Source/StructSignature.lean`), a short input that zero padding
would turn into a selector (`GetterRoutesControls.padded_short_fallback`) and negative nested offsets
(`OffsetChecksControls.lazy_negative_reference`).
-/

namespace Solidity.HuntAbiEntry

open Solidity.Evm Solidity.Source Solidity.Backend.AbiEntry
open Solidity.Source.SemanticsExamples (toyFixed F0 addr selOf s0 lit_ok)
open Solidity.Source.Examples (u256)
open Solidity.Roadmap (Pipeline Outcome)
open Interface (RouteCtx rawSelectorWord)

/-! ## Harness -/

def noVars : Contract := { vars := [] }
def globalOf {E : Env} (prog : Program E) (p : Pipeline) : Glob E :=
  ⟨prog, p, toyFixed, fun _ => wmod 0, fun _ _ => false, fun _ => .answer (.success []), wmod 0⟩

def frame (c : String) (data : List UInt8) (value : Nat) : Fr :=
  { F0 with contract := c, cd := data, value := wmod value }

/-- The machine at the entry: the raw selector word in cell 7, the calldata size in cell 8. -/
def start (F : Fr) : Machine :=
  { Machine.init (fun _ => 0) (wmod 0) with
    callvalue := F.value
    mem := fun a => if a = 7 then .val (rawSelectorWord F) else .val (wmod F.cd.length) }

/-- The word cell 8 holds after a run: `some none` for a revert, `none` for anything else. -/
def cell8 : Evm.Out → Option (Option Nat)
  | .ok m _ => match m.mem 8 with
    | .val w => some (some w.val)
    | _ => none
  | .revert => some none
  | _ => none

/-- Routing reads only whether a declaration has a body, so an empty one stands for each. -/
def bodies (E : Env) : Program E where
  body d := if d.kind == .function then some ⟨[], [], false, [], [], .nil, []⟩ else none
  consts _ := none
  inits _ := []
  ctor _ := none
  ctorLocals _ := []
  baseArgs _ := []
  contracts := E.contracts

/-- The label of a declaration: its place in the lists below. -/
def label (d : Decl) : Fin W :=
  match d.kind, d.name with
  | .function, "p" => wmod 5
  | .function, _ => wmod 1
  | .stateVar, _ => wmod 2
  | .receive, _ => wmod 3
  | .fallback, _ => wmod 4
  | _, _ => wmod 9

/-- The label the compiled entry of contract `c` stores for this calldata and value. -/
def route (u : Syn .unit) (p : Pipeline) (c : String) (data : List UInt8) (value : Nat := 0) :
    Option (Option Nat) :=
  cell8 (run (GetterRoutes.compiled (globalOf (bodies u.env) p) c label noVars 7).code
    (start (frame c data value)))

/-! ## Finding: a public variable that overrides an implemented function (`Override`) -/

namespace Override
def num (n : Nat) : Syn .expr := .lit (.num (.dec n 0 0))

def fnNode : Syn (.part false) :=
  .function (.ident "v") .nil (some .external) (some .view) .nil true none
    (.cons (.param u256 none none) .nil)
    (.some (.block (.cons (.stmtItem (.returnStmt (.some (num 1)))) .nil)))

def varNode : Syn (.part false) := .stateVar u256 (some .pub) none (some []) false "v" (.some (num 2))

/-- `contract Base { function v() external view virtual returns (uint256) { return 1; } }`
`contract Over is Base { uint256 public override v = 2; }` -/
def unit : Syn .unit := .unit
  (.cons (.contract false "Base" .none .nil (.cons fnNode .nil))
  (.cons (.contract false "Over" .none (.cons (.inherit ⟨"Base", []⟩ .none) .nil)
    (.cons varNode .nil)) .nil))

def E : Env := unit.env
def baseV : Decl := ⟨.function, "v", some "Base", false, fnNode⟩
def overV : Decl := ⟨.stateVar, "v", some "Over", false, varNode⟩

theorem declared : E.exposed "Over" = [baseV] ∧ E.getters "Over" = [(overV, [], .int IntTy.u256)] := by
  constructor <;> rfl

theorem dispatched (G : Glob E) (body : (G.prog.body baseV).isSome = true) :
    G.dispatchFn "Over" baseV = baseV := by
  have over : E.fnIn "Over" "v" [] = [] := rfl
  have base : E.fnIn "Base" "v" [] = [baseV] := rfl
  change ((["Over", "Base"].findSome? fun s =>
    (E.fnIn s "v" []).find? fun d' => (G.prog.body d').isSome)).getD baseV = baseV
  simp only [List.findSome?_cons, over, base, List.find?_nil, List.find?_cons, body, Option.getD_some]

/-- The dispatcher picks the overridden function, whatever the hash is, given a body for `Base.v`. -/
theorem picked (G : Glob E) (body : (G.prog.body baseV).isSome = true) (F : Fr)
    (contract : F.contract = "Over") (selector : F.cd.take 4 = G.selector "v()".toList) :
    G.pickFn F F.cd = some baseV := by
  have signature : baseV.fnSig E = some ([], [.int IntTy.u256]) := rfl
  have text : sigOf E.layout baseV.name [] = "v()".toList := rfl
  simp only [Glob.pickFn, contract, declared.1, List.find?_cons, dispatched G body, body, signature,
    text, selector, beq_self_eq_true, Bool.and_self]

/-- **Actual.** Any selected compilation of the entry of `Over` stores the label of `Base.v` for the
selector of `v()`, with any bytes after it. solc routes this calldata to the getter of `Over.v`. -/
theorem wrong_route (G : Glob E) (body : (G.prog.body baseV).isSome = true) (F : Fr)
    (contract : F.contract = "Over") (selector : F.cd.take 4 = G.selector "v()".toList)
    (labels : Decl → Fin W) (C : Contract) (base : Nat) (m : Machine) (size : Fin W)
    (word : m.mem base = .val (rawSelectorWord F)) (length : m.mem (base + 1) = .val size)
    (bytes : size.val = F.cd.length) (value : m.callvalue.val = 0) :
    run (GetterRoutes.compiled G F.contract labels C base).code m =
      .ok { m with mem := upd m.mem (base + 1) (.val (labels baseV)) } 0 := by
  have h := GetterRoutes.executed G F labels C base _ (GetterRoutes.selected G F.contract labels C base)
    m size word length bytes
  rw [h]
  simp only [Interface.sourceDispatchRow, picked G body F contract selector, Option.map_some,
    Option.orElse_some, Interface.specialRowOutcome, EntryRoutes.ordinaryRow, value, decide_true,
    Bool.or_true, if_true]

/-- Whenever the source elaborator accepts the unit, its program has the body `wrong_route` needs. -/
theorem elaborated_body (s : Settings) (el : Elaborated) (h : elaborate (resolveUnit s unit) = some el) :
    ∃ same : el.res.env = E, ((same ▸ el.prog : Program E).body baseV).isSome = true := by
  unfold elaborate at h
  split at h
  · rename_i ok
    cases h
    refine ⟨rfl, ?_⟩
    have bodies := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    have member : baseV ∈ E.decls := by
      change baseV ∈ [_, baseV, _, overV]
      exact .tail _ (.head _)
    have := List.all_eq_true.mp bodies baseV member
    have has : baseV.hasBody = true := rfl
    simp only [has, Bool.not_true, Bool.false_or] at this
    change ((elabBody E baseV).map Subtype.val).isSome = true
    simpa only [Option.isSome_map] using this
  · cases h

#guard [Pipeline.legacy, .viaIR].all fun p => (elaborate (resolveUnit { pipeline := p } unit)).isSome

/-! The wrong value, with the two typed bodies written out: `return 1;` and the initializer `2`. -/

theorem over_ty : overV.varTy E = some (.int IntTy.u256) := rfl

def lit (k : Nat) (h : (Q.ofInt k).FitsInt IntTy.u256 := by decide) {Γ : RCtx} :
    RExpr E Γ (.int IntTy.u256) := .conv (.const (Q.ofInt k)) (.inl (lit_ok _ _ k h))

def prog : Program E where
  body d := if d.kind == .function then
    some ⟨[], [.int IntTy.u256], false, [.int IntTy.u256], [.int IntTy.u256],
      .stmt (.retVal rfl (lit 1) rfl) .nil, []⟩ else none
  consts _ := none
  inits c := if c = "Over" then [⟨overV, _, over_ty, lit 2⟩] else []
  ctor _ := none
  ctorLocals _ := []
  baseArgs _ := []
  contracts := E.contracts

/-- Deploy `Over`, then call it with `data`. -/
def answer (p : Pipeline) (data : List UInt8) : Option Outcome :=
  let G := globalOf prog p
  match runAt (fun n => deploy G n "Over" (addr 1) (addr 7) (wmod 0) []) (s0 : St E) 40 with
  | (.ok (.success _), s) =>
    match runAt (fun n => runTx G n ⟨addr 7, addr 1, wmod 0, wmod 0, data⟩) s 40 with
    | (.ok o, _) => some o
    | _ => none
  | _ => none

/-- **Actual**: `1`. solc returns `2`. -/
theorem wrong_value : ∀ p ∈ [Pipeline.legacy, .viaIR],
    answer p (selOf "v()") = some (.success (Solidity.AbiEntry.wordBytes 1)) := by decide +kernel

/-- Control: the getter's own label is reachable, when the base only declares `v`. -/
def unitI : Syn .unit := .unit
  (.cons (.interface "Base" .nil (.cons (.function (.ident "v") .nil (some .external) (some .view) .nil
      false none (.cons (.param u256 none none) .nil) .none) .nil))
  (.cons (.contract false "Over" .none (.cons (.inherit ⟨"Base", []⟩ .none) .nil)
    (.cons varNode .nil)) .nil))

def declaredOnly : Program unitI.env := { bodies unitI.env with body := fun _ => none }
theorem interface_base : cell8 (run (GetterRoutes.compiled (globalOf declaredOnly .legacy) "Over"
      label noVars 7).code (start (frame "Over" (selOf "v()") 0))) = some (some 2) ∧
    route unit .legacy "Over" (selOf "v()") = some (some 1) := by decide +kernel

end Override
/-! ## Points 1, 7 and 8: short calldata, value, `receive` and `fallback` (`Special`) -/

namespace Special
def fn (name : String) (m : Option Source.Mutability) : Syn (.part false) :=
  .function (.ident name) .nil (some .external) m .nil false none .nil (.some (.block .nil))
def var : Syn (.part false) := .stateVar u256 (some .pub) none none false "x" .none
def recv : Syn (.part false) := .receive true true .nil false none (.some (.block .nil))
def fb (payable : Bool) : Syn (.part false) :=
  .fallback .fbNoParams true (if payable then some Source.Mutability.payable else none) .nil false none
    (.some (.block .nil))

def parts : List (Syn (.part false)) → Syn (.list (.part false))
  | [] => .nil
  | p :: ps => .cons p (parts ps)

/-- `f()`, `p() payable`, `uint256 public x`, and maybe `receive` and `fallback` (`true`: payable). -/
def unit (r : Bool) (f : Option Bool) : Syn .unit := .unit (.cons (.contract false "T" .none .nil
  (parts ([fn "f" none, fn "p" (some .payable), var] ++ (if r then [recv] else []) ++
    (f.map fb).toList))) .nil)

/-- solc 0.8.38 without a matching selector: no calldata goes to `receive` if there is one, all the
rest to `fallback`; without the target, or with value and no `payable`, an empty revert. -/
def solc (r : Bool) (f : Option Bool) (empty : Bool) (value : Nat) : Option Nat :=
  if empty && r then some 3 else f.bind fun payable => if payable || value == 0 then some 4 else none

def pipelines : List Pipeline := [.legacy, .viaIR]
/-- No calldata, one to three bytes, the first three bytes of `f()`'s selector, a foreign selector. -/
def unmatched : List (List UInt8) :=
  [[], [0xaa], [0xaa, 0xbb], [0xaa, 0xbb, 0xcc], (selOf "f()").take 3, [0xaa, 0xbb, 0xcc, 0xdd]]

/-- Points 1 and 8: 144 routes, with and without `receive`, a nonpayable or a payable `fallback`. -/
theorem special : ∀ p ∈ pipelines, ∀ r ∈ [false, true], ∀ f ∈ [none, some false, some true],
    ∀ data ∈ unmatched, ∀ value ∈ [0, 1],
      route (unit r f) p "T" data value = some (solc r f data.isEmpty value) := by decide +kernel

/-- Point 1 for every table and every selector word: a matching selector is never consulted. -/
theorem short (table : Interface.PayableRouteTable) (receive fallback : Option Interface.SpecialRow)
    (m : Machine) (word size : Fin W) (h : m.mem 7 = .val word) (h' : m.mem 8 = .val size)
    (short : size.val < 4) :
    run (EntryRoutes.compiled noVars 7 table receive fallback).code m =
      Interface.specialRowOutcome 7 (if size.val = 0 then receive.orElse fun _ => fallback
        else fallback) m := by
  rw [EntryRoutes.executed noVars 7 table receive fallback _ (EntryRoutes.selected ..) m word size h h',
    Interface.entryRouteOutcome, if_pos short]
  rfl

/-- Points 6 and 7: a function and a getter refuse value, and no payable `fallback` or `receive`
picks the call up; a payable function takes it; one or 33 bytes `0xff` after the selector change none of this. -/
theorem value : ∀ p ∈ pipelines, ∀ extra ∈ [[], [0xff], List.replicate 33 0xff],
    route (unit true (some true)) p "T" (selOf "f()" ++ extra) 0 = some (some 1) ∧
    route (unit true (some true)) p "T" (selOf "f()" ++ extra) 1 = some none ∧
    route (unit true (some true)) p "T" (selOf "x()" ++ extra) 0 = some (some 2) ∧
    route (unit true (some true)) p "T" (selOf "x()" ++ extra) 1 = some none ∧
    route (unit true (some true)) p "T" (selOf "p()" ++ extra) 1 = some (some 5) := by decide +kernel

end Special
/-! ## Points 2, 3 and 6: the head and its words (`Head`) -/

namespace Head
open Solidity.AbiEntry (Kind Param Input load byteAt wordBytes)

/-- The compiled gate of one value parameter after a selector: accepted, or reverted. -/
def gate (k : Kind) (args : List UInt8) : Option Bool :=
  let I : Input := ⟨[1, 2, 3, 4] ++ args, 0⟩
  let m : Machine := { Machine.init (fun _ => 0) (wmod 0) with
    mem := fun a => if a = 7 then .val (Interface.rawArgumentWord I) else .val (wmod I.size) }
  match run (SingleWordGate.compiled noVars 7 k (wmod 1)).code m with
  | .ok m' _ => if m'.mem 7 = .val (Interface.rawArgumentWord I) then some true else none
  | .revert => some false
  | _ => none

/-- Point 2 for every parameter list: a head that is one byte short reverts. -/
theorem one_short (ps : List Param) (label : Fin W) (m : Machine) (size : Fin W)
    (h : m.mem 8 = .val size) (short : size.val + 1 = 4 + Solidity.AbiEntry.headsOf ps) :
    run (HeadGate.compiled noVars 7 ps label).code m = .revert :=
  (HeadGate.rejected_iff noVars 7 ps label _ (HeadGate.selected ..) m size h).mpr (by
    show size.val < 4 + Solidity.AbiEntry.headsOf ps
    omega)

def kinds : List Kind := [.bool, .uint 160, .uint 8, .int 8, .enumBelow 3, .fixedBytes 4, .uint 256]

/-- Points 2 and 6 on each kind: 31 bytes revert, 32 pass, and so do 33 and 64. -/
theorem lengths : ∀ k ∈ kinds, gate k (List.replicate 31 0) = some false ∧
    ∀ extra ∈ [[], [0xff], List.replicate 32 0xff],
      gate k (List.replicate 32 0 ++ extra) = some true := by decide +kernel

/-- Point 3: the words sent to the bytecode, with the answer of solc 0.8.38 (`true`: accepted). -/
def words : List (Kind × Nat × Bool) :=
  [(.bool, 1, true), (.bool, 2, false), (.bool, 2 ^ 256 - 1, false),
   (.uint 160, 2 ^ 160 - 1, true), (.uint 160, 2 ^ 160, false),
   (.uint 8, 255, true), (.uint 8, 256, false),
   (.int 8, 127, true), (.int 8, 128, false), (.int 8, 2 ^ 256 - 128, true),
   (.int 8, 2 ^ 256 - 129, false),
   (.enumBelow 3, 2, true), (.enumBelow 3, 3, false), (.enumBelow 3, 256, false),
   (.fixedBytes 4, 0xaabbccdd * 2 ^ 224, true), (.fixedBytes 4, 0xaabbccdd * 2 ^ 224 + 1, false),
   (.fixedBytes 4, 0xaabbccdd * 2 ^ 224 + 2 ^ 223, false)]

theorem dirty : ∀ x ∈ words, gate x.1 (wordBytes x.2.1) = some x.2.2 := by decide +kernel

/-- Point 6: bytes after the first argument word never reach it. -/
theorem trailing (data extra : List UInt8) (full : 36 ≤ data.length) :
    load (data ++ extra) 4 = load data 4 := by
  have fold : ∀ (l : List Nat) (acc : Nat), (∀ i ∈ l, i < 32) →
      l.foldl (fun acc i => acc * 256 + (byteAt (data ++ extra) (4 + i)).toNat) acc =
        l.foldl (fun acc i => acc * 256 + (byteAt data (4 + i)).toNat) acc := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons i l ih =>
      intro acc small
      have : i < 32 := small i List.mem_cons_self
      have same : byteAt (data ++ extra) (4 + i) = byteAt data (4 + i) := by
        simp only [byteAt, List.getElem?_append_left (show 4 + i < data.length by omega)]
      rw [List.foldl_cons, List.foldl_cons, same, ih _ fun j h => small j (List.mem_cons_of_mem _ h)]
  simp only [load, fold _ 0 fun i h => List.mem_range.mp h]

end Head
/-! ## Points 4 and 5: dynamic arguments (`Dynamic`) -/

namespace Dynamic
open Solidity.AbiEntry
open Solidity.AbiEntry.Checks (cd observe neg u256 panic41)

def calldata (s : AbiEntry.Shape) : List Param := [{ shape := s, loc := .calldata }]
def memory (s : AbiEntry.Shape) : List Param := [{ shape := s, loc := .memory }]
def shapes : List AbiEntry.Shape := [.bytes, .array u256]
/-- Point 4: past the end, `2^64 - 1`, `2^64`, `-32`, `-4` (onto the selector) and `1`. -/
theorem offsets : ∀ s ∈ shapes, ∀ ps ∈ [calldata s, memory s],
    ∀ args ∈ [[0x40, 0], [lim, 0], [lim + 1, 0], [neg 32, 0], [neg 4, 0], [1, 0, 0]],
      (observe (cd args) ps).1 = "revert" := by decide +kernel

/-- Point 4: the offset `0` reads itself as the length `0`, and solc accepts the empty value. -/
theorem into_head : ∀ s ∈ shapes, ∀ ps ∈ [calldata s, memory s], ∀ args ∈ [[0], [0, 5]],
    observe (cd args) ps = ("run", (cd [0x20, 0]).data.drop 4) := by decide +kernel

/-- Point 5, calldata: each of these eleven lengths, which the data does not hold, is an empty
revert. -/
theorem calldata_lengths : ∀ s ∈ shapes, ∀ len ∈ [33, 2 ^ 32, 2 ^ 58, 2 ^ 59, lim - 4095, lim - 255,
    lim - 63, lim, lim + 1, 2 ^ 251, neg 1],
      (observe (cd [0x20, len, 1]) (calldata s)).1 = "revert" := by decide +kernel

/-- Point 5, memory: an empty revert, or the refusal by name where solc may answer `Panic(0x41)`. -/
theorem memory_lengths :
    (∀ len ∈ [33, 2 ^ 32, 2 ^ 58, 2 ^ 59], (observe (cd [0x20, len, 1]) (memory .bytes)).1 = "revert") ∧
    (∀ len ∈ [lim - 4095, lim - 255, lim - 63, lim, lim + 1, 2 ^ 251, neg 1],
      (observe (cd [0x20, len, 1]) (memory .bytes)).1 = panic41) ∧
    (∀ len ∈ [33, 2 ^ 32, 2 ^ 58], (observe (cd [0x20, len, 1]) (memory (.array u256))).1 = "revert") ∧
    (∀ len ∈ [2 ^ 59, lim - 4095, lim - 255, lim - 63, lim, lim + 1, 2 ^ 251, neg 1],
      (observe (cd [0x20, len, 1]) (memory (.array u256))).1 = panic41) := by decide +kernel

end Dynamic
/-! ## The source dispatcher on the text given to solc (`Text`)

`#guard` evaluates these; the kernel does not check them. The expected values are the result, or the
length of the revert data, of solc's bytecode, except in the last two guards: there solc returns the
36 bytes of `Panic(0x41)`, and the guards expect the empty revert of the dispatcher. -/

namespace Text
open Solidity.AbiEntry.Checks (neg)

def src : String := "
contract Args { enum E3 {A, B, C}
  function b(bool x) external pure returns (bool) { return x; }
  function a(address x) external pure returns (address) { return x; }
  function u8(uint8 x) external pure returns (uint8) { return x; }
  function i8(int8 x) external pure returns (int8) { return x; }
  function e(E3 x) external pure returns (E3) { return x; }
  function b4(bytes4 x) external pure returns (bytes4) { return x; }
  function u2(uint256 x, uint256 y) external pure returns (uint256) { return y; }
  function bc(bytes calldata x) external pure returns (uint256) { return x.length; }
  function bm(bytes memory x) external pure returns (uint256) { return x.length; }
  function ac(uint256[] calldata x) external pure returns (uint256) { return x.length; }
  function am(uint256[] memory x) external pure returns (uint256) { return x.length; }
  uint256 public g = 7;
  mapping(uint8 => uint256) public m;
}"

/-- A call answers with this word, or reverts with this many bytes. -/
def call (sig : String) (args : List Nat) (cut : Nat := 0) (extra : List UInt8 := []) (value : Nat := 0) :
    Option (Nat ⊕ Nat) :=
  match Solidity.Frontend.Checked.parse src.toUTF8.toList with
  | .error _ => none
  | .ok u => (elaborate (resolveUnit { pipeline := .viaIR } u)).bind fun el =>
    let G := globalOf el.prog .viaIR
    let data := selOf sig ++ (args.flatMap fun w => Solidity.AbiEntry.wordBytes (w % W))
    let data := data.take (data.length - cut) ++ extra
    match runAt (fun n => deploy G n "Args" (addr 1) (addr 7) (wmod 0) []) (s0 : St el.res.env) 60 with
    | (.ok (.success _), s) =>
      match runAt (fun n => runTx G n ⟨addr 7, addr 1, wmod value, wmod 0, data⟩) s 60 with
      | (.ok (.success d), _) =>
        if d.length = 32 then some (.inl (d.foldl (fun n b => n * 256 + b.toNat) 0)) else none
      | (.ok (.revert d), _) => some (.inr d.length)
      | _ => none
    | _ => none

def dynamic : List String := ["bc(bytes)", "bm(bytes)", "ac(uint256[])", "am(uint256[])"]
-- point 3
#guard [("b(bool)", 1), ("i8(int8)", neg 128), ("e(uint8)", 2)].map (fun x => call x.1 [x.2]) ==
  [some (.inl 1), some (.inl (neg 128)), some (.inl 2)]
#guard [("b(bool)", 2), ("a(address)", 2 ^ 160), ("u8(uint8)", 256), ("i8(int8)", 128),
  ("i8(int8)", neg 129), ("e(uint8)", 3), ("e(uint8)", 256), ("b4(bytes4)", 0xaabbccdd * 2 ^ 224 + 1),
  ("m(uint8)", 257)].all fun x => call x.1 [x.2] == some (.inr 0)
-- points 2, 6 and 7: a head one byte short, extra bytes, value (with bad data too, the
-- answer is the value check's empty revert)
#guard call "u2(uint256,uint256)" [1, 2] == some (.inl 2)
#guard call "u2(uint256,uint256)" [1, 2] (cut := 1) == some (.inr 0)
#guard call "m(uint8)" [1] (cut := 1) == some (.inr 0)
#guard call "u8(uint8)" [5] (extra := [0xff]) == some (.inl 5)
#guard call "g()" [99] == some (.inl 7)
#guard call "u8(uint8)" [5] (value := 1) == some (.inr 0) && call "g()" [] (value := 1) == some (.inr 0)
#guard call "bm(bytes)" [0x20, 2 ^ 64] (value := 1) == some (.inr 0)
-- point 4
#guard dynamic.all fun f => [[0x40, 0], [2 ^ 64 - 1, 0], [2 ^ 64, 0], [neg 32, 0], [neg 4, 0],
  [1, 0, 0]].all fun args => call f args == some (.inr 0)
#guard dynamic.all fun f => [[0], [0, 5]].all fun args => call f args == some (.inl 0)
-- point 5 (36 is the length of a `Panic` payload; its bytes are not compared): calldata, and
-- memory where solc's allocation cannot overflow
#guard ["bc(bytes)", "ac(uint256[])"].all fun f => [33, 2 ^ 32, 2 ^ 58, 2 ^ 59, 2 ^ 64 - 4096,
  2 ^ 64 - 256, 2 ^ 64 - 64, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 251, neg 1].all fun n =>
    call f [0x20, n, 1] == some (.inr 0)
#guard [33, 2 ^ 32, 2 ^ 58, 2 ^ 59, 2 ^ 64 - 4096, 2 ^ 64 - 256].all fun n =>
  call "bm(bytes)" [0x20, n, 1] == some (.inr 0)
#guard [33, 2 ^ 32, 2 ^ 58].all fun n => call "am(uint256[])" [0x20, n, 1] == some (.inr 0)
#guard ["bm(bytes)", "am(uint256[])"].all fun f => [2 ^ 64, 2 ^ 251, neg 1].all fun n =>
  call f [0x20, n, 1] == some (.inr 36)
-- the limit of point 5: solc answers these with the 36 bytes of `Panic(0x41)`
#guard [2 ^ 64 - 64, 2 ^ 64 - 1].all fun n => call "bm(bytes)" [0x20, n, 1] == some (.inr 0)
#guard [2 ^ 59, 2 ^ 64 - 4096, 2 ^ 64 - 1].all fun n =>
  call "am(uint256[])" [0x20, n, 1] == some (.inr 0)

end Text
/-! ## The finding on source text -/

def overrideSrc : String := "
contract Base { function v() external view virtual returns (uint256) { return 1; } }
contract Over is Base { uint256 public override v = 2; }"

-- solc: 2 in all four runs
#guard Examples.RedTeam.Source.run .legacy overrideSrc "Over" [⟨"v()", 0, []⟩] ==
  some [.success [], Examples.RedTeam.Source.ret 1]
#guard Examples.RedTeam.Source.run .viaIR overrideSrc "Over" [⟨"v()", 0, []⟩] ==
  some [.success [], Examples.RedTeam.Source.ret 1]

/-- Every theorem of this file, for one axiom pin. -/
def audited := And.intro @Override.wrong_route <| And.intro @Override.elaborated_body <|
  And.intro Override.wrong_value <| And.intro Override.interface_base <| And.intro Special.special <|
  And.intro Special.short <| And.intro Special.value <| And.intro Head.one_short <|
  And.intro Head.lengths <| And.intro Head.dirty <| And.intro Head.trailing <|
  And.intro Dynamic.offsets <| And.intro Dynamic.into_head <|
  And.intro Dynamic.calldata_lengths Dynamic.memory_lengths

/-- info: 'Solidity.HuntAbiEntry.audited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms audited

end Solidity.HuntAbiEntry
