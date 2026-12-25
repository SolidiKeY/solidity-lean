import Solidity.Backend.AbiEntry.GetterRoutes
import Solidity.Backend.AbiEntry.SingleWordGate
import Solidity.Examples.RedTeam.Source.Run
import Solidity.Semantics.AbiEntryChecks

/-! HEADER -/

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

/-- The dispatcher picks the overridden function, whatever the hash and the bodies are. -/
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
end Solidity.HuntAbiEntry
