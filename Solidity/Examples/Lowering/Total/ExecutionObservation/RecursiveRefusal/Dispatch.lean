import Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.Dispatch
import Solidity.Examples.Source.DispatchTraversal

/-! Forward controls use the real dispatch family and actual prefixes. They do
not assume parent refusal or claim aggregate propagation or compiler correctness. -/
namespace Solidity.Examples.Lowering.Total.ExecutionObservation.RecursiveRefusal.Dispatch
open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Source.AssumptionV2.Traversal
open Solidity.Roadmap Solidity.Source.EM
namespace Named
open Solidity.Examples.Source.DispatchTraversal.NamedSelectedChild

/-- `f(false)` selects an inhabited public declaration and decodes the real ABI word. -/
theorem forwards (G : Glob environment) (program : Program lookupProgram) plan
    (n path calls) (before : State environment []) receipt
    (refused : (Config.of n (.internal frame true (path ++ [0]) calls declaration
      (.cons (.bool false) .nil) []) (L0 environment, before.2)).Refused
        {G with prog := lookupProgram} program plan receipt) :
    (Config.of (n+1) (.dispatch frame path calls
      (boolInput {G with prog := lookupProgram} declaration)) before).Refused
        {G with prog := lookupProgram} program plan receipt :=
  dispatch_refusal_propagates
    (Solidity.Examples.Source.DispatchTraversal.inhabited_named_edge G program n path calls before) refused
end Named

/-- Four-byte scalar constant getter: the exact initializer, fresh locals and
original world reach the refusing expression at predecessor fuel. -/
theorem getter_forwards {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls d) (before : State E []) (ri : RInit E) receipt
    (absent : G.pickFn F [1, 2, 3, 4] = none)
    (picked : G.pickGetter F [1, 2, 3, 4] = some (d, [], .bool))
    (payment : F.value.val = 0) (constant : G.prog.consts d = some ri)
    (refused : (Config.of n (.expression F true (path ++ [1]) calls ri.e)
      (L0 E, before.2)).Refused G program plan receipt) :
    (Config.of (n+1) (.dispatch F path calls [1, 2, 3, 4]) before).Refused G program plan receipt := by
  exact dispatch_getter_refusal G program plan n F path calls _ d [] .bool before ri
    (.inl absent) picked (by simp only [payment, ne_eq, not_true_eq_false, not_false_eq_true])
    (by decide) (by decide) constant receipt refused

/-- Empty input chooses receive before fallback, then enters the exact empty locals body. -/
theorem receive_forwards {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls d fallback) (before : State E []) (body : RBody E) receipt
    (receive : E.special F.contract .receive = some d)
    (other : E.special F.contract .fallback = some fallback)
    (getter : G.pickGetter F [] = none)
    (payment : ¬ (F.value.val ≠ 0 && !d.specialPayable) = true)
    (found : G.prog.body d = some body) (locals : body.locals = [])
    (refused : (Config.of n (.modifiers F true body (program.body d body found) body.mods
      (locals ▸ L0 E) ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d]))
      before).Refused G program plan receipt) :
    (Config.of (n+1) (.dispatch F path calls []) before).Refused G program plan receipt := by
  have selected := Solidity.Examples.Source.DispatchTraversal.EmptySpecial.receive_priority F d fallback receive other
  exact dispatch_empty_body_refusal G program plan n F path calls [] d before body
    (.inr rfl) getter selected payment found locals receipt refused

/-- Nonempty fallback allocates the real output buffer before entering the
body with exactly the memory and calldata references and allocated heap. -/
theorem calldata_forwards {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls d) (before : State E []) (body : RBody E) receipt
    (absent : G.pickFn F [7] = none) (getter : G.pickGetter F [7] = none)
    (fallback : E.special F.contract .fallback = some d)
    (payment : ¬ (F.value.val ≠ 0 && !d.specialPayable) = true)
    (found : G.prog.body d = some body)
    (locals : body.locals = [.bytes .memory, .bytes .calldata])
    (refused : (Config.of (n+2) (.modifiers F true body (program.body d body found) body.mods
      (locals ▸ ((Vals.cons (.memRef rfl before.2.heap.next) .nil : Vals E.layout [.bytes .memory])).onto
        ((Vals.cons (.cdRef rfl 0 1) .nil : Vals E.layout [.bytes .calldata]).onto (L0 E)))
      ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d]))
      (before.1, {before.2 with heap :=
        (before.2.heap.alloc ⟨.bytes .memory, Data.bytes []⟩).1})).Refused G program plan receipt) :
    (Config.of (n+3) (.dispatch F path calls [7]) before).Refused G program plan receipt := by
  apply dispatch_calldata_body_refusal G program plan (n+2) F path calls [7] d before _ body
    (.inl absent) getter (by simpa only [selectedSpecial] using fallback) payment found
    (by simp only [locals, List.cons_ne_nil, not_false_eq_true]) locals
    (.cons (.memRef rfl before.2.heap.next) .nil)
    (Solidity.Examples.Source.DispatchTraversal.CalldataSpecial.allocation n before) receipt refused

/-- A value-bearing getter reverts before invoking the child; this ordinary
failure is distinct from the forwarded refusal and preserves the whole state. -/
theorem getter_payment_reverts {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls d) (before : State E [])
    (absent : G.pickFn F [1, 2, 3, 4] = none)
    (picked : G.pickGetter F [1, 2, 3, 4] = some (d, [], .bool))
    (payment : F.value.val ≠ 0) :
    (Config.of (n+1) (.dispatch F path calls [1, 2, 3, 4]) before).run G program plan =
      (.error (.source (.revert [])), before) := by
  exact Solidity.Examples.Source.DispatchTraversal.Getter.payment_rejected G _ n F path _ d [] .bool
    before absent picked payment

/-- Even valid getter selection cannot reach a refusal with zero child fuel. -/
theorem getter_exhaustion {E} (G : Glob E) (program : Program G.prog) plan
    (F path calls d) (before : State E []) (ri : RInit E)
    (absent : G.pickFn F [1, 2, 3, 4] = none)
    (picked : G.pickGetter F [1, 2, 3, 4] = some (d, [], .bool))
    (payment : F.value.val = 0) (constant : G.prog.consts d = some ri) :
    (Config.of 1 (.dispatch F path calls [1, 2, 3, 4]) before).run G program plan =
      (.error (.source .timeout), before) :=
  Solidity.Examples.Source.DispatchTraversal.Getter.expression_timeout G program plan F path calls _ d [] .bool
    before ri absent picked payment (by decide) rfl constant

open Solidity.Examples.Source.DispatchTraversal.NamedSelectedChild
private def namedGuard : Guard environment [.bool] := ⟨"selected-dispatch", .bool false⟩
private def namedBody : RBody environment := ⟨[.bool], [], false, [.bool], [.bool], .nil, []⟩
private def namedProgram : AssumptionV2.Program lookupProgram where
  body _ b found := by
    have same : namedBody = b := Option.some.inj found
    subst b
    exact ⟨.assume namedGuard .nil, rfl⟩
  ctor := (AssumptionV2.Program.legacy lookupProgram).ctor

/-- The actual public selector and Boolean decoder reach the decorated child.
The receipt records its initialized false argument and the selected body path. -/
theorem named_dispatch_refusal (G : Glob environment) (state : St environment) :
    let source := {G with prog := lookupProgram}
    let input := boolInput source declaration
    let before : State environment [] := (.nil, state)
    let values : Vals environment.layout [.bool] := .cons (.bool false) .nil
    let call : Invocation environment [] (RVal environment.layout (.ret [])) :=
      .internal frame true [0] [] declaration values []
    let snapshot : State environment [.bool] := (.cons (.bool false) .nil, state)
    let receipt : Refusal environment :=
      ⟨[.bool], ⟨.items (R := []) (M := false) (k := .body) namedGuard .nil, [0, 0, 0],
        [source.dispatchFn frame.contract declaration], source, {frame with checked := true},
        1, none, none, true⟩, snapshot, snapshot⟩
    (Config.of 8 (.dispatch frame [] [] input) before).Refused source namedProgram none receipt ∧
      (Config.of 7 call before).Refused source namedProgram none receipt ∧
      ((Invocation.dispatch frame [] [] input).run source namedProgram none 0 |>.run before).1 =
        .error (.source .timeout) := by
  dsimp only
  refine ⟨?_, rfl, rfl⟩
  have size : (boolInput {G with prog := lookupProgram} declaration).length = 36 := by
    simp only [boolInput, List.length_append, List.length_replicate, Glob.selector,
      List.length_take, wordBytes_length]
    rfl
  have nonempty : (boolInput {G with prog := lookupProgram} declaration).isEmpty = false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro empty
    rw [empty] at size
    contradiction
  apply dispatch_refusal_propagates (.named 7 frame [] [] _ declaration [.bool] []
    _ _ (.cons (.bool false) .nil) (inhabited_decode G (.nil, state)).1 nonempty
    declaration_signature (by decide)
    (by simp only [size, List.length_cons, List.length_nil]; omega)
    (inhabited_decode G (.nil, state)).2)
  rfl

namespace Fixtures
/-- Literal public scalar scalarDecl and both special declarations. These are
model fixtures; no frontend elaboration or external EVM adequacy is claimed. -/
def scalarDecl : Decl := ⟨.stateVar, "flag", some "C", false,
  .stateVar (.elem .bool) (some .pub) (some .constant) none false "flag" (.some (.lit (.bool true)))⟩
def receiveDecl : Decl := ⟨.receive, "receive", some "C", false,
  .receive true true .nil false none (.some (.block .nil))⟩
def fallbackDecl : Decl := ⟨.fallback, "fallback", some "C", false,
  .fallback (.fbParams (.param (.elem .bytes) (some .calldata) (some "input")) .nil
    (.cons (.param (.elem .bytes) (some .memory) (some "output")) .nil))
    true none .nil false none (.some (.block .nil))⟩
def getterEnv : Env := ⟨[scalarDecl]⟩
def specialEnv : Env := ⟨[receiveDecl, fallbackDecl]⟩
def initializer : RInit getterEnv := ⟨scalarDecl, .bool, rfl, .bool true⟩
def getterSource : Solidity.Source.Program getterEnv where
  body _ := none
  consts _ := some initializer
  inits _ := []
  ctor _ := none
  ctorLocals _ := []
  baseArgs _ := []
  contracts := ["C"]
def emptyBody : RBody specialEnv := ⟨[], [], false, [], [], .nil, []⟩
def dataBody : RBody specialEnv :=
  ⟨[], [], false, [.bytes .memory, .bytes .calldata], [.bytes .memory, .bytes .calldata], .nil, []⟩
def specialSource : Solidity.Source.Program specialEnv where
  body d := if d.kind = .receive then some emptyBody else some dataBody
  consts _ := none
  inits _ := []
  ctor _ := none
  ctorLocals _ := []
  baseArgs _ := []
  contracts := ["C"]

/-- Solidity `bool public constant flag = true;` supplies the sole getter candidate. -/
private theorem getter_candidates : getterEnv.getters frame.contract = [(scalarDecl, [], .bool)] := rfl
/-- The scalar getter fixture declares no named functions, so named dispatch is skipped. -/
private theorem getter_functions : getterEnv.exposed frame.contract = [] := rfl

/-- The actual getter selector selects the scalar constant with no named candidate. -/
theorem getter_edge (G : Glob getterEnv) (n : Nat) (before : State getterEnv []) :
    let source := {G with prog := getterSource}
    let input := source.selector (sigOf getterEnv.layout scalarDecl.name [])
    DispatchEdge source (Program.legacy getterSource)
      (Config.of (n+1) (.dispatch frame [] [] input) before)
      (Config.of n (.expression frame true [1] [] initializer.e) (L0 getterEnv, before.2)) := by
  dsimp only
  let source := {G with prog := getterSource}
  let input := source.selector (sigOf getterEnv.layout scalarDecl.name [])
  have size : input.length = 4 := by
    simp only [input, Glob.selector, List.length_take, wordBytes_length]; rfl
  have nonempty : input.isEmpty = false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro empty
    rw [empty] at size
    contradiction
  have takeInput : input.take 4 = input := by rw [← size, List.take_length]
  have picked : source.pickGetter frame input = some (scalarDecl, [], .bool) := by
    rw [Glob.pickGetter, getter_candidates]
    simp only [List.find?_cons, nonempty, takeInput, Bool.not_false, Bool.true_and]
    simp only [input, beq_self_eq_true]
  exact DispatchEdge.getter n frame [] [] input scalarDecl [] .bool before initializer
    (.inl (by simp only [Glob.pickFn, getter_functions, List.find?_nil])) picked (by decide)
    (by simp only [size, List.length_nil]; omega) (by decide) rfl

/-- Empty input selects receive although fallback is present, admits nonzero
payment, and uses the actual empty-local body lookup. -/
theorem receive_edge (G : Glob specialEnv) (n : Nat) (before : State specialEnv []) :
    let source := {G with prog := specialSource}
    let program := Program.legacy specialSource
    let paid := {frame with value := ⟨5, by decide⟩}
    DispatchEdge source program (Config.of (n+1) (.dispatch paid [] [] []) before)
      (Config.of n (.modifiers paid true emptyBody (program.body receiveDecl emptyBody (by rfl))
        [] .nil [2, 0] [2, 1] [receiveDecl]) before) := by
  dsimp only
  exact .emptyBody n _ [] [] [] receiveDecl before emptyBody (.inr rfl) rfl rfl
    (by decide) rfl rfl

/-- Nonempty input skips receive and allocates fallback output memory at the
real predecessor horizon, with exactly the calldata reference and new heap. -/
theorem calldata_edge (G : Glob specialEnv) (n : Nat) (before : State specialEnv []) :
    let source := {G with prog := specialSource}
    let program := Program.legacy specialSource
    DispatchEdge source program (Config.of (n+3) (.dispatch frame [] [] [7]) before)
      (Config.of (n+2) (.modifiers frame true dataBody (program.body fallbackDecl dataBody (by rfl))
        [] (.cons (.memRef rfl before.2.heap.next) (.cons (.cdRef rfl 0 1) .nil))
        [2, 0] [2, 1] [fallbackDecl])
        (before.1, {before.2 with heap := (before.2.heap.alloc ⟨.bytes .memory, Data.bytes []⟩).1})) := by
  dsimp only
  apply DispatchEdge.calldataBody (n+2) frame [] [] [7] fallbackDecl before _ dataBody
    (.inl rfl) rfl rfl (by decide) rfl (by decide) rfl
    (.cons (.memRef rfl before.2.heap.next) .nil)
  exact Solidity.Examples.Source.DispatchTraversal.CalldataSpecial.allocation n before
end Fixtures

#print axioms dispatch_refusal_propagates
#print axioms dispatch_named_refusal
#print axioms dispatch_getter_refusal
#print axioms dispatch_empty_body_refusal
#print axioms dispatch_calldata_body_refusal
#print axioms named_dispatch_refusal
#print axioms getter_forwards
#print axioms receive_forwards
#print axioms calldata_forwards
#print axioms getter_payment_reverts
#print axioms getter_exhaustion

end Solidity.Examples.Lowering.Total.ExecutionObservation.RecursiveRefusal.Dispatch
