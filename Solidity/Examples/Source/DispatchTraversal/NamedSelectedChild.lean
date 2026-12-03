import Solidity.Source.AssumptionV2.DispatchTraversal

/-! Named selected-child controls. These model computations do not establish
aggregate Source provenance, lowerLoopsCorrect, semantic freeze, canonical
binding, or external EVM equivalence. -/
namespace Solidity.Examples.Source.DispatchTraversal.NamedSelectedChild
open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Source.AssumptionV2.Traversal
open Solidity.Roadmap Solidity.Source.EM

/-- Solidity `f(...)`: actual refusal extraction identifies the selected internal
call, its predecessor fuel, decoded arguments, reset locals and decoding state.
The recursive receipt is retained unchanged. -/
theorem selected_origin {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls input d) (before : State E []) receipt
    (picked : G.pickFn F input = some d) (nonempty : input.isEmpty = false)
    (refused : (Config.of (n+1) (.dispatch F path calls input) before).Refused G program plan receipt) :
    ∃ (ps rs : List STy) (values : Vals E.layout ps) (middle : State E []),
      d.fnSig E = some (ps, rs) ∧
      (AM.lift (decodeArgs (input.drop 4) ps 0)).run before = (.ok values, middle) ∧
      (Config.of n (.internal F true (path ++ [0]) calls d values rs)
        (L0 E, middle.2)).Refused G program plan receipt ∧
      (Config.of n (.internal F true (path ++ [0]) calls d values rs)
        (L0 E, middle.2)).fuel + 1 = n+1 := by
  obtain ⟨child, edge, childRefused⟩ :=
    dispatch_origin G program plan n F path calls input before receipt refused
  obtain ⟨ps, rs, values, middle, signature, decoded, selected⟩ :=
    named_control G program n F path calls input d before child picked nonempty edge
  exact ⟨ps, rs, values, middle, signature, decoded, selected ▸ childRefused, rfl⟩

/-- Solidity `f(...)`: after successful decoding, the actual dispatch callback
runs with fresh locals and the decoder's global state. Its refusal bypasses
return encoding and preserves the entire returned global state and receipt;
local unwinding restores the caller's locals. -/
theorem callback_refusal {E} (G : Glob E) (callbacks : DispatchCalls G)
    (n F path input d ps rs) (values : Vals E.layout ps)
    (before middle after : State E []) receipt
    (picked : G.pickFn F input = some d) (nonempty : input.isEmpty = false)
    (signature : d.fnSig E = some (ps, rs))
    (payment : ¬ (F.value.val ≠ 0 && d.fnMut != some .payable) = true)
    (length : ¬ input.length < 4 + 32 * ps.length)
    (decoded : (AM.lift (decodeArgs (input.drop 4) ps 0)).run before = (.ok values, middle))
    (refused : (callbacks.internal (path ++ [0]) d values rs).run (L0 E, middle.2) =
      (.error (.refused receipt), after)) :
    (DispatchStep.run G F n callbacks path input).run before =
      (.error (.refused receipt), after) := by
  have restore : (middle.1, after.2) = after := by
    rcases middle with ⟨locals, state⟩
    rcases after with ⟨next, finalState⟩
    cases locals
    cases next
    rfl
  suffices computed : (DispatchStep.run G F n callbacks path input).run before =
      (.error (.refused receipt), (middle.1, after.2)) by
    simpa only [restore] using computed
  simp only [DispatchStep.run, picked, nonempty, signature, payment, length,
    ↓reduceIte, Bool.false_eq_true, pure_bind]
  rw [AM.run_bind, decoded]
  simp only []
  rw [AM.run_bind]
  simp only [ExceptT.run] at refused
  simp only [AM.sub, ExceptT.run, ExceptT.mk, refused]

/-- Solidity `f(bool)`: calldata uses the actual four-byte selector and a zero
Boolean word, rather than a potentially impossible short lookup premise. -/
def boolInput {E} (G : Glob E) (d : Decl) : Bytes :=
  G.selector (sigOf E.layout d.name [.bool]) ++ List.replicate 32 0

/-- Solidity `f(bool)`: a singleton exposed function with an available dispatch
body is selected by the real lookup contract. -/
theorem bool_selected {E} (G : Glob E) (F : Fr) (d : Decl) (rs : List STy)
    (exposed : E.exposed F.contract = [d])
    (body : (G.prog.body (G.dispatchFn F.contract d)).isSome = true)
    (signature : d.fnSig E = some ([.bool], rs)) :
    G.pickFn F (boolInput G d) = some d := by
  have size : (G.selector (sigOf E.layout d.name [.bool])).length = 4 := by
    simp only [Glob.selector, List.length_take, wordBytes_length]
    rfl
  have selectorPrefix : (boolInput G d).take 4 = G.selector (sigOf E.layout d.name [.bool]) := by
    rw [boolInput, ← size, List.take_left]
  simp [Glob.pickFn, exposed, body, signature, selectorPrefix]

/-- Solidity `f(bool)`: successful decoding yields exactly false and preserves
all state. The selector is discarded at its actual four-byte boundary. -/
theorem bool_decoded {E} (G : Glob E) (d : Decl) (before : State E []) :
    (AM.lift (decodeArgs ((boolInput G d).drop 4) [.bool] 0)).run before =
      (.ok (.cons (.bool false) .nil), before) := by
  have size : (G.selector (sigOf E.layout d.name [.bool])).length = 4 := by
    simp only [Glob.selector, List.length_take, wordBytes_length]
    rfl
  rw [boolInput, ← size, List.drop_left]
  rfl

/-- Solidity `function f(bool b) public {}` supplies an inhabited signature
and exposure fixture; no inconsistent lookup/signature pair is assumed. -/
def declaration : Decl := ⟨.function, "f", some "C", false,
  .function (.ident "f") (.cons (.param (.elem .bool) none (some "b")) .nil)
    (some .pub) none .nil false none .nil (.some (.block .nil))⟩

def environment : Env := ⟨[declaration]⟩

def frame : Fr where
  this := ⟨0, by decide⟩
  sender := ⟨0, by decide⟩
  value := ⟨0, by decide⟩
  static := false
  contract := "C"

/-- The selected Solidity declaration really has the Boolean signature. -/
theorem declaration_signature : declaration.fnSig environment = some ([.bool], []) := rfl

/-- The concrete public member is the sole exposed candidate. -/
theorem declaration_exposed : environment.exposed frame.contract = [declaration] := rfl

/-- Solidity `f(false)`: actual lookup and successful decoding are compatible.
The remaining body premise is exactly the production lookup's body requirement. -/
theorem reachable_decode (G : Glob environment) (before : State environment [])
    (body : (G.prog.body (G.dispatchFn frame.contract declaration)).isSome = true) :
    G.pickFn frame (boolInput G declaration) = some declaration ∧
    (AM.lift (decodeArgs ((boolInput G declaration).drop 4) [.bool] 0)).run before =
      (.ok (.cons (.bool false) .nil), before) :=
  ⟨bool_selected G frame declaration [] declaration_exposed body declaration_signature,
    bool_decoded G declaration before⟩

/-- Solidity `f(false)`: the recursive family is invoked at predecessor fuel,
with the exact selected declaration, false argument, reset locals, and unchanged
decoding state. Its refusal and complete global state return through dispatch. -/
theorem recursive_refusal (G : Glob environment) (program : Program G.prog) plan
    (n path calls) (before after : State environment []) receipt
    (body : (G.prog.body (G.dispatchFn frame.contract declaration)).isSome = true)
    (refused : ((family G program plan n).internal frame true (path ++ [0]) calls
      declaration (.cons (.bool false) .nil) []).run (L0 environment, before.2) =
        (.error (.refused receipt), after)) :
    (Config.of (n+1) (.dispatch frame path calls (boolInput G declaration)) before).run
      G program plan = (.error (.refused receipt), after) := by
  have size : (boolInput G declaration).length = 36 := by
    simp only [boolInput, List.length_append, List.length_replicate, Glob.selector,
      List.length_take, wordBytes_length]
    rfl
  have nonempty : (boolInput G declaration).isEmpty = false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro empty
    rw [empty] at size
    contradiction
  change (DispatchStep.run G frame n ((family G program plan n).dispatchCalls G program frame calls)
    path (boolInput G declaration)).run before = _
  apply callback_refusal G _ n frame path _ declaration [.bool] []
    (.cons (.bool false) .nil) before before after receipt
    (reachable_decode G before body).1 nonempty declaration_signature
    (by decide) (by simp only [size, List.length_cons, List.length_nil]; omega)
    (bool_decoded G declaration before)
  exact refused

/-- Solidity `f(false)`: extraction from an actual dispatch refusal fixes the
concrete declaration, predecessor fuel, false argument and entire child entry
state. This uses actual refusal extraction, not a supplied operational edge. -/
theorem bool_refusal_child (G : Glob environment) (program : Program G.prog) plan
    (n path calls) (before : State environment []) receipt
    (body : (G.prog.body (G.dispatchFn frame.contract declaration)).isSome = true)
    (refused : (Config.of (n+1) (.dispatch frame path calls (boolInput G declaration)) before).Refused
      G program plan receipt) :
    let child := Config.of n (.internal frame true (path ++ [0]) calls declaration
      (.cons (.bool false) .nil) []) (L0 environment, before.2)
    child.Refused G program plan receipt ∧ child.fuel + 1 = n+1 ∧
      child.before = (L0 environment, before.2) := by
  have size : (boolInput G declaration).length = 36 := by
    simp only [boolInput, List.length_append, List.length_replicate, Glob.selector,
      List.length_take, wordBytes_length]
    rfl
  have nonempty : (boolInput G declaration).isEmpty = false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro empty
    rw [empty] at size
    contradiction
  obtain ⟨ps, rs, values, middle, signature, decoded, propagated, fuel⟩ :=
    selected_origin G program plan n frame path calls _ declaration before receipt
      (reachable_decode G before body).1 nonempty refused
  rw [declaration_signature] at signature
  cases signature
  rw [bool_decoded] at decoded
  cases decoded
  exact ⟨propagated, fuel, rfl⟩

/-- An inhabited model program supplies the lookup body requirement. The
Boolean parameter remains in the empty body's locals; no source-elaboration or
aggregate-program certificate is asserted by this fixture. -/
def lookupProgram : Solidity.Source.Program environment where
  body _ := some ⟨[.bool], [], false, [.bool], [.bool], .nil, []⟩
  consts _ := none
  inits _ := []
  ctor _ := none
  ctorLocals _ := []
  baseArgs _ := []
  contracts := ["C"]

/-- The selected lookup and successful decoding premises are jointly inhabited
for every fixed hash and pipeline: replacing the program gives a concrete body. -/
theorem inhabited_decode (G : Glob environment) (before : State environment []) :
    let actual := { G with prog := lookupProgram }
    actual.pickFn frame (boolInput actual declaration) = some declaration ∧
    (AM.lift (decodeArgs ((boolInput actual declaration).drop 4) [.bool] 0)).run before =
      (.ok (.cons (.bool false) .nil), before) := by
  exact reachable_decode _ before rfl

end Solidity.Examples.Source.DispatchTraversal.NamedSelectedChild
