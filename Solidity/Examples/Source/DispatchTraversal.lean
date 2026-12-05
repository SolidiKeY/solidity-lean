import Solidity.Source.AssumptionV2.DispatchTraversal
import Solidity.Examples.Source.DispatchTraversal.Getter
import Solidity.Examples.Source.DispatchTraversal.EmptySpecial
import Solidity.Examples.Source.DispatchTraversal.CalldataSpecial
import Solidity.Examples.Source.DispatchTraversal.NamedAdmission
import Solidity.Examples.Source.DispatchTraversal.NamedSelectedChild

namespace Solidity.Examples.Source.DispatchTraversal
open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Source.AssumptionV2.Traversal
open Solidity.Roadmap Solidity.Source.EM

/-- A concrete allocation control through actual refusal extraction: the
selected internal child carries the decoded reference and the changed heap. -/
example {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls d) (before : State E []) receipt
    (picked : G.pickFn F ([0, 0, 0, 0] ++ List.replicate 31 0 ++ [32] ++ List.replicate 32 0) = some d)
    (signature : d.fnSig E = some ([.bytes .memory], []))
    (refused : (Config.of (n+1) (.dispatch F path calls
      ([0, 0, 0, 0] ++ List.replicate 31 0 ++ [32] ++ List.replicate 32 0)) before).Refused G program plan receipt) :
    ∃ child, child.Refused G program plan receipt ∧
      child = Config.of n (.internal F true (path ++ [0]) calls d
        (.cons (.memRef rfl before.2.heap.next) .nil : Vals E.layout [.bytes .memory]) [])
        (L0 E, {before.2 with heap := (before.2.heap.alloc ⟨.bytes .memory, Data.bytes []⟩).1}) ∧
      child.fuel + 1 = n+1 ∧ child.before.2.heap.next ≠ before.2.heap.next := by
  obtain ⟨child, edge, childRefused⟩ := dispatch_origin G program plan n F path calls _ before receipt refused
  have childFuel := edge.fuel
  obtain ⟨ps, rs, values, middle, sig, decoded, selected⟩ :=
    named_control G program n F path calls _ d before child picked rfl edge
  rw [signature] at sig
  cases sig
  have evaluated : (AM.lift (decodeArgs
      ((([0, 0, 0, 0] ++ List.replicate 31 0 ++ [32] ++ List.replicate 32 0) : Bytes).drop 4)
      [.bytes .memory] 0)).run before =
      (.ok (.cons (.memRef rfl before.2.heap.next) .nil),
        (before.1, {before.2 with heap := (before.2.heap.alloc ⟨.bytes .memory, Data.bytes []⟩).1})) := rfl
  rw [evaluated] at decoded
  cases decoded
  refine ⟨child, childRefused, selected, childFuel, ?_⟩
  rw [selected]
  exact Nat.succ_ne_self _

/-! Parent integration checks reuse the landed proofs. Lookup and body equations
are production contracts, not manufactured operational edges. These local
controls do not prove lowerLoopsCorrect, aggregate Source acceptance, external
EVM equivalence, or the original parent provenance/freeze/binding obligations.
The missing-signature equation below is defensive: picked_has_signature shows
its premises inconsistent. The one-byte named lookup example is not reused. -/

/-- Parent check of `Getter.refusal_child`. -/
example {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls input d ps r) (before : State E []) (ri : RInit E) receipt
    (skipped : G.pickFn F input = none ∨ input.isEmpty = true)
    (picked : G.pickGetter F input = some (d, ps, r))
    (constant : G.prog.consts d = some ri)
    (refused : (Config.of (n+1) (.dispatch F path calls input) before).Refused G program plan receipt) :
    ∃ child, DispatchEdge G program (Config.of (n+1) (.dispatch F path calls input) before) child ∧
      child = Config.of n (.expression F true (path ++ [1]) calls ri.e) (L0 E, before.2) ∧
      child.fuel + 1 = n+1 ∧ child.Refused G program plan receipt := by
  apply Getter.refusal_child <;> assumption

/-- Parent check of `Getter.expression_refusal`. -/
example {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls input d ps r) (before : State E []) (ri : RInit E) receipt
    (after : State E [])
    (absent : G.pickFn F input = none)
    (picked : G.pickGetter F input = some (d, ps, r)) (payment : F.value.val = 0)
    (length : input.length = 4 + 32 * ps.length)
    (types : (r :: ps).all STy.isValueTy = true)
    (constant : G.prog.consts d = some ri)
    (child : ((family G program plan n).expression F true (path ++ [1]) calls ri.e).run
      (L0 E, before.2) = (.error (.refused receipt), after)) :
    (Config.of (n+1) (.dispatch F path calls input) before).run G program plan =
      (.error (.refused receipt), (before.1, after.2)) := by
  apply Getter.expression_refusal <;> assumption

section EmptyLocalChecks
variable {E : Env} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) (F : Fr) (path : List Nat)
    (calls : List Decl) (d : Decl) (body : RBody E)
    (payment : ¬ (F.value.val ≠ 0 && !d.specialPayable) = true)
    (found : G.prog.body d = some body) (locals : body.locals = [])
include payment

/-- Parent check of `EmptySpecial.receive_refusal`. -/
example (getter : G.pickGetter F [] = none)
    (receive : E.special F.contract .receive = some d) (fallback : Decl)
    (also : E.special F.contract .fallback = some fallback)
    (before : State E []) receipt
    (refused : (Config.of (n+1) (.dispatch F path calls []) before).Refused G program plan receipt) :
    let child := Config.of n (.modifiers F true body (program.body d body found) body.mods
      (locals ▸ L0 E) ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d])) before
    DispatchEdge G program (Config.of (n+1) (.dispatch F path calls []) before) child ∧
      child.Refused G program plan receipt ∧ child.fuel + 1 = n+1 ∧ child.before = before := by
  apply EmptySpecial.receive_refusal <;> assumption

/-- Parent check of `EmptySpecial.empty_fallback_refusal`. -/
example (getter : G.pickGetter F [] = none)
    (receive : E.special F.contract .receive = none)
    (fallback : E.special F.contract .fallback = some d)
    (before : State E []) receipt
    (refused : (Config.of (n+1) (.dispatch F path calls []) before).Refused G program plan receipt) :
    let child := Config.of n (.modifiers F true body (program.body d body found) body.mods
      (locals ▸ L0 E) ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d])) before
    DispatchEdge G program (Config.of (n+1) (.dispatch F path calls []) before) child ∧
      child.Refused G program plan receipt ∧ child.fuel + 1 = n+1 ∧ child.before = before := by
  apply EmptySpecial.empty_fallback_refusal <;> assumption

/-- Parent check of `EmptySpecial.nonempty_fallback_refusal`. -/
example (input : Bytes) (nonempty : input.isEmpty = false)
    (picked : G.pickFn F input = none) (getter : G.pickGetter F input = none)
    (fallback : E.special F.contract .fallback = some d)
    (before : State E []) receipt
    (refused : (Config.of (n+1) (.dispatch F path calls input) before).Refused G program plan receipt) :
    let child := Config.of n (.modifiers F true body (program.body d body found) body.mods
      (locals ▸ L0 E) ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d])) before
    DispatchEdge G program (Config.of (n+1) (.dispatch F path calls input) before) child ∧
      child.Refused G program plan receipt ∧ child.fuel + 1 = n+1 ∧ child.before = before := by
  apply EmptySpecial.nonempty_fallback_refusal <;> assumption

end EmptyLocalChecks

/-- Parent check of `CalldataSpecial.allocation`. -/
example {E} (n : Nat) (before : State E []) :
    (AM.lift (zeroVals (n+2) [.bytes .memory])).run before =
      (.ok (.cons (.memRef rfl before.2.heap.next) .nil),
        (before.1, {before.2 with heap :=
          (before.2.heap.alloc ⟨.bytes .memory, Data.bytes []⟩).1})) := by
  apply CalldataSpecial.allocation <;> assumption

/-- Parent check of `CalldataSpecial.receive_empty`. -/
example {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls d) (before : State E []) receipt (body : RBody E)
    (receive : E.special F.contract .receive = some d)
    (getter : G.pickGetter F [] = none)
    (found : G.prog.body d = some body)
    (locals : body.locals = [.bytes .memory, .bytes .calldata])
    (refused : (Config.of (n+3) (.dispatch F path calls []) before).Refused G program plan receipt) :
    CalldataSpecial.ChildResult G program plan n F path calls [] d before receipt body found locals := by
  apply CalldataSpecial.receive_empty <;> assumption

/-- Parent check of `CalldataSpecial.fallback_empty`. -/
example {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls d) (before : State E []) receipt (body : RBody E)
    (receive : E.special F.contract .receive = none)
    (fallback : E.special F.contract .fallback = some d)
    (getter : G.pickGetter F [] = none)
    (found : G.prog.body d = some body)
    (locals : body.locals = [.bytes .memory, .bytes .calldata])
    (refused : (Config.of (n+3) (.dispatch F path calls []) before).Refused G program plan receipt) :
    CalldataSpecial.ChildResult G program plan n F path calls [] d before receipt body found locals := by
  apply CalldataSpecial.fallback_empty <;> assumption

/-- Parent check of `CalldataSpecial.fallback_nonempty`. -/
example {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls input d) (before : State E []) receipt (body : RBody E)
    (nonempty : input.isEmpty = false)
    (picked : G.pickFn F input = none)
    (fallback : E.special F.contract .fallback = some d)
    (getter : G.pickGetter F input = none)
    (found : G.prog.body d = some body)
    (locals : body.locals = [.bytes .memory, .bytes .calldata])
    (refused : (Config.of (n+3) (.dispatch F path calls input) before).Refused G program plan receipt) :
    CalldataSpecial.ChildResult G program plan n F path calls input d before receipt body found locals := by
  apply CalldataSpecial.fallback_nonempty <;> assumption

/-- Parent check of `NamedAdmission.picked_has_signature`. -/
example {E} (G : Glob E) (F : Fr) (input : Bytes) (d : Decl)
    (picked : G.pickFn F input = some d) : d.fnSig E ≠ none := by
  apply NamedAdmission.picked_has_signature <;> assumption

/-- Parent check of `NamedAdmission.missing_signature`. -/
example {E} (G : Glob E) (callbacks : DispatchCalls G)
    (n F path input d) (before : State E [])
    (picked : G.pickFn F input = some d) (nonempty : input.isEmpty = false)
    (signature : d.fnSig E = none) :
    (DispatchStep.run G F n callbacks path input).run before =
      (.error (.source (.stuck "signature")), before) := by
  apply NamedAdmission.missing_signature <;> assumption

/-- Parent check of `NamedAdmission.nonpayable_value`. -/
example {E} (G : Glob E) (callbacks : DispatchCalls G)
    (n F path input d ps rs) (before : State E [])
    (picked : G.pickFn F input = some d) (nonempty : input.isEmpty = false)
    (signature : d.fnSig E = some (ps, rs))
    (payment : (F.value.val ≠ 0 && d.fnMut != some .payable) = true) :
    (DispatchStep.run G F n callbacks path input).run before =
      (.error (.source (.revert [])), before) := by
  apply NamedAdmission.nonpayable_value <;> assumption

/-- Parent check of `NamedAdmission.short_calldata`. -/
example {E} (G : Glob E) (callbacks : DispatchCalls G)
    (n F path input d ps rs) (before : State E [])
    (picked : G.pickFn F input = some d) (nonempty : input.isEmpty = false)
    (signature : d.fnSig E = some (ps, rs))
    (payment : ¬ (F.value.val ≠ 0 && d.fnMut != some .payable) = true)
    (short : input.length < 4 + 32 * ps.length) :
    (DispatchStep.run G F n callbacks path input).run before =
      (.error (.source (.revert [])), before) := by
  apply NamedAdmission.short_calldata <;> assumption

/-- Parent check of `NamedAdmission.decoder_failure`. -/
example {E} (G : Glob E) (callbacks : DispatchCalls G)
    (n F path input d ps rs) (before after : State E []) (why : Solidity.Source.Halt)
    (picked : G.pickFn F input = some d) (nonempty : input.isEmpty = false)
    (signature : d.fnSig E = some (ps, rs))
    (payment : ¬ (F.value.val ≠ 0 && d.fnMut != some .payable) = true)
    (length : ¬ input.length < 4 + 32 * ps.length)
    (decoded : (decodeArgs (E := E) (input.drop 4) ps 0).run before =
      (.error why, after)) :
    (DispatchStep.run G F n callbacks path input).run before =
      (.error (.source why), after) := by
  apply NamedAdmission.decoder_failure <;> assumption

/-- Parent check of `NamedAdmission.payment_before_length`. -/
example {E} (G : Glob E) (callbacks : DispatchCalls G)
    (n F path d rs) (before : State E [])
    (picked : G.pickFn F (G.selector (sigOf E.layout d.name [.bool])) = some d)
    (signature : d.fnSig E = some ([.bool], rs))
    (payment : (F.value.val ≠ 0 && d.fnMut != some .payable) = true) :
    (G.selector (sigOf E.layout d.name [.bool])).length = 4 ∧
    (G.selector (sigOf E.layout d.name [.bool])).length < 4 + 32 * ([.bool] : List STy).length ∧
    (DispatchStep.run G F n callbacks path (G.selector (sigOf E.layout d.name [.bool]))).run before =
      (.error (.source (.revert [])), before) := by
  apply NamedAdmission.payment_before_length <;> assumption

/-- Parent check of `NamedAdmission.length_before_decoder`. -/
example {E} (G : Glob E) (callbacks : DispatchCalls G)
    (n F path d rs) (before : State E [])
    (picked : G.pickFn F
      ([1, 2, 3, 4] ++ List.replicate 32 0 ++ List.replicate 31 0 ++ [2]) = some d)
    (signature : d.fnSig E = some ([.bytes .memory, .bool, .bool, .bool], rs))
    (payment : ¬ (F.value.val ≠ 0 && d.fnMut != some .payable) = true) :
    (DispatchStep.run G F n callbacks path
      ([1, 2, 3, 4] ++ List.replicate 32 0 ++ List.replicate 31 0 ++ [2])).run before =
      (.error (.source (.revert [])), before) ∧
    (decodeArgs (E := E)
      (List.replicate 32 0 ++ List.replicate 31 0 ++ [2])
      [.bytes .memory, .bool, .bool, .bool] 0).run before =
      (.error (.revert []), (before.1, {before.2 with heap :=
        (before.2.heap.alloc ⟨.bytes .memory, Data.bytes []⟩).1})) := by
  apply NamedAdmission.length_before_decoder <;> assumption

/-- Parent check of `NamedAdmission.allocated_decoder_rejection`. -/
example {E} (G : Glob E) (callbacks : DispatchCalls G)
    (n F path d rs) (before : State E [])
    (picked : G.pickFn F
      ([1, 2, 3, 4] ++ List.replicate 32 0 ++ List.replicate 31 0 ++ [2]) = some d)
    (signature : d.fnSig E = some ([.bytes .memory, .bool], rs))
    (payment : ¬ (F.value.val ≠ 0 && d.fnMut != some .payable) = true) :
    (DispatchStep.run G F n callbacks path
      ([1, 2, 3, 4] ++ List.replicate 32 0 ++ List.replicate 31 0 ++ [2])).run before =
      (.error (.source (.revert [])),
        (before.1, {before.2 with heap :=
          (before.2.heap.alloc ⟨.bytes .memory, Data.bytes []⟩).1})) := by
  apply NamedAdmission.allocated_decoder_rejection <;> assumption

section NamedChecks
open NamedSelectedChild

/-- Parent check of `NamedSelectedChild.inhabited_decode`. -/
example (G : Glob environment) (before : State environment []) :
    let actual := { G with prog := lookupProgram }
    actual.pickFn frame (boolInput actual declaration) = some declaration ∧
    (AM.lift (decodeArgs ((boolInput actual declaration).drop 4) [.bool] 0)).run before =
      (.ok (.cons (.bool false) .nil), before) := by
  apply NamedSelectedChild.inhabited_decode <;> assumption

/-- Parent check of `NamedSelectedChild.recursive_refusal`. -/
example (G : Glob environment) (program : Program G.prog) plan
    (n path calls) (before after : State environment []) receipt
    (body : (G.prog.body (G.dispatchFn frame.contract declaration)).isSome = true)
    (refused : ((family G program plan n).internal frame true (path ++ [0]) calls
      declaration (.cons (.bool false) .nil) []).run (L0 environment, before.2) =
        (.error (.refused receipt), after)) :
    (Config.of (n+1) (.dispatch frame path calls (boolInput G declaration)) before).run
      G program plan = (.error (.refused receipt), after) := by
  apply NamedSelectedChild.recursive_refusal <;> assumption

/-- Parent check of `NamedSelectedChild.bool_refusal_child`. -/
example (G : Glob environment) (program : Program G.prog) plan
    (n path calls) (before : State environment []) receipt
    (body : (G.prog.body (G.dispatchFn frame.contract declaration)).isSome = true)
    (refused : (Config.of (n+1) (.dispatch frame path calls (boolInput G declaration)) before).Refused
      G program plan receipt) :
    let child := Config.of n (.internal frame true (path ++ [0]) calls declaration
      (.cons (.bool false) .nil) []) (L0 environment, before.2)
    child.Refused G program plan receipt ∧ child.fuel + 1 = n+1 ∧
      child.before = (L0 environment, before.2) := by
  apply NamedSelectedChild.bool_refusal_child <;> assumption

/-- Solidity `f(false)` with the landed inhabited lookup program: the body
witness is computed, while the actual recursive refusal remains a premise. -/
example (G : Glob environment) (program : Program lookupProgram) plan
    (n path calls) (before after : State environment []) receipt
    (refused : ((family {G with prog := lookupProgram} program plan n).internal
      frame true (path ++ [0]) calls declaration (.cons (.bool false) .nil) []).run
        (L0 environment, before.2) = (.error (.refused receipt), after)) :
    (Config.of (n+1) (.dispatch frame path calls
      (boolInput {G with prog := lookupProgram} declaration)) before).run
        {G with prog := lookupProgram} program plan = (.error (.refused receipt), after) := by
  exact NamedSelectedChild.recursive_refusal {G with prog := lookupProgram} program plan n path calls before after receipt rfl refused

/-- The same inhabited lookup program fixes the extracted child's complete
entry state and predecessor fuel, retaining the original receipt. -/
theorem inhabited_named_refusal_child (G : Glob environment) (program : Program lookupProgram) plan
    (n path calls) (before : State environment []) receipt
    (refused : (Config.of (n+1) (.dispatch frame path calls
      (boolInput {G with prog := lookupProgram} declaration)) before).Refused
        {G with prog := lookupProgram} program plan receipt) :
    let child := Config.of n (.internal frame true (path ++ [0]) calls declaration
      (.cons (.bool false) .nil) []) (L0 environment, before.2)
    child.Refused {G with prog := lookupProgram} program plan receipt ∧
      child.fuel + 1 = n+1 ∧ child.before = (L0 environment, before.2) := by
  exact NamedSelectedChild.bool_refusal_child {G with prog := lookupProgram} program plan n path calls before receipt rfl refused

/-- Solidity `f(false)`: the actual selector-plus-word calldata is nonempty
and exactly 36 bytes, for any glob. -/
theorem bool_input_size {E} (G : Glob E) (d : Decl) :
    (boolInput G d).length = 36 ∧ (boolInput G d).isEmpty = false := by
  have size : (boolInput G d).length = 36 := by
    simp only [boolInput, List.length_append, List.length_replicate, Glob.selector,
      List.length_take, wordBytes_length]
    rfl
  refine ⟨size, List.isEmpty_eq_false_iff.mpr fun empty => ?_⟩
  rw [empty] at size
  contradiction

/-- Solidity `f(false)` with the inhabited lookup program: the named
`DispatchEdge` is constructed outright, with every gate (lookup, nonempty
calldata, signature, payment, length) and decoding discharged from landed
exports, so this branch edge is reachable rather than conditional. -/
theorem inhabited_named_edge (G : Glob environment) (program : Program lookupProgram)
    (n path calls) (before : State environment []) :
    DispatchEdge {G with prog := lookupProgram} program
      (Config.of (n+1) (.dispatch frame path calls
        (boolInput {G with prog := lookupProgram} declaration)) before)
      (Config.of n (.internal frame true (path ++ [0]) calls declaration
        (.cons (.bool false) .nil) []) (L0 environment, before.2)) := by
  obtain ⟨size, nonempty⟩ := bool_input_size {G with prog := lookupProgram} declaration
  exact .named n frame path calls _ declaration [.bool] [] before before (.cons (.bool false) .nil)
    (NamedSelectedChild.inhabited_decode G before).1 nonempty declaration_signature (by decide)
    (by simp only [size, List.length_cons, List.length_nil]; omega)
    (NamedSelectedChild.inhabited_decode G before).2

/-- Solidity `f(false)`: an actual refusal of the inhabited dispatch is
extracted through the named branch edge itself; the edge target is the exact
selected child, which keeps the original receipt at predecessor fuel. -/
theorem inhabited_named_refusal_edge (G : Glob environment) (program : Program lookupProgram) plan
    (n path calls) (before : State environment []) receipt
    (refused : (Config.of (n+1) (.dispatch frame path calls
      (boolInput {G with prog := lookupProgram} declaration)) before).Refused
        {G with prog := lookupProgram} program plan receipt) :
    ∃ child, DispatchEdge {G with prog := lookupProgram} program
        (Config.of (n+1) (.dispatch frame path calls
          (boolInput {G with prog := lookupProgram} declaration)) before) child ∧
      child = Config.of n (.internal frame true (path ++ [0]) calls declaration
        (.cons (.bool false) .nil) []) (L0 environment, before.2) ∧
      child.Refused {G with prog := lookupProgram} program plan receipt ∧
      child.fuel + 1 = n+1 := by
  obtain ⟨child, edge, childRefused⟩ := dispatch_origin {G with prog := lookupProgram}
    program plan n frame path calls (boolInput {G with prog := lookupProgram} declaration)
    before receipt refused
  obtain ⟨ps, rs, values, middle, signature, decoded, selected⟩ :=
    named_control {G with prog := lookupProgram} program n frame path calls
      (boolInput {G with prog := lookupProgram} declaration) declaration before child
      (NamedSelectedChild.inhabited_decode G before).1
      (bool_input_size {G with prog := lookupProgram} declaration).2 edge
  rw [declaration_signature] at signature
  cases signature
  rw [(NamedSelectedChild.inhabited_decode G before).2] at decoded
  cases decoded
  exact ⟨child, edge, selected, childRefused, edge.fuel⟩

end NamedChecks

end Solidity.Examples.Source.DispatchTraversal
