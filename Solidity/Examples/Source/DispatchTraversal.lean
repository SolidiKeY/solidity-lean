import Solidity.Source.AssumptionV2.DispatchTraversal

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

/-- A constant getter refusal selects its initializer expression, at predecessor
fuel and with the original global state and unchanged refusal receipt. -/
example {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls input d ps r) (before : State E []) (ri : RInit E) receipt
    (absent : G.pickFn F input = none)
    (getter : G.pickGetter F input = some (d, ps, r))
    (constant : G.prog.consts d = some ri)
    (refused : (Config.of (n+1) (.dispatch F path calls input) before).Refused G program plan receipt) :
    ∃ child, child.Refused G program plan receipt ∧
      child = Config.of n (.expression F true (path ++ [1]) calls ri.e) (L0 E, before.2) ∧
      child.fuel + 1 = n+1 := by
  obtain ⟨child, edge, childRefused⟩ :=
    dispatch_origin G program plan n F path calls input before receipt refused
  have fuel := edge.fuel
  refine ⟨child, childRefused, ?_, fuel⟩
  cases edge with
  | named => simp_all
  | getter =>
    grind
  | emptyBody => simp_all
  | calldataBody => simp_all

/-- Actual special dispatch with no locals retains the selected modifiers child
and the entire incoming state; a supplied edge is not an input to this control. -/
private theorem empty_special {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls input d) (before : State E []) (body : RBody E) receipt
    (skip : G.pickFn F input = none ∨ input.isEmpty = true)
    (getter : G.pickGetter F input = none)
    (special : selectedSpecial (E := E) F input = some d)
    (found : G.prog.body d = some body) (locals : body.locals = [])
    (refused : (Config.of (n+1) (.dispatch F path calls input) before).Refused G program plan receipt) :
    (Config.of n (.modifiers F true body (program.body d body found) body.mods
      (locals ▸ L0 E) ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d])) before).Refused
      G program plan receipt := by
  obtain ⟨child, edge, childRefused⟩ :=
    dispatch_origin G program plan n F path calls input before receipt refused
  cases edge <;> grind

/-- Empty calldata selects receive before fallback, through actual dispatch. -/
example {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls d) (before : State E []) (body : RBody E) receipt
    (receive : E.special F.contract .receive = some d)
    (found : G.prog.body d = some body) (locals : body.locals = [])
    (refused : (Config.of (n+1) (.dispatch F path calls []) before).Refused G program plan receipt) :
    (Config.of n (.modifiers F true body (program.body d body found) body.mods
      (locals ▸ L0 E) ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d])) before).Refused
      G program plan receipt := by
  exact empty_special G program plan n F path calls [] d before body receipt
    (.inr rfl) (by simp [Glob.pickGetter]) (by simp [selectedSpecial, receive]) found locals refused

/-- With no receive, empty calldata selects fallback through actual dispatch. -/
example {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls d) (before : State E []) (body : RBody E) receipt
    (receive : E.special F.contract .receive = none)
    (fallback : E.special F.contract .fallback = some d)
    (found : G.prog.body d = some body) (locals : body.locals = [])
    (refused : (Config.of (n+1) (.dispatch F path calls []) before).Refused G program plan receipt) :
    (Config.of n (.modifiers F true body (program.body d body found) body.mods
      (locals ▸ L0 E) ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d])) before).Refused
      G program plan receipt := by
  exact empty_special G program plan n F path calls [] d before body receipt
    (.inr rfl) (by simp [Glob.pickGetter]) (by simp [selectedSpecial, receive, fallback]) found locals refused

/-- Nonempty unmatched calldata selects fallback even when receive exists. -/
example {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls d) (before : State E []) (body : RBody E) receipt
    (absent : G.pickFn F [1] = none) (getter : G.pickGetter F [1] = none)
    (fallback : E.special F.contract .fallback = some d)
    (found : G.prog.body d = some body) (locals : body.locals = [])
    (refused : (Config.of (n+1) (.dispatch F path calls [1]) before).Refused G program plan receipt) :
    (Config.of n (.modifiers F true body (program.body d body found) body.mods
      (locals ▸ L0 E) ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d])) before).Refused
      G program plan receipt := by
  exact empty_special G program plan n F path calls [1] d before body receipt
    (.inl absent) getter (by simp [selectedSpecial, fallback]) found locals refused

/-- The two-local fallback allocates the empty memory result and binds the
whole calldata slice before selecting the modifiers child with the same receipt. -/
example {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls d) (before : State E []) (body : RBody E) receipt
    (absent : G.pickFn F [1] = none) (getter : G.pickGetter F [1] = none)
    (fallback : E.special F.contract .fallback = some d)
    (found : G.prog.body d = some body)
    (locals : body.locals = [.bytes .memory, .bytes .calldata])
    (refused : (Config.of (n+3) (.dispatch F path calls [1]) before).Refused G program plan receipt) :
    ∃ child, child.Refused G program plan receipt ∧
      child = Config.of (n+2) (.modifiers F true body (program.body d body found) body.mods
        (locals ▸ (Vals.cons (.memRef rfl before.2.heap.next) .nil).onto
          ((Vals.cons (.cdRef rfl 0 1) .nil).onto (L0 E)))
        ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d]))
        (before.1, {before.2 with heap := (before.2.heap.alloc ⟨.bytes .memory, Data.bytes []⟩).1}) ∧
      child.fuel + 1 = n+3 ∧ child.before.2.heap.next ≠ before.2.heap.next := by
  obtain ⟨child, edge, childRefused⟩ :=
    dispatch_origin G program plan (n+2) F path calls [1] before receipt refused
  have fuel := edge.fuel
  have allocated : (AM.lift (zeroVals (n+2) [.bytes .memory])).run before =
      (.ok (.cons (.memRef rfl before.2.heap.next) .nil),
        (before.1, {before.2 with heap := (before.2.heap.alloc ⟨.bytes .memory, Data.bytes []⟩).1})) := rfl
  have special : selectedSpecial (E := E) F [1] = some d := by
    simp [selectedSpecial, fallback]
  have selected : child = Config.of (n+2) (.modifiers F true body (program.body d body found) body.mods
        (locals ▸ (Vals.cons (.memRef rfl before.2.heap.next) .nil).onto
          ((Vals.cons (.cdRef rfl 0 1) .nil).onto (L0 E)))
        ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d]))
        (before.1, {before.2 with heap := (before.2.heap.alloc ⟨.bytes .memory, Data.bytes []⟩).1}) := by
    cases edge <;> grind
  refine ⟨child, childRefused, selected, fuel, ?_⟩
  rw [selected]
  exact Nat.succ_ne_self _

/-- A declaration without a function signature is not selected by actual lookup. -/
example {E} (G : Glob E) (F : Fr) input d
    (exposed : E.exposed F.contract = [d]) (signature : d.fnSig E = none) :
    G.pickFn F input = none := by
  simp [Glob.pickFn, exposed, signature]

/-- Named payment rejects a length-sufficient input before decoding/callbacks. -/
example {E} (G : Glob E) (F : Fr) n (ops : DispatchCalls G) path d rs
    (picked : G.pickFn F [0, 0, 0, 0] = some d) (signature : d.fnSig E = some ([], rs))
    (payment : (F.value.val ≠ 0 && d.fnMut != some .payable) = true) :
    DispatchStep.run G F n ops path [0, 0, 0, 0] = AM.halt (.revert []) := by
  simp only [DispatchStep.run, picked, List.isEmpty_cons, signature, payment, if_true]
  rfl

/-- A short named input stops before decoding, even with zero payment. -/
example {E} (G : Glob E) (F : Fr) n (ops : DispatchCalls G) path d ps rs
    (picked : G.pickFn F [1] = some d) (signature : d.fnSig E = some (ps, rs))
    (zero : F.value.val = 0) :
    DispatchStep.run G F n ops path [1] = AM.halt (.revert []) := by
  have short : 1 < 4 + 32 * ps.length := by omega
  simp [DispatchStep.run, picked, signature, zero, short, AM.halt]

/-- A full-length Boolean word of two reaches decoding and reverts before
any callback, retaining the entire state. -/
example {E} (G : Glob E) (F : Fr) n (ops : DispatchCalls G) path d
    (before : State E [])
    (picked : G.pickFn F ([0, 0, 0, 0] ++ List.replicate 31 0 ++ [2]) = some d)
    (signature : d.fnSig E = some ([.bool], [])) (zero : F.value.val = 0) :
    (DispatchStep.run G F n ops path
      ([0, 0, 0, 0] ++ List.replicate 31 0 ++ [2])).run before =
      (.error (.source (.revert [])), before) := by
  have nonempty : ([0, 0, 0, 0] ++ List.replicate 31 0 ++ [2] : Bytes).isEmpty = false := rfl
  simp only [DispatchStep.run, picked, nonempty, signature, zero]
  rfl

/-- Getter payment rejection rejects a length-sufficient input. -/
example {E} (G : Glob E) (F : Fr) n (ops : DispatchCalls G) path d r
    (absent : G.pickFn F [0, 0, 0, 0] = none) (getter : G.pickGetter F [0, 0, 0, 0] = some (d, [], r))
    (payment : F.value.val ≠ 0) :
    DispatchStep.run G F n ops path [0, 0, 0, 0] = AM.halt (.revert []) := by
  simp only [DispatchStep.run, absent, getter]
  rw [if_pos payment]
  rfl

/-- A zero-payment short getter input fails before constant lookup. -/
example {E} (G : Glob E) (F : Fr) n (ops : DispatchCalls G) path d ps r
    (absent : G.pickFn F [1] = none) (getter : G.pickGetter F [1] = some (d, ps, r))
    (zero : F.value.val = 0) :
    DispatchStep.run G F n ops path [1] = AM.halt (.revert []) := by
  have short : 1 < 4 + 32 * ps.length := by omega
  simp [DispatchStep.run, absent, getter, zero, short, AM.halt]

/-- An unmatched nonempty input with no fallback reverts before body lookup. -/
example {E} (G : Glob E) (F : Fr) n (ops : DispatchCalls G) path
    (absent : G.pickFn F [1] = none) (getter : G.pickGetter F [1] = none)
    (fallback : E.special F.contract .fallback = none) :
    DispatchStep.run G F n ops path [1] = AM.halt (.revert []) := by
  simp [DispatchStep.run, absent, getter, fallback]

/-- Special payment rejection precedes body lookup. -/
example {E} (G : Glob E) (F : Fr) n (ops : DispatchCalls G) path d
    (absent : G.pickFn F [1] = none) (getter : G.pickGetter F [1] = none)
    (fallback : E.special F.contract .fallback = some d)
    (payment : (F.value.val ≠ 0 && !d.specialPayable) = true) :
    DispatchStep.run G F n ops path [1] = AM.halt (.revert []) := by
  simp only [DispatchStep.run, absent, getter, List.isEmpty_cons, Bool.false_eq_true, if_false, fallback, payment, if_true]
  rfl

/-- An admitted special declaration with no body reports the original error. -/
example {E} (G : Glob E) (F : Fr) n (ops : DispatchCalls G) path d
    (absent : G.pickFn F [1] = none) (getter : G.pickGetter F [1] = none)
    (fallback : E.special F.contract .fallback = some d)
    (zero : F.value.val = 0) (missing : G.prog.body d = none) :
    DispatchStep.run G F n ops path [1] = AM.halt (.stuck "special function without a body") := by
  simp [DispatchStep.run, absent, getter, fallback, zero]
  split <;> simp_all

/-- Unsupported special locals retain the original signature failure and do
not reach either supported body callback. -/
example {E} (G : Glob E) (F : Fr) n (ops : DispatchCalls G) path d (body : RBody E)
    (absent : G.pickFn F [1] = none) (getter : G.pickGetter F [1] = none)
    (fallback : E.special F.contract .fallback = some d)
    (zero : F.value.val = 0) (found : G.prog.body d = some body)
    (nonempty : body.locals ≠ [])
    (unsupported : body.locals ≠ [.bytes .memory, .bytes .calldata]) :
    DispatchStep.run G F n ops path [1] =
      AM.halt (.stuck "fallback with this signature is not modelled") := by
  simp [DispatchStep.run, absent, getter, fallback, zero]
  split <;> simp_all

/-- Actual lookup selects a single matching getter after excluding named calls. -/
example {E} (G : Glob E) (F : Fr) d
    (exposed : E.exposed F.contract = [])
    (getters : E.getters F.contract = [(d, [], .bool)])
    (selector : G.selector (sigOf E.layout d.name []) = [0, 0, 0, 0]) :
    G.pickFn F [0, 0, 0, 0] = none ∧
      G.pickGetter F [0, 0, 0, 0] = some (d, [], .bool) := by
  simp [Glob.pickFn, Glob.pickGetter, exposed, getters, selector]

/-- A full-length getter with a non-value result rejects before constant lookup. -/
example {E} (G : Glob E) (F : Fr) n (ops : DispatchCalls G) path d
    (absent : G.pickFn F [0, 0, 0, 0] = none)
    (getter : G.pickGetter F [0, 0, 0, 0] = some (d, [], .bytes .memory))
    (zero : F.value.val = 0) :
    DispatchStep.run G F n ops path [0, 0, 0, 0] =
      AM.halt (.stuck "getter of this type is not modelled") := by
  simp only [DispatchStep.run, absent, getter, zero]
  rfl

/-- An admitted value getter without a constant or variable type retains the
original error; these action equalities hold for every state and callback. -/
example {E} (G : Glob E) (F : Fr) n (ops : DispatchCalls G) path d
    (absent : G.pickFn F [0, 0, 0, 0] = none)
    (getter : G.pickGetter F [0, 0, 0, 0] = some (d, [], .bool))
    (zero : F.value.val = 0) (constant : G.prog.consts d = none)
    (variableType : d.varTy E = none) :
    DispatchStep.run G F n ops path [0, 0, 0, 0] = AM.halt (.stuck "getter type") := by
  simp [DispatchStep.run, absent, getter, zero, constant, variableType, STy.isValueTy, STy.oneWord]

end Solidity.Examples.Source.DispatchTraversal
