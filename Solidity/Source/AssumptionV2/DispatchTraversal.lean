import Solidity.Source.AssumptionV2.Provenance

/-! Local extraction of the recursive child selected by actual dispatch.
This does not assert aggregate root-to-site provenance. -/
namespace Solidity.Source.AssumptionV2.Traversal
open Solidity.Roadmap Solidity.Source.EM

/-- The special declaration selected by Source, including receive precedence. -/
def selectedSpecial {E : Env} (F : Fr) (input : Bytes) : Option Decl :=
  if input.isEmpty then (E.special F.contract .receive).orElse fun _ => E.special F.contract .fallback
  else E.special F.contract .fallback

/-- Branch-specific operational prefixes, with the exact successor locals and state. -/
inductive DispatchEdge {E} (G : Glob E) (program : Program G.prog) : Config E → Config E → Prop where
  | named (n F path calls input d ps rs) (before middle : State E []) (values : Vals E.layout ps)
      (picked : G.pickFn F input = some d) (nonempty : input.isEmpty = false)
      (signature : d.fnSig E = some (ps, rs))
      (payment : ¬ (F.value.val ≠ 0 && d.fnMut != some .payable) = true)
      (length : ¬ input.length < 4 + 32 * ps.length)
      (decoded : (AM.lift (decodeArgs (input.drop 4) ps 0)).run before = (.ok values, middle)) :
      DispatchEdge G program (Config.of (n+1) (.dispatch F path calls input) before)
        (Config.of n (.internal F true (path ++ [0]) calls d values rs) (L0 E, middle.2))
  | getter (n F path calls input d ps r) (before : State E []) (ri : RInit E)
      (skipped : G.pickFn F input = none ∨ input.isEmpty = true)
      (picked : G.pickGetter F input = some (d, ps, r))
      (payment : ¬ F.value.val ≠ 0) (length : ¬ input.length < 4 + 32 * ps.length)
      (valueTypes : ¬ (!((r :: ps).all STy.isValueTy)) = true)
      (constant : G.prog.consts d = some ri) :
      DispatchEdge G program (Config.of (n+1) (.dispatch F path calls input) before)
        (Config.of n (.expression F true (path ++ [1]) calls ri.e) (L0 E, before.2))
  | emptyBody (n F path calls input d) (before : State E []) (body : RBody E)
      (skipped : G.pickFn F input = none ∨ input.isEmpty = true)
      (getter : G.pickGetter F input = none) (special : selectedSpecial (E := E) F input = some d)
      (payment : ¬ (F.value.val ≠ 0 && !d.specialPayable) = true)
      (found : G.prog.body d = some body) (locals : body.locals = []) :
      DispatchEdge G program (Config.of (n+1) (.dispatch F path calls input) before)
        (Config.of n (.modifiers F true body (program.body d body found) body.mods
          (locals ▸ L0 E) ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d])) before)
  | calldataBody (n F path calls input d) (before middle : State E []) (body : RBody E)
      (skipped : G.pickFn F input = none ∨ input.isEmpty = true)
      (getter : G.pickGetter F input = none) (special : selectedSpecial (E := E) F input = some d)
      (payment : ¬ (F.value.val ≠ 0 && !d.specialPayable) = true)
      (found : G.prog.body d = some body) (nonempty : ¬ body.locals = [])
      (locals : body.locals = [.bytes .memory, .bytes .calldata])
      (out : Vals E.layout [.bytes .memory])
      (allocated : (AM.lift (zeroVals n [.bytes .memory])).run before = (.ok out, middle)) :
      DispatchEdge G program (Config.of (n+1) (.dispatch F path calls input) before)
        (Config.of n (.modifiers F true body (program.body d body found) body.mods
          (locals ▸ out.onto ((Vals.cons (.cdRef rfl 0 input.length) .nil).onto (L0 E)))
          ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d])) middle)

theorem DispatchEdge.fuel {E G program} {parent child : Config E}
    (edge : DispatchEdge G program parent child) : child.fuel + 1 = parent.fuel := by
  cases edge <;> rfl

local macro "primitive_refusal" : tactic => `(tactic|
  repeat' first
    | exact RefusalInvariant.lift _
    | exact RefusalInvariant.pure _
    | exact RefusalInvariant.halt _
    | refine RefusalInvariant.bind ?_ (fun _ => ?_)
    | split)

private theorem named_origin {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls input d) (before : State E []) receipt
    (picked : G.pickFn F input = some d) (nonempty : input.isEmpty = false)
    (refused : ((DispatchStep.run G F n ((family G program plan n).dispatchCalls G program F calls)
      path input).run before).1 = .error (.refused receipt)) :
    ∃ child, DispatchEdge G program (Config.of (n+1) (.dispatch F path calls input) before) child ∧
      child.Refused G program plan receipt := by
  simp only [DispatchStep.run, picked, nonempty, Family.dispatchCalls] at refused
  split at refused
  · rename_i ps rs signature
    split at refused
    · cases refused
    · rename_i payment
      split at refused
      · cases refused
      · rename_i length
        simp only [pure_bind] at refused
        rcases bind_origin _ _ before receipt refused with impossible | ⟨values, middle, decoded, tail⟩
        · exact False.elim (RefusalInvariant.lift (P := fun _ => False) _ _ _ impossible)
        · rcases bind_origin _ _ middle receipt tail with child | ⟨result, after, _, impossible⟩
          · refine ⟨Config.of n (.internal F true (path ++ [0]) calls d values rs) (L0 E, middle.2), ?_, ?_⟩
            · exact .named n F path calls input d ps rs before middle values picked nonempty signature payment length decoded
            · exact sub_origin _ _ _ _ child
          · exact False.elim ((show RefusalInvariant (fun _ => False) _ from by primitive_refusal) after receipt impossible)
  · cases refused

private theorem skipped_origin {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls input) (before : State E []) receipt
    (skipped : G.pickFn F input = none ∨ input.isEmpty = true)
    (refused : ((DispatchStep.run G F n ((family G program plan n).dispatchCalls G program F calls)
      path input).run before).1 = .error (.refused receipt)) :
    ∃ child, DispatchEdge G program (Config.of (n+1) (.dispatch F path calls input) before) child ∧
      child.Refused G program plan receipt := by
  simp only [DispatchStep.run, Family.dispatchCalls, Family.bodyCall] at refused
  split at refused
  · rename_i d picked nonempty
    rcases skipped with absent | empty
    · simp [picked] at absent
    · simp [nonempty] at empty
  · split at refused
    · rename_i d ps r getter
      split at refused
      · cases refused
      · rename_i payment
        split at refused
        · cases refused
        · rename_i length
          split at refused
          · cases refused
          · rename_i valueTypes
            simp only [pure_bind] at refused
            split at refused
            · rename_i ri constant
              rcases bind_origin _ _ before receipt refused with child | ⟨result, after, _, impossible⟩
              · refine ⟨Config.of n (.expression F true (path ++ [1]) calls ri.e) (L0 E, before.2), ?_, ?_⟩
                · exact .getter n F path calls input d ps r before ri skipped getter payment length valueTypes constant
                · exact sub_origin _ _ _ _ child
              · exact False.elim ((show RefusalInvariant (fun _ => False) _ from by primitive_refusal) after receipt impossible)
            · exact False.elim ((show RefusalInvariant (fun _ => False) _ from by primitive_refusal) before receipt refused)
            · cases refused
    · rename_i getter
      split at refused
      · rename_i d special
        split at refused
        · cases refused
        · rename_i payment
          simp only [pure_bind] at refused
          split at refused
          · rename_i body found
            split at refused
            · rename_i locals
              rcases bind_origin _ _ before receipt refused with child | ⟨result, after, _, impossible⟩
              · refine ⟨Config.of n (.modifiers F true body (program.body d body found) body.mods
                  (locals ▸ L0 E) ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d])) before, ?_, ?_⟩
                · exact .emptyBody n F path calls input d before body skipped getter special payment found locals
                · simpa only [Config.Refused, Config.run, Config.of, Invocation.run] using child
              · cases impossible
            · rename_i nonempty
              split at refused
              · rename_i locals
                rcases bind_origin _ _ before receipt refused with impossible | ⟨out, middle, allocated, tail⟩
                · exact False.elim (RefusalInvariant.lift (P := fun _ => False) _ _ _ impossible)
                · rcases bind_origin _ _ middle receipt tail with child | ⟨result, after, _, impossible⟩
                  · refine ⟨Config.of n (.modifiers F true body (program.body d body found) body.mods
                      (locals ▸ out.onto ((Vals.cons (.cdRef rfl 0 input.length) .nil).onto (L0 E)))
                      ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d])) middle, ?_, ?_⟩
                    · exact .calldataBody n F path calls input d before middle body skipped getter special payment found nonempty locals out allocated
                    · simpa only [Config.Refused, Config.run, Config.of, Invocation.run] using child
                  · exact False.elim ((show RefusalInvariant (fun _ => False) _ from by primitive_refusal) after receipt impossible)
              · cases refused
          · cases refused
      · cases refused

/-- Every actual dispatch refusal propagates from its selected predecessor-fuel
child, retaining the same receipt and the concrete operational prefix. -/
theorem dispatch_origin {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls input) (before : State E []) receipt
    (refused : (Config.of (n+1) (.dispatch F path calls input) before).Refused G program plan receipt) :
    ∃ child, DispatchEdge G program (Config.of (n+1) (.dispatch F path calls input) before) child ∧
      child.Refused G program plan receipt := by
  change ((DispatchStep.run G F n ((family G program plan n).dispatchCalls G program F calls) path input).run before).1 = _ at refused
  cases picked : G.pickFn F input with
  | none => exact skipped_origin G program plan n F path calls input before receipt (.inl picked) refused
  | some d => cases empty : input.isEmpty with
    | false => exact named_origin G program plan n F path calls input d before receipt picked empty refused
    | true => exact skipped_origin G program plan n F path calls input before receipt (.inr empty) refused

/-- A named selection excludes getter/special successors and fixes both the
callee inputs and the state produced by actual decoding. -/
theorem named_control {E} (G : Glob E) (program : Program G.prog)
    (n F path calls input d) (before : State E []) (child : Config E)
    (picked : G.pickFn F input = some d) (nonempty : input.isEmpty = false)
    (edge : DispatchEdge G program (Config.of (n+1) (.dispatch F path calls input) before) child) :
    ∃ (ps rs : List STy) (values : Vals E.layout ps) (middle : State E []),
      d.fnSig E = some (ps, rs) ∧
      (AM.lift (decodeArgs (input.drop 4) ps 0)).run before = (.ok values, middle) ∧
      child = Config.of n (.internal F true (path ++ [0]) calls d values rs) (L0 E, middle.2) := by
  cases edge with
  | named _ _ _ _ _ _ ps rs _ middle values selected _ signature _ _ decoded =>
    have same : _ := Option.some.inj (selected.symm.trans picked)
    subst d
    exact ⟨ps, rs, values, middle, signature, decoded, rfl⟩
  | getter _ _ _ _ _ _ _ _ _ _ skipped =>
    rcases skipped with absent | empty
    · simp [picked] at absent
    · simp [nonempty] at empty
  | emptyBody _ _ _ _ _ _ _ _ skipped =>
    rcases skipped with absent | empty
    · simp [picked] at absent
    · simp [nonempty] at empty
  | calldataBody _ _ _ _ _ _ _ _ _ skipped =>
    rcases skipped with absent | empty
    · simp [picked] at absent
    · simp [nonempty] at empty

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

end Solidity.Source.AssumptionV2.Traversal
