import Solidity.MachineSpec.Exact
import Solidity.MachineSpec.Lifetime

/-!
# Mutation kills: machine specifications

Each theorem states a property of a definition of `MachineSpec/Basic.lean` or
`MachineSpec/Lifetime.lean` that fails under a one-change mutant of that definition,
although the modules using the definition still checked under it (mutation run of the
protocol in `docs/audits/direction-tools/mutation-run/`).
-/

namespace Solidity.Examples.MutationKills.MachineSpec

open Solidity.MachineSpec Solidity.Lifetime Semantics

variable {m : Machine} {C C' : Contract}

/-! ## What the translation refuses -/

/-- The enum the machine names is declared. -/
theorem enum_declared (h : m.translate C = .ok C') : (lookupBy m.enum C.enums).isSome :=
  (Machine.translate_eq_ok_iff.1 h).1.enumVar.2.2.1

/-- A state fact names members of the enum only. -/
theorem fact_states (h : m.translate C = .ok C') {a : Fact} (ha : a ∈ m.facts) {S : Name}
    (hS : S ∈ a.states) : S ∈ m.states C :=
  (Machine.translate_eq_ok_iff.1 h).1.known ("a state fact", S) <|
    List.mem_append_left _ <| List.mem_append_right _ <|
      List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨S, hS, rfl⟩⟩

/-- Every state is initial or the target of a transition that has a source. -/
theorem state_has_origin (h : m.translate C = .ok C') {S : Name} (hS : S ∈ m.states C) :
    S ∈ m.initial ∨ ∃ l ∈ m.lines, l.2.target = S ∧ ∃ S₀, S₀ ∈ l.2.sources :=
  ((Machine.translate_eq_ok_iff.1 h).1.reached S hS).imp_right fun ⟨l, hl, ht, hs⟩ =>
    ⟨l, hl, ht, List.exists_mem_of_ne_nil _ hs⟩

/-- No parameter of an external function hides the state variable in its clause. -/
theorem param_ne_var (h : m.translate C = .ok C') {f : Name} {d : FunDecl}
    (hd : (f, d) ∈ C.funs) (hf : f ∈ m.external) : ∀ x ∈ d.params, x.1 ≠ m.var := fun x hx =>
  ((Machine.translate_eq_ok_iff.1 h).1.visible (f, d) (List.mem_append_left _
    (List.mem_filter.2 ⟨hd, List.contains_iff_mem.2 hf⟩))).1 x (List.mem_append_left _ hx)

/-- No parameter of an external function has the enum's name. -/
theorem param_ne_enum (h : m.translate C = .ok C') {f : Name} {d : FunDecl}
    (hd : (f, d) ∈ C.funs) (hf : f ∈ m.external) : ∀ x ∈ d.params, x.1 ≠ m.enum :=
  ((Machine.translate_eq_ok_iff.1 h).1.visible (f, d) (List.mem_append_left _
    (List.mem_filter.2 ⟨hd, List.contains_iff_mem.2 hf⟩))).2

/-- No constructor parameter has the name of the state variable or of the enum. -/
theorem constructor_param_ne (h : m.translate C = .ok C') {d : FunDecl} (hd : C.ctor = some d) :
    ∀ x ∈ d.params, x.1 ≠ m.var ∧ x.1 ≠ m.enum := fun x hx =>
  have v := (Machine.translate_eq_ok_iff.1 h).1.visible ("constructor", d)
    (List.mem_append_right _ (by simp [hd]))
  ⟨v.1 x (List.mem_append_left _ hx), v.2 x hx⟩

/-! ## The lifetime reading -/

/-- A clause with `msg.sender`, `msg.value` or `block.timestamp` as an operand of its
outermost operator is not persistent. -/
theorem env_not_persistent {b k : String} (h : (EnvKey.ofParts b k).isSome) (op : BinOp)
    (e : SpecExpr) : ¬ Persistent C (.binop op (.field (.name b) k) e) ∧
      ¬ Persistent C (.binop op e (.field (.name b) k)) := by
  constructor <;> intro p <;> have := p.2 <;> simp [SpecExpr.any, SpecExpr.foldMap, h] at this

section Runs

variable {f : Name} {Γ : NCtx} {pre : Fml C Γ.ctx} {Γ' : Ctx} {P : Prog C Γ.ctx Γ'}
  {before start : State C []} {t : World C}

/-- `f` does not run when no arguments meet what its obligation assumes in `before`,
the state before the payment is booked. -/
theorem no_run_of_requires (he : entry C f = .ok ⟨Γ, pre, Γ', P⟩)
    (no : ∀ H (heap : Heap H) (args : TEnv C H Γ.ctx),
      ¬ holds { before with H, heap, env := args } pre) : ¬ Runs f before start t := by
  rintro ⟨_, _, _, _, he', H, heap, args, hp, -⟩
  cases he.symm.trans he'
  exact no H heap args hp

/-- `f` does not run when its call succeeds for no arguments from `start`, the state
with the payment booked. -/
theorem no_run_of_revert (he : entry C f = .ok ⟨Γ, pre, Γ', P⟩)
    (no : ∀ H (heap : Heap H) (args : TEnv C H Γ.ctx) o,
      P.run { start with H, heap, env := args } ≠ .ok o) : ¬ Runs f before start t := by
  rintro ⟨_, _, _, _, he', H, heap, args, -, o, ho, -⟩
  cases he.symm.trans he'
  exact no H heap args o ho

end Runs

end Solidity.Examples.MutationKills.MachineSpec

/-- info: 'Solidity.Examples.MutationKills.MachineSpec.enum_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.MachineSpec.enum_declared
/-- info: 'Solidity.Examples.MutationKills.MachineSpec.fact_states' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.MachineSpec.fact_states
/-- info: 'Solidity.Examples.MutationKills.MachineSpec.state_has_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.MachineSpec.state_has_origin
/-- info: 'Solidity.Examples.MutationKills.MachineSpec.param_ne_var' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.MachineSpec.param_ne_var
/-- info: 'Solidity.Examples.MutationKills.MachineSpec.param_ne_enum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.MachineSpec.param_ne_enum
/-- info: 'Solidity.Examples.MutationKills.MachineSpec.constructor_param_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.MachineSpec.constructor_param_ne
/-- info: 'Solidity.Examples.MutationKills.MachineSpec.env_not_persistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.MachineSpec.env_not_persistent
/-- info: 'Solidity.Examples.MutationKills.MachineSpec.no_run_of_requires' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.MachineSpec.no_run_of_requires
/-- info: 'Solidity.Examples.MutationKills.MachineSpec.no_run_of_revert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.MachineSpec.no_run_of_revert
