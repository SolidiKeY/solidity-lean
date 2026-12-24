import Solidity.Tools.Goal
import Solidity.MachineSpec.Lifetime

namespace Solidity.Goals

open Solidity.Goal Solidity.MachineSpec Solidity.Lifetime

/-- **The translation is exactly the clauses.** It succeeds on accepted clauses
only, and changes the contract in three places: `VAR \in(all states)` is an
invariant, and so is `VAR \in(S1, S2) -> P` for each `in S1, S2: P`; each external function ensures the disjunction
of its lines' `\old(VAR) \in(S1, S2) && VAR == T`, or `VAR == \old(VAR)` without
a line; the constructor ensures `VAR \in(initial states)`. -/
def machineTranslation : Prop :=
  ∀ (m : Machine) (C : Contract),
    ((∃ C', m.translate C = .ok C') ↔ m.Accepted C) ∧
    ∀ C', m.translate C = .ok C' →
      let VAR : SpecExpr := .name m.var
      let isIn (e : SpecExpr) (Ss : List Name) : SpecExpr :=
        .member .uint e (Ss.map fun S => .field (.name m.enum) S)
      let line (l : Line) : SpecExpr := .binop .and (isIn (.old VAR) l.sources)
        (.binop .eqB VAR (.field (.name m.enum) l.target))
      let post (f : Name) : SpecExpr :=
        match (m.lines.filter (·.1 == f)).map (·.2) with
        | [] => .binop .eqB VAR (.old VAR)
        | l :: ls => ls.foldl (fun e l => .binop .or e (line l)) (line l)
      let ensure (e : SpecExpr) (d : FunDecl) : FunDecl :=
        { d with spec := { d.spec with ensures := d.spec.ensures ++ [e] } }
      C' = { C with
        inv := C.inv ++ isIn VAR (m.states C) ::
          m.facts.map fun a => .imp (isIn VAR a.states) a.holds
        funs := C.funs.map fun (f, d) =>
          (f, if m.external.contains f then ensure (post f) d else d)
        ctor := some (ensure (isIn VAR m.initial) (C.ctor.getD { params := [], body := [] })) }

/-- **The machine over the lifetime.** Premises: `C` is a translated contract;
its invariants read nothing a world forgets between transactions (no
`msg.sender`, `msg.value`, `block.timestamp` or transient variable); the
obligations of the constructor and of every external function are valid; `M`
lists every external function and nothing else, and its successful calls meet
the functions' `requires` and the bound `msg.value < 2^128` their obligations assume.

Then in `M`'s transition system each committed call of `f` moves the state along
one of `f`'s transitions (or keeps it, when `f` has none), and every reachable
world is in a state of the machine and satisfies the facts of that state.
A call that reverts commits nothing, and calls run without callbacks, as in
`Semantics/Lifetime.lean`. -/
def machineLifetime : Prop :=
  ∀ (m : Machine) (C₀ C : Contract) (D A : Type) (M : System C D A) (fn : A → Name),
    m.translate C₀ = .ok C →
    (∀ e ∈ C.inv, Persistent C e) →
    Proved C "constructor" →
    (∀ f ∈ m.external, Proved C f) →
    Interface M m.external fn →
    (∀ s a tx t, Lifetime.Reachable M s → s.accepts tx → M.allowCall s a tx →
      M.run s a tx = .ok t → m.Moves (fn a) s t) ∧
    ∀ s, Lifetime.Reachable M s → ∃ S ∈ m.states C, m.At s S ∧
      ∀ a ∈ m.facts, S ∈ a.states → Sat s a.holds

/-- State-machine specifications: the clauses are translated exactly, and valid
obligations make the contract follow the machine for its whole lifetime. -/
@[goal Solidity.MachineSpec.machine_specs "ms3-machine-lifetime-bridge"]
def machineSpecs : Prop := machineTranslation ∧ machineLifetime

end Solidity.Goals
