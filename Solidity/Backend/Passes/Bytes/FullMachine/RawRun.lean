import Solidity.Backend.Passes.Bytes.FullMachine.Effect

/-!
# Finite trace composition without a completion policy

The iterator preserves early terminal observations and outer refusal. A zero
step budget returns continuation, never failure or successful termination.
It is generic so a later checked step can reuse it. Raw execution below still
has no stack-cap, rollback, global fault or STOP/end-PC policy.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

def resume {S O : Type} (next : S → Option (S × Option O))
    (result : S × Option O) : Option (S × Option O) :=
  match result.2 with
  | none => next result.1
  | some _ => some result

def runFor {S O : Type} (next : S → Option (S × Option O)) :
    Nat → S → Option (S × Option O)
  | 0, s => some (s, none)
  | n + 1, s => (next s).bind (resume (runFor next n))

/-- Exact composition, including refusal and every early terminal result. -/
theorem runFor_add {S O : Type} (next : S → Option (S × Option O))
    (n m : Nat) (s : S) :
    runFor next (n + m) s = (runFor next n s).bind (resume (runFor next m)) := by
  induction n generalizing s with
  | zero => simp only [Nat.zero_add, runFor, Option.bind_some, resume]
  | succ n ih =>
      rw [Nat.succ_add]
      change (next s).bind (resume (runFor next (n + m))) =
        ((next s).bind (resume (runFor next n))).bind (resume (runFor next m))
      cases first : next s with
      | none => simp only [first, Option.bind_none]
      | some result =>
          obtain ⟨t, outcome⟩ := result
          cases outcome with
          | none => simpa only [first, Option.bind_some, resume] using ih t
          | some outcome => simp only [first, Option.bind_some, resume]

theorem runFor_terminal {S O : Type} (next : S → Option (S × Option O))
    (s t : S) (outcome : O) (n : Nat) (halt : next s = some (t, some outcome)) :
    runFor next (n + 1) s = some (t, some outcome) := by
  simp only [runFor, halt, Option.bind_some, resume]

def advance (n : Nat) (code : List UInt8) (s : State) := runFor (step code) n s

/-- Arbitrarily long raw continuation prefixes; not yet checked EVM divergence. -/
def ContinuesForever (code : List UInt8) (s : State) : Prop :=
  ∀ n, ∃ t, advance n code s = some (t, none)

#print axioms runFor_add
#print axioms runFor_terminal

end Solidity.Backend.Passes.Bytes.FullMachine.V2
