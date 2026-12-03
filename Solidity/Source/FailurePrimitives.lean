import Solidity.Source.Machine

namespace Solidity.Source.FailureExecution
open EM
variable {E : Env} {Γ : RCtx}

def check (plan : RuntimePlan) : EM E Γ Unit :=
  match plan with
  | none => pure ()
  | some _ => do
    let cursor := (← st).resource
    match cursor.stop? with
    | none => pure ()
    | some stop =>
      modSt fun s => { s with resource := { cursor with pending := some stop } }
      halt (.revert [])

example : check (E := E) (Γ := Γ) none = pure (f := EM E Γ) (α := Unit) () := rfl

def pending (plan : RuntimePlan) : EM E Γ Bool :=
  match plan with
  | none => pure false
  | some _ => do return (← st).resource.pending.isSome

example : pending (E := E) (Γ := Γ) none = pure (f := EM E Γ) (α := Bool) false := rfl

abbrev preflight {α : Type} (plan : RuntimePlan) (body : EM E Γ α) : EM E Γ α :=
  match plan with
  | none => body
  | some _ => do check plan; body

example {α : Type} (body : EM E Γ α) : preflight (E := E) (Γ := Γ) (α := α) none body = body := rfl

def frame {α : Type} (plan : RuntimePlan) (body : EM E Γ α) : EM E Γ α :=
  match plan with
  | none => body
  | some points => do
    check plan
    modSt fun s => { s with resource := s.resource.enterFrame points }
    let result ← attempt do
      check plan
      let value ← body
      check plan
      pure value
    modSt fun s => { s with resource := s.resource.leaveFrame }
    match result with
    | .ok value => pure value
    | .error why => halt why

example {α : Type} (body : EM E Γ α) : frame (E := E) (Γ := Γ) (α := α) none body = body := rfl

end Solidity.Source.FailureExecution
