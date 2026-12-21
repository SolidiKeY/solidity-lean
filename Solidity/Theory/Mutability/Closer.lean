import Solidity.Theory.Mutability.View
import Solidity.Calculus.Transient
import Solidity.Calculus.Logic


namespace Solidity.Theory.Mutability

open Solidity

variable {C : Contract}



namespace Transient

open Solidity.Transient

theorem holds_readOnly {L : Layout} {α : Type} {m : Modality} {body : Program C L α}
    {post : α → FrameState C L → Prop} {ctx : Context} {s : FrameState C L}
    (hμ : ReadOnlyCtx ctx) (proved : Holds m body post ctx s) :
    Holds m body (fun v t => post v t ∧ t.cells = s.cells ∧ globals t.base = globals s.base)
      ctx s := by
  unfold Holds at proved ⊢
  cases ran : Program.run body ctx s with
  | error e =>
    rw [ran] at proved
    exact proved
  | ok result =>
    obtain ⟨v, t⟩ := result
    rw [ran] at proved
    exact ⟨⟨proved.1, Program.static_preserves_all body hμ ran⟩, proved.2⟩

theorem holds_frame {L : Layout} {α : Type} {body : Program C L α} {ctx : Context}
    {s : FrameState C L} (hμ : ReadOnlyCtx ctx)
    (noPanic : Program.run body ctx s ≠ .error .panic) :
    Holds .box body (fun _ t => t.cells = s.cells ∧ globals t.base = globals s.base) ctx s := by
  have h : Holds .box body (fun _ _ => True) ctx s := by
    unfold Holds
    cases ran : Program.run body ctx s with
    | error e => exact ⟨trivial, by rw [← ran]; exact noPanic⟩
    | ok _ => exact ⟨trivial, by intro p; cases p⟩
  have h' := holds_readOnly hμ h
  unfold Holds at h' ⊢
  cases ran : Program.run body ctx s with
  | error e => rw [ran] at h'; exact h'
  | ok result => rw [ran] at h'; exact ⟨h'.1.2, h'.2⟩

end Transient

end Solidity.Theory.Mutability
