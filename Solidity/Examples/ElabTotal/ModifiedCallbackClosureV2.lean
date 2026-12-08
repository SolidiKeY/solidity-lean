import Solidity.Syntax.Elab.ModifiedCallbackClosureV2

namespace Solidity.ModifiedCallbackClosureV2.Controls

/-- A recursive site changes the reader and counter; the leaf observes both. -/
def routing : Body (β := fun _ : Nat => Nat) (fun n _ => n)
  | 0, sc, _ => fun st memo =>
      if sc.unchecked then .ok ((st.2, st), memo) else .error "checked leaf"
  | n + 1, sc, recur => fun st memo =>
      recur n { sc with unchecked := true } (Nat.lt_succ_self n)
        (st.1, st.2 + 1) memo

/-- The same routing behavior written with unrestricted callback inputs. -/
def routingStep (k : ElabV2.Knot Nat (fun _ => Nat)) :
    ElabV2.Knot Nat (fun _ => Nat)
  | 0, sc, st, memo =>
      if sc.unchecked then .ok ((st.2, st), memo) else .error "checked leaf"
  | n + 1, sc, st, memo =>
      k n { sc with unchecked := true } (st.1, st.2 + 1) memo

/-- The representation proof closes the unrestricted routing functional,
including both state layers and failures, rather than only its successful runs. -/
example : close (fun n _ => n) routing =
    routingStep (close (fun n _ => n) routing) := by
  apply close_eq_of_representation
  intro k
  funext n sc st memo
  cases n <;> rfl

/-- An unmatched leaf action retains its error rather than synthesizing a value. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (h : sc.unchecked = false) :
    close (fun n _ => n) routing 0 sc st memo = .error "checked leaf" := by
  change closeAt _ routing 0 sc st memo = _
  rw [closeAt]
  simp only [routing, h, Bool.false_eq_true, if_false]

/-- Two recursive sites use the updated reader and counter, preserving context
and memo in the complete result. This checks the generic construction only. -/
example (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    close (fun n _ => n) routing 2 sc (Γ,n) memo =
      .ok (((n + 1) + 1, (Γ,(n + 1) + 1)), memo) := by
  change closeAt _ routing 2 sc (Γ,n) memo = _
  rw [closeAt]
  change closeAt _ routing 1 _ (Γ,n + 1) memo = _
  rw [closeAt]
  change closeAt _ routing 0 _ (Γ,(n + 1) + 1) memo = _
  rw [closeAt]
  rfl

/-- The caller propagates errors from its recursive action without catching them. -/
def failing : Body (β := fun _ : Nat => Nat) (fun n _ => n)
  | 0, _, _ => fun _ _ => .error "recursive failure"
  | n + 1, sc, recur => recur n sc (Nat.lt_succ_self n)

example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    close (fun n _ => n) failing 1 sc st memo = .error "recursive failure" := by
  change closeAt _ failing 1 sc st memo = _
  rw [closeAt]
  change closeAt _ failing 0 sc st memo = _
  rw [closeAt]
  rfl

end Solidity.ModifiedCallbackClosureV2.Controls
