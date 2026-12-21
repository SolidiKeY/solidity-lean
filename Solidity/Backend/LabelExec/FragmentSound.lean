import Solidity.Backend.LabelExec.Fragment

/-! Soundness of the static fragment against the published numeric execution.
Metadata is never accepted as an execution result: actual step equations are
proved from opcode lookup and physical operand availability. -/
namespace Solidity.Backend.LabelExec

/-- Every recognized numeric row has its operands and returns one real word. -/
theorem numeric_domain (o : Op) (a b suffix : Nat) (stack : Scalar.Stack)
    (hrow : numericArity o = some (a,b)) (hlen : stack.length = a+suffix) :
    ∃ next, Scalar.numericStep o stack = some next ∧ next.length = b+suffix := by
  cases hu : Scalar.unary o with
  | some f =>
    simp only [numericArity, hu, Option.some.injEq, Prod.mk.injEq] at hrow
    rcases hrow with ⟨rfl,rfl⟩
    cases stack with
    | nil => simp only [List.length_nil] at hlen; omega
    | cons x xs =>
      refine ⟨f x :: xs, ?_, ?_⟩
      · simp only [Scalar.numericStep, hu, Scalar.applyUnary]
      · simp only [List.length_cons] at hlen ⊢; omega
  | none =>
    cases hb : Scalar.binary o with
    | some f =>
      simp only [numericArity, hu, hb, Option.some.injEq, Prod.mk.injEq] at hrow
      rcases hrow with ⟨rfl,rfl⟩
      cases stack with
      | nil => simp only [List.length_nil] at hlen; omega
      | cons x xs =>
        cases xs with
        | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
        | cons y ys =>
          refine ⟨f x y :: ys, ?_, ?_⟩
          · simp only [Scalar.numericStep, hu, hb, Scalar.applyBinary]
          · simp only [List.length_cons] at hlen ⊢; omega
    | none =>
      cases ht : Scalar.ternary o with
      | none => simp only [numericArity, hu, hb, ht, reduceCtorEq] at hrow
      | some f =>
        simp only [numericArity, hu, hb, ht, Option.some.injEq, Prod.mk.injEq] at hrow
        rcases hrow with ⟨rfl,rfl⟩
        cases stack with
        | nil => simp only [List.length_nil] at hlen; omega
        | cons x xs =>
          cases xs with
          | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
          | cons y ys =>
            cases ys with
            | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
            | cons z zs =>
              refine ⟨f x y z :: zs, ?_, ?_⟩
              · simp only [Scalar.numericStep, hu, hb, ht, Scalar.applyTernary]
              · simp only [List.length_cons] at hlen ⊢; omega

/-- The real exchange function is defined whenever its indexed operand exists. -/
theorem exchange_domain (a : Scalar.Word) (n : Nat) (stack : Scalar.Stack)
    (h : n < stack.length) :
    ∃ (b : Scalar.Word) (next : Scalar.Stack), Scalar.exchange a n stack = some (b,next) := by
  induction n generalizing stack with
  | zero =>
    cases stack with
    | nil => simp only [List.length_nil] at h; omega
    | cons x xs => exact ⟨x,a :: xs,rfl⟩
  | succ n ih =>
    cases stack with
    | nil => simp only [List.length_nil] at h; omega
    | cons x xs =>
      have hn : n < xs.length := by simp only [List.length_cons] at h; omega
      obtain ⟨b,next,he⟩ := ih xs hn
      refine ⟨b,x :: next,?_⟩
      simp only [Scalar.exchange, he, Option.map_some]

/-- A supported static row produces an ACTUAL Scalar.step result and height.
No independent chosen next stack is accepted as a premise. -/
theorem arity_domain (i : Instr) (a b suffix : Nat) (stack : Scalar.Stack)
    (hrow : arity i = some (a,b)) (hlen : stack.length = a+suffix) :
    ∃ next, Scalar.step i stack = some next ∧ next.length = b+suffix := by
  cases i with
  | push n imm =>
    simp only [arity, Option.some.injEq, Prod.mk.injEq] at hrow
    rcases hrow with ⟨rfl,rfl⟩
    refine ⟨Scalar.immediate imm.toList :: stack,rfl,?_⟩
    simp only [List.length_cons]
    omega
  | op o =>
    cases o <;> simp only [arity, Scalar.step] at hrow ⊢
    case DUP n =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hrow
      rcases hrow with ⟨rfl,rfl⟩
      have hn : n.val < stack.length := by omega
      have hg : stack[n.val]? = some (stack[n.val]'hn) := List.getElem?_eq_getElem hn
      refine ⟨(stack[n.val]'hn) :: stack,?_,?_⟩
      · simp only [Scalar.duplicate, hg, Option.map_some]
      · simp only [List.length_cons]; omega
    case SWAP n =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hrow
      rcases hrow with ⟨rfl,rfl⟩
      cases stack with
      | nil => simp only [List.length_nil] at hlen; omega
      | cons x xs =>
        have hn : n.val < xs.length := by simp only [List.length_cons] at hlen; omega
        obtain ⟨word,next,he⟩ := exchange_domain x n.val xs hn
        have hs : Scalar.swap n.val (x :: xs) = some (word :: next) := by
          simp only [Scalar.swap, he, Option.map_some]
        exact ⟨word :: next,hs,(Scalar.swap_length n.val hs).trans hlen⟩
    case POP =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hrow
      rcases hrow with ⟨rfl,rfl⟩
      cases stack with
      | nil => simp only [List.length_nil] at hlen; omega
      | cons x xs =>
        refine ⟨xs,rfl,?_⟩
        simp only [List.length_cons] at hlen
        omega
    all_goals exact numeric_domain _ _ _ _ _ hrow hlen


end Solidity.Backend.LabelExec
