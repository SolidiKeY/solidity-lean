import Solidity.Correctness.Elab.HoistArrayCongruence

/-! Checked guards for the production array and byte-literal callback schedules. -/
namespace Solidity.Examples.ElabTotal.HoistArrayCongruence
open Solidity Semantics ElabAgree
variable (C : Contract) [FreshNames]

private def arrayGuard (n : Nat) (next : List RawStmt → ElabM (SProg C))
    (ss : List RawStmt) : ElabM (SProg C) :=
  match ss with
  | .declMemory (.fixed _ len) _ none :: _ =>
    if len == n then next ss else throw "unexpected array length"
  | _ => throw "unexpected array allocation"

private def bytesGuard (n : Nat) (next : List RawStmt → ElabM (SProg C))
    (ss : List RawStmt) : ElabM (SProg C) :=
  match ss with
  | .declMemory (.named "bytes") _ (some (.newArr (.named "bytes") (.num len))) :: _ =>
    if len == n then next ss else throw "unexpected literal length"
  | _ => throw "unexpected bytes allocation"

/-- The guarded array callback refuses other allocation shapes and lengths. -/
example (rc : ElabRec C) (sc : ElabScope) (args : List RawExpr) :
    Agree sc (hoistWith C rc (.call "#array" args))
      (hoistWith C {rc with elabStmtsP := arrayGuard C args.length rc.elabStmtsP}
        (.call "#array" args)) := by
  apply hoistWith_array_agree
  intros
  simp only [arrayGuard, inlineArrayBody, beq_self_eq_true, ite_true]
  exact agree_refl _ _

/-- The guarded bytes callback admits only the recognized literal allocation. -/
example (rc : ElabRec C) (sc : ElabScope) (f : String) (args : List RawExpr)
    (bs : List Nat) (hb : (RawExpr.call f args).bytesLit? = some bs) :
    Agree sc (hoistWith C rc (.call f args))
      (hoistWith C {rc with elabStmtsP := bytesGuard C bs.length rc.elabStmtsP}
        (.call f args)) := by
  apply hoistWith_bytesLiteral_agree C _ _ sc f args bs hb
  intros
  simp only [bytesGuard, bytesLiteralBody, beq_self_eq_true, ite_true]
  exact agree_refl _ _

/-- A refused inline type check cannot yield a successful array run. -/
example (rc : ElabRec C) (sc : ElabScope) (args : List RawExpr) (err : String)
    (hbad : ∀ Γ, Out sc ctx Γ → inlineArrayTy C Γ args = .error err)
    (out : SProg C × RawExpr) : ¬ Out sc (hoistWith C rc (.call "#array" args)) out := by
  intro ho
  obtain ⟨Γ, T, x, hΓ, hT, _⟩ := hoistWith_array_origin C rc sc args out ho
  rw [hbad Γ hΓ] at hT
  cases hT

/-- A successful production literal run retains both the statement producer's
exact output and its actual capture; the output witness is usable by a consumer. -/
example (rc : ElabRec C) (sc : ElabScope) (out : SProg C × RawExpr)
    (ho : Out sc (hoistWith C {rc with elabStmtsP := fun _ => pure []}
      (.call "#bytes" [.num 0, .num 255, .num 256])) out) :
    ∃ x, Out sc (freshCapture "mv") x ∧ out = ([], .name (toString x)) := by
  rcases out with ⟨P, e⟩
  obtain ⟨x, hx, hQ, he⟩ := hoistWith_bytesLiteral_origin C
    {rc with elabStmtsP := fun _ => pure []} sc "#bytes"
    [.num 0, .num 255, .num 256] [0, 255, 256] rfl (P, e) ho
  have hP : P = [] := Out.pure_value hQ
  change e = .name (toString x) at he
  subst P
  subst e
  exact ⟨x, hx, rfl⟩

/-- Indexed writes preserve the literal numbers, including an out-of-byte-range
number: this agreement does not invent a byte validation or normalization. -/
example : bytesLiteralBody [0, 255, 256] "mv7" =
    [.declMemory (.named "bytes") "mv7" (some (.newArr (.named "bytes") (.num 3))),
     .assign (.index (.name "mv7") (.num 0)) (.num 0),
     .assign (.index (.name "mv7") (.num 1)) (.num 255),
     .assign (.index (.name "mv7") (.num 2)) (.num 256)] := by rfl

/-- Explicit arrays retain their fixed type, length, order and expressions. -/
example : inlineArrayBody (.named "uint8") [.num 7, .name "a"] "mv9" =
    [.declMemory (.fixed (.named "uint8") 2) "mv9" none,
     .assign (.index (.name "mv9") (.num 0)) (.num 7),
     .assign (.index (.name "mv9") (.num 1)) (.name "a")] := by rfl

private def C0 : Contract := { vars := [] }

-- Compiled checks of the actual partial type checker, separate from the proofs.
#guard match inlineArrayTy C0 [] [] with
  | .error e => e == "an inline array is nonempty"
  | .ok _ => false
#guard (inlineArrayTy C0 [] [.num 7]).toOption.isSome
#guard (RawExpr.call "#bytes" [.num 0, .num 255, .num 256]).bytesLit? == some [0, 255, 256]
#guard (RawExpr.call "#bytes" [.name "a"]).bytesLit? == none
#guard (RawExpr.call "#array" [.num 7]).bytesLit? == none

end Solidity.Examples.ElabTotal.HoistArrayCongruence
