import Solidity.Calculus.Sound

/-!
# The first iteration of a lowered `do … while`

`do body while (c)` is lowered to `first = true; while (first || c) { first = false; body }`
(`lowerLoops`), so the written invariant is read at a loop head where the body has not
run, and after the havoc nothing says which head it is.  A loop runs as its first
iteration unwound, whatever annotation either loop carries (`runR_loop`), so the
invariant may be read from the second head on.  This is a fact about runs, not a rule:
`loopStep` unwinds no loop that carries an invariant.
-/

namespace Solidity.Taclets.Remaining.LoopsDoWhile

open Solidity

variable {C : Contract} {Γ Γ₁ Γ₂ : Ctx}

/-- `if (c) { { body } while (c) body }`, the loop left annotated `a`. -/
def unwound (a : LoopAnn C Γ) (c : Val C Γ .bool) (body : Prog C Γ Γ₁) : Stmt C Γ Γ :=
  .ite c (.cons (.block body) (.cons (.loop a c body) .nil)) .nil

/-- An outcome is its state: the heap's extension it carries is a proof. -/
theorem out_eq_of_map_st {H : HTy} {r r' : TRes (Out C H Γ)}
    (h : r.map (·.st) = r'.map (·.st)) : r = r' := by
  rcases r with e | ⟨s, hs⟩ <;> rcases r' with e' | ⟨s', hs'⟩ <;> cases h <;> rfl

/-- **The first iteration**: a loop runs as its first iteration unwound, the loop left
with any annotation. -/
theorem runR_loop (a a' : LoopAnn C Γ) (c : Val C Γ .bool) (body : Prog C Γ Γ₁) :
    Stmt.runR (unwound a' c body) = Stmt.runR (.loop a c body) := by
  funext σ
  refine (out_eq_of_map_st ?_).symm
  show Stmt.runSt σ (.loop a c body) = Stmt.runSt σ (unwound a' c body)
  unfold unwound
  rw [Stmt.runSt_ite, Stmt.runSt_loop_unfold]
  cases c.evalT σ with
  | error => rfl
  | ok v =>
    cases v with
    | false => rfl
    | true =>
      show _ = (Prog.runSt σ (.cons (.block body) (.cons (.loop a' c body) .nil))).map
        (State.drop (Ext.refl (Γ := Γ)))
      rw [Prog.runSt_cons, Stmt.runSt_block]
      cases (Prog.runSt σ body).map (State.drop body.ext) with
      | error => rfl
      | ok τ =>
        show _ = (Prog.runSt τ (.cons (.loop a' c body) .nil)).map _
        rw [Prog.runSt_single, Stmt.runSt_loop_ann τ a' a]
        show Stmt.runSt τ (.loop a c body) = _
        cases Stmt.runSt τ (.loop a c body) <;> rfl

/-! ## The obligation, its lowered `do … while` loops unwound once -/

/-- The flag `x` of a condition `x || r`: a lowered `do … while`'s `first`. -/
def firstFlag : Val C Γ .bool → Option (Idx Γ (.val .bool))
  | .binop .or _ _ (@Val.simple _ _ .bool (.local x)) _ => some x
  | _ => none

/-- A loop with an invariant `I` and a condition `x || r` unwound once, the loop left with
`I && !x`; another statement as it is.  With it, that both run alike. -/
def unwindStmt : {Γ Γ₁ : Ctx} → (s : Stmt C Γ Γ₁) → { s' : Stmt C Γ Γ₁ // s'.runR = s.runR }
  | _, _, .loop (.inv I d b qs) c body =>
    match firstFlag c with
    | some x => ⟨unwound (.inv (.binop (p := .bool) .and rfl rfl I
        (.unop (p := .bool) .not rfl rfl (.simple (.local x)))) d b qs) c body, runR_loop _ _ _ _⟩
    | none => ⟨.loop (.inv I d b qs) c body, rfl⟩
  | _, _, s => ⟨s, rfl⟩

/-- `unwindStmt` at each statement of `P`, not inside them. -/
def unwindProg : {Γ Γ₁ : Ctx} → Prog C Γ Γ₁ → Prog C Γ Γ₁
  | _, _, .nil => .nil
  | _, _, .cons s P => .cons (unwindStmt s).1 (unwindProg P)

/-- The unwound program runs as the program. -/
theorem runR_unwindProg : {Γ Γ₁ : Ctx} → (P : Prog C Γ Γ₁) → (unwindProg P).runR = P.runR
  | _, _, .nil => rfl
  | _, _, .cons s P => by
    show TRun.seq (unwindStmt s).1.runR (unwindProg P).runR = TRun.seq s.runR P.runR
    rw [(unwindStmt s).2, runR_unwindProg P]

/-- `unwindProg` in the program of an obligation, behind its premises and parameters. -/
def unwindFml : {Γ : Ctx} → Fml C Γ → Fml C Γ
  | _, .imp a φ => .imp a (unwindFml φ)
  | _, .all x p φ => .all x p (unwindFml φ)
  | _, .modal m P κ φ => .modal m (unwindProg P) κ φ
  | _, φ => φ

/-- The unwound obligation says what the obligation says. -/
theorem holds_unwindFml : {Γ : Ctx} → (φ : Fml C Γ) → ∀ σ : State C Γ,
    holds σ (unwindFml φ) → holds σ φ
  | _, .imp _ φ, σ, h => fun ha => holds_unwindFml φ σ (h ha)
  | _, .all _ _ φ, _, h => fun v => holds_unwindFml φ _ (h v)
  | _, .modal m P κ φ, σ, h => by
    have hr : Prog.runFrames σ (unwindProg P) κ = Prog.runFrames σ P κ := by
      unfold Prog.runFrames Prog.run
      rw [runR_unwindProg]
    show m.afterRunTR (holds · φ) (Prog.runFrames σ P κ)
    rw [← hr]
    exact h
  | _, .tt, _, h | _, .eq .., _, h | _, .wellFormed _, _, h | _, .not _, _, h
  | _, .and .., _, h | _, .upd .., _, h | _, .havoc _, _, h | _, .bind .., _, h
  | _, .anon .., _, h | _, .allocAll .., _, h | _, .grow _, _, h => h

/-- **The shared first iteration**: an obligation holds in the model where its unwound
form is derived. -/
theorem valid_of_unwindFml {φ : Fml C []} (h : Proves C .all [] .nil (unwindFml φ)) :
    Fml.Valid φ :=
  fun σ => holds_unwindFml φ σ (h.fmlValid σ)

end Solidity.Taclets.Remaining.LoopsDoWhile
