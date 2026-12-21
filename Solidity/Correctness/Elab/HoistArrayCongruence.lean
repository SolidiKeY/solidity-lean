import Solidity.Correctness.Elab.HoistCongruence

/-! Agreement and successful outputs for the unchanged array materialization arms.
The premises concern only their actual generated statement lists. -/
namespace Solidity.ElabAgree
open Solidity Semantics
variable (C : Contract) [FreshNames]

/-- The fixed allocation and indexed writes in the explicit array arm. -/
def inlineArrayBody (T : RawTy) (args : List RawExpr) (x : String) : List RawStmt :=
  .declMemory (.fixed T args.length) x none ::
    args.zipIdx.map fun (a, i) => .assign (.index (.name x) (.num i)) a

/-- The dynamic bytes allocation and literal indexed writes in the generic call arm. -/
def bytesLiteralBody (bs : List Nat) (x : String) : List RawStmt :=
  .declMemory (.named "bytes") x (some (.newArr (.named "bytes") (.num bs.length))) ::
    bs.zipIdx.map fun (b, i) => .assign (.index (.name x) (.num i)) (.num b)

/-- Reduction of the production arm, retaining its type check and refusal. -/
theorem hoistWith_array_eq (rc : ElabRec C) (args : List RawExpr) :
    hoistWith C rc (.call "#array" args) = (do
      let Γ ← ctx
      let T ← ElabM.lift (inlineArrayTy C Γ args)
      let x ← freshCapture "mv"
      let Q ← rc.elabStmtsP (inlineArrayBody T args (toString x))
      pure (Q, RawExpr.name (toString x))) := by
  rfl

/-- Successful recognition selects the generic byte-literal materialization arm. -/
theorem hoistWith_bytesLiteral_eq (rc : ElabRec C) (f : String) (args : List RawExpr)
    (bs : List Nat) (hb : (RawExpr.call f args).bytesLit? = some bs) :
    hoistWith C rc (.call f args) = (do
      let x ← freshCapture "mv"
      let Q ← rc.elabStmtsP (bytesLiteralBody bs (toString x))
      pure (Q, RawExpr.name (toString x))) := by
  have hname : f = bytesLitName := by
    simp only [RawExpr.bytesLit?] at hb
    split at hb
    · simpa only [beq_iff_eq] using ‹(f == bytesLitName) = true›
    · cases hb
  subst f
  have hfold : (liftM (RawExpr.call bytesLitName args).foldConst : ElabM RawExpr) =
      pure (.call bytesLitName args) := rfl
  unfold hoistWith
  rw [hfold]
  simp -zeta only [pure_bind]
  dsimp +zetaDelta only [bytesLitName]
  split <;> try (exfalso; simp_all [RawExpr.call.injEq, bytesLitName]; done)
  rename_i heq
  obtain ⟨rfl, rfl⟩ := RawExpr.call.inj heq
  change (RawExpr.call "#bytes" args).bytesLit? = some bs at hb
  rw [hb]
  rfl

omit [FreshNames] in
private theorem out_lift {α : Type} {sc : ElabScope} {e : Except String α} {out : α}
    (ho : Out sc (ElabM.lift e) out) : e = .ok out := by
  obtain ⟨st, m, stNext, mNext, run⟩ := ho
  exact ElabControlProof.obs_lift (fun _ h => h) sc st m out stNext mNext run

/-- Whole-run array agreement needs only the list at a successful type check and
actual fresh capture. Failed checks never request a callback. -/
theorem hoistWith_array_agree (rc rd : ElabRec C) (sc : ElabScope) (args : List RawExpr)
    (hs : ∀ Γ T x, Out sc ctx Γ → inlineArrayTy C Γ args = .ok T →
      Out sc (freshCapture "mv") x →
      Agree sc (rc.elabStmtsP (inlineArrayBody T args (toString x)))
        (rd.elabStmtsP (inlineArrayBody T args (toString x)))) :
    Agree sc (hoistWith C rc (.call "#array" args))
      (hoistWith C rd (.call "#array" args)) := by
  rw [hoistWith_array_eq, hoistWith_array_eq]
  apply agree_bind (agree_refl _ _)
  intro Γ hΓ
  apply agree_bind (agree_refl _ _)
  intro T hT
  apply agree_bind (agree_refl _ _)
  intro x hx
  apply agree_bind (hs Γ T x hΓ (out_lift hT) hx)
  intro _ _
  exact agree_refl _ _

/-- Whole-run bytes agreement compares only the recognized literal list at the
actual capture, with no premises about other calls or callbacks. -/
theorem hoistWith_bytesLiteral_agree (rc rd : ElabRec C) (sc : ElabScope)
    (f : String) (args : List RawExpr) (bs : List Nat)
    (hb : (RawExpr.call f args).bytesLit? = some bs)
    (hs : ∀ x, Out sc (freshCapture "mv") x →
      Agree sc (rc.elabStmtsP (bytesLiteralBody bs (toString x)))
        (rd.elabStmtsP (bytesLiteralBody bs (toString x)))) :
    Agree sc (hoistWith C rc (.call f args)) (hoistWith C rd (.call f args)) := by
  rw [hoistWith_bytesLiteral_eq C rc f args bs hb,
    hoistWith_bytesLiteral_eq C rd f args bs hb]
  apply agree_bind (agree_refl _ _)
  intro x hx
  apply agree_bind (hs x hx)
  intro _ _
  exact agree_refl _ _

/-- Every successful array run exposes its successful type, actual capture,
exact statement callback output and returned name. -/
theorem hoistWith_array_origin (rc : ElabRec C) (sc : ElabScope) (args : List RawExpr)
    (out : SProg C × RawExpr) (ho : Out sc (hoistWith C rc (.call "#array" args)) out) :
    ∃ Γ T x, Out sc ctx Γ ∧ inlineArrayTy C Γ args = .ok T ∧
      Out sc (freshCapture "mv") x ∧
      Out sc (rc.elabStmtsP (inlineArrayBody T args (toString x))) out.1 ∧
      out.2 = .name (toString x) := by
  rw [hoistWith_array_eq] at ho
  obtain ⟨Γ, hΓ, ho⟩ := Out.bind ho
  obtain ⟨T, hT, ho⟩ := Out.bind ho
  obtain ⟨x, hx, ho⟩ := Out.bind ho
  obtain ⟨Q, hQ, ho⟩ := Out.bind ho
  have hout := Out.pure_value ho
  cases hout
  exact ⟨Γ, T, x, hΓ, out_lift hT, hx, hQ, rfl⟩

/-- Every successful byte materialization exposes the exact callback output
and actual capture used as its result name. -/
theorem hoistWith_bytesLiteral_origin (rc : ElabRec C) (sc : ElabScope)
    (f : String) (args : List RawExpr) (bs : List Nat)
    (hb : (RawExpr.call f args).bytesLit? = some bs) (out : SProg C × RawExpr)
    (ho : Out sc (hoistWith C rc (.call f args)) out) :
    ∃ x, Out sc (freshCapture "mv") x ∧
      Out sc (rc.elabStmtsP (bytesLiteralBody bs (toString x))) out.1 ∧
      out.2 = .name (toString x) := by
  rw [hoistWith_bytesLiteral_eq C rc f args bs hb] at ho
  obtain ⟨x, hx, ho⟩ := Out.bind ho
  obtain ⟨Q, hQ, ho⟩ := Out.bind ho
  have hout := Out.pure_value ho
  cases hout
  exact ⟨x, hx, hQ, rfl⟩

end Solidity.ElabAgree
