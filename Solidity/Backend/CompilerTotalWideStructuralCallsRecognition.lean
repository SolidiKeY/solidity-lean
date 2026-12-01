import Solidity.Backend.CompilerTotalWideStructuralCallsBase

/-! Successor call recognition uses only the independent predecessor grammar. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm Solidity.Evm.Memory
variable {C : Contract} {b n : Nat}
variable (previous : ∀ {Γ Δ : Ctx} {K L : AliasEnv} {P : Prog C Γ Δ},
  MemoryCallsAtDepthSyntax b n K P L → ∃ out,
    callsAtHeight b n (AliasEnv.toFrag Γ K) P = some out ∧ out.frag = AliasEnv.toFrag Δ L)

theorem FiniteMemoryProgSyntax.toCallsSucc {Γ Δ : Ctx} {K L : AliasEnv} {P : Prog C Γ Δ}
    (h : FiniteMemoryProgSyntax b K P L) : MemoryCallsAtDepthSyntax b (n + 1) K P L := by
  revert K L
  induction P using Solidity.Prog.rec (motive_1 := fun _ _ _ => True) <;> try trivial
  case nil => intro K L h; cases h; exact .nil n K
  case cons s P _ ih =>
    intro K L h
    cases h with | cons hs hp => exact .cons n (.finite n hs) (ih hp)

include previous in
theorem callsStmt_accepts_succ {Γ Δ : Ctx} (s : Stmt C Γ Δ) :
    ∀ K L, MemoryCallsStmtSyntax b (n + 1) K s L → ∃ out,
      callsStatementUsing b (callsExpandCall b (callsAtHeight b n)) (AliasEnv.toFrag Γ K) s = some out ∧ out.frag = AliasEnv.toFrag Δ L := by
  induction s using Solidity.Stmt.rec
    (motive_2 := fun Γ Δ P => ∀ K L, MemoryCallsAtDepthSyntax b (n + 1) K P L → ∃ out,
      callsProgramUsing b (callsExpandCall b (callsAtHeight b n)) (AliasEnv.toFrag Γ K) P = some out ∧ out.frag = AliasEnv.toFrag Δ L)
  case block body ih =>
    rename_i Γ₀ Γ₁
    intro K L hs
    have step {M} (hp : MemoryCallsAtDepthSyntax b (n + 1) K body M) : ∃ out,
        callsStatementUsing b (callsExpandCall b (callsAtHeight b n)) (AliasEnv.toFrag _ K) (.block body) = some out ∧
        out.frag = AliasEnv.toFrag _ (AliasEnv.restrict Γ₀ Γ₁ M) := by
      obtain ⟨child, hc, hf⟩ := ih K M hp
      rw [callsStatementUsing_block, hc]
      refine ⟨_, rfl, ?_⟩
      change child.frag.restrict _ = _
      simpa only [hf] using (AliasEnv.toFrag_restrict _ _ M).symm
    cases hs with
    | block _ hp => exact step hp
    | finite _ hs => cases hs with | block hp => exact step hp.toCallsSucc
  case ite c t e iht ihe =>
    rename_i Γ₀ Γ₁ Γ₂
    intro K L hs
    have step {M N} (hc : FiniteMemoryValSyntax K c)
        (ht : MemoryCallsAtDepthSyntax b (n + 1) K t M) (he : MemoryCallsAtDepthSyntax b (n + 1) K e N) : ∃ out,
        callsStatementUsing b (callsExpandCall b (callsAtHeight b n)) (AliasEnv.toFrag _ K) (.ite c t e) = some out ∧
        out.frag = AliasEnv.toFrag _ ((AliasEnv.restrict Γ₀ Γ₁ M).meet (AliasEnv.restrict Γ₀ Γ₂ N)) := by
      obtain ⟨cond, ec⟩ := hc.accepts b
      obtain ⟨left, et, hf⟩ := iht K M ht
      obtain ⟨right, ee, hg⟩ := ihe K N he
      rw [callsStatementUsing_ite, ec]
      simp only [Option.bind_eq_bind, Option.bind_some]; rw [et]
      simp only [Option.bind_some]; rw [ee]
      refine ⟨_, rfl, ?_⟩
      change (left.frag.restrict _).meet (right.frag.restrict _) = _
      simp only [hf, hg, AliasEnv.toFrag_meet, AliasEnv.toFrag_restrict]
    cases hs with
    | ite _ hc ht he => exact step hc ht he
    | finite _ hs => cases hs with | ite hc ht he => exact step hc ht.toCallsSucc he.toCallsSucc
  case nil => rename_i K L hs; cases hs; exact ⟨_, rfl, rfl⟩
  case cons =>
    rename_i s P ihs ihp K L hs
    cases hs with | cons _ hs hp =>
      obtain ⟨⟨F, code, need, cost, sound, allocates, zeroCost⟩, eh, hf⟩ := ihs _ _ hs
      dsimp only [Calls.Statement.frag] at hf
      subst F
      obtain ⟨tail, et, hg⟩ := ihp _ _ hp
      rw [callsProgramUsing_cons, eh]
      simp only [Option.bind_eq_bind, Option.bind_some]; rw [et]
      exact ⟨_, rfl, hg⟩
  case call f args ret body ih =>
    intro K L hs
    rw [callsStatementUsing_call]
    cases hs with
    | finite _ hs => cases hs
    | none _ f args body hp =>
      obtain ⟨out, ho, hf⟩ := previous hp
      rw [callsExpandCall_none, ho]; exact ⟨_, rfl, hf⟩
    | val _ f args p r res body hp =>
      obtain ⟨out, ho, hf⟩ := previous hp
      rw [callsExpandCall_val, ho]; exact ⟨_, rfl, hf⟩
    | mem _ f args R r hd hm body hp =>
      obtain ⟨out, ho, hf⟩ := previous hp
      rw [callsExpandCall_mem, ho]
      refine ⟨_, rfl, ?_⟩
      change (out.frag.restrict _).push (.mem R) .ok = _
      rw [hf, AliasEnv.toFrag_push, AliasEnv.toFrag_restrict]; rfl
  all_goals
    intro K L hs
    cases hs with | finite _ hs =>
      obtain ⟨out, ho, hf⟩ := hs.accepts
      refine ⟨Calls.plainStmt out, ?_, hf⟩
      unfold callsStatementUsing
      run_tac
        let some body := (← Lean.getConstInfo ``callsStatementUsing).value?
          | throwError "calls statement alias unavailable"
        let some name := body.getUsedConstants.find? (·.getString! == "statementUsing")
          | throwError "calls statement selector changed"
        Lean.Elab.Tactic.evalTactic (← `(tactic| delta $(Lean.mkIdent name)))
      simp only [ho]

include previous in
theorem callsProg_accepts_succ {Γ Δ : Ctx} {K L : AliasEnv} {P : Prog C Γ Δ}
    (hs : MemoryCallsAtDepthSyntax b (n + 1) K P L) : ∃ out,
      callsProgramUsing b (callsExpandCall b (callsAtHeight b n)) (AliasEnv.toFrag Γ K) P = some out ∧ out.frag = AliasEnv.toFrag Δ L := by
  revert K L
  induction P using Solidity.Prog.rec (motive_1 := fun _ _ _ => True) <;> try trivial
  case nil => intro K L hs; cases hs; exact ⟨_, rfl, rfl⟩
  case cons s P _ ih =>
    intro K L h
    cases h with | cons _ hs hp =>
      obtain ⟨⟨F, code, need, cost, sound, allocates, zeroCost⟩, eh, hf⟩ := callsStmt_accepts_succ previous _ _ _ hs
      dsimp only [Calls.Statement.frag] at hf
      subst F
      obtain ⟨tail, et, hg⟩ := ih hp
      rw [callsProgramUsing_cons, eh]
      simp only [Option.bind_eq_bind, Option.bind_some]; rw [et]
      exact ⟨_, rfl, hg⟩

theorem MemoryCallsAtDepthSyntax.accepts {Γ Δ : Ctx} {K L : AliasEnv} {P : Prog C Γ Δ}
    (hs : MemoryCallsAtDepthSyntax b n K P L) : ∃ out,
      callsAtHeight b n (AliasEnv.toFrag Γ K) P = some out ∧ out.frag = AliasEnv.toFrag Δ L := by
  induction n generalizing Γ Δ K L with
  | zero => exact calls_zero_iff.mp hs
  | succ n ih =>
    rw [callsAtHeight_succ]
    exact callsProg_accepts_succ (fun h => ih h) hs

end Solidity.Backend.CompilerTotalWide.Structural
