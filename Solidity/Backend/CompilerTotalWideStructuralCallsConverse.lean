import Solidity.Backend.CompilerTotalWideStructuralCallsRecognition

/-! Calls actual-selector converse; arbitrary semantic certificates are not premises. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm Solidity.Evm.Memory
variable {C : Contract} {b n : Nat}
variable (previous : ∀ {Γ Δ : Ctx} {K : AliasEnv} {P : Prog C Γ Δ}
  (out : Calls.Program b (AliasEnv.toFrag Γ K) P),
  callsAtHeight b n (AliasEnv.toFrag Γ K) P = some out →
  MemoryCallsAtDepthSyntax b n K P (AliasEnv.ofFrag out.frag))

private theorem callsLeaf_of {Γ Δ : Ctx} (s : Stmt C Γ Δ) (K : AliasEnv)
    (out : Calls.Statement b (AliasEnv.toFrag Γ K) s)
    (h : callsStatementUsing b (callsExpandCall b (callsAtHeight b n)) (AliasEnv.toFrag Γ K) s = some out)
    (select : ∀ result, Memory.compileStmt b (AliasEnv.toFrag Γ K) s = result →
      callsStatementUsing b (callsExpandCall b (callsAtHeight b n)) (AliasEnv.toFrag Γ K) s =
        result.map Calls.plainStmt) : MemoryCallsStmtSyntax b (n + 1) K s (AliasEnv.ofFrag out.frag) := by
  cases hc : Memory.compileStmt b (AliasEnv.toFrag Γ K) s with
  | none => rw [select none hc] at h; cases h
  | some child =>
    rw [select (some child) hc] at h; cases h
    exact .finite n (finiteMemoryStmtSyntax_of s K child hc)

include previous in
theorem callsStmtSyntax_of_succ {Γ Δ : Ctx} (s : Stmt C Γ Δ) :
    ∀ K (out : Calls.Statement b (AliasEnv.toFrag Γ K) s),
      callsStatementUsing b (callsExpandCall b (callsAtHeight b n)) (AliasEnv.toFrag Γ K) s = some out →
      MemoryCallsStmtSyntax b (n + 1) K s (AliasEnv.ofFrag out.frag) := by
  induction s using Solidity.Stmt.rec
    (motive_2 := fun Γ Δ P => ∀ K (out : Calls.Program b (AliasEnv.toFrag Γ K) P),
      callsProgramUsing b (callsExpandCall b (callsAtHeight b n)) (AliasEnv.toFrag Γ K) P = some out →
      MemoryCallsAtDepthSyntax b (n + 1) K P (AliasEnv.ofFrag out.frag))
  case block body ih =>
    intro K out h
    rw [callsStatementUsing_block] at h
    cases hb : callsProgramUsing b (callsExpandCall b (callsAtHeight b n)) (AliasEnv.toFrag _ K) body with
    | none => simp only [hb, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
    | some result =>
      simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
      cases h
      dsimp only [Calls.Statement.frag, Calls.block, Calls.branch]
      rw [← AliasEnv.toFrag_ofFrag result.frag, ← AliasEnv.toFrag_restrict, AliasEnv.ofFrag_toFrag]
      exact .block n (ih K result hb)
  case ite c t e iht ihe =>
    intro K out h
    rw [callsStatementUsing_ite] at h
    cases hc : compileVal b (AliasEnv.toFrag _ K) c with
    | none => simp only [hc, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
    | some cond =>
      cases ht : callsProgramUsing b (callsExpandCall b (callsAtHeight b n)) (AliasEnv.toFrag _ K) t with
      | none => simp only [hc, ht, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at h
      | some left =>
        cases he : callsProgramUsing b (callsExpandCall b (callsAtHeight b n)) (AliasEnv.toFrag _ K) e with
        | none => simp only [hc, ht, he, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at h
        | some right =>
          simp only [hc, ht, he, Option.bind_eq_bind, Option.bind_some] at h
          cases h
          dsimp only [Calls.Statement.frag, Calls.block, Calls.branch]
          rw [← AliasEnv.toFrag_ofFrag left.frag, ← AliasEnv.toFrag_ofFrag right.frag,
            ← AliasEnv.toFrag_restrict, ← AliasEnv.toFrag_restrict,
            ← AliasEnv.toFrag_meet, AliasEnv.ofFrag_toFrag]
          exact .ite n (memoryValSyntax_of_cert cond.cert) (iht K left ht) (ihe K right he)
  case nil =>
    rename_i K out h
    cases h
    simpa only [Calls.nil, Calls.plain, Calls.Program.frag, AliasEnv.ofFrag_toFrag] using MemoryCallsAtDepthSyntax.nil (C := C) (b := b) n K
  case cons =>
    rename_i s P ihs ihp K out h
    rw [callsProgramUsing_cons] at h
    cases hs : callsStatementUsing b (callsExpandCall b (callsAtHeight b n)) (AliasEnv.toFrag _ K) s with
    | none => simp only [hs, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
    | some head =>
      cases hp : callsProgramUsing b (callsExpandCall b (callsAtHeight b n)) head.frag P with
      | none => simp only [hs, hp, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at h
      | some tail =>
        simp only [hs, hp, Option.bind_eq_bind, Option.bind_some] at h
        cases h
        have ht := ihp (AliasEnv.ofFrag head.frag)
        rw [AliasEnv.toFrag_ofFrag] at ht
        exact .cons n (ihs K head hs) (ht tail hp)
  case call f args ret body ih =>
    intro K out h
    rw [callsStatementUsing_call] at h
    cases ret with
    | rets bs => rw [callsExpandCall_rets] at h; cases h
    | storage R r => rw [callsExpandCall_storage] at h; cases h
    | none =>
      rw [callsExpandCall_none] at h
      cases he : callsAtHeight b n (AliasEnv.toFrag _ K) (Calls.expandNone args body) with
      | none => simp only [he, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
      | some child =>
        simp only [he, Option.bind_eq_bind, Option.bind_some] at h
        cases h
        exact .none n f args body (previous child he)
    | val p r res =>
      rw [callsExpandCall_val] at h
      cases he : callsAtHeight b n (AliasEnv.toFrag _ K) (Calls.expandVal args p r res body) with
      | none => simp only [he, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
      | some child =>
        simp only [he, Option.bind_eq_bind, Option.bind_some] at h
        cases h
        exact .val n f args p r res body (previous child he)
    | mem R r hd hm =>
      rw [callsExpandCall_mem] at h
      cases he : callsAtHeight b n (AliasEnv.toFrag _ K) (Calls.expandMem args R r hd hm body) with
      | none => simp only [he, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
      | some child =>
        simp only [he, Option.bind_eq_bind, Option.bind_some] at h
        cases h
        change MemoryCallsStmtSyntax b (n + 1) K _
          (.stable :: AliasEnv.ofFrag (child.frag.restrict _))
        rw [← AliasEnv.toFrag_ofFrag child.frag, ← AliasEnv.toFrag_restrict, AliasEnv.ofFrag_toFrag]
        exact .mem n f args R r hd hm body (previous child he)
  all_goals
    intro K out h
    apply callsLeaf_of _ K out h
    intro result hc
    cases result <;> unfold callsStatementUsing
    all_goals
      run_tac
        let some body := (← Lean.getConstInfo ``callsStatementUsing).value?
          | throwError "calls statement alias unavailable"
        let some name := body.getUsedConstants.find? (·.getString! == "statementUsing")
          | throwError "calls statement selector changed"
        Lean.Elab.Tactic.evalTactic (← `(tactic| delta $(Lean.mkIdent name)))
      simp only [hc] <;> rfl

include previous in
theorem callsProgSyntax_of_succ {Γ Δ : Ctx} (P : Prog C Γ Δ) :
    ∀ K (out : Calls.Program b (AliasEnv.toFrag Γ K) P),
      callsProgramUsing b (callsExpandCall b (callsAtHeight b n)) (AliasEnv.toFrag Γ K) P = some out →
      MemoryCallsAtDepthSyntax b (n + 1) K P (AliasEnv.ofFrag out.frag) := by
  induction P using Solidity.Prog.rec (motive_1 := fun _ _ _ => True) <;> try trivial
  case nil =>
    intro K out h
    cases h
    simpa only [Calls.nil, Calls.plain, Calls.Program.frag, AliasEnv.ofFrag_toFrag] using MemoryCallsAtDepthSyntax.nil (C := C) (b := b) n K
  case cons s P hs ih =>
    intro K out h
    rw [callsProgramUsing_cons] at h
    cases es : callsStatementUsing b (callsExpandCall b (callsAtHeight b n)) (AliasEnv.toFrag _ K) s with
    | none => simp only [es, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
    | some head =>
      cases ep : callsProgramUsing b (callsExpandCall b (callsAtHeight b n)) head.frag P with
      | none => simp only [es, ep, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at h
      | some tail =>
        simp only [es, ep, Option.bind_eq_bind, Option.bind_some] at h
        cases h
        have ht := ih (AliasEnv.ofFrag head.frag)
        rw [AliasEnv.toFrag_ofFrag] at ht
        exact .cons n (callsStmtSyntax_of_succ previous s K head es) (ht tail ep)

theorem memoryCallsAtDepthSyntax_of {Γ Δ : Ctx} (P : Prog C Γ Δ) (K : AliasEnv)
    (out : Calls.Program b (AliasEnv.toFrag Γ K) P)
    (h : callsAtHeight b n (AliasEnv.toFrag Γ K) P = some out) :
    MemoryCallsAtDepthSyntax b n K P (AliasEnv.ofFrag out.frag) := by
  induction n generalizing Γ Δ K with
  | zero => exact calls_zero_iff.mpr ⟨out, h, (AliasEnv.toFrag_ofFrag _).symm⟩
  | succ n ih =>
    rw [callsAtHeight_succ] at h
    exact callsProgSyntax_of_succ (fun out ho => ih _ _ out ho) P K out h

theorem memoryCallsAtDepthSyntax_iff {Γ Δ : Ctx} {K L : AliasEnv} {P : Prog C Γ Δ} :
    MemoryCallsAtDepthSyntax b n K P L ↔ ∃ out,
      callsAtHeight b n (AliasEnv.toFrag Γ K) P = some out ∧ out.frag = AliasEnv.toFrag Δ L := by
  constructor
  · exact MemoryCallsAtDepthSyntax.accepts
  · rintro ⟨out, ho, hf⟩
    have hs := memoryCallsAtDepthSyntax_of P K out ho
    rw [hf, AliasEnv.ofFrag_toFrag] at hs
    exact hs

end Solidity.Backend.CompilerTotalWide.Structural
