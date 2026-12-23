import Solidity.Correctness.Elab.KnotStable.StmtArmConditional

/-! Certificates with a predicate on their sites. `Below C k B F` is a
`DecodeTraceV2` certificate of `F` all of whose callbacks satisfy `B`; its rules
follow the production combinators, so a family proof bounds each generated
statement where production issues it. No rank, potential or decrease occurs here. -/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2 StmtTraceExistence

variable {C : Contract} {k : DecodeKnot C} {B B' : DecodeSite → Prop} {β γ : Type}

/-- One certificate of `F` at the complete input, every site of which satisfies `B`. -/
def Below (C : Contract) (k : DecodeKnot C) (B : DecodeSite → Prop) (F : DecodeKnot C → ElabM β)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  ∃ sites, DecodeTraceV2 C k F sc st memo sites ∧ ∀ site ∈ sites, B site

namespace Below

theorem mono {F : DecodeKnot C → ElabM β} {sc st memo} (h : Below C k B F sc st memo)
    (le : ∀ site, B site → B' site) : Below C k B' F sc st memo :=
  let ⟨sites, traced, all⟩ := h
  ⟨sites, traced, fun site m => le site (all site m)⟩

/-- A stage that reads no callback. -/
theorem const (op : ElabM β) (sc st memo) : Below C k B (fun _ => op) sc st memo :=
  ⟨[], .ofV1 (.constant op sc st memo), by simp⟩

/-- One callback, at its own reader. -/
theorem call (i : Call) (sc st memo) (h : B ⟨i, sc, st, memo⟩) :
    Below C k B (fun K => K i) sc st memo :=
  ⟨_, .ofV1 (.call i sc st memo), by simpa using h⟩

theorem bind {F : DecodeKnot C → ElabM β} {G : DecodeKnot C → β → ElabM γ} {sc st memo}
    (first : Below C k B F sc st memo)
    (next : ∀ v st' memo', F k sc st memo = .ok ((v, st'), memo') →
      Below C k B (fun K => G K v) sc st' memo') :
    Below C k B (fun K => F K >>= G K) sc st memo := by
  obtain ⟨es, traced, all⟩ := first
  cases run : F k sc st memo with
  | error err => exact ⟨es, .bindError traced run, all⟩
  | ok out =>
    obtain ⟨⟨v, st'⟩, memo'⟩ := out
    obtain ⟨fs, rest, tail⟩ := next v st' memo' run
    exact ⟨es ++ fs, .bindOk traced run rest, fun site m =>
      (List.mem_append.mp m).elim (all site) (tail site)⟩

/-- After a refusal nothing is reached. -/
theorem refused (err : String) (G : DecodeKnot C → β → ElabM γ) (sc st memo) :
    Below C k B (fun K => throw err >>= G K) sc st memo :=
  .bind (.const (throw err) sc st memo) fun _ _ _ run => by cases run

theorem reader {F : DecodeKnot C → ElabM β} {sc st memo} (f : ElabScope → ElabScope)
    (inner : Below C k B F (f sc) st memo) :
    Below C k B (fun K => withReader f (F K)) sc st memo :=
  let ⟨sites, traced, all⟩ := inner
  ⟨sites, .reader f traced, all⟩

/-- A certificate depends on the computation at its own complete input only:
production preprocessing may be evaluated there before it is certified. -/
theorem transfer {F G : DecodeKnot C → ElabM β} {sc st memo}
    (same : ∀ K, F K sc st memo = G K sc st memo) (h : Below C k B G sc st memo) :
    Below C k B F sc st memo := by
  classical
  have wrap : F = fun K => (fun sc st memo => .ok (((sc, st, memo), st), memo) :
        ElabM (ElabScope × (ECtx × Nat) × CallMemo)) >>= fun v =>
      if v = (sc, st, memo) then G K else F K := by
    funext K sc' st' memo'
    change F K sc' st' memo' =
      (if (sc', st', memo') = (sc, st, memo) then G K else F K) sc' st' memo'
    split
    · rename_i h; cases h; exact same K
    · rfl
  rw [wrap]
  refine bind (const _ sc st memo) fun v st' memo' run => ?_
  cases run
  simpa only [if_true] using h

/-- A known value starts its continuation. -/
theorem start (v : β) (G : DecodeKnot C → β → ElabM γ) {sc st memo}
    (h : Below C k B (fun K => G K v) sc st memo) :
    Below C k B (fun K => pure v >>= G K) sc st memo :=
  .transfer (fun _ => rfl) h

/-- Production tests a condition that reads no callback. -/
theorem ite {c : Prop} [Decidable c] {F G : DecodeKnot C → ElabM β} {sc st memo}
    (yes : c → Below C k B F sc st memo) (no : ¬c → Below C k B G sc st memo) :
    Below C k B (fun K => if c then F K else G K) sc st memo := by
  split
  · exact yes ‹_›
  · exact no ‹_›

end Below

/-- Follow production's binds and tests from the certificates given (each a
family over states and memos); a stage that mentions no callback needs none. -/
syntax "follow" " [" term,* "]" : tactic
macro_rules
  | `(tactic| follow [$ts,*]) => do
    let ts := ts.getElems
    `(tactic| repeat' first
      | exact Below.const _ _ _ _
      | exact Below.refused _ _ _ _ _
      | refine Below.bind (Below.const _ _ _ _) fun _ _ _ _ => ?_
      $[| exact $ts _ _]*
      $[| refine Below.bind ($ts _ _) fun _ _ _ _ => ?_]*
      | split
      | dsimp only)

/-- A statement list issues its own statements, at the list's reader. -/
theorem stmts_below [FreshNames] (ss : List RawStmt) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (h : ∀ t ∈ ss, ∀ st memo, B ⟨.stmt t, sc, st, memo⟩) :
    Below C k B (fun K => elabStmtsPWith C (fun s => K (.stmt s)) ss) sc st memo := by
  induction ss generalizing st memo with
  | nil => exact .const _ sc st memo
  | cons s ss ih =>
    simp only [elabStmtsPWith]
    refine .bind (.call _ sc st memo (h s (by simp) st memo)) fun P st₁ m₁ _ => ?_
    exact .bind (ih st₁ m₁ fun t ht => h t (by simp [ht])) fun Q st₂ m₂ _ => .const _ sc st₂ m₂

/-- A branch issues its statements at the non-top reader. -/
theorem branch_below [FreshNames] (ss : List RawStmt) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (h : ∀ t ∈ ss, ∀ st memo, B ⟨.stmt t, {sc with top := false}, st, memo⟩) :
    Below C k B (fun K => elabBranchWith C (fun s => K (.stmt s)) ss) sc st memo := by
  unfold elabBranchWith
  refine .bind (.const _ sc st memo) fun v st₁ m₁ _ => ?_
  exact .bind (.reader _ (stmts_below ss _ st₁ m₁ h)) fun P st₂ m₂ _ => .const _ sc st₂ m₂

/-- A block of its own issues the branch's statements only. -/
theorem scope_below [FreshNames] (Γ : NCtx) (ss : List RawStmt) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (h : ∀ t ∈ ss, ∀ st memo, B ⟨.stmt t, {sc with top := false}, st, memo⟩) :
    Below C k B (fun K => elabScopeWith C (elabBranchWith C (fun s => K (.stmt s))) Γ ss)
      sc st memo := by
  unfold elabScopeWith
  exact .bind (branch_below ss sc st memo h) fun P st₁ m₁ _ => .const _ sc st₁ m₁

end Solidity.ElabAgree.StmtDecreases
