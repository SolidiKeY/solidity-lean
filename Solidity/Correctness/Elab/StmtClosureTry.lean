import Solidity.Correctness.Elab.AbiDecodeCongruence
import Solidity.Correctness.Elab.StmtCongruence
import Solidity.Syntax.Elab.MeasureV2
import Solidity.Syntax.Elab.Stmt

/-! Callback agreement for the closed statement arm of the elaborator knot. -/
namespace Solidity.ElabAgree

open Solidity Semantics

variable (C : Contract) [FreshNames]

/-- Every direct statement-1 rewrite ends at a constructor with no further
direct statement-1 rewrite. Other callbacks still need their own agreement. -/
theorem stmt1Site_no_second_self (sc : ElabScope) {s t u : RawStmt}
    (first : Stmt1Site C sc s (.stmt1 t)) :
    ¬ Stmt1Site C sc t (.stmt1 u) := by
  intro second
  cases first with
  | opAssign => cases second <;> contradiction
  | requireReason => cases second <;> contradiction
  | requireData => cases second <;> contradiction
  | require => cases second <;> contradiction
  | requireErr =>
    unfold RawStmt.requireWith at second
    split at second <;> cases second <;> contradiction

/-- Compose run agreement at the original statement and at the direct
rewrite sites described by Stmt1Site. Each arm can use the existing congruence;
the inner arm needs no agreement premise for its statement-1 field. -/
theorem elabStmt1ClosedWith_agree_of_sites (rc rc' : ElabRec C)
    (sc : ElabScope) (s : RawStmt)
    (outer : ∀ (f g : RawStmt → ElabM (SProg C)),
      (∀ t, Stmt1Site C sc s (.stmt1 t) → Agree sc (f t) (g t)) →
      Agree sc (elabStmt1With C {rc with elabStmt1 := f} s)
        (elabStmt1With C {rc' with elabStmt1 := g} s))
    (inner : ∀ t, Stmt1Site C sc s (.stmt1 t) →
      (∀ u, Stmt1Site C sc t (.stmt1 u) →
        Agree sc (rc.elabStmt1 u) (rc'.elabStmt1 u)) →
      Agree sc (elabStmt1With C rc t) (elabStmt1With C rc' t)) :
    Agree sc (elabStmt1ClosedWith C rc s) (elabStmt1ClosedWith C rc' s) := by
  unfold elabStmt1ClosedWith
  apply outer
  intro t ht
  exact inner t ht fun u hu => False.elim (stmt1Site_no_second_self C sc ht hu)

/-- Shapes of the checks generated before a try statement’s success body. -/
inductive TryDecodeCheck : RawStmt → Prop
  | range (p : PrimTy) (n : Nat) (x : String) :
      TryDecodeCheck (.require (inTyCond p n (.name x)))
  | enumBound (x : String) (n : Nat) :
      TryDecodeCheck (.require (.binop .lt (.name x) (.num n)))

private theorem out_forIn_invariant {α β : Type} (sc : ElabScope) (P : β → Prop)
    (xs : List α) (init v : β) (f : α → β → ElabM (ForInStep β))
    (hinit : P init)
    (hstep : ∀ a b r, P b → Out sc (f a b) r →
      P (match r with | .yield u | .done u => u))
    (hout : Out sc (forIn xs init f) v) : P v := by
  induction xs generalizing init with
  | nil =>
    simp only [List.forIn_nil] at hout
    rw [Out.pure_value hout]
    exact hinit
  | cons a xs ih =>
    simp only [List.forIn_cons] at hout
    obtain ⟨r, hr, hrest⟩ := Out.bind hout
    cases r with
    | done u =>
      rw [Out.pure_value hrest]
      exact hstep a init (.done u) hinit hr
    | yield u =>
      exact ih u (hstep a init (.yield u) hinit hr) hrest

private theorem decode_prefix_snoc {pre : List RawStmt} {check : RawStmt}
    (hpre : ∀ s ∈ pre, TryDecodeCheck s) (hcheck : TryDecodeCheck check) :
    ∀ s ∈ pre ++ [check], TryDecodeCheck s := by
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · exact hpre s hs
  · have eq : s = check := List.mem_singleton.mp hs
    exact eq.symm ▸ hcheck

/-- The decoder passes only generated range and enum checks ahead of the
unchanged success block. Agreement therefore needs no arbitrary raw prefix. -/
theorem elabStmt1With_tryCall_agree_decodePrefix (rc rd : ElabRec C) (sc : ElabScope)
    (e : RawExpr) (g : String) (args : List RawExpr) (rets : List (RawTy × String))
    (ok err : List RawStmt) (code : Option String) (pnc other : List RawStmt)
    (h_self : ∀ g (Γ : NCtx) as ρ,
      Agree sc (rc.trySelfBody g (Γ := Γ) as ρ) (rd.trySelfBody g (Γ := Γ) as ρ))
    (h_scope : ∀ Γ ss, Agree sc (rc.elabScope Γ ss) (rd.elabScope Γ ss))
    (h_ok : ∀ pre, (∀ s ∈ pre, TryDecodeCheck s) →
      Agree sc (rc.elabStmtsP (pre ++ ok)) (rd.elabStmtsP (pre ++ ok)))
    (h_panic : (RawStmt.catchBinder? pnc).1 = none → Agree sc (rc.elabStmtsP (RawStmt.catchBinder? pnc).2)
      (rd.elabStmtsP (RawStmt.catchBinder? pnc).2)) :
    Agree sc (elabStmt1With C rc (.tryCall e g args rets ok err code pnc other))
      (elabStmt1With C rd (.tryCall e g args rets ok err code pnc other)) := by
  -- Inline the unused memory-revert helper before comparing the try branch.
  cases code <;> unfold elabStmt1With <;> agree_run 0
  all_goals first
    | exact h_self _ _ _ _
    | exact h_scope _ _
    | exact h_panic ‹_›
    | apply h_ok
    | contradiction
    | apply agree_refl
  all_goals
    refine out_forIn_invariant sc (fun pre => ∀ s ∈ pre, TryDecodeCheck s) _ _ _ _ ?_ ?_ (by assumption)
    · change ∀ s ∈ ([] : List RawStmt), TryDecodeCheck s
      simp
    · intro row pre result hpre hstep
      rcases row with ⟨⟨⟨T, x⟩, p, v⟩, n⟩
      dsimp only at hstep
      obtain ⟨_, _, hbody⟩ := Out.bind hstep
      split at hbody <;> obtain ⟨_, _, hrest⟩ := Out.bind hbody
      all_goals
        first
        | obtain ⟨_, _, hjp⟩ := Out.bind hrest
        | have hjp := hrest
        try dsimp only at hjp
        repeat' split at hjp
        all_goals
          simp only [pure_bind] at hjp
          have eq := Out.pure_value hjp
          subst result
          first
          | exact hpre
          | exact decode_prefix_snoc hpre (.range _ _ _)
          | exact decode_prefix_snoc hpre (.enumBound _ _)

/-- A generated check has bounded V2 expression height regardless of widths
and enum sizes. The consuming rank proof still compares these real sites. -/
theorem tryDecodeCheck_height {s : RawStmt} (h : TryDecodeCheck s) :
    ElabV2.stmtHeight s ≤ 4 := by
  cases h with
  | range p n x =>
    by_cases hp : p = .int
    · simp [inTyCond, hp, ElabV2.stmtHeight, RawStmt.exprs, ElabCallHeight.heights, ElabCallHeight.height]
    · simp [inTyCond, hp, ElabV2.stmtHeight, RawStmt.exprs, ElabCallHeight.heights, ElabCallHeight.height]
  | enumBound x n =>
    simp [ElabV2.stmtHeight, RawStmt.exprs, ElabCallHeight.heights, ElabCallHeight.height]

end Solidity.ElabAgree
