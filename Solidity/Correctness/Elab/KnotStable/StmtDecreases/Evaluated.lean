import Solidity.Correctness.Elab.KnotStable.StmtDecreases.CallStmt
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Discard

/-! A builtin called as a statement, `keccak256(x);` or `abi.encode(x);`: production
rewrites it to the evaluation of the builtin's call, whose value is dropped. The
hoists are assumed `Within` a chosen relation, as in `CallStmt`. -/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2 StmtTraceExistence ElabControlProof
open HoistCallTailDecreases (Requests)

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- The builtin a call statement evaluates. -/
def evaluatedAs (C : Contract) : RawExpr → Option String
  | .name f => if evaluated C f then some f else none
  | .field (.name n) g => if builtinMember n g then some (n ++ "." ++ g) else none
  | _ => none

/-- What is left of the builtin's call after the pure preprocessing. -/
def EvalPrepared (C : Contract) (sc : ElabScope) (Γ : ECtx) (g : String) (as args' : List RawExpr) : Prop :=
  ∃ as₁ s₂ s₃, as.mapM (RawExpr.orderNamed sc.funs) = .ok as₁ ∧
    (RawStmt.eval [.call g as₁]).mapExprsM (fnPure C Γ) = .ok s₂ ∧ bytesStmt C Γ s₂ = .ok s₃ ∧
    s₃.mapExprsM (narrowPure C sc.unchecked Γ) = .ok (.eval args')

omit [FreshNames] in
theorem order_member {funs : List (Name × FunDecl)} {n g : String} :
    RawExpr.orderNamed funs (.field (.name n) g) = .ok (.field (.name n) g) := by
  obtain ⟨m, fuel⟩ : ∃ m, RawExpr.mapMSlack + (RawExpr.field (.name n) g).fuel = m + 1 + 1 :=
    ⟨RawExpr.mapMSlack + (RawExpr.field (.name n) g).fuel - 2, by simp only [RawExpr.mapMSlack]; omega⟩
  unfold RawExpr.orderNamed RawExpr.mapM
  rw [fuel, RawExpr.mapMFuel_succ]
  simp only [pure, Except.pure, bind, Except.bind, RawExpr.mapMFuel_succ]

/-- The builtin's requests, below any predicate on sites. -/
theorem evaluated_below (w : RawExpr) (g : String) (as : List RawExpr) (sc st memo) (builtin : evaluatedAs C w = some g)
    (own : ∀ args', EvalPrepared C sc st.1 g as args' → ∀ a ∈ args', Hoists k B sc a) :
    Below C k B (fun K => knotF C K (.stmt (.call w as))) sc st memo := by
  have order : w.orderNamed sc.funs = .ok w := by
    unfold evaluatedAs at builtin
    split at builtin
    · exact order_name
    · exact order_member
    · cases builtin
  refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
  unfold elabStmtPWith
  repeat refine Below.known rfl ?_
  refine Below.bind (Below.const _ _ _ _) fun s₁ _ _ run => ?_
  obtain ⟨first, same⟩ := lift_ok run; cases same; clear run
  obtain ⟨_, hw, rest⟩ := bind_ok first
  cases order.symm.trans hw
  obtain ⟨as₁, pass₁, eq⟩ := bind_ok rest; cases eq
  repeat refine Below.known rfl ?_
  unfold evaluatedAs at builtin
  dsimp -zeta -zetaHave -iota only
  split at builtin
  case h_3 => cases builtin
  all_goals
    split at builtin
    case isFalse => cases builtin
    case isTrue yes =>
    cases builtin
    split
    case h_3 => first
      | exact (‹∀ (n g : String) (l : List RawExpr), _ = RawStmt.call (.field (.name n) g) l → False› _ _ _ rfl).elim
      | exact (‹∀ (g : String) (l : List RawExpr), _ = RawStmt.call (.name g) l → False› _ _ rfl).elim
    all_goals try (cases ‹RawStmt.call _ _ = RawStmt.call _ _›; done)
    all_goals
      cases ‹RawStmt.call _ _ = RawStmt.call _ _›
      unfold evaluated at *
      rw [if_pos yes]
      repeat' first
        | own_stage
        | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done))
      all_goals
        have facts := own _ ⟨_, _, _, pass₁, by assumption, by assumption, by assumption⟩
        simp only [eval_shape, bind_assoc, pure_bind]
        refine .bind (eager_hoists _ _ _ sc facts _ _) fun _ _ _ _ => ?_
        target_finish

/-- **A builtin called as a statement**: what hoisting its call requests. -/
theorem anyEvaluated {R : RawExpr → RawExpr → Prop} {p : Call → ElabScope → Nat} (out : Within C R p) (w : RawExpr)
    (g : String) (as : List RawExpr) (sc st memo) (builtin : evaluatedAs C w = some g)
    (low : ∀ Γ args', EvalPrepared C sc Γ g as args' → ∀ a ∈ args', ∀ i, Requests C R a i →
      p i sc < p (.stmt (.call w as)) sc) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.call w as) sc st memo :=
  evaluated_below w g as sc st memo builtin fun args' prep a ha => low_hoists out (low _ args' prep a ha)

omit [FreshNames] in
/-- Two levels of the rewriting that orders named arguments: a name comes from that name, and a
member from the member of what its receiver is rewritten from. -/
theorem order_root (funs : List (Name × FunDecl)) {w w' : RawExpr} (h : w.orderNamed funs = .ok w') :
    (∀ x, w' = .name x → w = .name x) ∧
      ∀ b m, w' = .field b m → ∃ a, w = .field a m ∧ ∀ x, b = .name x → a = .name x := by
  obtain ⟨n, fuel⟩ : ∃ n, RawExpr.mapMSlack + w.fuel = n + 1 + 1 :=
    ⟨RawExpr.mapMSlack + w.fuel - 2, by simp only [RawExpr.mapMSlack]; omega⟩
  unfold RawExpr.orderNamed RawExpr.mapM at h
  rw [fuel] at h
  generalize same : (fun e : RawExpr => _) = f at h
  have name (n) {w w' : RawExpr} (h : RawExpr.mapMFuel f (n + 1) w = .ok w') :
      (∀ x, w' = .name x → w = .name x) ∧
        ∀ b m, w' = .field b m → ∃ a, w = .field a m ∧ RawExpr.mapMFuel f n a = .ok b := by
    rw [RawExpr.mapMFuel_succ] at h
    obtain ⟨v, one, h⟩ := bind_ok h
    have root : (∀ x, v = .name x → w = .name x) ∧ ∀ b m, v = .field b m → w = .field b m := by
      subst same
      dsimp only at one
      split at one
      · split at one
        · cases one; exact ⟨nofun, nofun⟩
        · split at one
          · split at one <;> cases one; exact ⟨nofun, nofun⟩
          · cases one; exact ⟨nofun, nofun⟩
      · split at one
        · split at one
          · split at one <;> cases one
            exact ⟨nofun, nofun⟩
          · cases one
        · cases one; exact ⟨nofun, nofun⟩
      · cases one; exact ⟨fun _ => id, fun _ _ => id⟩
    cases v with
    | field =>
      obtain ⟨b, inner, eq⟩ := bind_ok h; cases eq
      exact ⟨nofun, fun _ _ eq => by cases eq; exact ⟨_, root.2 _ _ rfl, inner⟩⟩
    | name => cases h; exact ⟨root.1, nofun⟩
    | _ =>
      repeat (obtain ⟨_, _, h⟩ := bind_ok h)
      cases h
      exact ⟨nofun, nofun⟩
  exact ⟨(name _ h).1, fun b m eq => by
    obtain ⟨a, rfl, inner⟩ := (name _ h).2 b m eq
    exact ⟨a, rfl, (name _ inner).1⟩⟩

omit [FreshNames] in
/-- **Every callee has a theorem**: a name (`anyNamedCall`, or `anyEvaluated` for a builtin only
evaluated), a builtin member (`anyEvaluated`), `push`, `pop` or `transfer` of a receiver
(`anyMember`, `anyTransferArgs`), or a value (`anyValueCall`). -/
theorem callee_cases (C : Contract) (sc : ElabScope) (w : RawExpr) :
    (∃ f, w = .name f) ∨ (∃ g, evaluatedAs C w = some g) ∨ (∃ e m, w = .field e m ∧ Member m) ∨
      ∀ w', w.orderNamed sc.funs = .ok w' → functionValue w' = true := by
  by_cases name : ∃ f, w = .name f
  · exact .inl name
  by_cases builtin : ∃ g, evaluatedAs C w = some g
  · exact .inr (.inl builtin)
  by_cases member : ∃ e m, w = .field e m ∧ Member m
  · exact .inr (.inr (.inl member))
  refine .inr (.inr (.inr fun w' h => ?_))
  obtain ⟨names, fields⟩ := order_root sc.funs h
  have other {a m} (eq : w = .field a m) : ["push", "pop", "transfer"].contains m = false := by
    refine Bool.eq_false_iff.mpr fun h => member ⟨a, m, eq, ?_⟩
    simpa [Member, or_comm, or_assoc, or_left_comm] using h
  unfold functionValue
  split
  · exact absurd ⟨_, names _ rfl⟩ name
  · rename_i n m
    obtain ⟨a, eq, kept⟩ := fields _ _ rfl
    cases kept n rfl
    have no : builtinMember n m = false := Bool.eq_false_iff.mpr fun h => builtin ⟨_, by rw [eq, evaluatedAs, if_pos h]⟩
    rw [other eq, no]; rfl
  · obtain ⟨a, eq, _⟩ := fields _ _ rfl
    rw [other eq]; rfl
  · rfl

end Solidity.ElabAgree.StmtDecreases
