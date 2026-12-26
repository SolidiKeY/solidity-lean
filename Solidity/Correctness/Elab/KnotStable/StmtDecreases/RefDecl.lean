import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Assign

/-! `T memory x = r;` and `T storage x = r;` for every right-hand side and any potential:
the right-hand side is hoisted, or the arguments of a call bound whole; the final arm
binds the reference; a call left there requests what `CallBelow` lists at a memory
reference, and its result at a storage one. The hoists are assumed `Within` a chosen
relation, as in `Assign`. The choice of `R` matters: captures are bounded at every type and
name, so where `R` lets a right-hand side return a call that carries that side itself, a
memory declaration is asked to be below itself. With `R` always true that is every one that is
not `settled` (`Examples/ElabTotal/StmtDecreases.lean`, `no_memory_for_all`). The reserved
type `#sliceBase`, which only calldata slices write, is treated in `Slice`. -/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2 StmtTraceExistence ElabControlProof
open HoistCallTailDecreases (Requests)

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- The final arm of a memory declaration. -/
theorem memory_arm (T : RawTy) (x : String) (r : RawExpr) (sc st memo)
    (called : ∀ f as, r = .call f as → CallBelow C sc f as fun i => ∀ st memo, B ⟨i, sc, st, memo⟩) :
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (.declMemory T x (some r))) sc st memo := by
  refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
  cases r with
  | call f as =>
    unfold elabStmt1With
    refine .bind (.const _ _ _ _) fun v _ _ _ => ?_
    split
    · exact .bind ((called f as rfl).memory _ _ _ _) fun _ _ _ _ => .const _ _ _ _
    · exact .const _ _ _ _
  | _ => exact .const _ _ _ _

/-- The final arm of a storage declaration. -/
theorem storage_arm (T : RawTy) (x : String) (r : RawExpr) (sc st memo)
    (called : ∀ f as, r = .call f as → ∀ st memo, B ⟨.callRet f as none 256 false false false false, sc, st, memo⟩) :
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (.declStorage T x (some r))) sc st memo := by
  refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
  cases r with
  | call f as =>
    unfold elabStmt1With
    refine .bind (.const _ _ _ _) fun v _ _ _ => ?_
    split
    · exact .bind (elabStorageCall_below _ _ _ _ _ _ _ (called f as rfl _ _)) fun _ _ _ _ => .const _ _ _ _
    · exact .const _ _ _ _
  | _ => exact .const _ _ _ _

omit [FreshNames] in
/-- The hoisting traversal of a statement of one expression is that expression's hoist. -/
theorem mapped_hoist (hoist : RawExpr → ElabM (SProg C × RawExpr)) (w : RawExpr → RawStmt) (r : RawExpr)
    (one : ∀ f : RawExpr → StateT (SProg C) ElabM RawExpr, (w r).mapExprsM f = w <$> f r) :
    ((w r).mapExprsM fun e => do
      let (Q, e) ← hoist e
      modify (· ++ Q)
      pure e : StateT (SProg C) ElabM RawStmt).run [] = hoist r >>= fun v => pure (w v.2, [] ++ v.1) := by
  rw [one]
  funext sc st memo
  simp only [StateT.run, StateT.bind, StateT.lift, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    StateT.pure, StateT.map, Functor.map, bind, pure, liftM, monadLift, MonadLift.monadLift]
  cases h : hoist r sc st memo <;>
    simp only [ReaderT.bind, ReaderT.pure, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, h]

omit [FreshNames] in
/-- The slice arm reads only its reserved type. -/
theorem memory_else {β : Type} (T : RawTy) (x : String) (r : RawExpr) (plain : T ≠ .named "#sliceBase")
    (F : String → RawExpr → β) (G : β) :
    (match RawStmt.declMemory T x (some r) with
      | .declMemory (.named "#sliceBase") x (some e) => F x e
      | _ => G) = G := by
  split
  · cases ‹RawStmt.declMemory _ _ _ = _›
    exact absurd rfl plain
  · rfl

/-- The two declarations of a reference. -/
def IsRefDecl (w : RawTy → String → Option RawExpr → RawStmt) : Prop := w = .declMemory ∨ w = .declStorage

theorem bytes_refDecl {w} (form : IsRefDecl w) {Γ : ECtx} {T : RawTy} {x : String} {r : RawExpr} {s' : RawStmt}
    (h : bytesStmt C Γ (w T x (some r)) = .ok s') : ∃ r', s' = w T x (some r') := by
  rcases form with rfl | rfl
  all_goals
    obtain ⟨_, step, eq⟩ := bind_ok h
    obtain ⟨_, outer, eq'⟩ := bind_ok step
    obtain ⟨_, _, eq''⟩ := bind_ok outer
    cases eq''; cases eq'; cases eq
    exact ⟨_, rfl⟩

omit [FreshNames] in
/-- A function found with a property is among those in scope. -/
theorem found_any {β : Type} {funs : List (String × β)} {f : String} {q : String × β → Bool}
    (h : (funs.find? (·.1 == f)).any q = true) : funs.any (·.1 == f) = true := by
  cases found : funs.find? (·.1 == f) with
  | none => rw [found] at h; cases h
  | some d => exact List.any_eq_true.mpr ⟨d, List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩

section Potential
variable {R : RawExpr → RawExpr → Prop} {p : Call → ElabScope → Nat} {s : RawStmt} {sc : ElabScope}

/-- What a reference declaration's right-hand side can become: a call is left only where the
hoist of `r` returns it, or where `r` calls a declared function, whose arguments alone are
prepared. -/
def LeftRef (sc : ElabScope) (R : RawExpr → RawExpr → Prop) (r v : RawExpr) : Prop :=
  Left R r v ∧ ∀ f as, v = .call f as → (settled r = false ∧ R r v) ∨ sc.funs.any (·.1 == f) = true

theorem hoist_ref (out : Within C R p) (e : RawExpr) :
    Obs ((callBodyRec C (knotWith (ElabV3.weightedRank C p) C)).hoist e) fun v : SProg C × RawExpr => LeftRef sc R e v.2 := by
  cases form : settled e with
  | true =>
    intro _ _ _ v _ _ run
    have plain : isCall v.2 = false := hoist_settled _ e form _ _ _ _ _ _ run
    exact ⟨.inr (.inl plain), fun f as eq => by rw [eq] at plain; cases plain⟩
  | false => exact fun _ _ _ _ _ _ run =>
      have left := outputs_of out _ _ _ _ _ _ _ run
      ⟨.inl ⟨form, left⟩, fun _ _ _ => .inl ⟨form, left⟩⟩

/-- Hoisting `T memory x = r;` and `T storage x = r;` for every `r`. -/
theorem ref_prepare (out : Within C R p) {w} (form : IsRefDecl w) (T : RawTy) (x : String) (r : RawExpr)
    (low : ∀ i, Reaches C R r i → p i sc < p (.stmt s) sc)
    (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (st memo)
    (tail : ∀ P r' st memo, LeftRef sc R r r' → Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc)
      (fun K => G K (P, w T x (some r'))) sc st memo) :
    Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc)
      (fun K => (callBodyRec C K).hoistStmt (w T x (some r)) >>= G K) sc st memo := by
  have own : ∀ i, Requests C R r i → p i sc < p (.stmt s) sc := fun i request => low i (.inl request)
  have whole := low_hoists out own
  have mapped r K : StateT.run (σ := SProg C) (m := ElabM) (RawStmt.mapExprsM _ (w T x (some r))) [] = _ :=
    mapped_hoist (callBodyRec C K).hoist (fun e => w T x (some e)) r fun _ => by
      rcases form with rfl | rfl <;> simp [RawStmt.mapExprsM]
  simp only [StmtConditional.statementPrepare_eq]
  rcases form with rfl | rfl <;> cases r
  case inl.newArr T' n =>
    unfold hoistStmtWith
    simp only [bind_assoc, pure_bind]
    exact .bind (low_hoists out (e := n) (fun i request =>
      own i (.operand (by simp [HoistCallTailDecreases.operands]) request)) _ _) fun _ _ _ _ => tail _ _ _ _ ⟨.inr (.inl rfl), nofun⟩
  case inl.call f args | inr.call f args =>
    unfold hoistStmtWith
    dsimp only
    simp only [bind_assoc, pure_bind]
    refine .bind (.const _ _ _ _) fun _ _ _ here => choose_bind (fun known => ?_) fun _ => ?_
    all_goals cases here
    · simp only [bind_assoc, pure_bind]
      exact .bind (args_low out f args (fun i m => low i (.inr ⟨f, args, rfl, m⟩)) _ _) fun _ _ _ run => tail _ _ _ _
        ⟨args_left out f args _ _ _ _ _ _ run, fun _ _ eq => .inr (by cases eq; first | exact known | exact found_any known)⟩
    · simp only [mapped, bind_assoc, pure_bind]
      exact .bind (whole _ _) fun _ _ _ run => tail _ _ _ _ (hoist_ref out _ _ _ _ _ _ _ run)
  all_goals
    unfold hoistStmtWith
    dsimp only
    simp only [mapped, bind_assoc, pure_bind]
    exact .bind (whole _ _) fun _ _ _ run => tail _ _ _ _ (hoist_ref out _ _ _ _ _ _ _ run)

/-- The passes and checks before the hoists of a reference declaration. -/
local macro "ref_stages " form:term : tactic => `(tactic|
  repeat' first
    | (refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
       obtain ⟨fact, same⟩ := lift_ok run; cases same; clear run
       obtain ⟨_, eq⟩ := bytes_refDecl ($form) fact; cases eq)
    | check_stage
    | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done)))

/-- The production stage of `T memory x = r;`, below any statement `s` that pays for it. -/
theorem memoryDecl_stage (out : Within C R p) (s : RawStmt) (T : RawTy) (x : String) (r : RawExpr) (sc st memo)
    (plain : T ≠ .named "#sliceBase")
    (low : ∀ Γ r', Prepared C sc Γ (.declMemory T x (some r)) (.declMemory T x (some r')) → ∀ i, Reaches C R r' i → p i sc < p (.stmt s) sc)
    (called : ∀ Γ r', Prepared C sc Γ (.declMemory T x (some r)) (.declMemory T x (some r')) → ∀ f as,
      LeftRef sc R r' (.call f as) → CallBelow C sc f as fun i => p i sc < p (.stmt s) sc) :
    Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc)
      (fun K => elabStmtPWith C (callBodyRec C K) (.declMemory T x (some r))) sc st memo := by
  unfold elabStmtPWith
  refine Below.transfer (fun K => congrFun (congrFun (congrFun (memory_else T x r plain _ _) _) _) _) ?_
  ref_stages .inl rfl
  all_goals
    refine ref_prepare out (.inl rfl) _ _ _ (low _ _ own_recorded) _ _ _ fun _ _ _ _ left => ?_
    repeat refine Below.bind (Below.const _ _ _ _) fun _ _ _ _ => ?_
    exact .bind (memory_arm _ _ _ _ _ _ fun f as eq => (called _ _ own_recorded f as (by rw [← eq]; exact left)).lift)
      fun _ _ _ _ => .const _ _ _ _

/-- **`T memory x = r;`**, for every right-hand side. -/
theorem anyMemoryDecl (out : Within C R p) (T : RawTy) (x : String) (r : RawExpr) (sc st memo)
    (plain : T ≠ .named "#sliceBase")
    (low : ∀ Γ r', Prepared C sc Γ (.declMemory T x (some r)) (.declMemory T x (some r')) → ∀ i, Reaches C R r' i → p i sc < p (.stmt (.declMemory T x (some r))) sc)
    (called : ∀ Γ r', Prepared C sc Γ (.declMemory T x (some r)) (.declMemory T x (some r')) → ∀ f as,
      LeftRef sc R r' (.call f as) → CallBelow C sc f as fun i => p i sc < p (.stmt (.declMemory T x (some r))) sc) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.declMemory T x (some r)) sc st memo :=
  Below.transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp [plain]) rfl _ _)
    (memoryDecl_stage out _ T x r sc st memo plain low called)

/-- **`T storage x = r;`**, for every right-hand side. -/
theorem anyStorageDecl (out : Within C R p) (T : RawTy) (x : String) (r : RawExpr) (sc st memo)
    (low : ∀ Γ r', Prepared C sc Γ (.declStorage T x (some r)) (.declStorage T x (some r')) → ∀ i, Reaches C R r' i →
      p i sc < p (.stmt (.declStorage T x (some r))) sc)
    (called : ∀ Γ r', Prepared C sc Γ (.declStorage T x (some r)) (.declStorage T x (some r')) → ∀ f as,
      LeftRef sc R r' (.call f as) →
        p (.callRet f as none 256 false false false false) sc < p (.stmt (.declStorage T x (some r))) sc) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.declStorage T x (some r)) sc st memo := by
  change Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p (.declStorage T x (some r)) sc)
    (fun K => knotF C K (.stmt (.declStorage T x (some r)))) sc st memo
  refine Below.transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
  unfold elabStmtPWith
  ref_stages .inr rfl
  all_goals
    refine ref_prepare out (.inr rfl) _ _ _ (low _ _ own_recorded) _ _ _ fun _ _ _ _ left => ?_
    repeat refine Below.bind (Below.const _ _ _ _) fun _ _ _ _ => ?_
    exact .bind (storage_arm _ _ _ _ _ _ fun f as eq _ _ => Prod.Lex.right _ (called _ _ own_recorded f as (by rw [← eq]; exact left)))
      fun _ _ _ _ => .const _ _ _ _

end Potential

end Solidity.ElabAgree.StmtDecreases
