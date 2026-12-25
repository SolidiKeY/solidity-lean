import Solidity.Semantics.RunFrame
import Solidity.Syntax.Elab.Surface.Plain

/-!
# Without a loop or a jump the lowered program runs as production's

On a block that needs no surface form, `elabLowered` fails with production's
error or gives production's program under one unused `return` flag
(`elabLowered_plain`), so whenever both elaborators succeed the two programs
have equal runs from every state (`elabLowered_run`).  No fact about the
lowering is assumed: that of an embedded program is `lowerLoops_surface_run`.

`elabXStmts` tests `RawStmt.needsSurface` on the freshened block, and so does
`elabLowered_run`; `elabLowered_run_raw` tests the block as written.  The test
runs `RawStmt.anyDeep`, a `partial def` opaque to the kernel.  The version on
the written block therefore takes its defining equation as a hypothesis
(`AnyDeepUnfolds`), and so must whoever proves the premise of
`elabLowered_run` for a concrete nonempty block.  That freshening keeps the
kinds of statements is proved for a block without a loop or a jump
(`freshenBlocks_kinds`).

The two elaborators are not compared here on a raw block that itself holds a
loop or a jump.  A loop in a callee that production inlines is not seen by the
test, so such a call is covered.  `Solidity.Goals.lowerLoopsCorrect` stays as
it is.
-/

namespace Solidity.SurfacePlainRun

/-! ### The lowering of an embedded program -/

section Lowering

variable {C : Contract}

/-- **An embedded intrinsic sequence lowers to its weakening.** -/
theorem lower_surface : {Γ Δ : Ctx} → (P : Prog C Γ Δ) → {Γt : Ctx} → (th : Thin Γ Γt) →
    (f : XLower.Flags Γt) → P.surface.lower th f = .ok ⟨(P.wk th).1, (P.wk th).2.2⟩
  | _, _, .nil, _, _, _ => by simp only [Prog.surface, XProg.lower]; rfl
  | _, _, .cons s P, _, th, f => by
    simp only [Prog.surface, XProg.lower, XStmt.lower, bind, Except.bind, pure, Except.pure,
      lower_surface P]
    rfl

/-- `P` as a block under a `return` flag that it never reads or sets. -/
def underFlag {Γ Δ : Ctx} (P : Prog C Γ Δ) : Stmt C Γ Γ :=
  .block (.cons (.declLocal .bool (.user "ret") (some (.simple (.bool false))))
    (P.wk (.drop .refl)).2.2)

/-- An embedded sequence lowers to its block under the flag. -/
theorem lowerLoops_surface {Γ Δ : Ctx} (P : Prog C Γ Δ) :
    P.surface.lowerLoops = .ok (underFlag P) := by
  unfold XProg.lowerLoops
  rw [lower_surface]
  rfl

/-- A scope that starts with one local ends by popping the rest, then it. -/
theorem drop_push_trans {t : LTy} {Γ Δ : Ctx} (e : Ext (t :: Γ) Δ) (σ : State C Δ) :
    σ.drop ((Ext.push .refl).trans e) = (σ.drop e).drop (.push .refl) := by
  simp only [State.drop, TEnv.drop_trans]

/-- **The lowered block runs as the sequence does as a block**, from every
state. -/
theorem lowerLoops_surface_run {Γ Δ : Ctx} (P : Prog C Γ Δ) {s : Stmt C Γ Γ}
    (h : P.surface.lowerLoops = .ok s) (σ : State C Γ) : s.run σ = (Stmt.block P).run σ := by
  rw [lowerLoops_surface] at h
  cases h
  have hd := TWkRel.drop (Prog.wk_over P (.drop .refl))
    (Prog.run_wk P (.drop .refl) σ ((false, σ.env) : TEnv C σ.H (.val .bool :: Γ)))
  change TRun.block _ (TRun.seq (TRun.declLocal .bool (some (.simple (.bool false))))
    (P.wk (.drop .refl)).2.2.runR) σ = (P.run σ).map (Out.drop P.ext)
  change TWkRel _ _ _ (((P.wk (.drop .refl)).2.2.runR (σ.push (t := .val .bool) false)).map _) at hd
  change Except.map _ (Except.map _
    ((P.wk (.drop .refl)).2.2.runR (σ.push (t := .val .bool) false))) = _
  revert hd
  cases (P.wk (.drop .refl)).2.2.runR (σ.push (t := .val .bool) false) <;> cases P.run σ
  · exact fun hd => congrArg Except.error (Eq.symm hd)
  · exact False.elim
  · exact False.elim
  · rintro ⟨d, -, h⟩
    refine congrArg Except.ok (Eq.trans ?_ (congrArg (Out.drop (.push .refl)) h))
    simp only [Out.drop, ← drop_push_trans]
    rfl

end Lowering

/-! ### Freshening keeps the kinds of statements without a loop or a jump -/

/-- A loop or a jump itself, its blocks not looked at. -/
def surfaceHead (s : RawStmt) : Bool :=
  s.isJump || (s matches .whileLoop .. | .forLoop .. | .doWhile .. | .loop ..)

/-- `surfaceHead` of the statement, then of each one in its blocks, at any depth. -/
def kinds (s : RawStmt) : List Bool := (s.flatMapDeep fun s => [s]).map surfaceHead

/-- `kinds` of each statement. -/
def kindsList (ss : List RawStmt) : List Bool := ss.flatMap kinds

theorem kinds_eq (s : RawStmt) : kinds s = surfaceHead s :: s.blocks.flatMap kindsList := by
  unfold kinds
  rw [RawStmt.flatMapDeep_eq]
  simp only [List.map_cons, List.map_flatMap, List.singleton_append]
  rfl

/-- A statement in a block of `s` is smaller than `s`. -/
theorem sizeOf_blocks {s t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b) :
    sizeOf t < sizeOf s := by
  have h := List.sizeOf_lt_of_mem ht
  cases s <;> simp only [RawStmt.blocks, List.mem_cons, List.not_mem_nil, or_false] at hb <;>
    (try rcases hb with rfl | rfl | rfl | rfl) <;> (try rcases hb with rfl | rfl | rfl) <;>
    (try rcases hb with rfl | rfl) <;> (try subst hb) <;> simp <;> omega

/-- Renaming the expressions of `s` itself keeps its kind and its blocks. -/
theorem renameHead (x y : String) (s : RawStmt) :
    let s' := (Id.run (s.mapExprsM (pure ∘ RawExpr.rename [(x, y)]))).renameQInv [(x, y)]
    surfaceHead s' = surfaceHead s ∧ s'.blocks = s.blocks := by
  cases s <;> exact ⟨rfl, rfl⟩

/-- Rewriting the blocks of `s` keeps its own kind. -/
theorem mapBlocks_head (f : List RawStmt → List RawStmt) (s : RawStmt) :
    surfaceHead (s.mapBlocks f) = surfaceHead s ∧ (s.mapBlocks f).blocks = s.blocks.map f := by
  cases s <;> exact ⟨rfl, rfl⟩

/-- Renaming a name keeps the kinds. -/
theorem kinds_renameName (x y : String) (s : RawStmt) : kinds (s.renameName x y) = kinds s := by
  rw [RawStmt.renameName_eq, kinds_eq, kinds_eq s, (mapBlocks_head _ _).1, (mapBlocks_head _ _).2,
    (renameHead x y s).1, (renameHead x y s).2, List.flatMap_map]
  congr 1
  simp only [kindsList, List.flatMap_def (f := kinds), List.flatMap_def (l := s.blocks)]
  refine congrArg List.flatten (List.map_congr_left fun b hb => congrArg List.flatten ?_)
  rw [List.map_map]
  exact List.map_congr_left fun t ht => kinds_renameName x y t
termination_by sizeOf s
decreasing_by exact sizeOf_blocks hb ht

theorem kindsList_renameName (x y : String) (ss : List RawStmt) :
    kindsList (ss.map (RawStmt.renameName x y)) = kindsList ss := by
  simp only [kindsList, List.flatMap_map, kinds_renameName]

/-- Renaming a declaration keeps the kinds. -/
theorem kinds_renameDecl (x y : String) (s : RawStmt) : kinds (s.renameDecl x y) = kinds s := by
  unfold RawStmt.renameDecl
  split <;> simp only [kinds_eq] <;> rfl

/-- Every result of `x` satisfies `Q`. -/
def Yields {α : Type} (x : FreshenM α) (Q : α → Prop) : Prop :=
  ∀ st a st', x st = .ok (a, st') → Q a

theorem Yields.pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) :
    Yields (Pure.pure a) Q := by
  intro st b st' e; cases e; exact h

theorem Yields.bind {α β : Type} {x : FreshenM α} {f : α → FreshenM β} {P : α → Prop}
    {Q : β → Prop} (hx : Yields x P) (hf : ∀ a, P a → Yields (f a) Q) : Yields (x >>= f) Q := by
  intro st b st' e
  change (x st >>= fun r => f r.1 r.2) = _ at e
  cases h : x st with
  | error => rw [h] at e; cases e
  | ok r => rw [h] at e; exact hf r.1 (hx _ _ _ h) _ _ _ e

theorem Yields.forIn {α β : Type} {Q : β → Prop} {f : α → β → FreshenM (ForInStep β)}
    (hf : ∀ a b, Q b → Yields (f a b) fun r => Q r.value) :
    (xs : List α) → {b : β} → Q b → Yields (ForIn.forIn xs b f) Q
  | [], _, h => by rw [List.forIn_nil]; exact .pure h
  | a :: xs, b, h => by
    rw [List.forIn_cons]
    refine .bind (hf a b h) fun r hr => ?_
    cases r with
    | done => exact .pure hr
    | yield => exact Yields.forIn hf xs hr

/-- `freshenList` keeps the kinds of a list without a loop or a jump of
fewer than `n` statements, at any depth. -/
def Fresh (n : Nat) : Prop :=
  ∀ ss, (kindsList ss).length < n → (∀ b ∈ kindsList ss, b = false) → ∀ flat live later,
    Yields (freshenList flat live later ss) fun r => kindsList r = kindsList ss

/-- One statement, from the lists inside it. -/
theorem freshenStmt_kinds {n : Nat} (ih : Fresh n) (s : RawStmt) (hn : (kinds s).length ≤ n)
    (hs : ∀ b ∈ kinds s, b = false) (live later : List String) :
    Yields (freshenStmt live later s) fun r => kinds r = kinds s := by
  rw [freshenStmt_eq]
  rw [kinds_eq] at hn hs
  have one : ∀ b ∈ s.blocks, ∀ flat live later,
      Yields (freshenList flat live later b) fun r => kindsList r = kindsList b := by
    intro b hb
    refine ih b ?_ fun k hk => hs k (.tail _ (List.mem_flatMap.2 ⟨b, hb, hk⟩))
    have := (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := kindsList) hb)).length_le
    rw [← List.flatMap_def] at this
    simp only [List.length_cons] at hn
    omega
  have hd := hs _ (.head _)
  cases s with
  | forLoop | whileLoop | doWhile | loop => cases hd
  | block b | unchecked b | checked _ b =>
    refine .bind (one b (.head _) _ _ _) fun b' h => .pure ?_
    simp only [kinds_eq, RawStmt.blocks, List.flatMap_cons, h]
    rfl
  | ite c t e =>
    refine .bind (one t (.head _) _ _ _) fun t' ht => .bind (one e (.tail _ (.head _)) _ _ _)
      fun e' he => .pure ?_
    simp only [kinds_eq, RawStmt.blocks, List.flatMap_cons, ht, he]
    rfl
  | tryCall r g as rets ok err code pnc other =>
    refine .bind (one ok (.head _) _ _ _) fun _ h₁ => .bind (one err (.tail _ (.head _)) _ _ _)
      fun _ h₂ => .bind (one pnc (.tail _ (.tail _ (.head _))) _ _ _) fun _ h₃ =>
      .bind (one other (.tail _ (.tail _ (.tail _ (.head _)))) _ _ _) fun _ h₄ => .pure ?_
    simp only [kinds_eq, RawStmt.blocks, List.flatMap_cons, h₁, h₂, h₃, h₄]
    rfl
  | _ => exact .pure rfl

theorem freshenList_kinds : (n : Nat) → Fresh n
  | 0 => fun _ h => absurd h (Nat.not_lt_zero _)
  | n + 1 => fun ss hn hs flat live later => by
    have ih := freshenList_kinds n
    cases ss with
    | nil => rw [freshenList_nil]; exact .pure rfl
    | cons s ss =>
      have hc : kindsList (s :: ss) = kinds s ++ kindsList ss := List.flatMap_cons
      rw [hc, List.length_append] at hn
      rw [hc] at hs
      have h1 : 0 < (kinds s).length := by rw [kinds_eq]; exact Nat.zero_lt_succ _
      rw [freshenList_cons, hc]
      refine .bind (freshenStmt_kinds ih s (by omega)
        (fun b hb => hs b (List.mem_append_left _ hb)) _ _) fun s' h' => ?_
      refine .bind (P := fun r => kindsList r.2.2 = kindsList ss ∧ kinds r.2.1 = kinds s)
        (Yields.forIn (fun x r hr => ?_) _ ⟨rfl, h'⟩) fun r hr => ?_
      · dsimp only
        split
        · exact .bind (P := fun _ => True) (fun _ _ _ _ => trivial) fun y _ =>
            .pure ⟨(kindsList_renameName ..).trans hr.1, (kinds_renameDecl ..).trans hr.2⟩
        · exact .pure hr
      · refine .bind (ih _ (by rw [hr.1]; omega)
          (by rw [hr.1]; exact fun b hb => hs b (List.mem_append_right _ hb)) _ _ _)
          fun ss' h => .pure ?_
        rw [show kindsList (r.2.1 :: ss') = kinds r.2.1 ++ kindsList ss' from List.flatMap_cons,
          h, hr.1, hr.2]

/-- **Freshening keeps the kinds of a list without a loop or a jump.** -/
theorem freshenBlocks_kinds {avoid live : List String} {ss ss' : List RawStmt}
    (hs : ∀ b ∈ kindsList ss, b = false) (h : freshenBlocks avoid live ss = .ok ss') :
    kindsList ss' = kindsList ss := by
  unfold freshenBlocks at h
  simp only [StateT.run', Functor.map, Except.map] at h
  split at h
  · cases h
  · rename_i r hr
    cases h
    exact freshenList_kinds _ ss (Nat.lt_succ_self _) hs _ _ _ _ r.1 r.2 hr

/-! ### The test on the block as written -/

/-- The defining equation of `RawStmt.anyDeep`, a `partial def`: Lean gives no
proof of it, so whoever uses it assumes that the constant is what its source
says.  The playground's `AnyDeepEq` is the same statement, in a module that
imports the site's proofs. -/
def AnyDeepUnfolds : Prop :=
  ∀ (p : RawStmt → Bool) (s : RawStmt),
    s.anyDeep p = (p s || s.blocks.any (·.any (RawStmt.anyDeep p)))

/-- `anyDeep` finds nothing iff no statement at any depth satisfies `p`. -/
theorem anyDeep_eq_false (H : AnyDeepUnfolds) (p : RawStmt → Bool) (s : RawStmt) :
    s.anyDeep p = false ↔ ∀ t ∈ s.flatMapDeep (fun s => [s]), p t = false := by
  rw [H, RawStmt.flatMapDeep_eq]
  simp only [Bool.or_eq_false_iff, List.any_eq_false, List.singleton_append, List.mem_cons,
    forall_eq_or_imp, List.mem_flatMap, Bool.not_eq_true]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro h t ⟨b, hb, u, hu, ht⟩
    exact (anyDeep_eq_false H p u).1 (h b hb u hu) t ht
  · intro h b hb u hu
    exact (anyDeep_eq_false H p u).2 fun t ht => h t ⟨b, hb, u, hu, ht⟩
termination_by sizeOf s
decreasing_by all_goals exact sizeOf_blocks hb hu

/-- No statement needs a surface form iff none, at any depth, is a loop or a jump. -/
theorem needsSurface_eq_false (H : AnyDeepUnfolds) (ss : List RawStmt) :
    ss.any RawStmt.needsSurface = false ↔ ∀ b ∈ kindsList ss, b = false := by
  simp only [List.any_eq_false, Bool.not_eq_true, RawStmt.needsSurface, RawStmt.hasJump,
    Bool.or_eq_false_iff, anyDeep_eq_false H, kindsList, kinds, List.mem_flatMap, List.mem_map]
  constructor
  · rintro h _ ⟨s, hs, t, ht, rfl⟩
    exact Bool.or_eq_false_iff.2 ⟨(h s hs).1 t ht, (h s hs).2 t ht⟩
  · exact fun h s hs => ⟨fun t ht => (Bool.or_eq_false_iff.1 (h _ ⟨s, hs, t, ht, rfl⟩)).1,
      fun t ht => (Bool.or_eq_false_iff.1 (h _ ⟨s, hs, t, ht, rfl⟩)).2⟩

/-! ### The two elaborators -/

variable (C : Contract) [FreshNames]

/-- **On a block without a loop or a jump, `elabLowered` is production's
program under an unused `return` flag**, or production's error. -/
theorem elabLowered_plain (ss : List RawStmt)
    (plain : ∀ ss', freshenBlocks (C.vars.map (·.1)) [] ss = .ok ss' →
      ss'.any RawStmt.needsSurface = false) :
    elabLowered C ss = (elabProgS C ss).map fun b => underFlag b.2 := by
  unfold elabLowered
  rw [elabXProgS_plain C ss plain]
  cases elabProgS C ss with
  | error => rfl
  | ok b => exact lowerLoops_surface b.2

/-- **Without a loop or a jump the two elaborators' programs have equal runs**
from every state, whenever both succeed.  `plain` is the test `elabXStmts`
makes, on the freshened block. -/
theorem elabLowered_run (ss : List RawStmt)
    (plain : ∀ ss', freshenBlocks (C.vars.map (·.1)) [] ss = .ok ss' →
      ss'.any RawStmt.needsSurface = false)
    {b : Blk C []} {s : Stmt C [] []} (hb : elabProgS C ss = .ok b)
    (hs : elabLowered C ss = .ok s) (σ : State C []) : s.run σ = (Stmt.block b.2).run σ := by
  unfold elabLowered at hs
  rw [elabXProgS_plain C ss plain, hb] at hs
  exact lowerLoops_surface_run b.2 hs σ

/-- `elabLowered_run` with the test on the block as written, given the
defining equation of `RawStmt.anyDeep`. -/
theorem elabLowered_run_raw (H : AnyDeepUnfolds) (ss : List RawStmt)
    (plain : ss.any RawStmt.needsSurface = false)
    {b : Blk C []} {s : Stmt C [] []} (hb : elabProgS C ss = .ok b)
    (hs : elabLowered C ss = .ok s) (σ : State C []) : s.run σ = (Stmt.block b.2).run σ := by
  refine elabLowered_run C ss (fun ss' h => ?_) hb hs σ
  have hk := (needsSurface_eq_false H ss).1 plain
  rw [needsSurface_eq_false H, freshenBlocks_kinds hk h]
  exact hk

/-- info: 'Solidity.SurfacePlainRun.lowerLoops_surface_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lowerLoops_surface_run

/-- info: 'Solidity.SurfacePlainRun.freshenBlocks_kinds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms freshenBlocks_kinds

/-- info: 'Solidity.SurfacePlainRun.elabLowered_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms elabLowered_plain

/-- info: 'Solidity.SurfacePlainRun.elabLowered_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms elabLowered_run

/-- info: 'Solidity.SurfacePlainRun.elabLowered_run_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms elabLowered_run_raw

end Solidity.SurfacePlainRun
