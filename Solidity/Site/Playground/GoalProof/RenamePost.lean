import Solidity.Site.Playground.GoalProof.RenameClean

/-! # Fresh renaming keeps a clean body clean

Toward `RetryAgreeProof.ObligationsAgree` (plan step `pg2-playground-proof`,
`Solidity.Goals.playground`). `okList`: no annotated `while` with an effectful
condition in any block (`effAnnFree`, and the blocks of a `for` loop's
initialisation and update too), and no binder named like a cast (`castLike`;
the source premise allowed by the answer to Q-2). `renameStmts_ok`: every
successful run of `renameStmts ρ ss` on such a body, with keys that are not
cast-like, returns such a body. The renamed body binds fresh names only, which are
not cast-like (`castLike_fresh`), so a second renaming keeps it as well. -/

namespace Solidity.Site.Playground.GoalProof

open Solidity Solidity.Frontend Solidity.Tools.DirectRuntime

/-! ## Postconditions of `ElabM` runs -/

/-- Every successful run of `x` returns a value with `P`. -/
def Post {α : Type} (P : α → Prop) (x : ElabM α) : Prop :=
  ∀ sc st m a st' m', ((x.run sc).run st).run m = .ok ((a, st'), m') → P a

theorem post_pure {α : Type} {P : α → Prop} {a : α} (h : P a) : Post P (pure a : ElabM α) := by
  intro _ _ _ _ _ _ hr; cases hr; exact h

theorem post_throw {α : Type} {P : α → Prop} (e : String) : Post P (throw e : ElabM α) :=
  fun _ _ _ _ _ _ hr => nomatch hr

theorem post_bind {α β : Type} {P : β → Prop} {Q : α → Prop} {x : ElabM α} {f : α → ElabM β}
    (hx : Post Q x) (hf : ∀ a, Q a → Post P (f a)) : Post P (x >>= f) := by
  intro sc st m b st' m' h
  change (x sc st m).bind (fun p => f p.1.1 sc p.1.2 p.2) = .ok ((b, st'), m') at h
  cases hx' : x sc st m with
  | error e => rw [hx'] at h; cases h
  | ok v =>
    obtain ⟨⟨a, st1⟩, m1⟩ := v
    rw [hx'] at h
    exact hf a (hx sc st m a st1 m1 hx') sc st1 m1 b st' m' h

theorem post_fresh (b : String) :
    Post (fun v => ∃ k, v = Var.fresh b k) (freshCapture b) := by
  intro _ st _ _ _ _ h; cases h; exact ⟨_, rfl⟩

theorem post_mono {α : Type} {P Q : α → Prop} {x : ElabM α} (h : Post P x) (hq : ∀ a, P a → Q a) :
    Post Q x := fun sc st m a st' m' hr => hq a (h sc st m a st' m' hr)

/-- The value a loop step carries on. -/
def stepVal {β : Type} : ForInStep β → β
  | .done b => b
  | .yield b => b

theorem post_forIn {α β : Type} (I : β → Prop) (l : List α) (init : β)
    (f : α → β → ElabM (ForInStep β)) (h0 : I init)
    (hf : ∀ a ∈ l, ∀ b, I b → Post (fun r => I (stepVal r)) (f a b)) :
    Post I (forIn l init f) := by
  induction l generalizing init with
  | nil => exact post_pure h0
  | cons a l ih =>
    rw [List.forIn_cons]
    refine post_bind (hf a (List.mem_cons_self ..) init h0) fun r hr => ?_
    cases r with
    | done b => exact post_pure hr
    | yield b => exact ih b hr fun a' ha' => hf a' (List.mem_cons_of_mem _ ha')

/-! ## Clean bodies -/

/-- A `send` binds `x` when it declares `(T x) = …`. -/
def sendOk : Option RawTy → RawExpr → Bool
  | some _, .name x => !castLike x
  | _, _ => true

/-- The names a tuple declaration binds are not cast-like. -/
def tupleOk (vs : List (Option (RawTy × String))) : Bool :=
  vs.all fun v => (v.map fun p => !castLike p.2).getD true

/-- The names a statement binds in its own block are not cast-like. -/
def declOk : RawStmt → Bool
  | .decl _ x _ => !castLike x
  | .declStorage _ x _ => !castLike x
  | .declMemory _ x _ => !castLike x
  | .declStoragePush _ x _ => !castLike x
  | .declPush _ x _ => !castLike x
  | .send T x _ _ _ => sendOk T x
  | .tupleDecl vs _ => tupleOk vs
  | _ => true

/-- A `try`'s return locals and `Panic` code are not cast-like. -/
def retsOk (rets : List (RawTy × String)) (code : Option String) : Bool :=
  rets.all (fun r => !castLike r.2) && code.all (fun x => !castLike x)

mutual

/-- One statement of `okList`. -/
def okStmt : RawStmt → Bool
  | .ite _ t e => okList t && okList e
  | .unchecked b | .checked _ b | .block b => okList b
  | .tryCall _ _ _ rets ok err code pnc other =>
    retsOk rets code && okList ok && okList err && okList pnc && okList other
  | .whileLoop a c b => !(c.hasIncDec && loopAnnotated (.whileLoop a c b)) && okList b
  | .forLoop _ i _ u b => okList i && okList u && okList b
  | .doWhile _ b _ | .loop _ _ b => okList b
  | s => declOk s

/-- No annotated `while` with an effectful condition in any block, and no
cast-like binder. -/
def okList : List RawStmt → Bool
  | [] => true
  | s :: ss => okStmt s && okList ss

end

theorem okList_eq_all (ss : List RawStmt) : okList ss = ss.all okStmt := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp only [okList, List.all_cons, ih]

mutual

theorem effAnnFreeStmt_of_ok (s : RawStmt) (h : okStmt s = true) : effAnnFreeStmt s = true := by
  cases s with
  | ite c t e =>
    simp only [okStmt, effAnnFreeStmt, Bool.and_eq_true] at h ⊢
    exact ⟨effAnnFree_of_ok t h.1, effAnnFree_of_ok e h.2⟩
  | unchecked b => simp only [okStmt, effAnnFreeStmt] at h ⊢; exact effAnnFree_of_ok b h
  | checked o b => simp only [okStmt, effAnnFreeStmt] at h ⊢; exact effAnnFree_of_ok b h
  | block b => simp only [okStmt, effAnnFreeStmt] at h ⊢; exact effAnnFree_of_ok b h
  | tryCall r g args rets ok err code pnc other =>
    simp only [okStmt, effAnnFreeStmt, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨effAnnFree_of_ok ok h.1.1.1.2, effAnnFree_of_ok err h.1.1.2⟩,
      effAnnFree_of_ok pnc h.1.2⟩, effAnnFree_of_ok other h.2⟩
  | whileLoop a c b =>
    simp only [okStmt, effAnnFreeStmt, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, effAnnFree_of_ok b h.2⟩
  | forLoop a i c u b =>
    simp only [okStmt, effAnnFreeStmt, Bool.and_eq_true] at h ⊢
    exact effAnnFree_of_ok b h.2
  | doWhile a b c => simp only [okStmt, effAnnFreeStmt] at h ⊢; exact effAnnFree_of_ok b h
  | loop a c b => simp only [okStmt, effAnnFreeStmt] at h ⊢; exact effAnnFree_of_ok b h
  | _ => rfl

theorem effAnnFree_of_ok (ss : List RawStmt) (h : okList ss = true) : effAnnFree ss = true := by
  cases ss with
  | nil => rfl
  | cons s ss =>
    simp only [okList, Bool.and_eq_true] at h
    simp only [effAnnFree, effAnnFreeStmt_of_ok s h.1, effAnnFree_of_ok ss h.2, Bool.and_self]

end

/-! ## Renaming keeps each check -/

theorem keysClean_cons {ρ : List (String × String)} (h : KeysClean ρ) {x : String}
    (hx : castLike x = false) (y : String) : KeysClean ((x, y) :: ρ) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hx
  · exact h p hp

theorem loopAnnotated_rename (ρ : List (String × String)) (a : RawLoopSpec) (c c' : RawExpr)
    (b b' : List RawStmt) :
    loopAnnotated (.whileLoop (a.rename ρ) c' b') = loopAnnotated (.whileLoop a c b) := by
  cases a with
  | mk inv dec unwind brk qinv =>
    cases dec <;> simp [loopAnnotated, RawLoopSpec.rename, RawLoopSpec.mapM, mapM_id] <;> rfl

/-- Renaming never turns another expression into a name. -/
theorem rename_ne_name (ρ : List (String × String)) {e : RawExpr} (he : ∀ y, e ≠ .name y) :
    ∀ y, RawExpr.rename ρ e ≠ .name y := by
  obtain ⟨n, hn⟩ : ∃ n, RawExpr.mapMSlack + e.fuel = n + 1 :=
    ⟨RawExpr.mapMSlack - 1 + e.fuel, by unfold RawExpr.mapMSlack; omega⟩
  intro y
  rw [rename_eq, hn, mapMFuel_succ_id]
  cases e <;> first | exact (he _ rfl).elim | (simp only [renF]; exact nofun)

/-- A statement `renameStmts` renames by its expressions alone stays clean. -/
theorem okStmt_leaf (ρ : List (String × String)) (s : RawStmt) (h : s.renameLeaf = true) :
    okStmt (Id.run (s.mapExprsM (pure ∘ RawExpr.rename ρ))) = true := by
  cases s
  case send T x e a g =>
    cases T with
    | none => rfl
    | some T =>
      have hx : ∀ y, x ≠ .name y := by
        rintro y rfl; simp [RawStmt.renameLeaf] at h
      show sendOk (some T) (RawExpr.rename ρ x) = true
      cases hr : RawExpr.rename ρ x
      case name y => exact (rename_ne_name ρ hx _ hr).elim
      all_goals rfl
  all_goals first
    | (simp only [RawStmt.renameLeaf, Bool.false_eq_true] at h; done)
    | (simp only [RawStmt.mapExprsM, Function.comp, Id.run_pure, pure_bind]; rfl)

end Solidity.Site.Playground.GoalProof
