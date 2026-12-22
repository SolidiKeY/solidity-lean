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
    cases dec <;> simp [loopAnnotated, RawLoopSpec.rename, RawLoopSpec.mapM] <;> rfl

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

/-- The postcondition `renameStmts_ok` proves. -/
abbrev OkOut (out : List RawStmt) : Prop := okList out = true

open CalleeKernel in
/-- **Renaming keeps a clean body clean**: with keys that are not cast-like,
every successful run of `renameStmts ρ ss` on a body with `okList` returns a
body with `okList`. -/
theorem renameStmts_ok (n : Nat) :
    ∀ (ρ : List (String × String)) (ss : List RawStmt), listWeight ss ≤ n → KeysClean ρ →
      okList ss = true → Post OkOut (renameStmts ρ ss) := by
  induction n with
  | zero =>
    intro ρ ss h _ _
    cases ss with
    | nil => rw [renameStmts_nil]; exact post_pure rfl
    | cons s ss => have := stmtWeight_pos s; simp only [listWeight] at h; omega
  | succ n ih =>
    intro ρ ss hw hρ hok
    cases ss with
    | nil => rw [renameStmts_nil]; exact post_pure rfl
    | cons s ss =>
      simp only [okList, Bool.and_eq_true] at hok
      obtain ⟨hs, hss⟩ := hok
      have tail (ρ' : List (String × String)) (h' : KeysClean ρ') :
          Post OkOut (renameStmts ρ' ss) :=
        ih ρ' ss (by have := stmtWeight_pos s; simp only [listWeight] at hw; omega) h' hss
      have sub (b : List RawStmt) (hb : listWeight b < stmtWeight s)
          (ρ' : List (String × String)) (h' : KeysClean ρ') (hb' : okList b = true) :
          Post OkOut (renameStmts ρ' b) :=
        ih ρ' b (by simp only [listWeight] at hw; omega) h' hb'
      have leaf (hl : s.renameLeaf = true) : Post OkOut (renameStmts ρ (s :: ss)) := by
        rw [renameStmts_leaf ρ ss s hl]
        refine post_bind (tail ρ hρ) fun rest hr => post_pure ?_
        simp only [OkOut, okList, okStmt_leaf ρ s hl, hr, Bool.and_self]
      have fresh (x b : String) (hx : castLike x = false) (hb : b = "se" ∨ b = "sp" ∨ b = "mv")
          (mk : String → RawStmt) (hmk : ∀ y, castLike y = false → okStmt (mk y) = true) :
          Post OkOut (do
            let y := toString (← freshCapture b)
            pure (mk y :: (← renameStmts ((x, y) :: ρ) ss))) := by
        refine post_bind (post_fresh _) ?_
        rintro v ⟨k, rfl⟩
        refine post_bind (tail _ (keysClean_cons hρ hx _)) fun rest hr => post_pure ?_
        simp only [OkOut, okList, hmk _ (castLike_fresh b hb k), hr, Bool.and_self]
      have whileOk (a : RawLoopSpec) (c : RawExpr) (b b' : List RawStmt)
          (h : (!(c.hasIncDec && loopAnnotated (.whileLoop a c b))) = true) :
          (!((RawExpr.rename ρ c).hasIncDec &&
            loopAnnotated (.whileLoop (a.rename ρ) (RawExpr.rename ρ c) b'))) = true := by
        rw [loopAnnotated_rename ρ a c (RawExpr.rename ρ c) b b']
        cases hl : loopAnnotated (.whileLoop a c b)
        · simp
        · simp only [hl, Bool.and_true, Bool.not_eq_true'] at h
          simp [hasIncDec_rename hρ h]
      have declx {x : String} (h : (!castLike x) = true) : castLike x = false := by simpa using h
      cases s
      case decl T x i =>
        rw [renameStmts_decl]
        exact fresh x "se" (declx hs) (by simp)
          (fun y => .decl T y (i.map (RawExpr.rename ρ)))
          fun y hy => by simp [okStmt, declOk, hy]
      case declStorage T x i =>
        rw [renameStmts_declStorage]
        exact fresh x "sp" (declx hs) (by simp)
          (fun y => .declStorage T y (i.map (RawExpr.rename ρ)))
          fun y hy => by simp [okStmt, declOk, hy]
      case declMemory T x i =>
        rw [renameStmts_declMemory]
        exact fresh x "mv" (declx hs) (by simp)
          (fun y => .declMemory T y (i.map (RawExpr.rename ρ)))
          fun y hy => by simp [okStmt, declOk, hy]
      case declStoragePush T x b =>
        rw [renameStmts_declStoragePush]
        exact fresh x "sp" (declx hs) (by simp)
          (fun y => .declStoragePush T y (RawExpr.rename ρ b))
          fun y hy => by simp [okStmt, declOk, hy]
      case declPush T x b =>
        rw [renameStmts_declPush]
        exact fresh x "se" (declx hs) (by simp)
          (fun y => .declPush T y (RawExpr.rename ρ b))
          fun y hy => by simp [okStmt, declOk, hy]
      case ite c t e =>
        rw [renameStmts_ite]
        simp only [okStmt, Bool.and_eq_true] at hs
        refine post_bind (sub t (by simp only [stmtWeight]; omega) ρ hρ hs.1) fun t' ht => ?_
        refine post_bind (sub e (by simp only [stmtWeight]; omega) ρ hρ hs.2) fun e' he => ?_
        refine post_bind (tail ρ hρ) fun r hr => post_pure ?_
        simp only [OkOut, okList, okStmt, ht, he, hr, Bool.and_self]
      case unchecked b =>
        rw [renameStmts_unchecked]
        simp only [okStmt] at hs
        refine post_bind (sub b (by simp only [stmtWeight]; omega) ρ hρ hs) fun b' hb => ?_
        refine post_bind (tail ρ hρ) fun r hr => post_pure ?_
        simp only [OkOut, okList, okStmt, hb, hr, Bool.and_self]
      case checked o b =>
        rw [renameStmts_checked]
        simp only [okStmt] at hs
        refine post_bind (sub b (by simp only [stmtWeight]; omega) ρ hρ hs) fun b' hb => ?_
        refine post_bind (tail ρ hρ) fun r hr => post_pure ?_
        simp only [OkOut, okList, okStmt, hb, hr, Bool.and_self]
      case block b =>
        rw [renameStmts_block]
        simp only [okStmt] at hs
        refine post_bind (sub b (by simp only [stmtWeight]; omega) ρ hρ hs) fun b' hb => ?_
        refine post_bind (tail ρ hρ) fun r hr => post_pure ?_
        simp only [OkOut, okList, okStmt, hb, hr, Bool.and_self]
      case whileLoop a c b =>
        rw [renameStmts_whileLoop]
        simp only [okStmt, Bool.and_eq_true] at hs
        refine post_bind (sub b (by simp only [stmtWeight]; omega) ρ hρ hs.2) fun b' hb => ?_
        refine post_bind (tail ρ hρ) fun r hr => post_pure ?_
        simp only [OkOut, okList, okStmt, whileOk a c b b' hs.1, hb, hr, Bool.and_self]
      case doWhile a b c =>
        rw [renameStmts_doWhile]
        simp only [okStmt] at hs
        refine post_bind (sub b (by simp only [stmtWeight]; omega) ρ hρ hs) fun b' hb => ?_
        refine post_bind (tail ρ hρ) fun r hr => post_pure ?_
        simp only [OkOut, okList, okStmt, hb, hr, Bool.and_self]
      case loop a c b =>
        rw [renameStmts_loop]
        simp only [okStmt] at hs
        refine post_bind (sub b (by simp only [stmtWeight]; omega) ρ hρ hs) fun b' hb => ?_
        refine post_bind (tail ρ hρ) fun r hr => post_pure ?_
        simp only [OkOut, okList, okStmt, hb, hr, Bool.and_self]
      case send T x e a g =>
        cases T with
        | none => exact leaf rfl
        | some T =>
          cases x
          case name x =>
            rw [renameStmts_send]
            exact fresh x "se" (declx hs) (by simp)
              (fun y => .send (some T) (.name y) (RawExpr.rename ρ e) (RawExpr.rename ρ a) g)
              fun y hy => by simp [okStmt, declOk, sendOk, hy]
          all_goals exact leaf rfl
      case forLoop a i c u b =>
        simp only [okStmt, Bool.and_eq_true] at hs
        obtain ⟨⟨hi, hu⟩, hb⟩ := hs
        cases i with
        | nil =>
          rw [renameStmts_forLoop_nil]
          refine post_bind (sub u (by simp only [stmtWeight]; omega) ρ hρ hu) fun u' hu' => ?_
          refine post_bind (sub b (by simp only [stmtWeight]; omega) ρ hρ hb) fun b' hb' => ?_
          refine post_bind (tail ρ hρ) fun r hr => post_pure ?_
          simp only [OkOut, okList, okStmt, hu', hb', hr, Bool.and_self]
        | cons s₀ i =>
          rw [renameStmts_forLoop_cons]
          have hin : okList (s₀ :: i ++ [.forLoop a [] c u b]) = true := by
            simp only [okList_eq_all, List.all_append, List.all_cons, List.all_nil] at hi ⊢
            simp only [hi, okStmt, okList, hu, hb, Bool.and_self]
          refine post_bind (sub _ (by
            simp only [listWeight_append, listWeight, stmtWeight]
            have := stmtWeight_pos s₀
            omega) ρ hρ hin) fun out hout => ?_
          split
          · rename_i a' c' u' b' hlast
            refine post_bind (tail ρ hρ) fun r hr => post_pure ?_
            have hall : out.all okStmt = true := (okList_eq_all out).symm.trans hout
            have hl : okStmt (.forLoop a' [] c' u' b') = true :=
              List.all_eq_true.mp hall _ (List.mem_of_getLast? hlast)
            have hd : okList out.dropLast = true := by
              rw [okList_eq_all, List.all_eq_true]
              exact fun x hx => List.all_eq_true.mp hall x (List.dropLast_subset _ hx)
            simp only [okStmt, Bool.and_eq_true] at hl
            simp only [OkOut, okList, okStmt, hd, hl.1.2, hl.2, hr, Bool.and_self]
          · exact post_throw _
      case tupleDecl vs e =>
        rw [renameStmts_tupleDecl]
        simp only [okStmt, declOk, tupleOk, List.all_eq_true] at hs
        dsimp only
        refine post_bind (post_forIn (fun r => tupleOk r.fst = true ∧ KeysClean r.snd) vs _ _
          ⟨rfl, hρ⟩ ?_) ?_
        · rintro v hv r ⟨h1, h2⟩
          cases v with
          | none =>
            refine post_bind (post_pure (P := fun _ => True) trivial) fun _ _ =>
              post_pure ⟨?_, h2⟩
            simp only [stepVal, tupleOk, List.all_append, List.all_cons, List.all_nil]
            simpa [tupleOk] using h1
          | some p =>
            obtain ⟨T, x⟩ := p
            have hx : castLike x = false := by simpa using hs _ hv
            refine post_bind (post_fresh _) ?_
            rintro w ⟨k, rfl⟩
            refine post_bind (post_pure (P := fun _ => True) trivial) fun _ _ =>
              post_pure ⟨?_, keysClean_cons h2 hx _⟩
            simp only [stepVal, tupleOk, List.all_append, List.all_cons, List.all_nil]
            simpa [tupleOk, castLike_fresh "se" (by simp) k] using h1
        · rintro ⟨vs', ρ'⟩ ⟨h1, h2⟩
          refine post_bind (tail ρ' h2) fun r hr => post_pure ?_
          simp only [OkOut, okList, okStmt, declOk, h1, hr, Bool.and_self]
      case tryCall r g args rets ok err code pnc other =>
        rw [renameStmts_tryCall]
        simp only [okStmt, retsOk, Bool.and_eq_true, List.all_eq_true] at hs
        obtain ⟨⟨⟨⟨⟨hr, hc⟩, hok⟩, herr⟩, hpnc⟩, hoth⟩ := hs
        dsimp only
        refine post_bind (post_forIn
          (fun st => (st.fst.all fun r => !castLike r.2) = true ∧ KeysClean st.snd) rets _ _
          ⟨rfl, hρ⟩ ?_) ?_
        · rintro ⟨T, x⟩ hv st ⟨h1, h2⟩
          have hx : castLike x = false := by simpa using hr _ hv
          refine post_bind (post_fresh _) ?_
          rintro w ⟨k, rfl⟩
          refine post_bind (post_pure (P := fun _ => True) trivial) fun _ _ =>
            post_pure ⟨?_, keysClean_cons h2 hx _⟩
          simp only [stepVal, List.all_append, List.all_cons, List.all_nil, h1,
            castLike_fresh "se" (by simp) k, Bool.not_false, Bool.and_self]
        · rintro ⟨rets', ρok⟩ ⟨h1, h2⟩
          have cont (code' : Option String) (ρp : List (String × String))
              (h3 : (code'.all fun x => !castLike x) = true) (h4 : KeysClean ρp) :
              Post OkOut (do
                let a ← renameStmts ρok ok
                let b ← renameStmts ρ err
                let c ← renameStmts ρp pnc
                let d ← renameStmts ρ other
                let e ← renameStmts ρ ss
                pure (RawStmt.tryCall (RawExpr.rename ρ r) g (args.map (RawExpr.rename ρ)) rets'
                  a b code' c d :: e)) := by
            refine post_bind (sub ok (by simp only [stmtWeight]; omega) ρok h2 hok) fun ok' h5 =>
              ?_
            refine post_bind (sub err (by simp only [stmtWeight]; omega) ρ hρ herr) fun err' h6 =>
              ?_
            refine post_bind (sub pnc (by simp only [stmtWeight]; omega) ρp h4 hpnc) fun pnc' h7 =>
              ?_
            refine post_bind (sub other (by simp only [stmtWeight]; omega) ρ hρ hoth)
              fun other' h8 => ?_
            refine post_bind (tail ρ hρ) fun rest h9 => post_pure ?_
            simp only [OkOut, okList, okStmt, retsOk, h1, h3, h5, h6, h7, h8, h9, Bool.and_self]
          cases code with
          | none =>
            refine post_bind (post_pure (P := fun y => y = ((none : Option String), ρ)) rfl) ?_
            rintro _ rfl
            exact cont none ρ rfl hρ
          | some x =>
            have hx : castLike x = false := by simpa using hc
            refine post_bind (post_fresh _) ?_
            rintro w ⟨k, rfl⟩
            refine post_bind (post_pure (P := fun y => y = (some (toString (Var.fresh "se" k)),
              (x, toString (Var.fresh "se" k)) :: ρ)) rfl) ?_
            rintro _ rfl
            exact cont _ _ (by simp [castLike_fresh "se" (by simp) k]) (keysClean_cons hρ hx _)
      all_goals exact leaf rfl

/-! ## The plain obligation's renaming and loop lowering, unrolled -/

theorem post_map {α β : Type} {P : α → Prop} {Q : β → Prop} {x : ElabM α} {f : α → β}
    (h : Post P x) (hq : ∀ a, P a → Q (f a)) : Post Q (f <$> x) := by
  rw [← bind_pure_comp]
  exact post_bind h fun a ha => post_pure (hq a ha)

/-- Two continuations that agree on every value `x` can return give one computation. -/
theorem bind_congr_post {α β : Type} {P : α → Prop} {x : ElabM α} {f g : α → ElabM β}
    (hx : Post P x) (hfg : ∀ a, P a → f a = g a) : x >>= f = x >>= g := by
  funext sc st m
  change (x sc st m).bind (fun p => f p.1.1 sc p.1.2 p.2) =
    (x sc st m).bind (fun p => g p.1.1 sc p.1.2 p.2)
  cases h : x sc st m with
  | error e => rfl
  | ok v =>
    obtain ⟨⟨a, st1⟩, m1⟩ := v
    show f a sc st1 m1 = g a sc st1 m1
    rw [hfg a (hx sc st m a st1 m1 h)]

theorem keysClean_nil : KeysClean [] := nofun

theorem okList_take (n : Nat) {ss : List RawStmt} (h : okList ss = true) :
    okList (ss.take n) = true := by
  rw [okList_eq_all, List.all_eq_true] at h ⊢
  exact fun x hx => h x (List.mem_of_mem_take hx)

theorem okList_drop (n : Nat) {ss : List RawStmt} (h : okList ss = true) :
    okList (ss.drop n) = true := by
  rw [okList_eq_all, List.all_eq_true] at h ⊢
  exact fun x hx => h x (List.mem_of_mem_drop hx)

theorem okList_append {a b : List RawStmt} (ha : okList a = true) (hb : okList b = true) :
    okList (a ++ b) = true := by
  rw [okList_eq_all] at ha hb ⊢
  rw [List.all_append, ha, hb, Bool.and_self]

/-- `prepBody` keeps a clean body clean. -/
theorem prepBody_ok (nRets : Nat) {b : List RawStmt} (h : okList b = true) :
    Post OkOut (prepBody nRets b) := by
  unfold prepBody
  split
  · exact post_map (renameStmts_ok _ [] _ (Nat.le_refl _) keysClean_nil (okList_drop nRets h))
      fun r hr => okList_append (okList_take nRets h) hr
  · exact post_pure h

/-- **The plain obligation's renaming and loop lowering, on the unrolled
body**: given `AnyDeepEq` (the equation of the `partial def` `RawStmt.anyDeep`)
and a source body with `okList` (no annotated `while` with an effectful
condition, no binder named like a cast), renaming then lowering the unrolled
body is renaming then lowering the body, with every loop specification erased
(`eraseSpecs`), as one `ElabM` computation. -/
theorem renameLower_unrollLoops (hD : AnyDeepEq) (rets : List String) (nRets : Nat)
    (body : List RawStmt) (hok : okList body = true) :
    (renameStmts [] (unrollLoops body) >>= lowerBodyLoops rets nRets) =
      LowerUnrollProof.eraseSpecs <$> (renameStmts [] body >>= lowerBodyLoops rets nRets) := by
  rw [renameStmts_unrollLoops, bind_map_left, map_bind]
  refine bind_congr_post (renameStmts_ok _ [] body (Nat.le_refl _) keysClean_nil hok) fun b hb => ?_
  rw [lowerBodyLoops_unrollLoops_erase hD, lowerBodyLoops_eq, map_bind]
  refine bind_congr_post (prepBody_ok nRets hb) fun r hr => ?_
  rw [if_pos (effAnnFree_of_ok r hr)]

end Solidity.Site.Playground.GoalProof
