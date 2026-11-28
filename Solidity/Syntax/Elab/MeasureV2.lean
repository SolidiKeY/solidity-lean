import Solidity.Syntax.Elab.CallMeasure

/-!
# The elaborator knot's measure, v2

An addition to `Syntax/Elab/Measure.lean`, which stays as it is.  The knot of
`Syntax/Elab/Stmt.lean` has three entries (`hoistCallCore`, `elabStmtP`,
`elabCallRet`); v1 measures five record fields, two of which (`hoistStmt`,
`elabStmt1`) the knot closes without recursion, and its `cut` is `Classical`.

* `Knot`, `cut`, `fix`: callbacks indexed by an entry, the callbacks failing
  off the entries below a level (decidable, so computable), and the knot of a
  functional `F` by well-founded recursion: `fix μ F i` is `F` over the cut
  below `i` (`fix_eq`), with no proof obligation.
* `fix_fixed`, `fix_unique`: where `F` is `Stable` (the same over a cut as over
  the callbacks), `fix μ F` satisfies `K = F K` and is its only stable solution.
* `fix_induction`: predicates on successful runs that `F` keeps hold of
  `fix μ F`, with no guard and no stability.
* `Call`, `rank`: the three entries and a candidate rank, lexicographic in the
  scope's `callRank`, the source loops left, the expression height, a tier (a
  call arm, an expression, a statement's control weight) and the nodes.
* Decreases of `rank`, each under the stated bound on the callee's input
  (`rank_lt`): a callee's body (`rank_body`, the scopes of `elabCallRetCore`), a
  subexpression (`rank_hoist`), a call's argument (`rank_arg`), a statement's
  own expression (`rank_own`) and child (`rank_child`), a lowered loop
  (`rank_lowered`).

`rank` is not a measure of the knot as it stands: these lemmas cover the call
arm, scopes, arguments, blocks and loop lowering, and their bounds fail at
other arms.  `hoistWith` writes a `while` loop (checked `**`, `#sliceCopy`) and
statements as high as its input (`a || f()`, an array or struct literal), where
`rank_written` does not apply; `elabStmt1With` re-enters at a statement no
lower (`require(c, m)`, a signed compound assignment, a tuple assignment); and
the dispatch helpers write an `if` as high as the call.  A rank for those arms,
and `Stable` at the knot's functional, are not established here.  The cycles of
`Examples/ElabTotal/Measure.lean` and `Examples/ElabTotal/Guard.lean` are ascents
in `rank` (`Examples/ElabTotal/MeasureV2.lean`).
-/

namespace Solidity.ElabV2

open Semantics ElabCallHeight ElabLoopMeasure

section Fix

variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  {ι : Type} {β : ι → Type}

/-- The knot's callbacks: an elaboration per entry. -/
abbrev Knot (ι : Type) (β : ι → Type) := (i : ι) → ElabM (β i)

/-- `k` below `a`: an entry whose measure is not below `a` fails. -/
def cut (μ : ι → ElabScope → α) (a : α) (k : Knot ι β) : Knot ι β :=
  fun i sc => if WellFoundedRelation.rel (μ i sc) a then (k i).run sc
    else (throw "" : ElabM (β i)).run sc

/-- Callbacks that run alike below `a` have the same cut. -/
theorem cut_congr {μ : ι → ElabScope → α} {a : α} {k k' : Knot ι β}
    (h : ∀ i sc, WellFoundedRelation.rel (μ i sc) a → (k i).run sc = (k' i).run sc) :
    cut μ a k = cut μ a k' := by
  funext i sc
  by_cases hlt : WellFoundedRelation.rel (μ i sc) a
  · exact (if_pos hlt).trans ((h i sc hlt).trans (if_pos hlt).symm)
  · exact (if_neg hlt).trans (if_neg hlt).symm

/-- `F` at the level `a`, over its own results below `a`. -/
def fixAt (μ : ι → ElabScope → α) (F : Knot ι β → Knot ι β) (a : α) (i : ι) (sc : ElabScope) :
    StateT (ECtx × Nat) (StateT CallMemo (Except String)) (β i) :=
  (F (fun j sc' => if _h : WellFoundedRelation.rel (μ j sc') a then fixAt μ F (μ j sc') j sc'
    else (throw "" : ElabM (β j)).run sc') i).run sc
termination_by a
decreasing_by assumption

/-- **The knot of `F`**, by recursion on the measure. -/
def fix (μ : ι → ElabScope → α) (F : Knot ι β → Knot ι β) : Knot ι β :=
  fun i sc => fixAt μ F (μ i sc) i sc

/-- The knot at `i` is `F` over the knot cut below `i`. -/
theorem fix_eq (μ : ι → ElabScope → α) (F : Knot ι β → Knot ι β) (i : ι) (sc : ElabScope) :
    (fix μ F i).run sc = (F (cut μ (μ i sc) (fix μ F)) i).run sc := by
  show fixAt μ F (μ i sc) i sc = _
  rw [fixAt]
  refine congrArg (fun k : Knot ι β => (F k i).run sc) ?_
  funext j sc'
  by_cases hlt : WellFoundedRelation.rel (μ j sc') (μ i sc)
  · exact (dif_pos hlt).trans (if_pos hlt).symm
  · exact (dif_neg hlt).trans (if_neg hlt).symm

/-- **The arm's decrease**: `F` at `i` is the same over `K` cut below `i`. -/
def Stable (μ : ι → ElabScope → α) (F : Knot ι β → Knot ι β) (K : Knot ι β) : Prop :=
  ∀ i sc, (F (cut μ (μ i sc) K) i).run sc = (F K i).run sc

/-- Where `F` is stable, its knot satisfies the defining equation. -/
theorem fix_fixed {μ : ι → ElabScope → α} {F : Knot ι β → Knot ι β}
    (h : Stable μ F (fix μ F)) : fix μ F = F (fix μ F) := by
  funext i sc
  exact (fix_eq μ F i sc).trans (h i sc)

/-- A solution at which `F` is stable is the knot. -/
theorem fix_unique {μ : ι → ElabScope → α} {F : Knot ι β → Knot ι β} {K : Knot ι β}
    (hK : K = F K) (h : Stable μ F K) : K = fix μ F := by
  suffices key : ∀ a i sc, μ i sc = a → (K i).run sc = (fix μ F i).run sc by
    funext i sc
    exact key _ i sc rfl
  intro a
  refine WellFounded.induction (C := fun a => ∀ i sc, μ i sc = a →
    (K i).run sc = (fix μ F i).run sc) WellFoundedRelation.wf a ?_
  intro a ih i sc ha
  subst ha
  calc (K i).run sc = (F K i).run sc := by rw [← hK]
    _ = (F (cut μ (μ i sc) K) i).run sc := (h i sc).symm
    _ = (F (cut μ (μ i sc) (fix μ F)) i).run sc := by
      rw [cut_congr (k := K) (k' := fix μ F) fun j sc' hlt => ih _ hlt j sc' rfl]
    _ = (fix μ F i).run sc := (fix_eq μ F i sc).symm

/-- Every successful run of every entry of `k` meets `Q`. -/
def Sat (Q : (i : ι) → ElabScope → ECtx × Nat → β i → ECtx × Nat → Prop) (k : Knot ι β) : Prop :=
  ∀ i sc st b st' m m', (((k i).run sc).run st).run m = .ok ((b, st'), m') → Q i sc st b st'

/-- **Induction over the knot's successful runs**: what `F` keeps holds of it. -/
theorem fix_induction {μ : ι → ElabScope → α} {F : Knot ι β → Knot ι β}
    (Q : (i : ι) → ElabScope → ECtx × Nat → β i → ECtx × Nat → Prop)
    (h : ∀ K, Sat Q K → Sat Q (F K)) : Sat Q (fix μ F) := by
  suffices key : ∀ a i sc, μ i sc = a → ∀ st b st' m m',
      (((fix μ F i).run sc).run st).run m = .ok ((b, st'), m') → Q i sc st b st' from
    fun i sc => key _ i sc rfl
  intro a
  refine WellFounded.induction (C := fun a => ∀ i sc, μ i sc = a → ∀ st b st' m m',
    (((fix μ F i).run sc).run st).run m = .ok ((b, st'), m') → Q i sc st b st')
    WellFoundedRelation.wf a ?_
  intro a ih i sc ha st b st' m m' hr
  subst ha
  rw [fix_eq] at hr
  refine h (cut μ (μ i sc) (fix μ F)) ?_ i sc st b st' m m' hr
  intro j sc' st b st' m m' hr
  by_cases hlt : WellFoundedRelation.rel (μ j sc') (μ i sc)
  · rw [show (cut μ (μ i sc) (fix μ F) j).run sc' = (fix μ F j).run sc' from if_pos hlt] at hr
    exact ih _ hlt j sc' rfl st b st' m m' hr
  · rw [show (cut μ (μ i sc) (fix μ F) j).run sc' = (throw "" : ElabM (β j)).run sc' from
      if_neg hlt] at hr
    cases hr

end Fix

/-- The knot's entries: `hoistCallCore`, `elabStmtP` and `elabCallRet`. -/
inductive Call where
  | hoist (e : RawExpr)
  | stmt (s : RawStmt)
  | callRet (f : String) (args : List RawExpr) (res : Option (Var × PrimTy)) (resW : Nat)
      (targets ctor resNew selfFrame : Bool)

/-- What each entry returns. -/
abbrev Call.Res (C : Contract) : Call → Type
  | .hoist _ => SProg C × RawExpr
  | .stmt _ => SProg C
  | .callRet .. => SProg C × Option (NCtx × RefTy × Var × Bool) × List (Var × LocalTy)

mutual
/-- The height of a statement's expressions, its blocks' included; `f(a);` is the call's. -/
def stmtHeight : RawStmt → Nat
  | .block b | .unchecked b | .checked _ b => listHeight b
  | .ite c t e => max (height c) (max (listHeight t) (listHeight e))
  | .tryCall r _ as _ ok err _ pnc other => max (heights (r :: as))
      (max (max (listHeight ok) (listHeight err)) (max (listHeight pnc) (listHeight other)))
  | .whileLoop a c b | .doWhile a b c | .loop a c b => max (heights (a.exprs ++ [c])) (listHeight b)
  | .forLoop a i c u b => max (heights (a.exprs ++ c.toList))
      (max (listHeight i) (max (listHeight u) (listHeight b)))
  | .call f as => max (height f) (match f with | .name g => height (.call g as) | _ => heights as)
  | s => heights s.exprs
def listHeight : List RawStmt → Nat
  | [] => 0
  | s :: ss => max (stmtHeight s) (listHeight ss)
end

/-- A rank: the scope's `callRank`, source loops, height, tier, nodes. -/
abbrev Rank := (Nat × Nat × Nat) × Nat × Nat × Nat × Nat

instance : DecidableRel (WellFoundedRelation.rel (α := Nat)) := fun a b =>
  inferInstanceAs (Decidable (a < b))

instance {α β : Type} [WellFoundedRelation α] [WellFoundedRelation β] [DecidableEq α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    [DecidableRel (WellFoundedRelation.rel (α := β))] :
    DecidableRel (WellFoundedRelation.rel (α := α × β)) := fun (a, b) (c, d) =>
  if h : WellFoundedRelation.rel a c then isTrue (Prod.Lex.left _ _ h)
  else if e : a = c then
    if h' : WellFoundedRelation.rel b d then isTrue (by subst e; exact Prod.Lex.right _ h')
    else isFalse fun hl => by
      cases hl with
      | left _ _ x => exact h x
      | right _ x => exact h' x
  else isFalse fun hl => by
    cases hl with
    | left _ _ x => exact h x
    | right _ _ => exact e rfl

/-- **A candidate rank** of the knot's entries (see the header for where it fails). -/
def rank (C : Contract) : Call → ElabScope → Rank
  | .hoist e, sc => (sc.callRank C, 0, height e, 1, e.nodes)
  | .stmt s, sc => (sc.callRank C, stmtCount s, stmtHeight s, CalleeKernel.stmtWeight s + 1, 0)
  | .callRet f args _ _ _ ctor _ _, sc => (sc.callRank C ctor, 0, height (.call f args), 0, 0)

/-- A rank is below another: the scope no higher, then the components in turn. -/
theorem rank_lt {s s' : Nat × Nat × Nat} {l h t n l' h' t' n' : Nat}
    (hs : s' = s ∨ WellFoundedRelation.rel s' s) (hl : l' ≤ l) (hh : l' = l → h' ≤ h)
    (ht : l' = l → h' = h → t' < t ∨ (t' = t ∧ n' < n)) :
    WellFoundedRelation.rel (α := Rank) (s', l', h', t', n') (s, l, h, t, n) := by
  rcases hs with rfl | hs
  · refine Prod.Lex.right _ ?_
    rcases Nat.lt_or_eq_of_le hl with hl | rfl
    · exact Prod.Lex.left _ _ hl
    · refine Prod.Lex.right _ ?_
      rcases Nat.lt_or_eq_of_le (hh rfl) with hh | rfl
      · exact Prod.Lex.left _ _ hh
      · refine Prod.Lex.right _ ?_
        rcases ht rfl rfl with ht | ⟨rfl, hn⟩
        · exact Prod.Lex.left _ _ ht
        · exact Prod.Lex.right _ hn
  · exact Prod.Lex.left _ _ hs

/-- The call rank reads the scope's `top`, `recs` and `funs` only. -/
theorem callRank_eq (C : Contract) {sc sc' : ElabScope} (ht : sc'.top = sc.top)
    (hr : sc'.recs = sc.recs) (hf : sc'.funs = sc.funs) (ctor : Bool) :
    sc'.callRank C ctor = sc.callRank C ctor := by
  simp only [ElabScope.callRank, ElabScope.unframedCount, ht, hr, hf]

/-- A scope's rank is no higher than its rank at a constructor's entry. -/
theorem callRank_le (C : Contract) (sc : ElabScope) (ctor : Bool) :
    sc.callRank C = sc.callRank C ctor ∨
      WellFoundedRelation.rel (sc.callRank C) (sc.callRank C ctor) := by
  cases ctor
  · exact .inl rfl
  · cases ht : sc.top
    · exact .inr (ElabScope.callRank_ctor C sc sc ht)
    · exact .inl (by simp only [ElabScope.callRank, ht, Bool.or_false, Bool.or_true])

/-- A branch's scope (`top := false`) is no higher. -/
theorem callRank_branch (C : Contract) (sc : ElabScope) :
    ({ sc with top := false } : ElabScope).callRank C = sc.callRank C ∨
      WellFoundedRelation.rel (({ sc with top := false } : ElabScope).callRank C) (sc.callRank C) := by
  cases ht : sc.top
  · exact .inl (callRank_eq C (sc' := { sc with top := false }) (sc := sc) ht.symm rfl rfl false)
  · exact .inr (ElabScope.callRank_top C sc _ ht rfl)

/-- **A callee's scope is below the call's** (`elabCallRetCore`'s): the constructor's
or a strict prefix of the functions, the frames kept; or a recursive callee's fresh frame. -/
theorem callRank_body (C : Contract) (sc sc' : ElabScope) (f : String) (ctor : Bool)
    (ht : sc'.top = false)
    (h : (sc'.recs = sc.recs ∧ (ctor = true ∨
          ∃ i, sc.funs.findIdx? (·.1 == f) = some i ∧ sc'.funs = sc.funs.take i)) ∨
      (isRecursiveC C f = true ∧ sc.recs.find? (·.name == f) = none ∧
        ∃ rf : RecFrame, rf.name = f ∧ sc'.recs = rf :: sc.recs)) :
    WellFoundedRelation.rel (sc'.callRank C) (sc.callRank C ctor) := by
  cases ctor
  · rcases h with ⟨hr, hc | ⟨i, hi, hf⟩⟩ | ⟨hrec, hnone, rf, rfl, hr⟩
    · cases hc
    · rw [callRank_eq C (sc := { sc with top := false, funs := sc.funs.take i }) ht hr hf]
      exact ElabScope.callRank_found C sc f i hi
    · rw [callRank_eq C (sc := { sc with top := false, funs := sc'.funs, recs := rf :: sc.recs })
        ht hr rfl]
      exact ElabScope.callRank_freshFrame C sc rf sc'.funs hrec hnone
  · exact ElabScope.callRank_ctor C sc sc' ht

section Decrease

variable (C : Contract) (sc : ElabScope)

/-- `elabCallRet` to a statement of the callee's body, in the callee's scope. -/
theorem rank_body (sc' : ElabScope) (s : RawStmt) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (resW : Nat) (targets ctor resNew selfFrame : Bool)
    (ht : sc'.top = false)
    (h : (sc'.recs = sc.recs ∧ (ctor = true ∨
          ∃ i, sc.funs.findIdx? (·.1 == f) = some i ∧ sc'.funs = sc.funs.take i)) ∨
      (isRecursiveC C f = true ∧ sc.recs.find? (·.name == f) = none ∧
        ∃ rf : RecFrame, rf.name = f ∧ sc'.recs = rf :: sc.recs)) :
    WellFoundedRelation.rel (rank C (.stmt s) sc')
      (rank C (.callRet f args res resW targets ctor resNew selfFrame) sc) :=
  Prod.Lex.left _ _ (callRank_body C sc sc' f ctor ht h)

/-- `hoistCallCore` to an expression of less height, or as high with fewer nodes. -/
theorem rank_hoist {a e : RawExpr}
    (h : height a < height e ∨ height a = height e ∧ a.nodes < e.nodes) :
    WellFoundedRelation.rel (rank C (.hoist a) sc) (rank C (.hoist e) sc) :=
  rank_lt (.inl rfl) (Nat.le_refl 0) (fun _ => by omega) (fun _ hh => .inr ⟨rfl, by omega⟩)

/-- `elabCallRet` to one of its arguments. -/
theorem rank_arg (f : String) {a : RawExpr} {args : List RawExpr} (h : a ∈ args)
    (res : Option (Var × PrimTy)) (resW : Nat) (targets ctor resNew selfFrame : Bool) :
    WellFoundedRelation.rel (rank C (.hoist a) sc)
      (rank C (.callRet f args res resW targets ctor resNew selfFrame) sc) :=
  rank_lt (callRank_le C sc ctor) (Nat.le_refl 0) (fun _ => Nat.le_of_lt (argument_lt_call f h))
    (fun _ hh => absurd hh (Nat.ne_of_lt (argument_lt_call f h)))

/-- `hoistCallCore` to the call arm, at a call no higher. -/
theorem rank_call {e : RawExpr} {f : String} {args : List RawExpr}
    (h : height (.call f args) ≤ height e) (res : Option (Var × PrimTy)) (resW : Nat)
    (targets resNew selfFrame : Bool) :
    WellFoundedRelation.rel (rank C (.callRet f args res resW targets false resNew selfFrame) sc)
      (rank C (.hoist e) sc) :=
  rank_lt (.inl rfl) (Nat.le_refl 0) (fun _ => h) (fun _ _ => .inl Nat.zero_lt_one)

/-- `hoistCallCore` to a statement, where that has no source loop and less height. -/
theorem rank_written {e : RawExpr} {s : RawStmt} {sc' : ElabScope}
    (hs : sc'.callRank C = sc.callRank C ∨ WellFoundedRelation.rel (sc'.callRank C) (sc.callRank C))
    (hc : stmtCount s = 0) (h : stmtHeight s < height e) :
    WellFoundedRelation.rel (rank C (.stmt s) sc') (rank C (.hoist e) sc) :=
  rank_lt hs (Nat.le_of_eq hc) (fun _ => Nat.le_of_lt h) (fun _ hh => absurd hh (Nat.ne_of_lt h))

/-- `elabStmtP` to a statement with fewer source loops, then less height, then less weight. -/
theorem rank_stmt {s s' : RawStmt} {sc' : ElabScope}
    (hs : sc'.callRank C = sc.callRank C ∨ WellFoundedRelation.rel (sc'.callRank C) (sc.callRank C))
    (h : stmtCount s' < stmtCount s ∨ stmtCount s' = stmtCount s ∧
      (stmtHeight s' < stmtHeight s ∨ stmtHeight s' = stmtHeight s ∧
        CalleeKernel.stmtWeight s' < CalleeKernel.stmtWeight s)) :
    WellFoundedRelation.rel (rank C (.stmt s') sc') (rank C (.stmt s) sc) :=
  rank_lt hs (by omega) (fun _ => by omega) (fun _ _ => .inl (by omega))

/-- `elabStmtP` to an expression no higher than the statement. -/
theorem rank_stmt_hoist {s : RawStmt} {e : RawExpr} (h : height e ≤ stmtHeight s) :
    WellFoundedRelation.rel (rank C (.hoist e) sc) (rank C (.stmt s) sc) :=
  rank_lt (.inl rfl) (Nat.zero_le _) (fun _ => h)
    (fun _ _ => .inl (Nat.succ_lt_succ (CalleeKernel.stmtWeight_pos s)))

/-- `elabStmtP` to the call arm; a constructor's from a deploying scope (`elabCtorWith`). -/
theorem rank_stmt_call {s : RawStmt} {f : String} {args : List RawExpr}
    (h : height (.call f args) ≤ stmtHeight s) (res : Option (Var × PrimTy)) (resW : Nat)
    (targets ctor resNew selfFrame : Bool) (hc : ctor = true → sc.top = true) :
    WellFoundedRelation.rel (rank C (.callRet f args res resW targets ctor resNew selfFrame) sc)
      (rank C (.stmt s) sc) := by
  refine rank_lt (.inl ?_) (Nat.zero_le _) (fun _ => h) (fun _ _ => .inl (Nat.succ_pos _))
  cases ctor
  · rfl
  · simp only [ElabScope.callRank, hc rfl, Bool.or_true, Bool.or_false]

end Decrease

/-- A statement's own expressions are no higher than it. -/
theorem exprs_le_stmtHeight (s : RawStmt) : heights s.exprs ≤ stmtHeight s := by
  cases s <;> simp only [stmtHeight] <;> first
    | exact Nat.le_refl _
    | (simp only [RawStmt.exprs, heights]; omega)
    | (rename_i f as; cases f <;> simp only [RawStmt.exprs, heights, height] <;> omega)

/-- `elabStmtP` to one of the statement's own expressions. -/
theorem rank_own (C : Contract) (sc : ElabScope) {s : RawStmt} {e : RawExpr} (h : e ∈ s.exprs) :
    WellFoundedRelation.rel (rank C (.hoist e) sc) (rank C (.stmt s) sc) :=
  rank_stmt_hoist C sc (Nat.le_trans (mem_height_le h) (exprs_le_stmtHeight s))

/-- A list's member is no larger than the list, in each statement component. -/
theorem mem_le {s : RawStmt} {ss : List RawStmt} (h : s ∈ ss) :
    stmtCount s ≤ listCount ss ∧ stmtHeight s ≤ listHeight ss ∧
      CalleeKernel.stmtWeight s ≤ CalleeKernel.listWeight ss := by
  induction ss with
  | nil => cases h
  | cons t ss ih =>
    simp only [listCount, listHeight, CalleeKernel.listWeight]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- A statement's block is no larger than it, and lighter. -/
theorem block_le {s : RawStmt} {b : List RawStmt} (h : b ∈ s.blocks) :
    listCount b ≤ stmtCount s ∧ listHeight b ≤ stmtHeight s ∧
      CalleeKernel.listWeight b < CalleeKernel.stmtWeight s := by
  cases s <;> simp only [RawStmt.blocks, List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals
    simp only [stmtCount, stmtHeight, CalleeKernel.stmtWeight]
    rcases h with rfl | rfl | rfl | rfl <;> omega

/-- `elabStmtP` to a statement of one of its blocks, in a scope no higher. -/
theorem rank_child (C : Contract) {sc sc' : ElabScope} {s s' : RawStmt} {b : List RawStmt}
    (hs : sc'.callRank C = sc.callRank C ∨ WellFoundedRelation.rel (sc'.callRank C) (sc.callRank C))
    (hb : b ∈ s.blocks) (h : s' ∈ b) :
    WellFoundedRelation.rel (rank C (.stmt s') sc') (rank C (.stmt s) sc) := by
  have := mem_le h
  have := block_le hb
  exact rank_stmt C sc hs (by omega)

/-- `elabStmtP` at a source loop to a statement of its lowering. -/
theorem rank_lowered [FreshNames] (C : Contract) {sc sc' : ElabScope} (rs : Option (List String))
    (s : RawStmt) (hroot : rootCount s = 1) (sc₀ : ElabScope) (st st' : ECtx × Nat)
    (m m' : CallMemo) (out : List RawStmt)
    (hrun : (((lowerLoops rs [s]).run sc₀).run st).run m = .ok ((out, st'), m'))
    (hs : sc'.callRank C = sc.callRank C ∨ WellFoundedRelation.rel (sc'.callRank C) (sc.callRank C))
    {s' : RawStmt} (h : s' ∈ out) :
    WellFoundedRelation.rel (rank C (.stmt s') sc') (rank C (.stmt s) sc) := by
  have := (mem_le h).1
  have := lowerLoops_single_count rs s sc₀ st st' m m' out hrun
  exact rank_stmt C sc hs (by omega)

end Solidity.ElabV2
