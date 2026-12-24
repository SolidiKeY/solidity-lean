import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers

/-!
# Closing the wallet's leaves

What `SocialRecovery`'s leaves need beyond `sol_auto` (see `Refusals.lean`), as checked lemmas over
the repository's own decision procedure (`Fml.toLS`, `LFml.decideLift`):

* `close` decides a leaf from the few premises named (`keep`), `a <= b` read as `!(a > b)` (`norm`),
  and with `split` in the cases of the premises' guards; `parts` takes a leaf's clauses apart;
* the lemmas after `via` do the linear steps on a counter that the decision does not do;
* `sol_parts` walks an obligation and hands back its leaves (`Parts`), one theorem each.

Every step runs with the standard heartbeat budget.
-/

namespace Solidity.Examples.Stress.SocialRecovery

open Decide

variable {C : Contract} {R : RuleSet} {Γ₀ Γ : Ctx}

/-! ## Fewer premises -/

/-- `0 <= x`, as the layout premise starts each word's range. -/
def isLow : {s : Srt} → Tm C Γ s → Bool
  | _, .app2 (.binop op _) (.app0 _) _ => op == .le
  | _, _ => false

/-- A premise without its range conjuncts. -/
def slim : Fml C Γ → Fml C Γ
  | .and (.and (.eq a b) φ) ψ => if isLow a then slim ψ else .and (.and (.eq a b) φ) (slim ψ)
  | .and φ ψ => .and φ (slim ψ)
  | φ => φ

theorem slim_holds (τ : State C Γ) (φ : Fml C Γ) : holds τ φ → holds τ (slim φ) := by
  fun_induction slim φ <;> simp_all [holds]

/-- The premises of `H` whose positions, the last one `0`, are in `ks`; the others hidden. -/
def keep : {Γ : Ctx} → Hyps C Γ₀ Γ → List Nat → Hyps C Γ₀ Γ
  | _, .nil, _ => .nil
  | _, .pre H a, ks =>
    if ks.contains 0 then .pre (keep H ((ks.filter (· != 0)).map (· - 1))) (slim a)
    else keep H (ks.map (· - 1))
  | _, .upd H m U, ks => .upd (keep H ks) m U
  | _, .havoc H, ks => .havoc (keep H ks)
  | _, .all H x p, ks => .all (keep H ks) x p
  | _, .bind H m x t, ks => .bind (keep H ks) m x t
  | _, .anon H xs, ks => .anon (keep H ks) xs
  | _, .allocAll H x A, ks => .allocAll (keep H ks) x A
  | _, .grow H, ks => .grow (keep H ks)

theorem keep_wrap (H : Hyps C Γ₀ Γ) : ∀ (ks : List Nat) (φ : Fml C Γ) (σ : State C Γ₀),
    holds σ ((keep H ks).wrap φ) → holds σ (H.wrap φ) := by
  induction H with
  | nil => exact fun _ _ _ h => h
  | pre H a ih =>
    intro ks φ σ h
    unfold keep at h
    split at h
    · exact ih _ (.imp a φ) σ ((keep H _).wrap_mono (φ := .imp (slim a) φ) (ψ := .imp a φ)
        (fun τ h ha => h (slim_holds τ a ha)) σ h)
    · exact H.wrap_mono (ψ := .imp a φ) (fun _ h _ => h) σ (ih _ _ _ h)
  | _ => rename_i ih; exact fun ks _ => ih ks _

/-! ## The decision, comparisons normalized -/

/-- `a <= b` as `!(a > b)`, `a >= b` as `!(a < b)`, another operation as it is. -/
def cmp : (op : BinOp) → (p : PrimTy) → op.accepts p = true →
    LTm C (.val p) → LTm C (.val p) → LTm C (.val (op.ret p))
  | .le, .uint, _, x, y =>
    .app1 (.unop .not (p := .bool) rfl) (.app2 (.binop .gt (p := .uint) rfl) x y)
  | .ge, .uint, _, x, y =>
    .app1 (.unop .not (p := .bool) rfl) (.app2 (.binop .lt (p := .uint) rfl) x y)
  | _, _, h, x, y => .app2 (.binop _ h) x y

theorem cmp_eval (g : State C []) (ν : AEnv) (op : BinOp) (p : PrimTy) (h : op.accepts p = true)
    (x y : LTm C (.val p)) :
    (cmp op p h x y).eval g ν = (LTm.app2 (.binop op h) x y).eval g ν := by
  have not_lt (a b : Int) : (!decide (a < b)) = decide (b ≤ a) := by
    rw [← decide_not]; exact decide_eq_decide.2 Int.not_lt
  unfold cmp
  split
  case h_3 => rfl
  all_goals
    rename_i x y
    show ((LTm.eval g ν x).bind fun a => (LTm.eval g ν y).bind _).bind _ =
      (LTm.eval g ν x).bind fun a => (LTm.eval g ν y).bind _
    rcases LTm.eval g ν x with _ | a <;> rcases LTm.eval g ν y with _ | b <;> try rfl
    exact congrArg some (not_lt ..)

/-- `cmp` at the head of a term. -/
def normT : {s : Srt} → LTm C s → LTm C s
  | _, .app2 (.binop op h) x y => cmp op _ h x y
  | _, t => t

theorem normT_eval (g : State C []) (ν : AEnv) {s : Srt} (t : LTm C s) :
    (normT t).eval g ν = t.eval g ν := by
  cases t with
  | app2 o x y => cases o <;> first | rfl | exact cmp_eval g ν ..
  | _ => rfl

/-- `normT` in every equation, and `¬(α ∧ β) → ψ` in the two cases of `α`. -/
def norm : LFml C → LFml C
  | .tt => .tt
  | .eq a b => .eq (normT a) (normT b)
  | .not φ => .not (norm φ)
  | .and φ ψ => .and (norm φ) (norm ψ)
  | .imp (.not (.and α β)) ψ =>
    .and (.imp (norm α) (.imp (.not (norm β)) (norm ψ))) (.imp (.not (norm α)) (norm ψ))
  | .imp φ ψ => .imp (norm φ) (norm ψ)
  | .all k p φ => .all k p (norm φ)

theorem norm_holds (g : State C []) (φ : LFml C) :
    ∀ ν : AEnv, (norm φ).holds g ν ↔ φ.holds g ν := by
  induction φ using norm.induct with
  | case1 => exact fun _ => .rfl
  | case2 a b => intro ν; simp only [norm, LFml.holds, normT_eval]
  | case3 φ ih => exact fun ν => not_congr (ih ν)
  | case4 φ ψ ih₁ ih₂ => exact fun ν => and_congr (ih₁ ν) (ih₂ ν)
  | case5 α β ψ iα iβ iψ =>
    intro ν; simp only [norm, LFml.holds, iα ν, iβ ν, iψ ν]
    by_cases h : α.holds g ν <;> simp [h]
  | case6 φ ψ h ih₁ ih₂ => intro ν; simp only [norm, LFml.holds, ih₁ ν, ih₂ ν]
  | case7 k p φ ih => exact fun ν => forall_congr' fun _ => ih _

/-- The guards of the implications among a leaf's premises. -/
def guards : LFml C → List (LFml C)
  | .imp φ ψ => of φ ++ guards ψ
  | .all _ _ φ => guards φ
  | _ => []
where of : LFml C → List (LFml C)
  | .and φ ψ => of φ ++ of ψ
  | .imp φ _ => [φ]
  | _ => []

/-- The leaf decided in every case of the formulas `gs`. -/
def decideIn : List (LFml C) → LFml C → Bool
  | [], l => l.decideLift
  | φ :: gs, l => decideIn gs (.imp φ l) && decideIn gs (.imp (.not φ) l)

theorem decideIn_valid : (gs : List (LFml C)) → (l : LFml C) → decideIn gs l = true → l.Valid
  | [], _, h => LFml.decideLift_valid h
  | φ :: gs, l, h => fun g ν => by
    have h := Bool.and_eq_true _ _ ▸ h
    exact (Classical.em (φ.holds g ν)).elim (decideIn_valid gs _ h.1 g ν)
      (decideIn_valid gs _ h.2 g ν)

/-- `Seq.checkCore` on the normalized leaf, with `split` in the cases of its guards. -/
def check (split : Bool) (ψ : Fml C []) : Bool :=
  (ψ.toLS true SymS.init).any fun l =>
    l.boundsOk && decideIn (if split then guards (norm l) else []) (norm l)

/-- **A leaf closed from the premises `ks`**, one kernel evaluation. -/
theorem close {H : Hyps C [] Γ} {φ : Fml C Γ} (ks : List Nat) (split : Bool := false)
    (h : ((H.wrap φ).modalFree && check split ((keep H ks).wrap φ)) = true) :
    Proves C R [] H φ := by
  simp only [check, Bool.and_eq_true, Option.any_eq_true] at h
  obtain ⟨hm, l, hl, -, hc⟩ := h
  exact .closeValid (fun σ => keep_wrap H ks φ σ (Fml.Valid.of_toLS hl
    (fun g ν => (norm_holds g l ν).1 (decideIn_valid _ _ hc g ν)) σ)) hm

/-! ## A leaf in two parts -/

/-- The conjuncts of a formula. -/
def clauses : Fml C Γ → List (Fml C Γ)
  | .and φ ψ => clauses φ ++ clauses ψ
  | φ => [φ]

theorem clauses_holds (τ : State C Γ) (φ : Fml C Γ) :
    (∀ ψ ∈ clauses φ, holds τ ψ) → holds τ φ := by
  fun_induction clauses φ <;> simp_all [holds, or_imp, forall_and]

/-- A conjunction. -/
def conj : List (Fml C Γ) → Fml C Γ
  | [] => .tt
  | [φ] => φ
  | φ :: l => .and φ (conj l)

theorem conj_holds (τ : State C Γ) (l : List (Fml C Γ)) (h : holds τ (conj l)) :
    ∀ ψ ∈ l, holds τ ψ := by
  fun_induction conj l <;> simp_all [holds]

/-- The clauses of `φ` whose positions are in `is`, or those that are not. -/
def part (b : Bool) (is : List Nat) (φ : Fml C Γ) : Fml C Γ :=
  conj (((clauses φ).zipIdx.filter (is.contains ·.2 == b)).map (·.1))

/-- A leaf from its clauses `is`, after the others. -/
theorem parts {H : Hyps C [] Γ} {φ : Fml C Γ} (is : List Nat)
    (h' : Proves C R [] H (part false is φ)) (h : Proves C R [] H (part true is φ)) (hm : (H.wrap φ).modalFree = true) :
    Proves C R [] H φ := by
  refine .closeValid (fun σ => H.wrap_and (fun τ h h' => clauses_holds τ φ fun ψ hψ => ?_) σ
    (h.sound σ) (h'.sound σ)) hm
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hψ
  have mem : ((clauses φ)[i], i) ∈ (clauses φ).zipIdx := by
    simp [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hi]
  cases e : is.contains i
  · exact conj_holds τ _ h' _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨mem, by simpa using e⟩, rfl⟩)
  · exact conj_holds τ _ h _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨mem, by simpa using e⟩, rfl⟩)

/-! ## Linear steps on a counter -/

abbrev bin (op : BinOp) (h : op.accepts .uint = true) (a b : Tm C Γ (.val .uint)) :
    Tm C Γ (.val (op.ret .uint)) := .app2 (.binop op h) a b
abbrev num (n : Nat) (h : PrimTy.uint.inRange n = true := by decide) : Tm C Γ (.val .uint) :=
  .app0 (.lit (p := .uint) ⟨n, h⟩)
/-- The equation a condition stands for. -/
abbrev is (b : Bool) (t : Tm C Γ (.val .bool)) : Fml C Γ := .eq t (.app0 (.lit (p := .bool) b))

/-- A leaf from a formula that gives it at the same state. -/
theorem via {H : Hyps C [] Γ} {φ χ : Fml C Γ} (h : Proves C R [] H χ)
    (hm : (H.wrap φ).modalFree = true) (hχ : ∀ τ : State C Γ, holds τ χ → holds τ φ) :
    Proves C R [] H φ := .closeValid (fun σ => H.wrap_mono hχ σ (h.sound σ)) hm

theorem bin_eval {τ : State C Γ} {op : BinOp} {h : op.accepts .uint = true}
    {a b : Tm C Γ (.val .uint)} :
    (bin op h a b).denote τ = (a.denote τ).bind fun x => binopT op h x (b.denote τ) := rfl
theorem lit_eval {τ : State C Γ} {p : PrimTy} {v : p.Denote} :
    (Tm.app0 (.lit v) : Tm C Γ _).denote τ = some v := rfl

/-- Linear arithmetic on what the words `ts` read. -/
macro "words " ts:term,+ : tactic => do
  let gen ← ts.getElems.mapM fun t => `(tacticSeq|
    (generalize Tm.denote _ $t = x at *; rcases x with _ | ⟨x, hx⟩; rotate_left; have hx' := hx))
  `(tactic| (simp only [is, holds, bin_eval, lit_eval] at *
             $[all_goals $gen]*
             all_goals simp [binopT, BinOp.shortT, BinOp.evalT, BinOp.evalNum, BinOp.arithInt,
               PrimTy.ofInt?, Semantics.uintBound] at *
             all_goals dsimp only [BinOp.ret, BinOp.isArith, PrimTy.Denote] at *
             all_goals simp [PrimTy.inRange] at *
             all_goals omega))

section Counter

/-! `c` is `find(storage, p)` and `old i p` its value in `\old(storage)`. -/

variable {H : Hyps C [] Γ} {A : Fml C Γ} {s : Tm C Γ .st} {p : Tm C Γ (.path (.prim .uint))}
  {a c o : Tm C Γ (.val .uint)}

abbrev now (s : Tm C Γ .st) (p : Tm C Γ (.path (.prim .uint))) := Tm.app2 .find s p
abbrev old (i : Idx Γ .old) (p : Tm C Γ (.path (.prim .uint))) := Tm.app2 .find (.pvS i) p

/-- `c = o -% 1` and `0 < o` give `c = o - 1`. -/
theorem pred_of_wrap
    (h : Proves C R [] H (.and (.eq c (bin .subW rfl o (num 1))) (is true (bin .lt rfl (num 0) o))))
    (hm : (H.wrap (.eq c (bin .sub rfl o (num 1)))).modalFree = true) :
    Proves C R [] H (.eq c (bin .sub rfl o (num 1))) :=
  via h hm fun _ h => by words c, o

/-- `c = o -% 1` and `!(o <= a)` give `a <= c`. -/
theorem le_pred (i : Idx Γ .old)
    (h : Proves C R [] H (.and (.eq (now s p) (bin .subW rfl (old i p) (num 1)))
      (is false (bin .le rfl (old i p) a))))
    (hm : (H.wrap (is true (bin .le rfl a (now s p)))).modalFree = true) :
    Proves C R [] H (is true (bin .le rfl a (now s p))) :=
  via h hm fun _ h => by words now s p, old i p, a

/-- `c = o + 1`, which returned, and `a <= o` give `a <= c`. -/
theorem le_succ (i : Idx Γ .old)
    (h : Proves C R [] H (.and (.eq (now s p) (bin .add rfl (old i p) (num 1)))
      (.and (is true (bin .le rfl a (old i p))) (is true (bin .le rfl (num 0) (now s p))))))
    (hm : (H.wrap (is true (bin .le rfl a (now s p)))).modalFree = true) :
    Proves C R [] H (is true (bin .le rfl a (now s p))) :=
  via h hm fun _ h => by words now s p, old i p, a

/-- `c = o + 1`, which returned, and `A → o >= a` give `A → c >= a`. -/
theorem ge_succ (i : Idx Γ .old)
    (h : Proves C R [] H (.and (.eq (now s p) (bin .add rfl (old i p) (num 1)))
      (.and (.imp A (is true (bin .ge rfl (old i p) a)))
        (is true (bin .le rfl (num 0) (now s p))))))
    (hm : (H.wrap (.imp A (is true (bin .ge rfl (now s p) a)))).modalFree = true) :
    Proves C R [] H (.imp A (is true (bin .ge rfl (now s p) a))) :=
  via h hm fun _ ⟨h, h₁, h₂⟩ hA => by have h₁ := h₁ hA; clear hA; words now s p, old i p, a

/-- `c = a`, which returned, gives `A → c >= a`. -/
theorem ge_of_eq (h : Proves C R [] H (.and (.eq c a) (is true (bin .le rfl (num 0) c))))
    (hm : (H.wrap (.imp A (is true (bin .ge rfl c a)))).modalFree = true) :
    Proves C R [] H (.imp A (is true (bin .ge rfl c a))) :=
  via h hm fun _ h _ => by words c, a

end Counter

/-- A leaf whose premises contradict each other. -/
theorem dead {H : Hyps C [] Γ} {φ : Fml C Γ} (h : Proves C R [] H (.not .tt))
    (hm : (H.wrap φ).modalFree = true) : Proves C R [] H φ :=
  via h hm fun _ h => absurd trivial h

/-! ## The tactics -/

open Lean Elab Tactic Meta

/-- The goal as its leaf `Proves …`, unfolded. -/
def leafGoal : TacticM MVarId := do
  let rec go (e : Expr) (n : Nat) : MetaM Expr := do
    let e ← whnfCore (← instantiateMVars e)
    if e.isAppOf ``Proves then return e
    match n, ← unfoldDefinition? e with
    | n + 1, some e => go e n
    | _, _ => throwError "not a leaf"
  let g ← (← getMainGoal).change (← go (← (← getMainGoal).getType) 64)
  replaceMainGoal [g]; return g

/-- `leaf`: the goal unfolded to its leaf; `leaf is`: in two parts, its clauses `is` after the
others (`parts`). -/
elab "leaf" is:(ppSpace term:max)? : tactic => do
  discard leafGoal
  if let some is := is then
    evalTactic (← `(tactic| refine parts $is ?_ ?_ (by decide +kernel)))

/-- `from_premises [ks]`: a leaf from its premises `ks`; with `split`, in the cases of their
guards (`close`).  The kernel check has a standard budget of its own. -/
elab "from_premises " ks:term:max split:(&" split")? : tactic => withMainContext do
  let g ← leafGoal
  let_expr Proves C R _ Γ H φ := (← g.getType) | throwError "not a leaf"
  let ks ← instantiateMVars (← elabTermEnsuringType ks (mkApp (mkConst ``List [0]) (mkConst ``Nat)))
  Term.synthesizeSyntheticMVarsNoPostponing
  let thm := mkAppN (mkConst ``close) #[C, R, Γ, H, φ, ← instantiateMVars ks, toExpr split.isSome]
  let_expr Eq _ b _ := (← inferType thm).bindingDomain! | throwError "from_premises: `close` changed"
  g.assign (mkApp thm (← withCurrHeartbeats (Decide.trueLemma b)))

/-- `impossible [ks]`: a leaf whose premises `ks` contradict each other (`dead`). -/
macro "impossible " ks:term:max : tactic =>
  `(tactic| (leaf; refine dead ?_ (by decide +kernel); from_premises $ks))

/-- `counter lem`: a clause by a lemma on counters, its premise left. -/
macro "counter " t:ident : tactic => `(tactic|
  (apply $t; (case hm => decide +kernel);
   (try case i => repeat first | exact Idx.here | apply Idx.there)))

/-- Leaves to prove, and the obligation from them. -/
abbrev Parts (P : Prop) := (L : List Prop) ×' (L.foldr And True → P)

/-- `sol_derive`'s walk (`Walk.movesAt`), each rule with a standard budget. -/
partial def walk (g : MVarId) : TacticM (List MVarId) := do
  for (tacs, _) in ← withCurrHeartbeats (Walk.movesAt g false) do
    let s ← saveState
    if let some gs ← tryCatchRuntimeEx
        (some <$> withCurrHeartbeats (Walk.withStepDepth (ProofTree.runOn g tacs)))
        fun _ => do s.restore; pure none then
      return (← gs.mapM walk).flatten
  return [g]

/-- `sol_parts` proves `Parts (⊢ φ)`: the leaves of `φ`'s walk. -/
elab "sol_parts" : tactic => do
  let goal ← getMainGoal
  let type ← goal.getType
  let aux ← mkFreshExprMVar type
  setGoals [aux.mvarId!]
  evalTactic (← `(tactic| (apply PSigma.mk; intro l)))
  let g ← getMainGoal
  g.withContext do
    let l := (← getLCtx).lastDecl.get!
    let ls ← walk g
    withCurrHeartbeats do
    let tys ← ls.mapM fun g => do instantiateMVars (← g.getType)
    let some L := (← instantiateMVars l.type).find? (·.isMVar) | throwError "sol_parts: no list"
    L.mvarId!.assign (← mkListLit (mkSort 0) tys)
    let mut p := l.toExpr
    for g' in ls do
      let_expr And a b := (← whnf (← inferType p)) | throwError "sol_parts: too few leaves"
      g'.assign (mkApp3 (mkConst ``And.left) a b p)
      p := mkApp3 (mkConst ``And.right) a b p
  -- a definition of its own, so that the caller's budget is not spent on the term
  goal.assign (← withCurrHeartbeats <|
    mkAuxDefinition (← mkAuxDeclName) type (← instantiateMVars aux) (compile := false))
  setGoals []

end Solidity.Examples.Stress.SocialRecovery
