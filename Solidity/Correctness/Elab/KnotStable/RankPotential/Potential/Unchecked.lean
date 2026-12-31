import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Charge

/-! The wrapping rewrite of `unchecked { … }` raises no statement cost. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics

variable {C : Contract} {sc : ElabScope} {d : Bool}

private theorem nums_mapM {F : RawExpr → Except String RawExpr}
    (hF : ∀ n b, F (.num n) = .ok b → b = .num n) (bs : List Nat) (out : List RawExpr)
    (h : (bs.map RawExpr.num).mapM F = .ok out) : out = bs.map .num := by
  induction bs generalizing out with
  | nil => cases h; rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.mapM_cons] at h
    obtain ⟨a, ha, h⟩ := bind_ok h
    obtain ⟨as, hs, h⟩ := bind_ok h
    cases h
    rw [hF b a ha, ih as hs, List.map_cons]

private theorem num_mapM {F : RawExpr → Except String RawExpr}
    (hF : ∀ n, F (.num n) = .ok (.num n)) (fuel n : Nat) (b : RawExpr)
    (h : RawExpr.mapMFuel F fuel (.num n) = .ok b) : b = .num n := by
  cases fuel with
  | zero => cases h
  | succ fuel => rw [RawExpr.mapMFuel_succ, hF] at h; cases h; rfl

private theorem num_fold (n : Nat) : (RawExpr.num n).foldConst = .ok (.num n) := by
  have : ¬ (n : Int) < 0 := by omega
  simp [RawExpr.foldConst, RawExpr.constRat?, this]
  rfl

/-- Rewriting a call keeps the callee, and a list of number literals. -/
private theorem uncheck_call {f : String} {args : List RawExpr} {out : RawExpr}
    (h : (RawExpr.call f args).uncheck = .ok out) :
    ∃ args', out = .call f args' ∧ ∀ bs : List Nat, args = bs.map .num → args' = args := by
  unfold RawExpr.uncheck RawExpr.mapM at h
  generalize RawExpr.mapMSlack + _ = fuel at h
  cases fuel with
  | zero => cases h
  | succ fuel =>
    rw [RawExpr.mapMFuel_succ] at h
    obtain ⟨_, hm, h⟩ := bind_ok h
    cases hm
    obtain ⟨args', hs, h⟩ := bind_ok h
    cases h
    refine ⟨args', rfl, fun bs hb => ?_⟩
    subst hb
    exact nums_mapM (fun n b => num_mapM (fun n => by simp only [num_fold]; rfl) fuel n b) bs _ hs

private theorem literal_nums {f : String} {args : List RawExpr}
    (h : (RawExpr.call f args).bytesLit?.isSome) : ∃ bs : List Nat, args = bs.map .num := by
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp h
  exact ⟨bs, (RawExpr.call.inj (bytesLit_shape _ _ hbs)).2⟩

/-- Neither charge rises when a call's arguments and their number do not. -/
private theorem direct_call_mono {f : String} {args out : List RawExpr}
    (h : weights C out ≤ weights C args ∧ out.length = args.length) :
    charge C sc true (.call f out) ≤ charge C sc true (.call f args) := by
  have := root_call (C := C) (sc := sc) (charge := true) (g := f) h
  simp only [charge]
  split <;> omega

theorem uncheck_hoistCost (e out : RawExpr) (h : e.uncheck = .ok out) :
    hoistCost C out ≤ hoistCost C e := by
  have low := uncheck_weight (C := C) e out h
  cases e with
  | call f args =>
    obtain ⟨args', rfl, same⟩ := uncheck_call h
    have args_le : weights C args' ≤ weights C args := by
      have := uncheck_root (C := C) (sc := { funs := [(f, { params := [], body := [] })] })
        (charge := true) _ _ h
      simpa [root] using this
    by_cases lit : (RawExpr.call f args).bytesLit?.isSome = true
    · obtain ⟨bs, hb⟩ := literal_nums lit
      rw [same bs hb]
      exact Nat.le_refl _
    · by_cases adr : f = "address"
      · simp only [hoistCost, adr, true_or, if_true]; omega
      · refine Nat.le_trans (hoistCost_le _) (Nat.le_trans low ?_)
        simp only [hoistCost, adr, lit, or_self, if_false, Bool.false_eq_true]
        exact Nat.le_refl _
  | _ => exact Nat.le_trans (hoistCost_le out) low

theorem uncheck_charge (e out : RawExpr) (h : e.uncheck = .ok out) :
    charge C sc d out ≤ charge C sc d e := by
  cases d with
  | false => simpa only [charge] using uncheck_hoistCost e out h
  | true =>
  have low := uncheck_root (C := C) (sc := sc) (charge := true) e out h
  cases e with
  | call f args =>
    obtain ⟨args', rfl, _⟩ := uncheck_call h
    have := uncheck_root (C := C) (sc := { funs := [(f, { params := [], body := [] })] })
      (charge := true) _ _ h
    have args_le : weights C args' ≤ weights C args := by simpa [root] using this
    simp only [charge]
    split <;> omega
  | _ => exact Nat.le_trans (charge_le out) (uncheck_weight _ out h)

private theorem exprs_charges (es out : List RawExpr) (h : es.mapM RawExpr.uncheck = .ok out) :
    charges C sc d out ≤ charges C sc d es := by
  induction es generalizing out with
  | nil => cases h; exact Nat.le_refl _
  | cons e es ih =>
    simp only [List.mapM_cons] at h
    obtain ⟨a, ha, h⟩ := bind_ok h
    obtain ⟨as, hs, h⟩ := bind_ok h
    cases h
    have := uncheck_charge (C := C) (sc := sc) (d := d) e a ha
    have := ih as hs
    simp only [charges]
    omega

private theorem option_charges (e out : Option RawExpr) (h : e.mapM RawExpr.uncheck = .ok out) :
    charges C sc d out.toList ≤ charges C sc d e.toList := by
  cases e with
  | none => cases h; exact Nat.le_refl _
  | some e =>
    cases he : e.uncheck with
    | error err => simp only [Option.mapM, he, Functor.map, Except.map] at h; cases h
    | ok b =>
      simp only [Option.mapM, he, Functor.map, Except.map] at h
      cases h
      have := uncheck_charge (C := C) (sc := sc) (d := d) e b he
      simpa [charges] using this

private theorem targets_charges (ts out : List (Option RawExpr))
    (h : ts.mapM (fun t => t.mapM RawExpr.uncheck) = .ok out) :
    charges C sc d (out.filterMap id) ≤ charges C sc d (ts.filterMap id) := by
  induction ts generalizing out with
  | nil => cases h; exact Nat.le_refl _
  | cons t ts ih =>
    simp only [List.mapM_cons] at h
    obtain ⟨a, ha, h⟩ := bind_ok h
    obtain ⟨as, hs, h⟩ := bind_ok h
    cases h
    have := option_charges (C := C) (sc := sc) (d := d) t a ha
    have := ih as hs
    cases a <;> cases t <;>
      simp only [List.filterMap_cons, id, Option.toList, charges] at * <;> omega

/-- A named call statement keeps its callee, so its call is rewritten in place. -/
private theorem call_charges (f f' : RawExpr) (as as' : List RawExpr) (hf : f.uncheck = .ok f')
    (hs : as.mapM RawExpr.uncheck = .ok as') :
    own C sc (.call f' as') ≤ own C sc (.call f as) := by
  have head := uncheck_charge (C := C) (sc := sc) (d := true) f f' hf
  have args := exprs_charges (C := C) (sc := sc) (d := true) as as' hs
  simp only [own, direct]
  by_cases named : ∃ g, f' = .name g
  · obtain ⟨g, rfl⟩ := named
    cases ElabV3.uncheck_name_of_output f g hf
    have := direct_call_mono (C := C) (sc := sc) (f := g) (uncheck_args as as' hs)
    simp only [ElabV3.statementCallExprs, RawStmt.exprs, charges]
    omega
  · have : ElabV3.statementCallExprs (.call f' as') = f' :: as' := by
      cases f' <;> first | rfl | exact absurd ⟨_, rfl⟩ named
    have sub : charges C sc true (f :: as) ≤
        charges C sc true (ElabV3.statementCallExprs (.call f as)) := by
      cases f <;> simp only [ElabV3.statementCallExprs, RawStmt.exprs, charges] <;> omega
    rw [this]
    simp only [charges] at sub ⊢
    omega

attribute [local irreducible] RawExpr.uncheck

private theorem max_mono {a b a' b' : Nat} (ha : a ≤ a') (hb : b ≤ b') :
    max a b ≤ max a' b' := by omega

/-- Read the stages of a successful rewrite, then compare what they keep.
`rest` bounds the rewrite of a shorter list. -/
local macro "compare_charges " h:ident rest:term : tactic => `(tactic| (
  repeat' (
    obtain ⟨_, hx, next⟩ := bind_ok $h
    clear $h
    have $h := next
    clear next
    first
      | (have := $rest hx; clear hx)
      | (have := uncheck_charge (C := C) (sc := sc) (d := true) _ _ hx
         have := uncheck_charge (C := C) (sc := sc) (d := false) _ _ hx; clear hx)
      | (have := exprs_charges (C := C) (sc := sc) (d := false) _ _ hx; clear hx)
      | (have := option_charges (C := C) (sc := sc) (d := false) _ _ hx; clear hx)
      | (have := targets_charges (C := C) (sc := sc) (d := false) _ _ hx; clear hx))
  cases $h:ident
  simp only [nestedList, own, nested, direct, charges_append, RawLoopSpec.exprs,
    ElabV3.statementCallExprs, RawStmt.exprs, charges]
  repeat' with_reducible first
    | assumption | exact Nat.le_refl _ | apply max_mono | apply Nat.add_le_add_left))

/-- Rewriting a statement without blocks. -/
private theorem leaf_charges {s out : RawStmt} (h : s.mapExprsM RawExpr.uncheck = .ok out)
    (leaf : s.blocks = []) :
    max (own C sc out) (nested C sc out) ≤ max (own C sc s) (nested C sc s) := by
  cases s
  case call f as =>
    obtain ⟨f', hf, h⟩ := bind_ok h
    obtain ⟨as', ha, h⟩ := bind_ok h
    cases h
    exact max_mono (call_charges f f' as as' hf ha) (Nat.le_refl _)
  case send T x r a full => cases T <;> compare_charges h (Nat.le_refl _)
  all_goals first | (cases leaf; done) | compare_charges h (Nat.le_refl _)

private theorem uncheck_nested (n : Nat) : ∀ ss, CalleeKernel.listWeight ss = n → ∀ out,
    uncheckStmts ss = .ok out → nestedList C sc out ≤ nestedList C sc ss := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro (_ | ⟨s, ss⟩) rfl out h
    · rw [uncheckStmts.eq_def] at h; cases h; exact Nat.le_refl _
    have rest {b out : List RawStmt} (h : uncheckStmts b = .ok out)
        (hb : CalleeKernel.listWeight b < CalleeKernel.stmtWeight s + CalleeKernel.listWeight ss) :
        nestedList C sc out ≤ nestedList C sc b := ih _ hb b rfl out h
    clear ih
    have pos := CalleeKernel.stmtWeight_pos s
    have tail {s' : RawStmt} (ht : (uncheckStmts ss >>= fun ss' => pure (s' :: ss')) = .ok out)
        (head : max (own C sc s') (nested C sc s') ≤ max (own C sc s) (nested C sc s)) :
        nestedList C sc out ≤ nestedList C sc (s :: ss) := by
      obtain ⟨ss', hs, h⟩ := bind_ok ht
      cases h
      have := rest hs (by omega)
      simp only [nestedList]
      omega
    rw [uncheckStmts.eq_def] at h
    cases s
    case assignIncDec => cases h
    case incDec op l =>
      simp only [pure_bind] at h
      obtain ⟨l', hl, h⟩ := bind_ok h
      have := uncheck_charge (C := C) (sc := sc) (d := false) l l' hl
      have : charge C sc false (.num 1) ≤ charge C sc false l := hoistCost_pos (C := C) l
      refine tail h ?_
      simp only [own, nested, direct, ElabV3.statementCallExprs, RawStmt.exprs, charges]
      omega
    case checked o b =>
      cases o
      · cases h
      · simp only [pure_bind] at h
        obtain ⟨_, hx, h⟩ := bind_ok h
        have := rest hx (by simp only [CalleeKernel.stmtWeight]; omega)
        exact tail h (max_mono (Nat.le_refl _) this)
    case opAssign | pushOpAssign | pushIncDec | ite | unchecked | block | tryCall | whileLoop |
        doWhile | loop | forLoop =>
      simp only [pure_bind] at h
      clear tail
      compare_charges h (fun h => rest h (by simp only [CalleeKernel.stmtWeight] at *; omega))
    all_goals
      obtain ⟨s', hs, h⟩ := bind_ok h
      exact tail h (leaf_charges hs rfl)

/-- The wrapping rewrite of `unchecked` keeps its statements below the block. -/
theorem stmtCost_uncheck {ss body : List RawStmt} (h : uncheckStmts ss = .ok body)
    {t : RawStmt} (ht : t ∈ body) : stmtCost C sc t < stmtCost C sc (.unchecked ss) := by
  have low := nestedList_le.mp (uncheck_nested (C := C) (sc := sc) _ ss rfl body h) t ht
  show _ < 1 + max _ (nestedList C sc ss)
  omega

end Solidity.ElabKnotLaws.RankPotential
