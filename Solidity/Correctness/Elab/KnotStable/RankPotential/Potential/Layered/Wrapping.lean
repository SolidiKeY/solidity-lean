import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Rank
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Member

/-! `layered` at `unchecked { … }`: the wrapping rewrite raises none of the measures, at any nesting
(`uncheck_drop`), so the rewritten statements are below the block (`layered_unchecked`). Nothing here
proves `Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabV2 ElabAgree StmtDecreases

variable {C : Contract} {sc : ElabScope}

/-- `e'` exceeds `e` in no measure, at no nesting. -/
def Drop (C : Contract) (e e' : RawExpr) : Prop :=
  (∀ r : Ranks, @codec r e' ≤ @codec r e) ∧ nest e' ≤ nest e ∧ ∀ N, layer C N e' ≤ layer C N e

/-- The same for lists, of the same length. -/
def Drops (C : Contract) (es es' : List RawExpr) : Prop :=
  (∀ r : Ranks, @codecs r es' ≤ @codecs r es) ∧ nests es' ≤ nests es ∧
    (∀ N, layers C N es' ≤ layers C N es) ∧ es'.length = es.length

theorem Drop.refl (e : RawExpr) : Drop C e e := ⟨fun _ => Nat.le_refl _, Nat.le_refl _, fun _ => Nat.le_refl _⟩

theorem Drop.trans {a b c : RawExpr} (h : Drop C a b) (k : Drop C b c) : Drop C a c :=
  ⟨fun r => Nat.le_trans (k.1 r) (h.1 r), Nat.le_trans k.2.1 h.2.1, fun N => Nat.le_trans (k.2.2 N) (h.2.2 N)⟩

/-- Two lists, each member dropping to its partner. -/
inductive Each (C : Contract) : List RawExpr → List RawExpr → Prop
  | nil : Each C [] []
  | cons {e e' : RawExpr} {es es' : List RawExpr} (h : Drop C e e') (hs : Each C es es') :
      Each C (e :: es) (e' :: es')

theorem Each.drops {es es' : List RawExpr} (h : Each C es es') : Drops C es es' := by
  induction h with
  | nil => exact ⟨fun _ => Nat.le_refl _, Nat.le_refl _, fun _ => Nat.le_refl _, rfl⟩
  | cons h _ hs =>
    refine ⟨fun r => ?_, ?_, fun N => ?_, by simp only [List.length_cons, hs.2.2.2]⟩
    · have := h.1 r; have := hs.1 r; simp only [codecs]; omega
    · have := h.2.1; have := hs.2.1; simp only [nests]; omega
    · have := h.2.2 N; have := hs.2.2.1 N; simp only [layers]; omega

theorem Each.refl : ∀ es, Each C es es
  | [] => .nil
  | e :: es => .cons (.refl e) (Each.refl es)

theorem Each.append {as as' bs bs' : List RawExpr} (h : Each C as as') (k : Each C bs bs') :
    Each C (as ++ bs) (as' ++ bs') := by
  induction h with
  | nil => exact k
  | cons h _ ih => exact .cons h ih

theorem each_list {F : RawExpr → Except String RawExpr} (hF : ∀ e e', F e = .ok e' → Drop C e e')
    (es out : List RawExpr) (h : es.mapM F = .ok out) : Each C es out := by
  induction es generalizing out with
  | nil => cases h; exact .nil
  | cons e es ih =>
    rw [List.mapM_cons] at h
    obtain ⟨a, ha, h⟩ := RankPotential.bind_ok h
    obtain ⟨as, hs, h⟩ := RankPotential.bind_ok h
    cases h
    exact .cons (hF _ _ ha) (ih _ hs)

theorem gate_mono {N n n' v v' : Nat} (hn : n' ≤ n) (hv : v' ≤ v) : gate N n' v' ≤ gate N n v := by
  unfold gate; repeat' split
  all_goals omega

theorem Drops.call {es es' : List RawExpr} (h : Drops C es es') (f : String) :
    Drop C (.call f es) (.call f es') := by
  obtain ⟨c, n, w, l⟩ := h
  refine ⟨fun r => ?_, ?_, fun N => ?_⟩
  · have := c r; simp only [codec]; omega
  · simp only [nest]; omega
  · have := w N
    simp only [layer, l]
    refine gate_mono (by omega) ?_
    repeat' split
    all_goals omega

theorem Drops.named {es es' : List RawExpr} (h : Drops C es es') (f : String) (ns : List String) :
    Drop C (.named f ns es) (.named f ns es') := by
  obtain ⟨c, n, w, _⟩ := h
  exact ⟨fun r => by have := c r; simp only [codec]; omega, by simp only [nest]; omega,
    fun N => by have := w N; simp only [layer]; exact gate_mono (by omega) (by omega)⟩

theorem Drops.tuple {es es' : List RawExpr} (h : Drops C es es') : Drop C (.tuple es) (.tuple es') := by
  obtain ⟨c, n, w, _⟩ := h
  exact ⟨fun r => by have := c r; simp only [codec]; omega, by simp only [nest]; omega,
    fun N => by have := w N; simp only [layer]; exact gate_mono (by omega) (by omega)⟩

theorem Drop.binop {a b a' b' : RawExpr} (ha : Drop C a a') (hb : Drop C b b') (op : BinOp)
    (num : ∀ k, b = .num k → b' = .num k) : Drop C (.binop op a b) (.binop op a' b') := by
  have o : outer op b' = true → outer op b = true := by
    cases op <;> simp only [outer] <;> try exact id
    cases b <;> simp only [implies_true]
    rw [num _ rfl]; exact id
  have p : (if outer op b' then (if op = .div then 8 else 4096 ^ 2) else 1 : Nat) ≤
      if outer op b then (if op = .div then 8 else 4096 ^ 2) else 1 := by
    cases h : outer op b' with
    | true => rw [o h]; exact Nat.le_refl _
    | false => simp only [Bool.false_eq_true, if_false]; repeat' split
               all_goals decide
  have q : (if outer op b' then 1 else 0 : Nat) ≤ if outer op b then 1 else 0 := by
    cases h : outer op b' with
    | true => rw [o h]; exact Nat.le_refl _
    | false => exact Nat.zero_le _
  refine ⟨fun r => ?_, ?_, fun N => ?_⟩
  · have := ha.1 r; have := hb.1 r; simp only [codec]; omega
  · have := ha.2.1; have := hb.2.1; simp only [nest]; omega
  · have := ha.2.2 N; have := hb.2.2 N; have := ha.2.1; have := hb.2.1
    simp only [layer]; exact gate_mono (by omega) (by omega)

/-- A rewrite of single nodes that raises nothing keeps that through a traversal. -/
private theorem mapMFuel_drop {F : RawExpr → Except String RawExpr} (num : ∀ n, F (.num n) = .ok (.num n))
    (hf : ∀ a b, F a = .ok b → Drop C a b) (fuel : Nat) (e out : RawExpr)
    (h : e.mapMFuel F fuel = .ok out) : Drop C e out := by
  induction fuel generalizing e out with
  | zero => cases h
  | succ fuel ih =>
    rw [RawExpr.mapMFuel_succ] at h
    obtain ⟨mid, hm, h⟩ := RankPotential.bind_ok h
    refine (hf e mid hm).trans ?_
    cases mid <;> simp only [] at h
    case num | name | bool | env => cases h; exact .refl _
    case call f args | named f ns args | tuple args =>
      obtain ⟨outs, hs, h⟩ := RankPotential.bind_ok h
      cases h
      have l := (each_list ih args outs hs).drops
      first | exact l.call _ | exact l.named _ _ | exact l.tuple
    case binop op a b =>
      obtain ⟨a', ha, h⟩ := RankPotential.bind_ok h
      obtain ⟨b', hb, h⟩ := RankPotential.bind_ok h
      cases h
      refine (ih _ _ ha).binop (ih _ _ hb) op ?_
      rintro k rfl
      cases fuel with
      | zero => cases hb
      | succ fuel => rw [RawExpr.mapMFuel_succ, num] at hb; cases hb; rfl
    all_goals
      repeat' (
        obtain ⟨_, step, next⟩ := RankPotential.bind_ok h
        clear h; have h := next; clear next
        have ⟨c, n, w⟩ := ih _ _ step; clear step)
      cases h
      refine ⟨fun r => ?_, ?_, fun N => ?_⟩
      · simp only [codec]
        (repeat rename ∀ _ : Ranks, _ => c; have := c r; clear c)
        omega
      · simp only [nest]; omega
      · simp only [layer]
        (repeat rename ∀ _ : Nat, _ ≤ _ => w; have := w N; clear w)
        exact gate_mono (by omega) (by omega)

private theorem num_fold (n : Nat) : (RawExpr.num n).foldConst = .ok (.num n) := by
  have : ¬ (n : Int) < 0 := by omega
  simp [RawExpr.foldConst, RawExpr.constRat?, this]
  rfl

/-- An expression that nests at least `N` deep weighs something there. -/
theorem layer_pos_of {e : RawExpr} {N : Nat} (h : N ≤ nest e) : 0 < layer C N e := by
  have (v : Nat) (hv : 0 < v) (n : Nat) (h : N ≤ n) : 0 < gate N n v := by rw [gate, if_neg (by omega)]; exact hv
  cases e <;> simp only [nest] at h <;> simp only [layer] <;> refine this _ ?_ _ h
  case call f args => have := seat_pos C f args.length; repeat' split
                      all_goals omega
  case binop => repeat' split
                all_goals omega
  all_goals omega

private theorem fold_drop {e out : RawExpr} (h : e.foldConst = .ok out) : Drop C e out := by
  rcases ElabHoist.foldConst_same_or_lit e out h with rfl | lit
  · exact .refl _
  cases e
  case num => rw [num_fold] at h; cases h; exact .refl _
  case unop | binop =>
    refine ⟨fun r => ?_, ?_, fun N => ?_⟩
    · unfold RawExpr.isLit at lit; split at lit <;> first | exact Nat.zero_le _ | cases lit
    · unfold RawExpr.isLit at lit; split at lit <;> first | exact Nat.zero_le _ | cases lit
    have small : layer C N out ≤ if N = 0 then 2 else 0 := by
      unfold RawExpr.isLit at lit
      split at lit
      case h_3 => cases lit
      all_goals simp only [layer, gate, nest]; repeat' split
      all_goals omega
    refine Nat.le_trans small ?_
    split
    · subst N
      simp only [layer, gate, Nat.not_lt_zero, if_false]
      first
        | (have := layer_pos_of (C := C) (Nat.zero_le (nest ‹RawExpr›)); omega)
        | (have pos (a : RawExpr) : 0 < layer C 0 a := layer_pos_of (Nat.zero_le _)
           have := pos ‹RawExpr›
           repeat' split
           all_goals omega)
    · exact Nat.zero_le _
  all_goals cases h; cases lit

/-- One node of `RawExpr.uncheck`. -/
private def uncheckNode (e : RawExpr) : Except String RawExpr := do
  match ← e.foldConst with
  | .binop op a b =>
    let op' : BinOp := match op with
      | .add => .addW | .sub => .subW | .mul => .mulW | .pow => .powW | op => op
    pure (.binop op' a b)
  | .opAssign op l r =>
    let op' : BinOp := match op with
      | .add => .addW | .sub => .subW | .mul => .mulW | .pow => .powW | op => op
    pure (.opAssign op' l r)
  | .incDec .. => throw "`++` or `−−` inside an expression in `unchecked`"
  | e => pure e

private theorem mapMFuel_uncheck (fuel : Nat) (e out : RawExpr)
    (h : e.mapMFuel uncheckNode fuel = .ok out) : Drop C e out := by
  refine mapMFuel_drop (F := uncheckNode) (fun n => ?_) (fun a b h => ?_) fuel e out h
  · simp only [uncheckNode, num_fold]; rfl
  obtain ⟨mid, hm, h⟩ := RankPotential.bind_ok h
  refine (fold_drop hm).trans ?_
  cases mid <;> simp only [] at h <;> cases h
  case binop.refl op a b =>
    cases op <;> refine ⟨fun r => ?_, ?_, fun N => ?_⟩ <;>
      first
        | exact Nat.le_refl _
        | (simp only [codec, opRank]; omega)
        | (simp only [nest, outer, Bool.false_eq_true, if_false, if_true]; omega)
        | (simp only [layer, outer, Bool.false_eq_true, if_false, if_true]
           exact gate_mono (by omega) (by simp <;> omega))
  case opAssign.refl op a b =>
    cases op <;> refine ⟨fun r => ?_, ?_, fun N => ?_⟩ <;>
      first
        | exact Nat.le_refl _
        | (simp only [codec, opRank]; omega)
  all_goals exact .refl _

/-- **Wrapping an expression** raises no measure at any nesting. -/
theorem uncheck_drop {e out : RawExpr} (h : e.uncheck = .ok out) : Drop C e out := mapMFuel_uncheck _ e out h

theorem bare_le (sc : ElabScope) (e : RawExpr) : Drop C e (bare sc e) := by
  cases e with
  | call f args =>
    by_cases known : f = bytesLitName ∨ sc.funs.any (·.1 == f) = true
    · rw [bare, if_pos known]
      have := seat_pos C f args.length
      refine ⟨fun r => by simp only [codec]; omega, by simp only [nest]; omega, fun N => ?_⟩
      simp only [layer]
      refine gate_mono (by omega) ?_
      repeat' split
      all_goals omega
    · rw [bare, if_neg known]; exact .refl _
  | _ => exact .refl _

theorem Drops.bare {es es' : List RawExpr} (h : Drops C es es') (f : String) :
    Drop C (bare sc (.call f es)) (bare sc (.call f es')) := by
  by_cases known : f = bytesLitName ∨ sc.funs.any (·.1 == f) = true
  · rw [RankPotential.bare, RankPotential.bare, if_pos known, if_pos known]; exact h.tuple
  · rw [RankPotential.bare, RankPotential.bare, if_neg known, if_neg known]; exact h.call f

theorem uncheck_bare {e out : RawExpr} (h : e.uncheck = .ok out) : Drop C (bare sc e) (bare sc out) := by
  cases e
  case call f args =>
    unfold RawExpr.uncheck RawExpr.mapM at h
    generalize RawExpr.mapMSlack + _ = fuel at h
    cases fuel with
    | zero => cases h
    | succ fuel =>
      rw [RawExpr.mapMFuel_succ] at h
      obtain ⟨_, hm, h⟩ := RankPotential.bind_ok h
      cases hm
      obtain ⟨args', hs, h⟩ := RankPotential.bind_ok h
      cases h
      exact (each_list (fun e e' => mapMFuel_uncheck _ e e') _ _ hs).drops.bare f
  all_goals exact (uncheck_drop h).trans (bare_le sc out)

theorem uncheck_each {es out : List RawExpr} (h : es.mapM RawExpr.uncheck = .ok out) : Each C es out :=
  each_list (fun _ _ => uncheck_drop) es out h

theorem uncheck_option {e out : Option RawExpr} (h : e.mapM RawExpr.uncheck = .ok out) :
    Each C e.toList out.toList := by
  cases e with
  | none => cases h; exact .nil
  | some e =>
    cases he : e.uncheck with
    | error => simp only [Option.mapM, he, Functor.map, Except.map] at h; cases h
    | ok => simp only [Option.mapM, he, Functor.map, Except.map] at h; cases h; exact .cons (uncheck_drop he) .nil

theorem uncheck_targets {ts out : List (Option RawExpr)}
    (h : ts.mapM (fun t => t.mapM RawExpr.uncheck) = .ok out) :
    Each C (ts.filterMap id) (out.filterMap id) := by
  induction ts generalizing out with
  | nil => cases h; exact .nil
  | cons t ts ih =>
    rw [List.mapM_cons] at h
    obtain ⟨a, ha, h⟩ := RankPotential.bind_ok h
    obtain ⟨as, hs, h⟩ := RankPotential.bind_ok h
    cases h
    have head := uncheck_option (C := C) ha
    have eq (t : Option RawExpr) (ts) : (t :: ts).filterMap id = t.toList ++ ts.filterMap id := by
      cases t <;> rfl
    rw [eq, eq]
    exact head.append (ih hs)

/-- What the rewrite makes of one statement's own expressions. -/
def Rewrites (C : Contract) (sc : ElabScope) (s t : RawStmt) : Prop :=
  factor t = factor s ∧ Each C (reads sc s) (reads sc t)

attribute [local irreducible] RawExpr.uncheck

/-- Read a successful rewrite off, stage by stage. -/
local macro "rewritten " h:ident : tactic => `(tactic| (
  repeat' (obtain ⟨_, _, next⟩ := RankPotential.bind_ok $h; clear $h; have $h := next; clear next)
  cases $h:ident
  refine ⟨⟨rfl, ?_⟩, rfl, rfl⟩
  simp only [reads, RawStmt.exprs]
  repeat' with_reducible first
    | exact Each.nil
    | refine Each.cons ?_ ?_
    | refine Each.append ?_ ?_
    | exact uncheck_drop (by assumption)
    | exact uncheck_bare (by assumption)
    | exact uncheck_each (by assumption)
    | exact uncheck_option (by assumption)
    | exact uncheck_targets (by assumption)
    | exact Each.refl _))

private theorem uncheck_name {g : String} {out : RawExpr} (h : (RawExpr.name g).uncheck = .ok out) :
    out = .name g := by
  unfold RawExpr.uncheck RawExpr.mapM at h
  generalize RawExpr.mapMSlack + _ = fuel at h
  cases fuel with
  | zero => cases h
  | succ fuel => rw [RawExpr.mapMFuel_succ] at h; cases h; rfl

private theorem uncheck_num {n : Nat} {out : RawExpr} (h : (RawExpr.num n).uncheck = .ok out) :
    out = .num n := by
  unfold RawExpr.uncheck RawExpr.mapM at h
  generalize RawExpr.mapMSlack + _ = fuel at h
  cases fuel with
  | zero => cases h
  | succ fuel =>
    rw [RawExpr.mapMFuel_succ] at h
    simp only [num_fold] at h
    cases h; rfl

/-- An operator and its wrapping form cost the same. -/
private theorem wrap_drop {op w : BinOp} {a b : RawExpr}
    (h : w = op ∨ (op = .add ∧ w = .addW) ∨ (op = .sub ∧ w = .subW) ∨ (op = .mul ∧ w = .mulW)) :
    Drop C (.binop op a b) (.binop w a b) := by
  rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .refl _
  all_goals
    refine ⟨fun r => ?_, ?_, fun N => ?_⟩ <;>
      first
        | exact Nat.le_refl _
        | (simp only [codec, opRank]; omega)
        | (simp only [nest, outer, Bool.false_eq_true, if_false]; omega)
        | (simp only [layer, outer, Bool.false_eq_true, if_false]; exact gate_mono (by omega) (by simp <;> omega))

/-- Rewriting a statement without blocks. -/
private theorem leaf_rewrites {s t : RawStmt} (h : s.mapExprsM RawExpr.uncheck = .ok t)
    (leaf : s.blocks = []) (op : ∀ o l r, s ≠ .opAssign o l r) :
    Rewrites C sc s t ∧ t.blocks = [] ∧ sourceLoop t = false := by
  cases s
  case opAssign o l r => exact absurd rfl (op o l r)
  case call f as =>
    obtain ⟨f', hf, h⟩ := RankPotential.bind_ok h
    obtain ⟨as', hs, h⟩ := RankPotential.bind_ok h
    cases h
    refine ⟨⟨rfl, ?_⟩, rfl, rfl⟩
    by_cases named : ∃ g, f' = .name g
    · obtain ⟨g, rfl⟩ := named
      cases ElabV3.uncheck_name_of_output f g hf
      exact .cons ((uncheck_each hs).drops.bare g) .nil
    · have out : reads sc (.call f' as') = f' :: as' := by
        cases f' <;> first | rfl | exact absurd ⟨_, rfl⟩ named
      rw [out]
      have within : reads sc (.call f as) = f :: as := by
        cases f <;> first | rfl | exact absurd ⟨_, uncheck_name hf⟩ named
      rw [within]
      exact .cons (uncheck_drop hf) (uncheck_each hs)
  case send T x r a full => cases T <;> rewritten h
  all_goals first | (cases leaf; done) | rewritten h

/-- A measure of a statement's own expressions that no rewrite raises, `x++` to `x +%= 1` included. -/
structure Sinks (C : Contract) (sc : ElabScope) (f : RawStmt → Nat) : Prop where
  kept : ∀ s t, Rewrites C sc s t → f t ≤ f s
  step : ∀ op w l l', w = .addW ∨ w = .subW → Drop C l l' → f (.opAssign w l' (.num 1)) ≤ f (.incDec op l)

private theorem uncheck_mosts {k : Nat} {f : RawStmt → Nat} (sinks : Sinks C sc f) (n : Nat) :
    ∀ ss, CalleeKernel.listWeight ss = n → ∀ out, uncheckStmts ss = .ok out → mosts k f out ≤ mosts k f ss := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro (_ | ⟨s, ss⟩) rfl out h
    · rw [uncheckStmts.eq_def] at h; cases h; exact Nat.le_refl _
    have rest {b out : List RawStmt} (h : uncheckStmts b = .ok out)
        (hb : CalleeKernel.listWeight b < CalleeKernel.stmtWeight s + CalleeKernel.listWeight ss) :
        mosts k f out ≤ mosts k f b := ih _ hb b rfl out h
    clear ih
    have pos := CalleeKernel.stmtWeight_pos s
    have part {b out : List RawStmt} (h : uncheckStmts b = .ok out)
        (hb : CalleeKernel.listWeight b < CalleeKernel.stmtWeight s) := rest h (Nat.lt_add_right _ hb)
    have tail {s' : RawStmt} (ht : (uncheckStmts ss >>= fun ss' => pure (s' :: ss')) = .ok out)
        (head : most k f s' ≤ most k f s) : mosts k f out ≤ mosts k f (s :: ss) := by
      obtain ⟨ss', hs, h⟩ := RankPotential.bind_ok ht
      cases h
      have := rest hs (by omega)
      simp only [mosts]
      omega
    rw [uncheckStmts.eq_def] at h
    cases s
    case assignIncDec => cases h
    case checked o b =>
      cases o
      · cases h
      · simp only [pure_bind] at h
        obtain ⟨b', hx, h⟩ := RankPotential.bind_ok h
        have := rest hx (by simp only [CalleeKernel.stmtWeight]; omega)
        have := sinks.kept (.checked .ignoring b) (.checked .ignoring b') ⟨rfl, .nil⟩
        refine tail h ?_
        simp only [most]; omega
    case incDec op l =>
      simp only [pure_bind] at h
      obtain ⟨l', hl, h⟩ := RankPotential.bind_ok h
      refine tail h (sinks.step op _ l l' ?_ (uncheck_drop hl))
      split <;> simp
    case opAssign op l e =>
      simp only [pure_bind] at h
      obtain ⟨l', hl, h⟩ := RankPotential.bind_ok h
      obtain ⟨e', he, h⟩ := RankPotential.bind_ok h
      refine tail h (sinks.kept _ _ ⟨rfl, .cons
        (((uncheck_drop hl).binop (uncheck_drop he) op ?_).trans (wrap_drop ?_)) .nil⟩)
      · rintro k rfl; exact uncheck_num he
      · cases op <;> simp
    case pushOpAssign op b r =>
      simp only [pure_bind] at h
      obtain ⟨b', hb, h⟩ := RankPotential.bind_ok h
      obtain ⟨r', hr, h⟩ := RankPotential.bind_ok h
      exact tail h (sinks.kept _ _ ⟨rfl, .cons (uncheck_drop hb) (.cons (uncheck_drop hr) .nil)⟩)
    case pushIncDec op b =>
      simp only [pure_bind] at h
      obtain ⟨b', hb, h⟩ := RankPotential.bind_ok h
      exact tail h (sinks.kept _ _ ⟨rfl, .cons (uncheck_drop hb) .nil⟩)
    case ite c a b =>
      simp only [pure_bind] at h
      obtain ⟨c', hc, h⟩ := RankPotential.bind_ok h
      obtain ⟨a', ha, h⟩ := RankPotential.bind_ok h
      obtain ⟨b', hb, h⟩ := RankPotential.bind_ok h
      have := part ha (by simp only [CalleeKernel.stmtWeight]; omega)
      have := part hb (by simp only [CalleeKernel.stmtWeight]; omega)
      have := sinks.kept (.ite c a b) (.ite c' a' b') ⟨rfl, .cons (uncheck_drop hc) .nil⟩
      exact tail h (by simp only [most]; omega)
    case unchecked a =>
      simp only [pure_bind] at h
      obtain ⟨a', ha, h⟩ := RankPotential.bind_ok h
      have := part ha (by simp only [CalleeKernel.stmtWeight]; omega)
      have := sinks.kept (.unchecked a) (.unchecked a') ⟨rfl, .nil⟩
      exact tail h (by simp only [most]; omega)
    case block a =>
      simp only [pure_bind] at h
      obtain ⟨a', ha, h⟩ := RankPotential.bind_ok h
      have := part ha (by simp only [CalleeKernel.stmtWeight]; omega)
      have := sinks.kept (.block a) (.block a') ⟨rfl, .nil⟩
      exact tail h (by simp only [most]; omega)
    case tryCall r g xs rets a b code c d =>
      simp only [pure_bind] at h
      obtain ⟨r', hr, h⟩ := RankPotential.bind_ok h
      obtain ⟨xs', hxs, h⟩ := RankPotential.bind_ok h
      obtain ⟨a', ha, h⟩ := RankPotential.bind_ok h
      obtain ⟨b', hb, h⟩ := RankPotential.bind_ok h
      obtain ⟨c', hc, h⟩ := RankPotential.bind_ok h
      obtain ⟨d', hd, h⟩ := RankPotential.bind_ok h
      have := part ha (by simp only [CalleeKernel.stmtWeight]; omega)
      have := part hb (by simp only [CalleeKernel.stmtWeight]; omega)
      have := part hc (by simp only [CalleeKernel.stmtWeight]; omega)
      have := part hd (by simp only [CalleeKernel.stmtWeight]; omega)
      have := sinks.kept (.tryCall r g xs rets a b code c d) (.tryCall r' g xs' rets a' b' code c' d') ⟨rfl, .cons (uncheck_drop hr) (uncheck_each hxs)⟩
      exact tail h (by simp only [most]; omega)
    case whileLoop i c a =>
      simp only [pure_bind] at h
      obtain ⟨c', hc, h⟩ := RankPotential.bind_ok h
      obtain ⟨a', ha, h⟩ := RankPotential.bind_ok h
      have := part ha (by simp only [CalleeKernel.stmtWeight]; omega)
      have := sinks.kept (.whileLoop i c a) (.whileLoop i c' a') ⟨rfl, (Each.refl _).append (.cons (uncheck_drop hc) .nil)⟩
      exact tail h (by simp only [most]; omega)
    case doWhile i a c =>
      simp only [pure_bind] at h
      obtain ⟨a', ha, h⟩ := RankPotential.bind_ok h
      obtain ⟨c', hc, h⟩ := RankPotential.bind_ok h
      have := part ha (by simp only [CalleeKernel.stmtWeight]; omega)
      have := sinks.kept (.doWhile i a c) (.doWhile i a' c') ⟨rfl, (Each.refl _).append (.cons (uncheck_drop hc) .nil)⟩
      exact tail h (by simp only [most]; omega)
    case loop i c a =>
      simp only [pure_bind] at h
      obtain ⟨c', hc, h⟩ := RankPotential.bind_ok h
      obtain ⟨a', ha, h⟩ := RankPotential.bind_ok h
      have := part ha (by simp only [CalleeKernel.stmtWeight]; omega)
      have := sinks.kept (.loop i c a) (.loop i c' a') ⟨rfl, (Each.refl _).append (.cons (uncheck_drop hc) .nil)⟩
      exact tail h (by simp only [most]; omega)
    case forLoop i a c b d =>
      simp only [pure_bind] at h
      obtain ⟨a', ha, h⟩ := RankPotential.bind_ok h
      obtain ⟨c', hc, h⟩ := RankPotential.bind_ok h
      obtain ⟨b', hb, h⟩ := RankPotential.bind_ok h
      obtain ⟨d', hd, h⟩ := RankPotential.bind_ok h
      have := part ha (by simp only [CalleeKernel.stmtWeight]; omega)
      have := part hb (by simp only [CalleeKernel.stmtWeight]; omega)
      have := part hd (by simp only [CalleeKernel.stmtWeight]; omega)
      have := sinks.kept (.forLoop i a c b d) (.forLoop i a' c' b' d') ⟨rfl, (Each.refl _).append (uncheck_option hc)⟩
      exact tail h (by simp only [most]; omega)
    all_goals
      obtain ⟨s', hs, h⟩ := RankPotential.bind_ok h
      have ⟨kept, flat, once⟩ := leaf_rewrites (C := C) (sc := sc) hs rfl (by simp)
      refine tail h (most_le.mpr ?_)
      rw [flat, once]
      simpa [most] using sinks.kept _ _ kept

private theorem depth_sinks (r : Ranks) : Sinks C sc fun s => @codecs r (reads sc s) where
  kept _ _ h := h.2.drops.1 r
  step op w l l' hw h := by
    have := h.1 r
    rcases hw with rfl | rfl <;>
      (simp only [reads, RawStmt.exprs, codecs, codec, opRank]; omega)

private theorem height_sinks : Sinks C sc fun s => nests (reads sc s) where
  kept _ _ h := h.2.drops.2.1
  step op w l l' hw h := by
    have := h.2.1
    rcases hw with rfl | rfl <;>
      (simp only [reads, RawStmt.exprs, nests, nest, outer, Bool.false_eq_true, if_false]; omega)

private theorem heavy_sinks (N : Nat) : Sinks C sc fun s => factor s * layers C N (reads sc s) where
  kept _ _ h := by rw [h.1]; exact Nat.mul_le_mul_left _ (h.2.drops.2.2.1 N)
  step op w l l' hw h := by
    have low := h.2.2 N
    have := h.2.1
    by_cases deep : N ≤ nest l'
    · have := layer_pos_of (C := C) (Nat.le_trans deep this)
      rcases hw with rfl | rfl <;>
        (simp only [reads, RawStmt.exprs, layers, layer, factor, outer, gate, Bool.false_eq_true, if_false]
         repeat' split
         all_goals omega)
    · rcases hw with rfl | rfl <;>
        (simp only [reads, RawStmt.exprs, layers, layer, nest, factor, outer, gate, Bool.false_eq_true, if_false]
         rw [if_pos (by omega)]
         omega)

/-- **The field `unchecked`.** -/
theorem layered_unchecked [FreshNames] (ss body : List RawStmt) (sc : ElabScope)
    (run : uncheckStmts ss = .ok body) : ∀ t ∈ body,
      WellFoundedRelation.rel (layered C (.stmt t) {sc with unchecked := true, top := false})
        (layered C (.stmt (.unchecked ss)) sc) := by
  intro t ht
  rw [layered_scope C (.stmt t) (show ({sc with unchecked := true, top := false} : ElabScope).funs = sc.funs from rfl)]
  have fall {k : Nat} {f : RawStmt → Nat} (sinks : Sinks C sc f) : most k f t ≤ most k f (.unchecked ss) :=
    Nat.le_trans (mosts_mem ht) (Nat.le_trans (uncheck_mosts sinks _ ss rfl body run)
      (by simp only [most]; omega))
  refine rank_lt (fall (depth_sinks _)) (fall (depth_sinks _)) (fall height_sinks) fun _ _ same => ?_
  have : heavy C sc (height sc t) t ≤ heavy C sc (height sc (.unchecked ss)) (.unchecked ss) := by
    rw [show height sc t = _ from same]; exact fall (heavy_sinks _)
  have size : loopWeight t < loopWeight (.unchecked ss) := by
    have := loopWeight_mem ht
    rw [StmtDecreases.uncheck_weight _ ss body rfl run] at this
    simp only [loopWeight]; omega
  omega
end Solidity.ElabKnotLaws.RankPotential
