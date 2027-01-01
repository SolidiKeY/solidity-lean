import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryLastComponent

/-! The structural layer of the last-component output bound. Ordinary calls
in the inner hoister use the supplied knot bound. Named arguments keep the
same call toll after selection, and captured names have depth zero. -/
namespace Solidity.ElabKnotLaws.RankClosed.EntryShallowStructural
open Semantics ElabControlProof ElabAgree HoistBuiltinDecreases EntryLastComponent

variable {C : Contract} {B : Nat}

private abbrev Within (e : RawExpr) (x : ElabM (SProg C × RawExpr)) : Prop :=
  ElabControlProof.Obs x (fun out => enc B (depth out.2) ≤ enc B (depth e))

private theorem within_of_le {e a : RawExpr} {x : ElabM (SProg C × RawExpr)}
    (h : Within (B := B) a x) (le : enc B (depth a) ≤ enc B (depth e)) :
    Within (B := B) e x :=
  fun sc st memo out st' memo' run => Nat.le_trans (h sc st memo out st' memo' run) le

attribute [local irreducible] depth depths

private theorem name_within (e : RawExpr) (P : SProg C) (x : String) :
    Within (B := B) e (pure (P, .name x)) :=
  obs_pure (by simp only [depth, enc_zero]; exact Nat.zero_le _)

private theorem capture_within {a : RawExpr} {x : ElabM (SProg C × RawExpr)}
    (shape : ElabControlProof.Obs x (fun out => out.2 = a ∨ ∃ u, out.2 = .name u)) : Within (B := B) a x := by
  intro sc st memo out st' memo' run
  rcases shape sc st memo out st' memo' run with same | ⟨u, name⟩
  · rw [same]
    exact Nat.le_refl _
  · rw [name, depth, enc_zero]
    exact Nat.zero_le _

variable [FreshNames]

private theorem captureExpr_within (a : RawExpr) : Within (B := B) a (captureExpr C a) :=
  capture_within (ElabCallArgsGood.captureExpr_shape C a)

private theorem captureBefore_within (a : RawExpr) (later : List RawExpr) :
    Within (B := B) a (captureBefore C a later) :=
  capture_within (ElabCallArgsGood.captureBefore_shape C a later)

private theorem forceArg_within (a : RawExpr) : Within (B := B) a (forceArg C a) :=
  capture_within fun sc st memo out st' memo' run =>
    (HoistCallTailDecreases.forceArg_output (C := C) (a := a) (b := a) (R := fun e e' => e' = e) rfl none
      sc st memo out st' memo' run).symm

private theorem narrowCapture_within (a : RawExpr) : Within (B := B) a (narrowCapture C a) := by
  unfold narrowCapture
  repeat' first
    | exact obs_pure (Nat.le_refl _)
    | exact name_within a _ _
    | exact obs_throw
    | (with_reducible apply obs_any; intro _)
    | split

omit [FreshNames] in
private theorem field_mono {a a' : RawExpr} {f : String}
    (h : enc B (depth a') ≤ enc B (depth a)) :
    enc B (depth (.field a' f)) ≤ enc B (depth (.field a f)) := by
  by_cases counted : f = "selector" ∨ f = "address"
  · simpa only [depth, if_pos counted] using up_mono h
  · simpa only [depth, if_neg counted] using h

local macro "close_depth" : tactic => `(tactic| (
  try simp only [Prod.fst, Prod.snd, depth] at *
  first
  | with_reducible apply step_mono; simp only [enc_sup]; omega
  | with_reducible apply raise_mono; simp only [enc_sup]; omega
  | (try simp only [enc_sup, enc_zero] at *); omega))

/-- Walk successful binds, retaining depth bounds on the values that are rebuilt. -/
local syntax "keep_depth " term,+ : tactic
macro_rules
  | `(tactic| keep_depth $hs,*) => `(tactic| repeat' first
    | with_reducible exact obs_throw
    | with_reducible exact name_within _ _ _
    | (first $[| (with_reducible apply obs_bind $(hs.getElems); rintro ⟨_, _⟩ _)]*)
    | (with_reducible apply obs_pure; close_depth)
    | (with_reducible apply obs_any; intro _)
    | split)

private theorem binop_within {H : RawExpr → ElabM (SProg C × RawExpr)} (op : BinOp)
    {a b : RawExpr} (ha : Within (B := B) a (H a)) (hb : Within (B := B) b (H b)) :
    Within (B := B) (.binop op a b) (hoistBinopWith C H op a b) := by
  have pair {x y : RawExpr} (hx : Within (B := B) x (H x)) (hy : Within (B := B) y (H y)) :
      ElabControlProof.Obs (hoistPairWith C H x y) (fun out =>
        enc B (depth out.2.1) ≤ enc B (depth x) ∧ enc B (depth out.2.2) ≤ enc B (depth y)) := by
    have unchanged : Within (B := B) y (pure ([], y) : ElabM (SProg C × RawExpr)) :=
      obs_pure (Nat.le_refl _)
    unfold hoistPairWith
    dsimp only
    keep_depth hx, captureExpr_within (B := B) _, captureBefore_within (B := B) _ _, hy, unchanged
  unfold hoistBinopWith
  cases C.evalOrder.binaryLeftToRight <;> simp only [if_true, Bool.false_eq_true, if_false]
  · refine obs_bind (pair hb ha) fun ⟨_, _, _⟩ ⟨_, _⟩ => obs_pure ?_
    close_depth
  · refine obs_bind (pair ha hb) fun ⟨_, _, _⟩ ⟨_, _⟩ => obs_pure ?_
    close_depth

omit [FreshNames] in
private theorem named_request_le (fields ns : List String) (args : List RawExpr) (f : String) :
    enc B (depth (.call f (fields.map fun g => (lookupBy g (ns.zip args)).getD (.num 0)))) ≤
      enc B (depth (.named f ns args)) := by
  rw [depth, depth]
  apply toll_mono
  apply depths_le.2
  intro a ha
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp ha
  cases h : lookupBy g (ns.zip args) with
  | none => simp only [Option.getD_none, depth, enc_zero]; exact Nat.zero_le _
  | some e => exact depth_mem (List.of_mem_zip (lookupBy_eq_some_mem h)).2

omit [FreshNames] in
private theorem folded_le (e a : RawExpr) (h : e.foldConst = .ok a) :
    enc B (depth a) ≤ enc B (depth e) := by
  rcases ElabHoist.foldConst_same_or_lit e a h with rfl | lit
  · exact Nat.le_refl _
  · have zero : depth a = (0, 0) := by
      cases a <;> simp only [RawExpr.isLit, Bool.false_eq_true] at lit
      · rw [depth]
      · rename_i op a
        cases op <;> cases a <;> simp_all [depth]
    rw [zero, enc_zero]
    exact Nat.zero_le _

section Arms
variable {rc : ElabRec C}

private abbrev Operands (B : Nat) (rc : ElabRec C) (e : RawExpr) : Prop :=
  ∀ a, a.nodes < e.nodes ∨ (∃ f args, a = .call f args) → Within (B := B) a (rc.hoist a)

omit [FreshNames] in
private theorem fold_success {e out : RawExpr} (h : e.foldConst = .ok out) :
    (liftM e.foldConst : ElabM RawExpr) = pure out := by
  rw [h]
  rfl

local macro "enter_arm " hf:ident : tactic => `(tactic| (
  simp -zeta only [hoistWith, fold_success $hf:ident, pure_bind]
  try dsimp +zetaDelta only))

local macro "child_bound" : tactic => `(tactic| (apply Or.inl; simp only [RawExpr.nodes]; omega))

private theorem binop_arm {e a b : RawExpr} {op : BinOp} (hf : e.foldConst = .ok (.binop op a b))
    (hh : Operands B rc (.binop op a b)) (hb : rc.hoistBinop = hoistBinopWith C rc.hoist) :
    Within (B := B) (.binop op a b) (hoistWith C rc e) := by
  have ha := hh a (by child_bound)
  have both := binop_within op ha (hh b (by child_bound))
  rw [← hb] at both
  enter_arm hf
  keep_depth ha, both, narrowCapture_within (B := B) _

private theorem field_arm {e a : RawExpr} {f : String} (hf : e.foldConst = .ok (.field a f))
    (ha : Within (B := B) a (rc.hoist a)) :
    Within (B := B) (.field a f) (hoistWith C rc e) := by
  enter_arm hf
  repeat' first
    | (with_reducible apply obs_bind ha; rintro ⟨_, _⟩ _)
    | (with_reducible apply obs_bind (captureExpr_within (B := B) _); rintro ⟨_, _⟩ _)
    | (with_reducible apply obs_pure; apply field_mono; omega)
    | (with_reducible apply obs_any; intro _)
    | split

private theorem ternary_arm {e c a b : RawExpr} (hf : e.foldConst = .ok (.ternary c a b))
    (hc : Within (B := B) c (rc.hoist c)) :
    Within (B := B) (.ternary c a b) (hoistWith C rc e) := by
  enter_arm hf
  with_reducible apply obs_bind hc
  rintro ⟨P, c'⟩ hc'
  have unchanged (Q : SProg C) :
      Within (B := B) (.ternary c a b) (pure (Q, .ternary c' a b)) := obs_pure (by close_depth)
  repeat' first
    | with_reducible exact name_within _ _ _
    | with_reducible exact unchanged _
    | with_reducible exact obs_throw
    | (with_reducible apply obs_any; intro _)
    | split

private theorem modular_arm {e a b k : RawExpr} {op : ModOp}
    (hf : e.foldConst = .ok (.modular op a b k)) (hh : Operands B rc (.modular op a b k))
    (hargs : rc.hoistArgs = hoistArgsWith C rc.hoist) :
    Within (B := B) (.modular op a b k) (hoistWith C rc e) := by
  have hk := hh k (by child_bound)
  let limit := enc B (depth (.modular op a b k))
  have list (args : List RawExpr) (sub : ∀ x ∈ args, x ∈ [a, b, k]) :
      ElabControlProof.Obs (rc.hoistArgs args) (fun out => ∀ x ∈ out.2, enc B (depth x) ≤ limit) := by
    rw [hargs]
    refine ElabCallArgsGood.ordinary_good C _ (fun x => by
      simp only [depth, enc_zero]; exact Nat.zero_le _) _ args fun x hx => ?_
    have member := sub x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    all_goals
      intro sc st memo out st' memo' run
      have bound := hh _ (by child_bound) sc st memo out st' memo' run
      dsimp only [limit]
      simp only [depth, enc_sup]
      omega
  have left := list [a, b, k] fun _ h => h
  have right := list [b, a] (by simp)
  enter_arm hf
  repeat' first
    | with_reducible exact obs_throw
    | (with_reducible apply obs_bind hk; rintro ⟨_, _⟩ _)
    | (with_reducible apply obs_bind left; rintro ⟨_, _⟩ _)
    | (with_reducible apply obs_bind right; rintro ⟨_, _⟩ _)
    | (with_reducible apply obs_bind (captureExpr_within (B := B) _); rintro ⟨_, _⟩ _)
    | (with_reducible apply obs_pure
       simp_all only [limit, depth, enc_sup, List.mem_cons, List.not_mem_nil,
         or_false, forall_eq_or_imp, forall_eq]
       omega)
    | (with_reducible apply obs_any; intro _)
    | split

private theorem unop_arm {e a : RawExpr} {op : UnOp} (hf : e.foldConst = .ok (.unop op a))
    (ha : Within (B := B) a (rc.hoist a)) :
    Within (B := B) (.unop op a) (hoistWith C rc e) := by
  enter_arm hf
  keep_depth ha, narrowCapture_within (B := B) _

private theorem index_arm {e a b : RawExpr} (hf : e.foldConst = .ok (.index a b))
    (ha : Within (B := B) a (rc.hoist a)) (hb : Within (B := B) b (rc.hoist b)) :
    Within (B := B) (.index a b) (hoistWith C rc e) := by
  enter_arm hf
  keep_depth ha, hb, captureExpr_within (B := B) _, forceArg_within (B := B) _

private theorem assign_arm {e l r : RawExpr} (hf : e.foldConst = .ok (.assign l r))
    (hr : Within (B := B) r (rc.hoist r)) :
    Within (B := B) (.assign l r) (hoistWith C rc e) := by
  enter_arm hf
  keep_depth hr, captureExpr_within (B := B) _, forceArg_within (B := B) _

private theorem named_arm {e : RawExpr} {f : String} {ns : List String} {args : List RawExpr}
    (hf : e.foldConst = .ok (.named f ns args)) (hh : Operands B rc (.named f ns args)) :
    Within (B := B) (.named f ns args) (hoistWith C rc e) := by
  have request := within_of_le (hh _ (.inr ⟨f, _, rfl⟩))
    (named_request_le ((C.structFields f).map (·.1)) ns args f)
  enter_arm hf
  repeat' first
    | with_reducible exact request
    | with_reducible exact obs_throw
    | (with_reducible apply obs_any; intro _)
    | split

private theorem capture_arm {e a : RawExpr} (hf : e.foldConst = .ok a)
    (shape : match a with | .incDec .. | .newArr .. => True | _ => False) :
    Within (B := B) a (hoistWith C rc e) := by
  cases a <;> try contradiction
  all_goals
    enter_arm hf
    keep_depth captureExpr_within (B := B) _

private theorem structural_within (hb : rc.hoistBinop = hoistBinopWith C rc.hoist)
    (hargs : rc.hoistArgs = hoistArgsWith C rc.hoist) (e : RawExpr)
    (noncall : ∀ f args, e ≠ .call f args) (hh : Operands B rc e) :
    Within (B := B) e (hoistWith C rc e) := by
  cases hf : e.foldConst with
  | error err =>
    unfold hoistWith
    rw [show (liftM e.foldConst : ElabM RawExpr) = throw err by rw [hf]; rfl]
    exact obs_throw
  | ok s =>
    have small := ElabHoist.foldConst_nodes_le e s hf
    replace hh : Operands B rc s := fun a ha => hh a (ha.imp_left (Nat.lt_of_lt_of_le · small))
    refine within_of_le ?_ (folded_le e s hf)
    cases s with
    | num | name | bool | env => enter_arm hf; exact obs_pure (Nat.le_refl _)
    | tuple => enter_arm hf; exact obs_throw
    | call f args =>
      rcases ElabHoist.foldConst_same_or_lit e _ hf with same | lit
      · exact (noncall _ _ same.symm).elim
      · cases lit
    | field a f => exact field_arm hf (hh a (by child_bound))
    | binop => exact binop_arm hf hh hb
    | ternary c a b => exact ternary_arm hf (hh c (by child_bound))
    | modular => exact modular_arm hf hh hargs
    | unop op a => exact unop_arm hf (hh a (by child_bound))
    | index a b => exact index_arm hf (hh a (by child_bound)) (hh b (by child_bound))
    | assign l r => exact assign_arm hf (hh r (by child_bound))
    | opAssign op l r =>
      intro sc st memo out st' memo' run
      have shape := ElabCallHeight.compound_assignment_output C rc e l r op hf
        sc st memo out st' memo' run
      rw [shape, depth]
      apply enc_raise
      rw [enc_sup]
      exact Nat.le_max_left _ _
    | incDec | newArr => exact capture_arm hf trivial
    | named => exact named_arm hf hh
end Arms

attribute [local irreducible] fnMemoryDispatchWith abiEncodeWith

private theorem inner_within (K : DecodeKnot C) (hk : ∀ e, Within (B := B) e (K (.hoist e)))
    (e : RawExpr) : Within (B := B) e ((callBodyRec C K).hoist e) := by
  rw [HoistConditional.structural_entry]
  split
  · exact hk _
  · rename_i noncall
    refine structural_within (rc := callBodyRec C K) rfl rfl e
      (fun f args h => noncall f args h) fun a ha => ?_
    by_cases call : ∃ f args, a = .call f args
    · obtain ⟨f, args, rfl⟩ := call
      rw [HoistConditional.structural_entry]
      exact hk _
    · have := ha.resolve_right call
      exact inner_within K hk a
termination_by e.nodes

/-- The inner layer required by `OutputsPayment.outputsWithin_of_layer` for the
relation `fun e out => Le (depth out) (depth e)`. -/
theorem inner (K : DecodeKnot C)
    (hk : ∀ e, ElabControlProof.Obs (K (.hoist e)) (fun out => Le (depth out.2) (depth e))) :
    ∀ e, ElabControlProof.Obs ((callBodyRec C K).hoist e) (fun out => Le (depth out.2) (depth e)) :=
  fun e sc st memo out st' memo' run =>
    le_iff.mpr fun B => inner_within (B := B) K
      (fun a sc st memo out st' memo' run => le_iff.mp (hk a sc st memo out st' memo' run) B)
      e sc st memo out st' memo' run

/-- The outer layer required by `OutputsPayment.outputsWithin_of_layer` with
the ordinary-call arm supplied separately. -/
theorem arm (K : DecodeKnot C)
    (hk : ∀ e, ElabControlProof.Obs (K (.hoist e)) (fun out => Le (depth out.2) (depth e)))
    (ordinary : ∀ f args, ElabControlProof.Obs (knotF C K (.hoist (.call f args)))
      (fun out => Le (depth out.2) (depth (.call f args)))) :
    ∀ e, ElabControlProof.Obs (knotF C K (.hoist e)) (fun out => Le (depth out.2) (depth e)) := by
  intro e
  have bound := inner K hk e
  rw [HoistConditional.structural_entry] at bound
  cases e
  case call f args => exact ordinary f args
  all_goals exact bound

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryShallowStructural.inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inner
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryShallowStructural.arm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms arm

end Solidity.ElabKnotLaws.RankClosed.EntryShallowStructural
