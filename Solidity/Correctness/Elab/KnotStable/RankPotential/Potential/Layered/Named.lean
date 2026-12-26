import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Congr

/-! `RawExpr.orderNamed`, the first pass, raises none of the measures (`orderNamed_pass`).
Nothing here proves `Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics
variable [Ranks] {C : Contract} {N P : Nat}

/-- A rewrite of single nodes that raises nothing keeps that through a traversal. -/
private theorem mapMFuel_pass {F : RawExpr → Except String RawExpr} (num : ∀ n, F (.num n) = pure (.num n))
    (hf : ∀ a b, F a = .ok b → Pass C 1 a b) (fuel : Nat) (e out : RawExpr)
    (h : e.mapMFuel F fuel = .ok out) : Pass C 1 e out := by
  induction fuel generalizing e out with
  | zero => cases h
  | succ fuel ih =>
    rw [RawExpr.mapMFuel_succ] at h
    obtain ⟨mid, hm, h⟩ := bind_ok h
    refine (hf e mid hm).trans (Q := 1) ?_
    have hP : 1 ≤ 1 := Nat.le_refl _
    cases mid <;> simp only [] at h
    case num | name | bool | env => cases h; exact .refl _
    case call f args | named f ns args | tuple args =>
      obtain ⟨outs, hs, h⟩ := bind_ok h
      cases h
      have l : Args C 1 args outs := pass_list args outs (fun a _ b hb => ih a b hb) hs
      first | exact l.call hP _ | exact l.named hP _ _ | exact l.tuple hP
    case binop op a b =>
      obtain ⟨a', ha, h⟩ := bind_ok h
      obtain ⟨b', hb, h⟩ := bind_ok h
      cases h
      refine (ih _ _ ha).binop hP (ih _ _ hb) op ?_
      rintro k rfl
      cases fuel with
      | zero => cases hb
      | succ fuel => rw [RawExpr.mapMFuel_succ, num] at hb; cases hb; rfl
    case field a _ | unop _ a | incDec _ a | newArr _ a =>
      obtain ⟨a', ha, h⟩ := bind_ok h
      cases h
      have ha := ih _ _ ha
      first | exact ha.field hP _ | exact ha.unop hP _ | exact ha.incDec hP _ | exact ha.newArr hP _
    case index a b | assign a b | opAssign _ a b =>
      obtain ⟨a', ha, h⟩ := bind_ok h
      obtain ⟨b', hb, h⟩ := bind_ok h
      cases h
      have ha := ih _ _ ha
      have hb := ih _ _ hb
      first | exact ha.index hP hb | exact ha.assign hP hb | exact ha.opAssign hP hb _
    case ternary a b c | modular _ a b c =>
      obtain ⟨a', ha, h⟩ := bind_ok h
      obtain ⟨b', hb, h⟩ := bind_ok h
      obtain ⟨c', hc, h⟩ := bind_ok h
      cases h
      have ha := ih _ _ ha
      have hb := ih _ _ hb
      have hc := ih _ _ hc
      first | exact ha.ternary hP hb hc | exact ha.modular hP hb hc _

/-- `addmod(a, b, k)` read as an operator. -/
private theorem modular_pass (f : String) (op : ModOp) (a b k : RawExpr) :
    Pass C 1 (.call f [a, b, k]) (.modular op a b k) := by
  refine .of ?_ fun N low => ?_
  · simp only [codec_eqs, codecs_eqs]; omega
  have := layer_facts C N a
  have := layer_facts C N b
  have := layer_facts C N k
  have := seat_pos C f 3
  simp only [nest, nests, layer, layers, List.length_cons, List.length_nil] at *
  generalize seat C f _ = s at *
  cases c : castName f <;> cases d : hashName f <;>
    simp only [c, d, gate, Bool.or_true, Bool.or_false, Bool.or_self, Bool.false_eq_true, if_false,
      if_true] at * <;> repeat' split
  all_goals omega

omit [Ranks] in
private theorem lookup_or_zero (p : String) : ∀ (ns : List String) (args : List RawExpr),
    (lookupBy p (ns.zip args)).getD (.num 0) ∈ args ∨
      (lookupBy p (ns.zip args)).getD (.num 0) = .num 0
  | [], _ | _ :: _, [] => .inr rfl
  | n :: ns, a :: args => by
    rw [List.zip_cons_cons, lookupBy]
    split
    · exact .inl List.mem_cons_self
    · exact (lookup_or_zero p ns args).imp_left (List.mem_cons_of_mem _)

omit [Ranks] in
theorem nests_le {args : List RawExpr} {n : Nat} : nests args ≤ n ↔ ∀ a ∈ args, nest a ≤ n := by
  induction args with
  | nil => simp [nests]
  | cons a args ih => simp only [nests, Nat.max_le, ih, List.forall_mem_cons]

omit [Ranks] in
theorem layers_le {args : List RawExpr} {n : Nat} :
    layers C N args ≤ n ↔ ∀ a ∈ args, layer C N a ≤ n := by
  induction args with
  | nil => simp [layers]
  | cons a args ih => simp only [layers, Nat.max_le, ih, List.forall_mem_cons]

/-- A call `f({q: b, p: a})` of a declared function, put in the order of its parameters. -/
private theorem named_pass (f : String) (ns ps : List String) (args : List RawExpr)
    (len : ns.length = ps.length) :
    Pass C 1 (.named f ns args) (.call f (ps.map fun p => (lookupBy p (ns.zip args)).getD (.num 0))) := by
  generalize ho : (ps.map fun p => (lookupBy p (ns.zip args)).getD (.num 0)) = outs
  have size : outs.length = ns.length := by rw [← ho, List.length_map, len]
  have mem : ∀ a ∈ outs, a ∈ args ∨ a = .num 0 := by
    intro a ha
    rw [← ho] at ha
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
    exact lookup_or_zero p ns args
  have low : nests outs ≤ nests args := nests_le.mpr fun a ha => by
    rcases mem a ha with h | rfl
    · exact nests_le.mp (Nat.le_refl _) a h
    · exact Nat.zero_le _
  have flat : codecs outs ≤ codecs args := codecs_le.mpr fun a ha => by
    rcases mem a ha with h | rfl
    · exact codecs_le.mp (Nat.le_refl _) a h
    · exact Nat.zero_le _
  refine .of (by simp only [codec_eqs]; omega) fun N hN => ?_
  simp only [nest] at hN
  have heavy : layers C N outs ≤ layers C N args := layers_le.mpr fun a ha => by
    rcases mem a ha with h | rfl
    · exact layers_le.mp (Nat.le_refl _) a h
    · rw [layer_low (by simp only [nest]; omega)]; exact Nat.zero_le _
  have : seat C f outs.length ≤ seat C f (max ns.length (C.structFields f).length) :=
    seat_mono C f (by omega)
  have none : nests outs < N := by omega
  simp only [nest, layer]
  have : layers C N outs = 0 := Nat.le_zero.mp (layers_le.mpr fun a ha => by
    rw [layer_low (Nat.lt_of_le_of_lt (nests_le.mp (Nat.le_refl _) a ha) none)]; exact Nat.zero_le _)
  cases c : castName f <;> cases d : hashName f <;>
    simp only [c, d, gate, Bool.or_true, Bool.or_false, Bool.or_self, Bool.false_eq_true, if_false,
      if_true] at * <;> repeat' split
  all_goals omega

/-- **Ordering named arguments** raises nothing. -/
theorem orderNamed_pass (C : Contract) (funs : List (Name × FunDecl)) (e out : RawExpr)
    (h : e.orderNamed funs = .ok out) : Pass C 1 e out := by
  unfold RawExpr.orderNamed RawExpr.mapM at h
  refine mapMFuel_pass ?_ ?_ _ e out h
  · exact fun _ => rfl
  intro a b h
  cases a <;> try (cases h; exact .refl _)
  case call f args =>
    simp only [] at h
    split at h
    · cases h; exact .refl _
    · split at h
      · split at h
        · cases h; exact modular_pass _ _ _ _ _
        · cases h
      · cases h; exact .refl _
  case named f ns args =>
    simp only [] at h
    split at h
    · split at h
      · rename_i each
        split at h
        · cases h
        · cases h
          simp only [Bool.and_eq_true, beq_iff_eq] at each
          exact named_pass f ns _ args each.1
      · cases h
    · cases h; exact .refl _
end Solidity.ElabKnotLaws.RankPotential
