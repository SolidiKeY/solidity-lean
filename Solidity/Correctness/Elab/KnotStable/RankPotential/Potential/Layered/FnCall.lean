import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Fn
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Names

/-! `fnPure`, the second pass, satisfies `Pass C 1` on success (`fnPure_pass`), at its specified cutoffs.
Nothing here proves `Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics
variable [Ranks] {C : Contract} {N P : Nat} [FreshNames]


omit [Ranks] [FreshNames] in
private theorem callValue_plain : encodeBuiltin callValueName = false := by decide +kernel

omit [FreshNames] in
/-- At cutoffs at or above the source call nesting, both encoder argument lists have zero layer charge under the nesting bound. -/
theorem encoder_pass {f : String} (h : encodeBuiltin f = true) {args outs : List RawExpr}
    (low : nests outs ≤ nests args ∧ codecs outs ≤ codecs args) : Pass C 1 (.call f args) (.call f outs) := by
  have plain : castName f = false ∧ hashName f = false := by
    simp [castName, hashName, encoder_rank h]
  have other : f ≠ callValueName := fun e => by rw [e, callValue_plain] at h; cases h
  refine .of (by simp only [codec_eqs]; omega) fun N hN => ?_
  have zero {as : List RawExpr} (l : nests as < N) : layers C N as = 0 :=
    Nat.le_zero.mp (layers_le.mpr fun a ha => by
      rw [layer_low (Nat.lt_of_le_of_lt (nests_le.mp (Nat.le_refl _) a ha) l)]; exact Nat.zero_le _)
  simp only [nest, plain, Bool.or_self, Bool.false_eq_true, if_false] at hN ⊢
  simp only [layer, plain, Bool.or_self, Bool.false_eq_true, if_false, seat, other,
    zero (as := outs) (by omega), zero (as := args) (by omega), gate]
  repeat' split
  all_goals omega

omit [FreshNames] in
theorem mapM_nests {α : Type} {F : α → Except String RawExpr} {n k : Nat} (as : List α)
    (outs : List RawExpr) (hf : ∀ a ∈ as, ∀ b, F a = .ok b → nest b ≤ n ∧ codec b ≤ k)
    (h : as.mapM F = .ok outs) : nests outs ≤ n ∧ codecs outs ≤ k := by
  induction as generalizing outs with
  | nil => cases h; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | cons a as ih =>
    simp only [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bind_ok h
    obtain ⟨bs, hs, h⟩ := bind_ok h
    cases h
    have one := hf a List.mem_cons_self b hb
    have rest := ih bs (fun x hx => hf x (List.mem_cons_of_mem _ hx)) hs
    exact ⟨Nat.max_le.mpr ⟨one.1, rest.1⟩, Nat.max_le.mpr ⟨one.2, rest.2⟩⟩

omit [FreshNames] in
private theorem mark_nest (b : RawExpr) :
    nest (.call "bytes24" [b]) = nest b ∧ codec (.call "bytes24" [b]) = codec b := by
  simp only [nest, nests, codec_eqs, codecs_eqs, hash_rank bytes24, bytes24, Bool.or_true, if_true]; omega

/-- The conversion of an ABI argument nests nothing. -/
private theorem encodeCallArg_nest {Γ : ECtx} {T : String} {a out : RawExpr}
    (h : encodeCallArg C Γ T a = .ok out) : nest out ≤ nest a ∧ codec out ≤ codec a := by
  rcases ElabV3.FreshBounds.encodeCallArg_primitive h with rfl | ⟨rfl, ty⟩
  · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · have own : codecRank T = 0 := Decidable.byContradiction fun e => by
      obtain ⟨b, c, x, y⟩ := codec_untyped e
      simp [b, c, x, y] at ty
    have name : (castName T || hashName T) = true := by
      simp only [castName, hashName, own]
      rcases ty with t | t | rfl | rfl <;> simp [*]
    simp only [nest, nests, codec_eqs, codecs_eqs, Ranks.free own, name, if_true]; omega

/-- `abi.encodeCall`: conversions are written inside the encoder, one level deeper than it. -/
private theorem encodeCall_pass (C : Contract) (Γ : ECtx) (f : String) (head : RawExpr)
    (args : List RawExpr) (out : RawExpr) (hf : (f == "abi.encodeCall") = true)
    (ih : ∀ a, a.nodes < (RawExpr.call f (head :: args)).nodes → ∀ b,
      fnPure C Γ a = .ok b → Pass C 1 a b)
    (h : fnPure C Γ (.call f (head :: args)) = .ok out) :
    Pass C 1 (.call f (head :: args)) out := by
  have enc : encodeBuiltin f = true := by
    rw [beq_iff_eq.mp hf]
    rfl
  have low {a b : RawExpr} (p : Pass C 1 a b) : nest b ≤ nest a ∧ codec b ≤ codec a :=
    ⟨(p _ (Nat.le_refl _)).1, p.codecs_le⟩
  rw [fnPure_encodeCall C Γ f head args hf] at h
  extract_lets finish at h
  have hfinish (head' : RawExpr) (hh : nest head' ≤ nest head ∧ codec head' ≤ codec head)
      (h : finish head' = .ok out) : Pass C 1 (.call f (head :: args)) out := by
    dsimp -zeta only [finish] at h
    split at h
    · rename_i t _
      extract_lets actual at h
      split at h
      · extract_lets emit at h
        have hemit (u : PUnit) (h : emit u = .ok out) : Pass C 1 (.call f [head, t]) out := by
          dsimp -zeta only [emit] at h
          obtain ⟨outs, hs, h⟩ := bind_ok h
          cases h
          have tail : nests outs ≤ nest t ∧ codecs outs ≤ codec t := by
            refine mapM_nests _ outs ?_ hs
            rintro ⟨T, a⟩ ha b hb
            have mem := (List.of_mem_zip ha).2
            have size := encodeCallActual_nodes mem
            have part : nest a ≤ nest t ∧ codec a ≤ codec t := by
              dsimp only [actual] at mem
              split at mem
              · exact ⟨nests_le.mp (Nat.le_refl _) a mem,
                  by simpa only [codec_eqs] using codecs_le.mp (Nat.le_refl _) a mem⟩
              · cases List.mem_singleton.1 mem; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
            obtain ⟨a', ea, hb⟩ := bind_ok hb
            obtain ⟨b', eb, hb⟩ := bind_ok hb
            have conv : nest a' ≤ nest a ∧ codec a' ≤ codec a := encodeCallArg_nest ea
            have small : a'.nodes ≤ a.nodes + 1 := by
              rcases encodeCallArg_ok ea with rfl | rfl
              · omega
              · simp only [RawExpr.nodes, RawExpr.nodesList]; omega
            have hb' := low (ih a' (by
              have := RawExpr.nodes_pos head
              simp only [RawExpr.nodes, RawExpr.nodesList]; omega) b' eb)
            split at hb <;> cases hb
            · rw [(mark_nest b').1, (mark_nest b').2]; omega
            · omega
          refine encoder_pass enc ?_
          simp only [nests, nest, codecs_eqs, codec_eqs]; omega
        split at h
        · simp only [pure_bind] at h
          exact hemit PUnit.unit h
        · cases h
      · cases h
    · cases h
  split at h
  · rename_i r g hr
    obtain ⟨b, eb, h⟩ := bind_ok h
    simp only [pure_bind] at h
    have hs := extMember?_nodes hr
    obtain ⟨a, rfl, hp⟩ := receiver_pass hr
    refine hfinish (.field b g) ?_ h
    exact low ((hp.trans (Q := 1) (ih r (by
      simp only [RawExpr.nodes, RawExpr.nodesList] at *; omega) b eb)).field (by decide) g)
  · obtain ⟨b, eb, h⟩ := bind_ok h
    exact hfinish b (low (ih head (by
      simp only [RawExpr.nodes, RawExpr.nodesList]; omega) b eb)) h

/-- The other encoders mark their arguments inside the encoder too. -/
private theorem encodeBuiltin_pass (C : Contract) (Γ : ECtx) (f : String)
    (head : RawExpr) (args : List RawExpr) (out : RawExpr)
    (hf : ¬(f == "abi.encodeCall") = true)
    (hb : (encodeBuiltin f && (lookupBy f C.funs).isNone) = true)
    (ih : ∀ a, a ∈ head :: args → ∀ b, fnPure C Γ a = .ok b → Pass C 1 a b)
    (h : fnPure C Γ (.call f (head :: args)) = .ok out) :
    Pass C 1 (.call f (head :: args)) out := by
  rw [fnPure_encodeBuiltin C Γ f head args hf hb] at h
  obtain ⟨outs, hs, h⟩ := bind_ok h
  cases h
  have enc : encodeBuiltin f = true := by
    simp only [Bool.and_eq_true] at hb
    exact hb.1
  refine encoder_pass enc (mapM_nests _ outs ?_ hs)
  intro a ha b hb
  obtain ⟨b', eb, hb⟩ := bind_ok hb
  have hn : nest b' ≤ nests (head :: args) ∧ codec b' ≤ codecs (head :: args) :=
    ⟨Nat.le_trans (ih a ha b' eb _ (Nat.le_refl _)).1 (nests_le.mp (Nat.le_refl _) a ha),
      Nat.le_trans (ih a ha b' eb).codecs_le (codecs_le.mp (Nat.le_refl _) a ha)⟩
  extract_lets rest fallback at hb
  have hrest (u : PUnit) (hr : rest u = .ok b) :
      nest b ≤ nests (head :: args) ∧ codec b ≤ codecs (head :: args) := by
    dsimp only [rest] at hr
    cases hr
    exact hn
  have hfall (u : PUnit) (hr : fallback u = .ok b) :
      nest b ≤ nests (head :: args) ∧ codec b ≤ codecs (head :: args) := by
    dsimp -zeta only [fallback] at hr
    repeat' first
      | exact hrest PUnit.unit hr
      | simp only [pure_bind] at hr
      | split at hr
      | cases hr
  split at hb
  · extract_lets encode at hb
    have hencode (u : PUnit) (hr : encode u = .ok b) :
      nest b ≤ nests (head :: args) ∧ codec b ≤ codecs (head :: args) := by
      dsimp -zeta only [encode] at hr
      split at hr
      · cases hr; rw [(mark_nest b').1, (mark_nest b').2]; exact hn
      · cases hr
    split at hb
    · cases hb
    · simp only [pure_bind] at hb
      exact hencode PUnit.unit hb
  · simp only [pure_bind] at hb
    exact hfall PUnit.unit hb

private theorem call_pass (C : Contract) (Γ : ECtx) (f : String) (head : RawExpr)
    (args : List RawExpr) (out : RawExpr)
    (ih : ∀ a, a.nodes < (RawExpr.call f (head :: args)).nodes → ∀ b,
      fnPure C Γ a = .ok b → Pass C 1 a b)
    (h : fnPure C Γ (.call f (head :: args)) = .ok out) :
    Pass C 1 (.call f (head :: args)) out := by
  have part (a : RawExpr) (ha : a ∈ head :: args) (b : RawExpr) (hb : fnPure C Γ a = .ok b) :
      Pass C 1 a b :=
    ih a (by have := RawExpr.nodes_lt_of_mem ha; simp only [RawExpr.nodes]; omega) b hb
  by_cases hf : (f == "abi.encodeCall") = true
  · exact encodeCall_pass C Γ f head args out hf ih h
  by_cases hb : (encodeBuiltin f && (lookupBy f C.funs).isNone) = true
  · exact encodeBuiltin_pass C Γ f head args out hf hb part h
  have whole (head' : RawExpr) (outs : List RawExpr) (hh : Pass C 1 head head')
      (hs : args.mapM (fnPure C Γ) = .ok outs) :
      Pass C 1 (.call f (head :: args)) (.call f (head' :: outs)) := by
    have l : Args C 1 args outs :=
      pass_list args outs (fun a ha b hb => part a (List.mem_cons_of_mem _ ha) b hb) hs
    exact (Args.cons hh l).call (by decide) f
  by_cases hv : (f == callValueName) = true
  · rw [fnPure_callValue C Γ f head args hf hb hv] at h
    extract_lets finish at h
    have hfinish (b : RawExpr) (hn : Pass C 1 head b) (h : finish b = .ok out) :
        Pass C 1 (.call f (head :: args)) out := by
      dsimp only [finish] at h
      obtain ⟨outs, hs, h⟩ := bind_ok h
      cases h
      exact whole b outs hn hs
    split at h
    · rename_i r g hr
      obtain ⟨b, eb, h⟩ := bind_ok h
      simp only [pure_bind] at h
      have hs := extMember?_nodes hr
      obtain ⟨a, rfl, hp⟩ := receiver_pass hr
      exact hfinish (.field b g) ((hp.trans (Q := 1) (ih r (by
        simp only [RawExpr.nodes, RawExpr.nodesList] at *; omega) b eb)).field (by decide) g) h
    · obtain ⟨b, eb, h⟩ := bind_ok h
      exact hfinish b (part head List.mem_cons_self b eb) h
  · rw [fnPure_call_cons C Γ f head args hf hb hv] at h
    obtain ⟨head', eh, h⟩ := bind_ok h
    obtain ⟨outs, hs, h⟩ := bind_ok h
    cases h
    exact whole head' outs (part head List.mem_cons_self head' eh) hs

/-- Successful function-value preprocessing satisfies `Pass C 1` at the cutoffs in `Pass`. -/
theorem fnPure_pass (C : Contract) (Γ : ECtx) (e out : RawExpr)
    (h : fnPure C Γ e = .ok out) : Pass C 1 e out := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) (b : RawExpr) (hb : fnPure C Γ a = .ok b) :=
    fnPure_pass C Γ a b hb
  have hP : 1 ≤ 1 := Nat.le_refl _
  cases e
  case num | name | bool | env =>
    first
      | rw [(fnPure_other C Γ).1] at h
      | rw [(fnPure_other C Γ).2.1] at h
      | rw [(fnPure_other C Γ).2.2.1] at h
      | rw [(fnPure_other C Γ).2.2.2] at h
    cases h; exact .refl _
  case field a m => exact field_pass C Γ a out m ih h
  case call f args =>
    cases args with
    | nil => rw [fnPure_call_nil] at h; cases h; exact .refl _
    | cons a args => exact call_pass C Γ f a args out ih h
  case named f ns args | tuple args =>
    first | rw [fnPure_named] at h | rw [fnPure_tuple] at h
    obtain ⟨outs, hs, h⟩ := bind_ok h
    cases h
    have l : Args C 1 args outs := pass_list args outs (fun a ha b hb =>
      ih a (by have := RawExpr.nodes_lt_of_mem ha; simp only [RawExpr.nodes]; omega) b hb) hs
    first | exact l.named hP _ _ | exact l.tuple hP
  case assign l a | opAssign op l a =>
    first | rw [fnPure_assign] at h | rw [fnPure_opAssign] at h
    obtain ⟨a', ha, h⟩ := bind_ok h
    cases h
    have ha := ih a (by simp only [RawExpr.nodes]; omega) a' ha
    first | exact (Pass.refl l).assign hP ha | exact (Pass.refl l).opAssign hP ha _
  case unop op a | incDec op a | newArr T a =>
    first | rw [fnPure_unop] at h | rw [fnPure_incDec] at h | rw [fnPure_newArr] at h
    obtain ⟨a', ha, h⟩ := bind_ok h
    cases h
    have ha := ih a (by simp only [RawExpr.nodes]; omega) a' ha
    first | exact ha.unop hP _ | exact ha.incDec hP _ | exact ha.newArr hP _
  case index a b | binop op a b =>
    first | rw [fnPure_index] at h | rw [fnPure_binop] at h
    obtain ⟨a', ha, h⟩ := bind_ok h
    obtain ⟨b', hb, h⟩ := bind_ok h
    cases h
    have ha := ih a (by simp only [RawExpr.nodes]; omega) a' ha
    have hb' := ih b (by simp only [RawExpr.nodes]; omega) b' hb
    first
      | exact ha.index hP hb'
      | (refine ha.binop hP hb' op ?_
         rintro k rfl
         rw [(fnPure_other C Γ).1] at hb; cases hb; rfl)
  case ternary c a b | modular op c a b =>
    first | rw [fnPure_ternary] at h | rw [fnPure_modular] at h
    obtain ⟨c', hc, h⟩ := bind_ok h
    obtain ⟨a', ha, h⟩ := bind_ok h
    obtain ⟨b', hb, h⟩ := bind_ok h
    cases h
    have hc := ih c (by simp only [RawExpr.nodes]; omega) c' hc
    have ha := ih a (by simp only [RawExpr.nodes]; omega) a' ha
    have hb := ih b (by simp only [RawExpr.nodes]; omega) b' hb
    first | exact hc.ternary hP ha hb | exact hc.modular hP ha hb _
termination_by e.nodes

end Solidity.ElabKnotLaws.RankPotential
