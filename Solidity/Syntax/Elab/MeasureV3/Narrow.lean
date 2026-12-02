import Solidity.Syntax.Elab.MeasureV3.Foundation
import Solidity.Syntax.Elab.NarrowPreprocessingHeight

/-!
# Narrowing bounds for weighted rank composition

Exposes the existing Stmt-free narrowing height bounds alongside the weighted
foundation. Uniform narrowing bounds are supplied by the separate narrowing
producer; this module does not replace those obligations.
-/

namespace Solidity.ElabV3

open Semantics

/-- Byte preprocessing followed by narrowing has a uniform height bound.
The byte pass's three-node reserve survives as sixty-six height units. -/
theorem bytes_narrow_height (C : Contract) (Γb Γn : ECtx) (unc : Bool)
    (e b out : RawExpr) (hb : bytesPure C Γb e = .ok b)
    (hn : narrowPure C unc Γn b = .ok out) :
    ElabCallHeight.height out + 66 ≤ 88 * e.nodes := by
  have hbytes := bytesPure_nodes C Γb e b hb
  have hnarrow := narrowPure_height_of_wrap C unc Γn
    (ElabCallHeight.narrowWrapNode_height C unc Γn) b out hn
  omega

/-- An expected byte-width conversion consumes the byte pass's three-node
reserve, so the subsequent narrowing still fits the same multiplicative bound.
The contexts and original expression used by the conversion are arbitrary. -/
theorem bytes_convert_narrow_height (C : Contract) (Γb Γc Γn : ECtx)
    (unc : Bool) (n : Option Nat) (o e b converted out : RawExpr)
    (hb : bytesPure C Γb e = .ok b)
    (hc : toBytesAt? C Γc n o b = .ok converted)
    (hn : narrowPure C unc Γn converted = .ok out) :
    ElabCallHeight.height out ≤ 88 * e.nodes := by
  have hbytes := bytesPure_nodes C Γb e b hb
  have hconvert := toBytesAt?_nodes C Γc n o b converted hc
  have hnarrow := narrowPure_height_of_wrap C unc Γn
    (ElabCallHeight.narrowWrapNode_height C unc Γn) converted out hn
  omega


/-- Sum of expression charges, used to retain the reserve of each mapped slot. -/
def expressionCharge (p : RawExpr → Nat) : List RawExpr → Nat
  | [] => 0
  | e :: es => p e + expressionCharge p es

private theorem charge_append (p : RawExpr → Nat) (as bs : List RawExpr) :
    expressionCharge p (as ++ bs) = expressionCharge p as + expressionCharge p bs := by
  induction as with
  | nil => simp only [List.nil_append, expressionCharge, Nat.zero_add]
  | cons a as ih => simp only [List.cons_append, expressionCharge, ih]; omega

private theorem charge_mono (p q : RawExpr → Nat) (h : ∀ e, p e ≤ q e)
    (es : List RawExpr) : expressionCharge p es ≤ expressionCharge q es := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih => simp only [expressionCharge]; have := h e; omega

private theorem bind_ok {α β : Type} {x : Except String α}
    {f : α → Except String β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error err => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem charge_mapM (p q : RawExpr → Nat)
    (F : RawExpr → Except String RawExpr)
    (hf : ∀ a b, F a = .ok b → p b ≤ q a)
    (es out : List RawExpr) (h : es.mapM F = .ok out) :
    expressionCharge p out ≤ expressionCharge q es := by
  induction es generalizing out with
  | nil => cases h; exact Nat.le_refl _
  | cons e es ih =>
    simp only [List.mapM_cons] at h
    obtain ⟨a, ha, h⟩ := bind_ok h
    obtain ⟨as, hs, h⟩ := bind_ok h
    cases h
    have := hf e a ha
    have := ih as hs
    simp only [expressionCharge]
    omega

private theorem charge_option (p q : RawExpr → Nat)
    (F : RawExpr → Except String RawExpr)
    (hf : ∀ a b, F a = .ok b → p b ≤ q a)
    (e out : Option RawExpr) (h : e.mapM F = .ok out) :
    expressionCharge p out.toList ≤ expressionCharge q e.toList := by
  cases e with
  | none => cases h; exact Nat.le_refl _
  | some e =>
    change (F e >>= fun a => pure (some a)) = .ok out at h
    obtain ⟨a, ha, h⟩ := bind_ok h
    cases h
    simpa only [Option.toList_some, expressionCharge, Nat.add_zero] using hf e a ha

private theorem charge_targets (p q : RawExpr → Nat)
    (F : RawExpr → Except String RawExpr)
    (hf : ∀ a b, F a = .ok b → p b ≤ q a)
    (es out : List (Option RawExpr)) (h : es.mapM (·.mapM F) = .ok out) :
    expressionCharge p (out.filterMap id) ≤ expressionCharge q (es.filterMap id) := by
  induction es generalizing out with
  | nil => cases h; exact Nat.le_refl _
  | cons e es ih =>
    simp only [List.mapM_cons] at h
    obtain ⟨a, ha, h⟩ := bind_ok h
    obtain ⟨as, hs, h⟩ := bind_ok h
    cases h
    have ho := charge_option p q F hf e a ha
    have ht := ih as hs
    cases e <;> cases a <;>
      simp only [List.filterMap_cons, id, Option.toList_none, Option.toList_some,
        expressionCharge, Nat.add_zero] at * <;> omega

private theorem charge_loop (p q : RawExpr → Nat)
    (F : RawExpr → Except String RawExpr)
    (hf : ∀ a b, F a = .ok b → p b ≤ q a) (hid : ∀ e, p e ≤ q e)
    (a out : RawLoopSpec) (h : a.mapM F = .ok out) :
    expressionCharge p out.exprs ≤ expressionCharge q a.exprs := by
  unfold RawLoopSpec.mapM at h
  obtain ⟨inv, hi, h⟩ := bind_ok h
  obtain ⟨dec, hd, h⟩ := bind_ok h
  cases h
  have := charge_mapM p q F hf a.inv inv hi
  have := charge_option p q F hf a.dec dec hd
  have := charge_mono p q hid (a.qinv.flatMap RawInv.exprs)
  simp only [RawLoopSpec.exprs, charge_append]
  omega

/-- Successful statement expression mapping transports additive charges.
Quantified loop invariants are unchanged; declaring `send` targets can be
rewritten even though they are omitted from `exprs`. Neither case is erased. -/
theorem mapExprsM_charge (p q : RawExpr → Nat)
    (F : RawExpr → Except String RawExpr)
    (hf : ∀ a b, F a = .ok b → p b ≤ q a) (hid : ∀ e, p e ≤ q e)
    (s out : RawStmt) (h : s.mapExprsM F = .ok out) :
    expressionCharge p out.exprs ≤ expressionCharge q s.exprs := by
  cases s <;> simp only [RawStmt.mapExprsM] at h
  all_goals
    repeat' (obtain ⟨_, _, h⟩ := bind_ok h)
    cases h
    repeat' first
      | (have hb := hf _ _ ‹F _ = .ok _›; clear ‹F _ = .ok _›)
      | (have hb := charge_mapM p q F hf _ _ ‹List.mapM F _ = .ok _›;
          clear ‹List.mapM F _ = .ok _›)
      | (have hb := charge_option p q F hf _ _ ‹Option.mapM F _ = .ok _›;
          clear ‹Option.mapM F _ = .ok _›)
      | (have hb := charge_targets p q F hf _ _ ‹List.mapM (fun x : Option RawExpr => x.mapM F) _ = Except.ok _›;
          clear ‹List.mapM (fun x : Option RawExpr => x.mapM F) _ = Except.ok _›)
      | (have hb := charge_loop p q F hf hid _ _ ‹RawLoopSpec.mapM F _ = .ok _›;
          clear ‹RawLoopSpec.mapM F _ = .ok _›)
    try cases ‹Option RawTy›
    all_goals simp only [RawStmt.exprs, expressionCharge, charge_append] at * <;> omega


private theorem heights_le_of_mem (es : List RawExpr) (n : Nat)
    (h : ∀ e ∈ es, ElabCallHeight.height e ≤ n) : ElabCallHeight.heights es ≤ n := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    exact Nat.max_le.mpr ⟨h e List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

/-- Affine expression bounds transfer to the maximum over a statement's own
expressions, including unchanged quantified invariants and typed send behavior. -/
theorem mapExprsM_affine_height (k b : Nat) (hk : 1 ≤ k)
    (F : RawExpr → Except String RawExpr)
    (hf : ∀ a z, F a = .ok z → ElabCallHeight.height z ≤ k * ElabCallHeight.height a + b)
    (s out : RawStmt) (h : s.mapExprsM F = .ok out) :
    ElabCallHeight.heights out.exprs ≤ k * ElabCallHeight.heights s.exprs + b := by
  apply heights_le_of_mem
  intro e he
  exact RawStmt.mapExprsM_own_bound F s out h e he ElabCallHeight.height k b _ hk
    (fun _ hx => ElabCallHeight.mem_height_le hx) hf

/-- Multiplicative expression bounds transfer to statement expression maxima.
The multiplier's lower bound also covers unchanged quantified invariants. -/
theorem mapExprsM_weighted_height (k : Nat) (hk : 1 ≤ k)
    (F : RawExpr → Except String RawExpr)
    (hf : ∀ a b, F a = .ok b → ElabCallHeight.height b ≤ k * ElabCallHeight.height a)
    (s out : RawStmt) (h : s.mapExprsM F = .ok out) :
    ElabCallHeight.heights out.exprs ≤ k * ElabCallHeight.heights s.exprs := by
  simpa only [Nat.add_zero] using mapExprsM_affine_height k 0 hk F
    (fun a b hab => by simpa only [Nat.add_zero] using hf a b hab) s out h

private theorem charge_linear_nodes (a b : Nat) (es : List RawExpr) :
    expressionCharge (fun e => a * e.nodes + b) es =
      a * RawExpr.nodesList es + b * es.length := by
  induction es with
  | nil => simp only [expressionCharge, RawExpr.nodesList, List.length_nil, Nat.mul_zero]
  | cons e es ih =>
    simp only [expressionCharge, RawExpr.nodesList, List.length_cons, ih,
      Nat.mul_add, Nat.mul_succ]
    omega

/-- Byte statement preprocessing bounds the sum of its own expression nodes.
Each mapped slot supplies three reserved nodes; an additional expected-width
conversion consumes at most one such reserve. Blocks are not counted here. -/
theorem bytesStmt_exprs_nodes (C : Contract) (Γ : ECtx) (s out : RawStmt)
    (h : bytesStmt C Γ s = .ok out) :
    RawExpr.nodesList out.exprs ≤ 4 * RawExpr.nodesList s.exprs := by
  unfold bytesStmt at h
  obtain ⟨mid, hm, h⟩ := bind_ok h
  have hb := mapExprsM_charge (fun e => 1 * e.nodes + 3) (fun e => 4 * e.nodes + 0)
    (bytesPure C Γ) (by intro a b hab; simpa using bytesPure_nodes C Γ a b hab)
    (by intro e; dsimp only; simp only [Nat.one_mul, Nat.add_zero]; have := e.nodes_pos; omega) s mid hm
  rw [charge_linear_nodes 1 3, charge_linear_nodes 4 0] at hb
  simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at hb
  split at h
  all_goals
    repeat' (obtain ⟨_, _, h⟩ := bind_ok h)
    cases h
    try have hc := toBytesAt?_nodes C Γ _ _ _ _ ‹toBytesAt? C Γ _ _ _ = .ok _›
    simp only [RawStmt.exprs, RawExpr.nodesList, List.length_cons, List.length_nil,
      Option.toList_some, Nat.add_zero] at hb ⊢
    omega

private theorem heights_charge (es : List RawExpr) :
    ElabCallHeight.heights es ≤ expressionCharge ElabCallHeight.height es := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih => simp only [ElabCallHeight.heights, expressionCharge]; omega

/-- Narrowing a statement's own expressions, including unchanged quantified
invariants, is bounded by the input expression-node sum. -/
theorem narrowStmt_exprs_height (C : Contract) (unc : Bool) (Γ : ECtx)
    (s out : RawStmt) (h : s.mapExprsM (narrowPure C unc Γ) = .ok out) :
    ElabCallHeight.heights out.exprs ≤ 22 * RawExpr.nodesList s.exprs := by
  have hb := mapExprsM_charge ElabCallHeight.height (fun e => 22 * e.nodes + 0)
    (narrowPure C unc Γ)
    (by
      intro a b hab
      exact narrowPure_height_of_wrap C unc Γ
        (ElabCallHeight.narrowWrapNode_height C unc Γ) a b hab)
    (by intro e; change ElabCallHeight.height e ≤ 22 * e.nodes; have := height_nodes e; omega) s out h
  have := heights_charge out.exprs
  rw [charge_linear_nodes 22 0] at hb
  simp only [Nat.zero_mul, Nat.add_zero] at hb
  omega

/-- The actual byte-then-narrow statement suffix has a uniform own-expression
height bound, even when the two passes use different contexts. This does not
bound nested blocks or the preceding named-argument/function-value passes. -/
theorem bytesStmt_narrow_height (C : Contract) (Γb Γn : ECtx) (unc : Bool)
    (s b out : RawStmt) (hb : bytesStmt C Γb s = .ok b)
    (hn : b.mapExprsM (narrowPure C unc Γn) = .ok out) :
    ElabCallHeight.heights out.exprs ≤ 88 * RawExpr.nodesList s.exprs := by
  have := bytesStmt_exprs_nodes C Γb s b hb
  have := narrowStmt_exprs_height C unc Γn b out hn
  omega

/-- Optional byte conversion has the same height reserve for arbitrary
fresh-name choices, including rejected widths and literal alignment. -/
theorem toBytesAt?_height_fresh [FreshNames] (C : Contract) (Γ : ECtx)
    (n : Option Nat) (o e out : RawExpr) (h : toBytesAt? C Γ n o e = .ok out) :
    ElabCallHeight.height out ≤ ElabCallHeight.height e + 10 := by
  cases n with
  | none => cases h; omega
  | some n =>
    change toBytesAt C Γ n o e = .ok out at h
    unfold toBytesAt at h
    cases hl : o.bytesLit? with
    | some bs =>
      simp only [hl] at h
      cases hb : bytesAlign n bs with
      | error err => simp only [hb, bind, Except.bind] at h; cases h
      | ok k =>
        simp only [hb, bind, Except.bind, pure, Except.pure] at h
        cases h
        simp only [ElabCallHeight.height]
        have := ElabCallHeight.height_pos e
        omega
    | none =>
      simp only [hl, pure_bind] at h
      cases ht : bytesOf? C Γ o with
      | none => simp only [ht] at h; cases h; omega
      | some m =>
        simp only [ht] at h
        split at h
        · cases h; omega
        · split at h
          · cases h
            have := call_cost_le (tyName .uint (8 * n))
            have := ElabCallHeight.height_pos e
            simp only [widenBytes, ElabCallHeight.height, ElabCallHeight.heights]
            omega
          · cases h

end Solidity.ElabV3
