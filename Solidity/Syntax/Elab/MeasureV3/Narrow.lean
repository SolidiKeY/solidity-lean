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

namespace FreshBounds

variable [FreshNames]

/-- The actual external receiver has smaller weighted height than its member.
The special spelling `this` becomes the equally high self-address leaf. -/
theorem extMember_height {C : Contract} {Γ : ECtx} {e r : RawExpr} {g : String}
    (h : extMember? C Γ e = some (r, g)) :
    ElabCallHeight.height r < ElabCallHeight.height e := by
  unfold extMember? at h
  split at h
  · split at h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨r', hr, rfl, rfl⟩ := h
      unfold extRecv? at hr
      split at hr
      · cases hr; simp only [ElabCallHeight.height]; omega
      · cases hr; simp only [ElabCallHeight.height]; omega
      · split at hr
        · cases hr; simp only [ElabCallHeight.height]; omega
        · cases hr
    · cases h
  · cases h

/-- Member preprocessing adds at most three levels over the actual recursive
outputs. No bound on unrelated smaller-node expressions is assumed. -/
theorem fnPure_field_limit (C : Contract) (Γ : ECtx) (e out : RawExpr) (m : String)
    (lim : Nat)
    (he : ∀ b, fnPure C Γ e = .ok b → ElabCallHeight.height b ≤ lim)
    (hr : ∀ r g, (extMember? C Γ e = some (r, g) ∨
        extMember? C Γ (.field e m) = some (r, g)) → ∀ b,
      fnPure C Γ r = .ok b → ElabCallHeight.height b ≤ lim)
    (h : fnPure C Γ (.field e m) = .ok out) :
    ElabCallHeight.height out ≤ lim + 3 := by
  rw [fnPure_field] at h
  extract_lets base typed at h
  have hbase (u : PUnit) (hb : base u = .ok out) :
      ElabCallHeight.height out ≤ lim + 3 := by
    dsimp -zeta only [base] at hb
    split at hb
    · rename_i r g hm
      split at hb
      · obtain ⟨b, eb, hb⟩ := bind_ok hb
        have hn := hr r g (Or.inr hm) b eb
        cases hb
        simp only [ElabCallHeight.height]
        omega
      · cases hb
    · obtain ⟨b, eb, hb⟩ := bind_ok hb
      have hn := he b eb
      cases hb
      simp only [ElabCallHeight.height]
      omega
  have htyped (u : Unit) (hb : typed u = .ok out) :
      ElabCallHeight.height out ≤ lim + 3 := by
    dsimp -zeta only [typed] at hb
    split at hb
    · split at hb
      · obtain ⟨b, eb, hb⟩ := bind_ok hb
        have hn := he b eb
        have hp := ElabCallHeight.height_pos b
        split at hb <;> cases hb <;> simp only [ElabCallHeight.height] <;> omega
      · simp only [pure_bind] at hb
        exact hbase PUnit.unit hb
    · simp only [pure_bind] at hb
      exact hbase PUnit.unit hb
  split at h
  · split at h
    · rename_i r g hm
      extract_lets selector at h
      have hselector (u : PUnit) (hb : selector u = .ok out) :
          ElabCallHeight.height out ≤ lim + 3 := by
        dsimp -zeta only [selector] at hb
        split at hb
        · cases hb; simp only [ElabCallHeight.height]; omega
        · cases hb
      split at h
      · obtain ⟨b, eb, h⟩ := bind_ok h
        have hn := hr r g (Or.inl hm) b eb
        cases h
        omega
      · simp only [pure_bind] at h
        exact hselector PUnit.unit h
    · simp only [pure_bind] at h
      exact htyped () h
  · simp only [pure_bind] at h
    exact hbase PUnit.unit h

/-- The member arm consumes a height-based structural induction hypothesis.
It only instantiates that hypothesis at its operand or actual receiver. -/
theorem fnPure_field_height_step (C : Contract) (Γ : ECtx) (e out : RawExpr)
    (m : String) (k : Nat) (hk : 3 ≤ k)
    (ih : ∀ a, a.nodes < (RawExpr.field e m).nodes → ∀ b,
      fnPure C Γ a = .ok b → ElabCallHeight.height b ≤ k * ElabCallHeight.height a)
    (h : fnPure C Γ (.field e m) = .ok out) :
    ElabCallHeight.height out ≤ k * ElabCallHeight.height (.field e m) := by
  have he (b : RawExpr) (hb : fnPure C Γ e = .ok b) :=
    ih e (by simp only [RawExpr.nodes]; omega) b hb
  have hr (r : RawExpr) (g : String)
      (hm : extMember? C Γ e = some (r, g) ∨
        extMember? C Γ (.field e m) = some (r, g)) (b : RawExpr)
      (hb : fnPure C Γ r = .ok b) : ElabCallHeight.height b ≤ k * ElabCallHeight.height e := by
    have hs : r.nodes < (RawExpr.field e m).nodes := by
      rcases hm with hm | hm <;> have hn := extMember?_nodes hm
      all_goals simp only [RawExpr.nodes] at *; omega
    have hh : ElabCallHeight.height r ≤ ElabCallHeight.height e := by
      rcases hm with hm | hm <;> have hh := extMember_height hm
      all_goals simp only [ElabCallHeight.height] at *; omega
    exact Nat.le_trans (ih r hs b hb) (Nat.mul_le_mul_left k hh)
  have := fnPure_field_limit C Γ e out m (k * ElabCallHeight.height e) he hr h
  simp only [ElabCallHeight.height, Nat.mul_add, Nat.mul_one]
  omega


/-- An ABI argument's optional fixed-byte marker adds two levels after
preprocessing the actual successful conversion, not every smaller expression. -/
theorem fnPure_encodeArg_limit (C : Contract) (Γ : ECtx) (T : String)
    (a out : RawExpr) (lim : Nat)
    (ih : ∀ a', encodeCallArg C Γ T a = .ok a' → ∀ b,
      fnPure C Γ a' = .ok b → ElabCallHeight.height b ≤ lim)
    (h : (do
      let a' ← encodeCallArg C Γ T a
      let lowered ← fnPure C Γ a'
      if ((rawFnTyOfExpr? C Γ a').bind fnParts?).any (fun (x : List String × List String × Bool) => x.2.2) then
        return RawExpr.call "bytes24" [lowered]
      return lowered) = .ok out) : ElabCallHeight.height out ≤ lim + 2 := by
  obtain ⟨a', ea, h⟩ := bind_ok h
  obtain ⟨b, eb, h⟩ := bind_ok h
  have hn := ih a' ea b eb
  have hc := bytes24_cost_le
  split at h <;> cases h
  all_goals
    try simp only [ElabCallHeight.height, ElabCallHeight.heights]
    omega


/-- ABI builtins add at most a fixed-byte marker to each lowered argument. -/
theorem fnPure_encodeBuiltin_height (C : Contract) (Γ : ECtx) (f : String)
    (head : RawExpr) (args : List RawExpr) (out : RawExpr) (lim : Nat)
    (hf : ¬(f == "abi.encodeCall") = true)
    (hb : (encodeBuiltin f && (lookupBy f C.funs).isNone) = true)
    (ih : ∀ a, a ∈ head :: args → ∀ b,
      fnPure C Γ a = .ok b → ElabCallHeight.height b ≤ lim)
    (h : fnPure C Γ (.call f (head :: args)) = .ok out) :
    ElabCallHeight.height out ≤ lim + 11 := by
  rw [fnPure_encodeBuiltin C Γ f head args hf hb] at h
  obtain ⟨outs, hs, h⟩ := bind_ok h
  have hm : ElabCallHeight.heights outs ≤ lim + 2 := by
    apply mapM_height_limit _ _ outs (lim + 2) ?_ hs
    intro a ha b hb
    obtain ⟨b', eb, hb⟩ := bind_ok hb
    have hn := ih a ha b' eb
    have hc := bytes24_cost_le
    extract_lets rest fallback at hb
    have hrest (u : PUnit) (hr : rest u = .ok b) : ElabCallHeight.height b ≤ lim + 2 := by
      dsimp only [rest] at hr
      cases hr
      omega
    have hfall (u : PUnit) (hr : fallback u = .ok b) : ElabCallHeight.height b ≤ lim + 2 := by
      dsimp -zeta only [fallback] at hr
      repeat' first
        | exact hrest PUnit.unit hr
        | simp only [pure_bind] at hr
        | split at hr
        | cases hr
    split at hb
    · extract_lets encode at hb
      have hencode (u : PUnit) (hr : encode u = .ok b) : ElabCallHeight.height b ≤ lim + 2 := by
        dsimp -zeta only [encode] at hr
        split at hr
        · cases hr
          simp only [ElabCallHeight.height, ElabCallHeight.heights]
          omega
        · cases hr
      split at hb
      · cases hb
      · simp only [pure_bind] at hb
        exact hencode PUnit.unit hb
    · simp only [pure_bind] at hb
      exact hfall PUnit.unit hb

  cases h
  have hc := call_cost_le f
  simp only [ElabCallHeight.height]
  omega

/-- Pure conversion interfaces used by the generic induction; the public
wrapper supplies them without adding any premise to its bound. -/
structure FnHeightInputs (C : Contract) (Γ : ECtx) : Prop where
  arg : ∀ {T : String} {a out : RawExpr}, encodeCallArg C Γ T a = .ok out →
    ElabCallHeight.height out ≤ ElabCallHeight.height a + 2
  actual : ∀ {t a : RawExpr}, a ∈ (match t with | .tuple xs => xs | a => [a]) →
    ElabCallHeight.height a ≤ ElabCallHeight.height t
theorem encodeCallArg_primitive {C : Contract} {Γ : ECtx} {T : String}
    {a out : RawExpr} (h : encodeCallArg C Γ T a = .ok out) :
    out = a ∨ (out = .call T [a] ∧
      ((bytesTy? T).isSome ∨ (castTy? T).isSome ∨ T = "bool" ∨ T = "address")) := by
  unfold encodeCallArg at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h; first
    | done
    | exact Or.inl rfl
    | exact Or.inr ⟨rfl, by
        by_cases hb : T = "bool" <;> by_cases ha : T = "address" <;> simp_all⟩

theorem fnPure_encodeCall_limit (C : Contract) (Γ : ECtx) (bounds : FnHeightInputs C Γ) (f : String)
    (head : RawExpr) (args : List RawExpr) (out : RawExpr) (lim : Nat)
    (hf : (f == "abi.encodeCall") = true)
    (ih : ∀ a, a.nodes < (RawExpr.call f (head :: args)).nodes →
      ElabCallHeight.height a ≤ ElabCallHeight.heights (head :: args) + 2 → ∀ b,
      fnPure C Γ a = .ok b → ElabCallHeight.height b ≤ lim)
    (h : fnPure C Γ (.call f (head :: args)) = .ok out) :
    ElabCallHeight.height out ≤ lim + 11 := by
  have hfEq : f = "abi.encodeCall" := by simpa only [beq_iff_eq] using hf
  have hc : ElabCallHeight.cost f = 4 := by rw [hfEq]; rfl
  have hp := RawExpr.nodes_pos head
  rw [fnPure_encodeCall C Γ f head args hf] at h
  extract_lets finish at h
  have hfinish (head' : RawExpr) (hh : ElabCallHeight.height head' ≤ lim + 1)
      (h : finish head' = .ok out) : ElabCallHeight.height out ≤ lim + 11 := by
    dsimp -zeta only [finish] at h
    split at h
    · rename_i t houter
      extract_lets actual at h
      split at h
      · rename_i expected he
        extract_lets emit at h
        have hemit (u : PUnit) (h : emit u = .ok out) :
            ElabCallHeight.height out ≤ lim + 11 := by
          dsimp -zeta only [emit] at h
          obtain ⟨outs, hs, h⟩ := bind_ok h
          have hm : ElabCallHeight.heights outs ≤ lim + 2 := by
            apply mapM_height_limit _ _ outs (lim + 2) ?_ hs
            rintro ⟨T, a⟩ ha b hb
            apply fnPure_encodeArg_limit C Γ T a b lim ?_ hb
            intro a' ea b' eb
            have hm := encodeCallActual_nodes (List.of_mem_zip ha).2
            have hah := bounds.actual (List.of_mem_zip ha).2
            have hac := bounds.arg ea
            have hsize : a'.nodes ≤ a.nodes + 1 := by
              rcases encodeCallArg_ok ea with rfl | rfl
              · omega
              · simp only [RawExpr.nodes, RawExpr.nodesList]; omega
            apply ih a' ?_ ?_ b' eb
            · simp only [RawExpr.nodes, RawExpr.nodesList]; omega
            · simp only [ElabCallHeight.heights, Nat.max_zero]; omega
          cases h
          simp only [ElabCallHeight.height, ElabCallHeight.heights]
          omega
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
    apply hfinish (.field b g) ?_ h
    have hs := extMember?_nodes hr
    have hh := extMember_height hr
    have hn := ih r (by simp only [RawExpr.nodes, RawExpr.nodesList]; omega)
      (by simp only [ElabCallHeight.heights]; omega) b eb
    simp only [ElabCallHeight.height]
    omega
  · obtain ⟨b, eb, h⟩ := bind_ok h
    apply hfinish b ?_ h
    have hn := ih head (by simp only [RawExpr.nodes, RawExpr.nodesList]; omega)
      (by simp only [ElabCallHeight.heights]; omega) b eb
    omega
theorem fnPure_encodeCall_height_step (C : Contract) (Γ : ECtx) (bounds : FnHeightInputs C Γ) (f : String)
    (head : RawExpr) (args : List RawExpr) (out : RawExpr) (k : Nat) (hk : 6 ≤ k)
    (hf : (f == "abi.encodeCall") = true)
    (ih : ∀ a, a.nodes < (RawExpr.call f (head :: args)).nodes → ∀ b,
      fnPure C Γ a = .ok b → ElabCallHeight.height b ≤ k * ElabCallHeight.height a)
    (h : fnPure C Γ (.call f (head :: args)) = .ok out) :
    ElabCallHeight.height out ≤ k * ElabCallHeight.height (.call f (head :: args)) := by
  have hb := fnPure_encodeCall_limit C Γ bounds f head args out
    (k * (ElabCallHeight.heights (head :: args) + 2)) hf (by
      intro a hn hh b eb
      exact Nat.le_trans (ih a hn b eb) (Nat.mul_le_mul_left k hh)) h
  have hfEq : f = "abi.encodeCall" := by simpa only [beq_iff_eq] using hf
  have hc : ElabCallHeight.cost f = 4 := by rw [hfEq]; rfl
  simp only [ElabCallHeight.height, hc, Nat.mul_add] at hb ⊢
  omega
theorem fnPure_call_height_step (C : Contract) (Γ : ECtx) (bounds : FnHeightInputs C Γ) (f : String)
    (head : RawExpr) (args : List RawExpr) (out : RawExpr)
    (ih : ∀ a, a.nodes < (RawExpr.call f (head :: args)).nodes → ∀ b,
      fnPure C Γ a = .ok b → ElabCallHeight.height b ≤ 12 * ElabCallHeight.height a)
    (h : fnPure C Γ (.call f (head :: args)) = .ok out) :
    ElabCallHeight.height out ≤ 12 * ElabCallHeight.height (RawExpr.call f (head :: args)) := by
  let lim := 12 * ElabCallHeight.heights (head :: args)
  have hc := call_cost_le f
  have hcp : 0 < ElabCallHeight.cost f := by
    simpa only [ElabCallHeight.height, ElabCallHeight.heights, Nat.zero_add] using
      ElabCallHeight.height_pos (.call f [])
  have hargs (a : RawExpr) (ha : a ∈ head :: args) (b : RawExpr)
      (hb : fnPure C Γ a = .ok b) : ElabCallHeight.height b ≤ lim := by
    have hn := RawExpr.nodes_lt_of_mem ha
    have hh := ElabCallHeight.mem_height_le ha
    have := ih a (by simp only [RawExpr.nodes]; omega) b hb
    dsimp only [lim]; omega
  by_cases hf : (f == "abi.encodeCall") = true
  · exact fnPure_encodeCall_height_step C Γ bounds f head args out 12 (by decide) hf ih h
  by_cases hb : (encodeBuiltin f && (lookupBy f C.funs).isNone) = true
  · have := fnPure_encodeBuiltin_height C Γ f head args out lim hf hb hargs h
    simp only [ElabCallHeight.height]; dsimp only [lim] at *; simp only [ElabCallHeight.heights] at *; omega
  have htail (outs : List RawExpr) (hs : args.mapM (fnPure C Γ) = .ok outs) :=
    mapM_height_limit _ args outs lim (fun a ha => hargs a (List.mem_cons_of_mem _ ha)) hs
  by_cases hv : (f == callValueName) = true
  · rw [fnPure_callValue C Γ f head args hf hb hv] at h
    extract_lets finish at h
    have hfinish (b : RawExpr) (hn : ElabCallHeight.height b ≤ lim + 1)
        (h : finish b = .ok out) :
        ElabCallHeight.height out ≤ 12 * ElabCallHeight.height (RawExpr.call f (head :: args)) := by
      dsimp only [finish] at h
      obtain ⟨outs, hs, h⟩ := bind_ok h
      have hm := htail outs hs
      cases h
      simp only [ElabCallHeight.height, ElabCallHeight.heights]
      dsimp only [lim] at *; simp only [ElabCallHeight.heights] at *; omega
    split at h
    · rename_i r g hr
      obtain ⟨b, eb, h⟩ := bind_ok h
      simp only [pure_bind] at h
      apply hfinish (.field b g) ?_ h
      have hn := extMember?_nodes hr
      have hh := extMember_height hr
      have hb := ih r (by simp only [RawExpr.nodes, RawExpr.nodesList]; omega) b eb
      simp only [ElabCallHeight.height, ElabCallHeight.heights] at *
      dsimp only [lim]
      simp only [ElabCallHeight.heights]
      omega
    · obtain ⟨b, eb, h⟩ := bind_ok h
      have hn := hargs head (List.mem_cons_self ..) b eb
      exact hfinish b (by omega) h
  · rw [fnPure_call_cons C Γ f head args hf hb hv] at h
    obtain ⟨head', eh, h⟩ := bind_ok h
    obtain ⟨outs, hs, h⟩ := bind_ok h
    have hh := hargs head (List.mem_cons_self ..) head' eh
    have hm := htail outs hs
    cases h
    simp only [ElabCallHeight.height, ElabCallHeight.heights]
    dsimp only [lim] at *; simp only [ElabCallHeight.heights] at *; omega
theorem fnPure_weighted_height (C : Contract) (Γ : ECtx) (bounds : FnHeightInputs C Γ) (e out : RawExpr)
    (h : fnPure C Γ e = .ok out) : ElabCallHeight.height out ≤ 12 * ElabCallHeight.height e := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) (b : RawExpr)
      (hb : fnPure C Γ a = .ok b) := fnPure_weighted_height C Γ bounds a b hb
  cases e <;> simp only [RawExpr.nodes] at ih
  case num n => rw [(fnPure_other C Γ).1 n] at h; cases h; simp only [ElabCallHeight.height]; decide
  case name x => rw [(fnPure_other C Γ).2.1 x] at h; cases h; simp only [ElabCallHeight.height]; decide
  case bool b => rw [(fnPure_other C Γ).2.2.1 b] at h; cases h; simp only [ElabCallHeight.height]; decide
  case env k => rw [(fnPure_other C Γ).2.2.2 k] at h; cases h; simp only [ElabCallHeight.height]; decide
  case field a f => exact fnPure_field_height_step C Γ a out f 12 (by decide) ih h
  case call f args =>
    cases args with
    | nil =>
      rw [fnPure_call_nil] at h
      cases h
      have := call_cost_le f
      simp only [ElabCallHeight.height, ElabCallHeight.heights]
      omega
    | cons a args => exact fnPure_call_height_step C Γ bounds f a args out ih h
  case named f ns args | tuple args =>
    first | rw [fnPure_named] at h | rw [fnPure_tuple] at h
    obtain ⟨outs, hs, h⟩ := bind_ok h
    have hm := mapM_height_limit (fnPure C Γ) args outs (12 * ElabCallHeight.heights args) (by
      intro a ha b hb
      have hn := RawExpr.nodes_lt_of_mem ha
      have hi := ih a (by omega) b hb
      have hh := ElabCallHeight.mem_height_le ha
      omega) hs
    cases h
    simp only [ElabCallHeight.height]
    first | (have := call_cost_le f; omega) | omega
  case assign l r | opAssign op l r =>
    first | rw [fnPure_assign] at h | rw [fnPure_opAssign] at h
    obtain ⟨r', er, h⟩ := bind_ok h
    have hr := ih r (by omega) r' er
    cases h
    simp only [ElabCallHeight.height]
    omega
  all_goals
    first
      | rw [fnPure_index] at h
      | rw [fnPure_binop] at h
      | rw [fnPure_unop] at h
      | rw [fnPure_ternary] at h
      | rw [fnPure_incDec] at h
      | rw [fnPure_newArr] at h
      | rw [fnPure_modular] at h
    repeat' (obtain ⟨b, eb, h⟩ := bind_ok h; have hn := ih _ (by omega) b eb)
    cases h
    simp only [ElabCallHeight.height]
    omega
termination_by e.nodes
decreasing_by assumption
end FreshBounds

/-- Wrapping arithmetic, including constant folding, does not increase v2 height. -/
theorem uncheck_height_le (e out : RawExpr) (h : e.uncheck = .ok out) :
    ElabCallHeight.height out ≤ ElabCallHeight.height e := by
  unfold RawExpr.uncheck at h
  suffices exprPotential v2Weights out ≤ exprPotential v2Weights e by
    simpa only [exprPotential_v2Weights] using this
  apply mapM_potential v2Weights _ ?_ e out h
  intro a b hab
  obtain ⟨mid, hm, hab⟩ := bind_ok hab
  have hb := ElabCallHeight.foldConst_height_le a mid hm
  simp only [exprPotential_v2Weights]
  cases mid <;> simp only [] at hab <;> cases hab
  all_goals simpa only [ElabCallHeight.height] using hb

private theorem mapMFuel_name_of_output
    (F : RawExpr → Except String RawExpr)
    (hf : ∀ e g, F e = .ok (.name g) → e = .name g)
    (fuel : Nat) (e : RawExpr) (g : String)
    (h : e.mapMFuel F fuel = .ok (.name g)) : e = .name g := by
  cases fuel with
  | zero => cases h
  | succ fuel =>
    rw [RawExpr.mapMFuel_succ] at h
    obtain ⟨mid, hm, h⟩ := bind_ok h
    cases mid <;> simp only [] at h
    all_goals repeat' (obtain ⟨_, _, h⟩ := bind_ok h)
    all_goals cases h
    exact hf _ _ hm

/-- The unchecked rewrite cannot introduce a direct named-call callee. -/
theorem uncheck_name_of_output (e : RawExpr) (g : String)
    (h : e.uncheck = .ok (.name g)) : e = .name g := by
  unfold RawExpr.uncheck RawExpr.mapM at h
  apply mapMFuel_name_of_output _ ?_ _ e g h
  intro a f ha
  obtain ⟨mid, hm, ha⟩ := bind_ok ha
  cases mid <;> simp only [] at ha <;> cases ha
  rcases ElabHoist.foldConst_same_or_lit _ _ hm with he | hl
  · exact he.symm
  · simp only [RawExpr.isLit, Bool.false_eq_true] at hl

/-- Rewriting only a statement's expressions with unchecked arithmetic preserves
its full height, including the reserve for a direct named call. -/
theorem mapExprsM_uncheck_stmtHeight (s out : RawStmt)
    (h : s.mapExprsM RawExpr.uncheck = .ok out) :
    ElabV2.stmtHeight out ≤ ElabV2.stmtHeight s := by
  have hh := mapExprsM_weighted_height 1 (by decide) RawExpr.uncheck
    (fun a b hab => by simpa only [Nat.one_mul] using uncheck_height_le a b hab) s out h
  simp only [Nat.one_mul] at hh
  have hi := ElabV2.exprs_le_stmtHeight s
  cases s <;> simp only [RawStmt.mapExprsM] at h
  all_goals repeat' (obtain ⟨_, _, h⟩ := bind_ok h)
  all_goals cases h
  all_goals try (simpa only [ElabV2.stmtHeight] using hh)
  all_goals try (simp only [ElabV2.stmtHeight]; omega)
  all_goals try (simp only [RawStmt.exprs, ElabCallHeight.heights] at hh; simp only [ElabV2.stmtHeight, ElabCallHeight.heights]; omega)
  case call.refl =>
    rename_i f args f' hf args' hargs hkeep
    have ha := mapM_height_limit RawExpr.uncheck args args' (ElabCallHeight.heights args)
      (fun a ha b hab => Nat.le_trans (uncheck_height_le a b hab)
        (ElabCallHeight.mem_height_le ha)) hargs
    cases f' <;> try (simp only [ElabV2.stmtHeight, RawStmt.exprs,
      ElabCallHeight.heights] at hh hi ⊢; omega)
    have he := uncheck_name_of_output _ _ hf
    subst f
    simp only [ElabV2.stmtHeight, ElabCallHeight.height]
    omega

namespace UncheckHeightProof
private def Obs {α : Type} (x : Except String α) (Q : α → Prop) : Prop :=
  ∀ a, x = .ok a → Q a
private theorem obs_pure {α : Type} {a : α} {Q : α → Prop} (h : Q a) :
    Obs (pure a) Q := by intro b he; cases he; exact h
private theorem obs_bind {α β : Type} {x : Except String α} {f : α → Except String β}
    {P : α → Prop} {Q : β → Prop} (hx : Obs x P)
    (hf : ∀ a, P a → Obs (f a) Q) : Obs (x >>= f) Q := by
  intro b h
  obtain ⟨a, ha, hb⟩ := bind_ok h
  exact hf a (hx a ha) b hb
private theorem obs_throw {α : Type} {err : String} {Q : α → Prop} :
    Obs (throw err : Except String α) Q := by intro a h; cases h
private theorem obs_throw_bind {α β : Type} {err : String}
    {f : α → Except String β} {Q : β → Prop} :
    Obs ((throw err : Except String α) >>= f) Q := by intro a h; cases h
private theorem expr (e : RawExpr) :
    Obs e.uncheck (fun out => ElabCallHeight.height out ≤ ElabCallHeight.height e) :=
  uncheck_height_le e
private theorem exprs (es : List RawExpr) : Obs (es.mapM RawExpr.uncheck)
    (fun out => ElabCallHeight.heights out ≤ ElabCallHeight.heights es) := by
  intro out h
  exact mapM_height_limit RawExpr.uncheck es out _
    (fun a ha b hab => Nat.le_trans (uncheck_height_le a b hab)
      (ElabCallHeight.mem_height_le ha)) h
private theorem option (e : Option RawExpr) : Obs (e.mapM RawExpr.uncheck)
    (fun out => ElabCallHeight.heights out.toList ≤ ElabCallHeight.heights e.toList) := by
  intro out h
  cases e with
  | none => cases h; exact Nat.le_refl _
  | some e =>
    cases he : e.uncheck with
    | error err => simp only [Option.mapM, he, Functor.map, Except.map] at h; cases h
    | ok b =>
      simp only [Option.mapM, he, Functor.map, Except.map] at h
      cases h
      simpa only [Option.toList_some, ElabCallHeight.heights, Nat.max_zero] using
        uncheck_height_le e b he
private theorem weight_cons (s : RawStmt) (ss : List RawStmt) :
    CalleeKernel.listWeight (s :: ss) = CalleeKernel.stmtWeight s + CalleeKernel.listWeight ss := rfl
private theorem heights_append (as bs : List RawExpr) :
    ElabCallHeight.heights (as ++ bs) =
      max (ElabCallHeight.heights as) (ElabCallHeight.heights bs) := by
  induction as with
  | nil => simp only [List.nil_append, ElabCallHeight.heights, Nat.zero_max]
  | cons a as ih => simp only [List.cons_append, ElabCallHeight.heights, ih, Nat.max_assoc]
private theorem stmt (s : RawStmt) : Obs (s.mapExprsM RawExpr.uncheck)
    (fun out => ElabV2.stmtHeight out ≤ ElabV2.stmtHeight s) :=
  mapExprsM_uncheck_stmtHeight s
private theorem max_mono {a b c d : Nat} (h : a ≤ c) (k : b ≤ d) :
    max a b ≤ max c d := by omega
private theorem height_key (n : Nat) : ∀ ss, CalleeKernel.listWeight ss = n →
    Obs (uncheckStmts ss) (fun out => ElabV2.listHeight out ≤ ElabV2.listHeight ss) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ss hn
    subst n
    cases ss with
    | nil => rw [uncheckStmts.eq_def]; exact obs_pure (Nat.le_refl _)
    | cons s ss =>
      have recCall (b : List RawStmt)
          (hb : CalleeKernel.listWeight b < CalleeKernel.listWeight (s :: ss)) :
          Obs (uncheckStmts b) (fun out => ElabV2.listHeight out ≤ ElabV2.listHeight b) :=
        ih _ hb b rfl
      rw [uncheckStmts.eq_def]
      dsimp only
      split
      all_goals try simp only [pure_bind]
      all_goals repeat (first
        | (with_reducible apply obs_pure
           clear ih recCall
           simp only [ElabV2.listHeight, ElabV2.stmtHeight, RawStmt.exprs,
             ElabCallHeight.heights, ElabCallHeight.height, heights_append, Nat.max_zero] at *
           solve
           | repeat' first | assumption | exact Nat.le_refl _ | apply max_mono
           | have := ElabCallHeight.height_pos ‹RawExpr›; omega)
        | with_reducible exact obs_throw
        | with_reducible exact obs_throw_bind
        | (with_reducible apply obs_bind (recCall _ (by
             simp only [weight_cons, CalleeKernel.stmtWeight];
             first | omega | (have := CalleeKernel.stmtWeight_pos ‹RawStmt›; omega)))
           intro outTail hTail)
        | (with_reducible apply obs_bind (expr _); intro out h)
        | (with_reducible apply obs_bind (exprs _); intro out h)
        | (with_reducible apply obs_bind (option _); intro out h)
        | (with_reducible apply obs_bind (stmt _); intro out h)
        | split)
end UncheckHeightProof

/-- Successful unchecked rewriting does not increase the complete list height. -/
theorem uncheckStmts_height_le (ss out : List RawStmt)
    (h : uncheckStmts ss = .ok out) : ElabV2.listHeight out ≤ ElabV2.listHeight ss :=
  UncheckHeightProof.height_key (CalleeKernel.listWeight ss) ss rfl out h

/-- Every actual transformed child of an unchecked statement is smaller at the
scope selected by unchecked elaboration. No assumption on callback outputs is needed. -/
theorem rank_unchecked_child (C : Contract) (sc : ElabScope)
    (ss out : List RawStmt) (child : RawStmt)
    (h : uncheckStmts ss = .ok out) (hc : child ∈ out) :
    WellFoundedRelation.rel
      (ElabV2.rank C (.stmt child) {sc with unchecked := true, top := false})
      (ElabV2.rank C (.stmt (.unchecked ss)) sc) := by
  have hm := ElabV2.mem_le hc
  have hh := uncheckStmts_height_le ss out h
  have hw := uncheckStmts_weight ss out h
  have hn := uncheckStmts_loopCount ss out h
  apply ElabV2.rank_stmt C sc
  · simpa only [ElabScope.callRank] using ElabV2.callRank_branch C sc
  · simp only [ElabLoopMeasure.stmtCount, ElabV2.stmtHeight, CalleeKernel.stmtWeight]
    omega

end Solidity.ElabV3
