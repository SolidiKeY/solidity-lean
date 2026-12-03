import Solidity.Syntax.Elab.NarrowPreprocessingHeight

namespace Solidity.ElabCallHeight

open Semantics

private theorem bindOk {α β : Type} {x : Except String α}
    {f : α → Except String β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error err => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem modulo_height (e : RawExpr) (n : Nat) :
    height (.binop .mod e (.num n)) ≤ height e + 1 := by
  have := height_pos e
  simp only [height]
  omega

private theorem bitNot_height (a : RawExpr) (n : Nat) :
    height (.binop .subW (.num n) a) ≤ height (.unop .bnot a) := by
  have := height_pos a
  simp only [height]
  omega

/-- The non-signed binary arm may check both literals before returning the
original node or adding the modulo required by the narrow width. -/
theorem narrowWrapNode_unsigned_binop_height (C : Contract) (unc : Bool) (Γ : ECtx)
    (op : BinOp) (a b out : RawExpr) (p : PrimTy) (n : Nat)
    (signed : (p == .int) = false)
    (typed : intTyOf C Γ (.binop op a b) = some (p, n))
    (success : narrowWrapNode C unc Γ (.binop op a b) = .ok out) :
    height out ≤ height (.binop op a b) + 1 := by
  by_cases wide : 256 ≤ n
  · simp [narrowWrapNode, typed, signed, wide, pure, Except.pure, bind, Except.bind] at success
    rw [← success]
    omega
  · cases op <;> simp [narrowWrapNode, typed, signed, wide, pure, Except.pure] at success
    all_goals
      repeat' (obtain ⟨_, _, success⟩ := bindOk success)
      cases success
      first | exact modulo_height _ _ | omega

/-- A successful rewrite at a non-signed type adds at most one height level. -/
theorem narrowWrapNode_unsigned_height (C : Contract) (unc : Bool) (Γ : ECtx)
    (e out : RawExpr) (p : PrimTy) (n : Nat)
    (signed : (p == .int) = false)
    (typed : intTyOf C Γ e = some (p, n))
    (success : narrowWrapNode C unc Γ e = .ok out) :
    height out ≤ height e + 1 := by
  cases e
  case binop op a b =>
    exact narrowWrapNode_unsigned_binop_height C unc Γ op a b out p n signed typed success
  case unop op a =>
    cases op <;> by_cases wide : 256 ≤ n <;>
      simp [narrowWrapNode, typed, signed, wide, pure, Except.pure,
        bind, Except.bind] at success
    all_goals
      rw [← success]
      first | have := bitNot_height a (2 ^ n - 1); omega | omega
  all_goals
    simp [narrowWrapNode, typed, signed, pure, Except.pure, bind, Except.bind] at success
    rw [← success]
    omega

/-- The wrapper leaves an expression without an integer type unchanged. -/
theorem narrowWrapNode_noType (C : Contract) (unc : Bool) (Γ : ECtx) (e : RawExpr)
    (typed : intTyOf C Γ e = none) : narrowWrapNode C unc Γ e = .ok e := by
  simp [narrowWrapNode, typed, pure, Except.pure]

private theorem costBound (f : String) : cost f ≤ 9 := by
  unfold cost
  split <;> first | decide | (split <;> decide)

private def wrapWord (a : RawExpr) : RawExpr :=
  match a.litVal? with
  | some v => .num (v % ((2 ^ 256 : Nat) : Int)).toNat
  | none => .call "uint" [a]

private theorem wordHeight (a : RawExpr) : height (wrapWord a) ≤ height a + 1 := by
  have hu : cost "uint" = 1 := rfl
  have ha := height_pos a
  cases h : a.litVal? <;> simp only [wrapWord, h, height, heights, hu, Nat.max_zero] <;> omega

private theorem castBinaryHeight (f : String) (op op' : BinOp) (a b a' b' : RawExpr)
    (ha : height a' ≤ height a + 1) (hb : height b' ≤ height b + 1) :
    height (.call f [.binop op' a' b']) ≤ height (.binop op a b) + 10 := by
  have hc := costBound f
  simp only [height, heights, Nat.max_zero]
  omega

private theorem negCastHeight (f : String) (a : RawExpr) :
    height (.call f [.binop .subW (.num 0) (.call "uint" [a])]) ≤ height (.unop .neg a) + 10 := by
  have hu : cost "uint" = 1 := rfl
  have hc := costBound f
  simp only [height, heights, hu, Nat.max_zero]
  omega

/-- The wrapper either preserves a signed unary node or adds its bounded cast. -/
theorem narrowWrapNode_signed_unop_height (C : Contract) (unc : Bool) (Γ : ECtx)
    (op : UnOp) (a out : RawExpr) (n : Nat)
    (typed : intTyOf C Γ (.unop op a) = some (.int, n))
    (success : narrowWrapNode C unc Γ (.unop op a) = .ok out) :
    height out ≤ height (.unop op a) + 10 := by
  cases op <;> cases unc <;> by_cases wide : 256 ≤ n <;>
    simp [narrowWrapNode, typed, wide, pure, Except.pure, bind, Except.bind] at success
  all_goals
    try (cases hlit : a.isLit <;> simp [hlit] at success)
  all_goals
    rw [← success]
    first
    | exact negCastHeight _ _
    | (have := height_pos a; simp only [height]; omega)

/-- The signed wrapping-power branch fits the bound whether or not its base is a literal. -/
theorem narrowWrapNode_signed_pow_height (C : Contract) (unc : Bool) (Γ : ECtx)
    (a b out : RawExpr) (n : Nat)
    (typed : intTyOf C Γ (.binop .powW a b) = some (.int, n))
    (success : narrowWrapNode C unc Γ (.binop .powW a b) = .ok out) :
    height out ≤ height (.binop .powW a b) + 10 := by
  have bound := castBinaryHeight (tyName .int n) .powW .powW a b (wrapWord a) b
    (wordHeight a) (by omega)
  cases lit : a.litVal? with
  | none =>
    cases unc <;> simp [narrowWrapNode, typed, lit, pure, Except.pure, bind, Except.bind] at success <;>
      rw [← success] <;> simpa [wrapWord, lit] using bound
  | some v =>
    cases unc <;> by_cases fits : (intRange .int n).fst ≤ v ∧ v ≤ (intRange .int n).snd <;>
      simp [narrowWrapNode, typed, lit, fits, pure, Except.pure, bind, Except.bind,
        throw, MonadExceptOf.throw, instMonadExceptOfExcept] at success
    all_goals
      rw [← success]
      simpa [wrapWord, lit] using bound

/-- The narrow signed shift can add a cast around its left operand and result. -/
theorem narrowWrapNode_signed_shift_height (C : Contract) (unc : Bool) (Γ : ECtx)
    (a b out : RawExpr) (n : Nat)
    (typed : intTyOf C Γ (.binop .shl a b) = some (.int, n))
    (success : narrowWrapNode C unc Γ (.binop .shl a b) = .ok out) :
    height out ≤ height (.binop .shl a b) + 10 := by
  have bound := castBinaryHeight (tyName .int n) .shl .shl a b (wrapWord a) b
    (wordHeight a) (by omega)
  cases unc <;> by_cases narrow : n < 256 <;>
    simp [narrowWrapNode, typed, narrow, Nat.le_of_not_gt, Nat.not_le_of_lt,
      pure, Except.pure, bind, Except.bind] at success <;> rw [← success]
  all_goals first | (simpa [wrapWord] using bound) | omega

/-- Signed wrapping arithmetic casts both operands. Negative literal addition
and subtraction use the opposite word operator with the literal magnitude. -/
theorem narrowWrapNode_signed_word_height (C : Contract) (unc : Bool) (Γ : ECtx)
    (op : BinOp) (a b out : RawExpr) (n : Nat)
    (arm : op = .addW ∨ op = .subW ∨ op = .mulW)
    (typed : intTyOf C Γ (.binop op a b) = some (.int, n))
    (success : narrowWrapNode C unc Γ (.binop op a b) = .ok out) :
    height out ≤ height (.binop op a b) + 10 := by
  rcases arm with rfl | rfl | rfl <;> cases unc <;>
    simp [narrowWrapNode, typed, pure, Except.pure] at success
  all_goals
    repeat' (obtain ⟨_, _, success⟩ := bindOk success)
  all_goals
    cases lit : b.litVal? with
    | none =>
      simp only [lit, Except.ok.injEq] at success
      rw [← success]
      apply castBinaryHeight <;> first | exact wordHeight _ |
        (simp [wrapWord, lit, height, heights, Nat.max_zero, show cost "uint" = 1 from rfl]; omega)
    | some v =>
      by_cases neg : v < 0 <;> simp only [lit, neg, if_true, if_false, Except.ok.injEq] at success <;>
        rw [← success] <;> apply castBinaryHeight
      all_goals first | exact wordHeight _ | (simp only [height]; omega)

/-- Other signed binary cases only check literal fit before returning the node. -/
private theorem signedOtherBinary (C : Contract) (unc : Bool) (Γ : ECtx)
    (op : BinOp) (a b out : RawExpr) (n : Nat)
    (add : op ≠ .addW) (sub : op ≠ .subW) (mul : op ≠ .mulW)
    (pow : op ≠ .powW) (shift : op ≠ .shl) (division : unc = true → op ≠ .div)
    (typed : intTyOf C Γ (.binop op a b) = some (.int, n))
    (success : narrowWrapNode C unc Γ (.binop op a b) = .ok out) :
    out = .binop op a b := by
  cases unc <;> cases op <;> try contradiction
  all_goals
    try (have := division rfl; contradiction)
  all_goals
    by_cases wide : 256 ≤ n <;>
      simp [narrowWrapNode, typed, wide, pure, Except.pure] at success
  all_goals
    repeat' (obtain ⟨_, _, success⟩ := bindOk success)
    cases success
    rfl

private theorem signedBinaryHeight (C : Contract) (unc : Bool) (Γ : ECtx)
    (op : BinOp) (a b out : RawExpr) (n : Nat)
    (typed : intTyOf C Γ (.binop op a b) = some (.int, n))
    (success : narrowWrapNode C unc Γ (.binop op a b) = .ok out) :
    height out ≤ height (.binop op a b) + 10 := by
  by_cases word : op = .addW ∨ op = .subW ∨ op = .mulW
  · exact narrowWrapNode_signed_word_height C unc Γ op a b out n word typed success
  by_cases power : op = .powW
  · subst op
    exact narrowWrapNode_signed_pow_height C unc Γ a b out n typed success
  by_cases shift : op = .shl
  · subst op
    exact narrowWrapNode_signed_shift_height C unc Γ a b out n typed success
  by_cases division : unc = true ∧ op = .div
  · rcases division with ⟨rfl, rfl⟩
    have hb := narrowWrapNode_intDiv_height C Γ a b out n typed success
    have hc := costBound (tyName .int n)
    omega
  rw [signedOtherBinary C unc Γ op a b out n
    (fun h => word (.inl h)) (fun h => word (.inr (.inl h)))
    (fun h => word (.inr (.inr h))) power shift (fun h h' => division ⟨h, h'⟩) typed success]
  omega

private theorem signedNodeHeight (C : Contract) (unc : Bool) (Γ : ECtx)
    (e out : RawExpr) (n : Nat) (typed : intTyOf C Γ e = some (.int, n))
    (success : narrowWrapNode C unc Γ e = .ok out) : height out ≤ height e + 10 := by
  cases e
  case binop op a b => exact signedBinaryHeight C unc Γ op a b out n typed success
  case unop op a => exact narrowWrapNode_signed_unop_height C unc Γ op a out n typed success
  all_goals
    cases unc <;> simp [narrowWrapNode, typed, pure, Except.pure, bind, Except.bind] at success <;>
      rw [← success] <;> omega

/-- Successful production wrapping of one node adds at most ten levels. -/
theorem narrowWrapNode_height (C : Contract) (unc : Bool) (Γ : ECtx) (e out : RawExpr)
    (success : narrowWrapNode C unc Γ e = .ok out) : height out ≤ height e + 10 := by
  cases typed : intTyOf C Γ e with
  | none =>
    rw [narrowWrapNode_noType C unc Γ e typed] at success
    cases success
    omega
  | some t =>
    obtain ⟨p, n⟩ := t
    cases p
    case int => exact signedNodeHeight C unc Γ e out n typed success
    all_goals
      have hb := narrowWrapNode_unsigned_height C unc Γ e out _ n (by decide) typed success
      omega

private theorem narrowListHeight (f : RawExpr → Except String RawExpr)
    (args out : List RawExpr) (h : args.mapM f = .ok out)
    (bound : ∀ a ∈ args, ∀ b, f a = .ok b → height b ≤ 11 * height a) :
    heights out ≤ 11 * heights args := by
  induction args generalizing out with
  | nil => cases h; simp only [heights, Nat.mul_zero]; exact Nat.le_refl _
  | cons a args ih =>
    simp only [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bindOk h
    obtain ⟨bs, hs, h⟩ := bindOk h
    have hb' := bound a (List.mem_cons_self ..) b hb
    have hs' := ih bs hs (fun a ha => bound a (List.mem_cons_of_mem _ ha))
    cases h
    simp only [heights]
    omega

/-- A local ten-level bound for wrapping lifts to a uniform height bound
for the actual bottom-up preprocessing traversal. -/
theorem narrowPure_height_of_wrap_fresh [FreshNames] (C : Contract) (unc : Bool) (Γ : ECtx)
    (wrap : ∀ e out, narrowWrapNode C unc Γ e = .ok out → height out ≤ height e + 10)
    (e out : RawExpr) (h : narrowPure C unc Γ e = .ok out) :
    height out ≤ 11 * height e := by
  have ih (a : RawExpr) (smaller : a.nodes < e.nodes) (b : RawExpr)
      (hb : narrowPure C unc Γ a = .ok b) : height b ≤ 11 * height a :=
    narrowPure_height_of_wrap_fresh C unc Γ wrap a b hb
  obtain ⟨num, name, bool, env, tuple, assign, opAssign⟩ := narrowPure_other C unc Γ
  cases e <;> simp only [RawExpr.nodes] at ih
  case num n => rw [num n] at h; cases h; omega
  case name x => rw [name x] at h; cases h; omega
  case bool b => rw [bool b] at h; cases h; omega
  case env k => rw [env k] at h; cases h; omega
  case tuple args => rw [tuple args] at h; cases h; omega
  case assign a b => rw [assign a b] at h; cases h; omega
  case opAssign op a b => rw [opAssign op a b] at h; cases h; omega
  case binop op a b =>
    rw [narrowPure_binop] at h
    obtain ⟨a', ra, h⟩ := bindOk h
    obtain ⟨b', rb, h⟩ := bindOk h
    have ha := ih a (by omega) a' ra
    have hb := ih b (by omega) b' rb
    have hw := wrap _ _ h
    simp only [height] at hw ⊢
    omega
  case unop op a =>
    rw [narrowPure_unop] at h
    obtain ⟨a', ra, h⟩ := bindOk h
    have ha := ih a (by omega) a' ra
    have hw := wrap _ _ h
    simp only [height] at hw ⊢
    omega
  case index a b =>
    have finish (success : (do
        pure (RawExpr.index (← narrowPure C unc Γ a) (← narrowPure C unc Γ b))) = .ok out) :
        height out ≤ 11 * height (.index a b) := by
      obtain ⟨a', ra, success⟩ := bindOk success
      obtain ⟨b', rb, success⟩ := bindOk success
      have ha := ih a (by omega) a' ra
      have hb := ih b (by omega) b' rb
      cases success
      simp only [height]
      omega
    rw [narrowPure_index] at h
    split at h
    · split at h
      · obtain ⟨_, _, h⟩ := bindOk h
        exact finish h
      · exact finish (by simpa only [pure_bind] using h)
    · exact finish (by simpa only [pure_bind] using h)
  case call f args =>
    rw [narrowPure_call] at h
    obtain ⟨bs, hs, h⟩ := bindOk h
    have bounds := narrowListHeight _ args bs hs (fun a ha => ih a (by
      have := RawExpr.nodes_lt_of_mem ha
      omega))
    cases h
    simp only [height]
    omega
  case named f ns args =>
    rw [narrowPure_named] at h
    obtain ⟨bs, hs, h⟩ := bindOk h
    have bounds := narrowListHeight _ args bs hs (fun a ha => ih a (by
      have := RawExpr.nodes_lt_of_mem ha
      omega))
    cases h
    simp only [height]
    omega
  all_goals
    first
    | rw [narrowPure_field] at h
    | rw [narrowPure_incDec] at h
    | rw [narrowPure_newArr] at h
    | rw [narrowPure_ternary] at h
    | rw [narrowPure_modular] at h
    repeat' (obtain ⟨b, rb, h⟩ := bindOk h; have _ := ih _ (by omega) b rb)
    cases h
    simp only [height]
    omega
termination_by e.nodes
decreasing_by assumption

/-- A local ten-level bound for wrapping lifts to a uniform height bound
for the actual bottom-up preprocessing traversal. -/
theorem narrowPure_height_of_wrap (C : Contract) (unc : Bool) (Γ : ECtx)
    (wrap : ∀ e out, narrowWrapNode C unc Γ e = .ok out → height out ≤ height e + 10)
    (e out : RawExpr) (h : narrowPure C unc Γ e = .ok out) :
    height out ≤ 11 * height e := by
  have ih (a : RawExpr) (smaller : a.nodes < e.nodes) (b : RawExpr)
      (hb : narrowPure C unc Γ a = .ok b) : height b ≤ 11 * height a :=
    narrowPure_height_of_wrap C unc Γ wrap a b hb
  obtain ⟨num, name, bool, env, tuple, assign, opAssign⟩ := narrowPure_other C unc Γ
  cases e <;> simp only [RawExpr.nodes] at ih
  case num n => rw [num n] at h; cases h; omega
  case name x => rw [name x] at h; cases h; omega
  case bool b => rw [bool b] at h; cases h; omega
  case env k => rw [env k] at h; cases h; omega
  case tuple args => rw [tuple args] at h; cases h; omega
  case assign a b => rw [assign a b] at h; cases h; omega
  case opAssign op a b => rw [opAssign op a b] at h; cases h; omega
  case binop op a b =>
    rw [narrowPure_binop] at h
    obtain ⟨a', ra, h⟩ := bindOk h
    obtain ⟨b', rb, h⟩ := bindOk h
    have ha := ih a (by omega) a' ra
    have hb := ih b (by omega) b' rb
    have hw := wrap _ _ h
    simp only [height] at hw ⊢
    omega
  case unop op a =>
    rw [narrowPure_unop] at h
    obtain ⟨a', ra, h⟩ := bindOk h
    have ha := ih a (by omega) a' ra
    have hw := wrap _ _ h
    simp only [height] at hw ⊢
    omega
  case index a b =>
    have finish (success : (do
        pure (RawExpr.index (← narrowPure C unc Γ a) (← narrowPure C unc Γ b))) = .ok out) :
        height out ≤ 11 * height (.index a b) := by
      obtain ⟨a', ra, success⟩ := bindOk success
      obtain ⟨b', rb, success⟩ := bindOk success
      have ha := ih a (by omega) a' ra
      have hb := ih b (by omega) b' rb
      cases success
      simp only [height]
      omega
    rw [narrowPure_index] at h
    split at h
    · split at h
      · obtain ⟨_, _, h⟩ := bindOk h
        exact finish h
      · exact finish (by simpa only [pure_bind] using h)
    · exact finish (by simpa only [pure_bind] using h)
  case call f args =>
    rw [narrowPure_call] at h
    obtain ⟨bs, hs, h⟩ := bindOk h
    have bounds := narrowListHeight _ args bs hs (fun a ha => ih a (by
      have := RawExpr.nodes_lt_of_mem ha
      omega))
    cases h
    simp only [height]
    omega
  case named f ns args =>
    rw [narrowPure_named] at h
    obtain ⟨bs, hs, h⟩ := bindOk h
    have bounds := narrowListHeight _ args bs hs (fun a ha => ih a (by
      have := RawExpr.nodes_lt_of_mem ha
      omega))
    cases h
    simp only [height]
    omega
  all_goals
    first
    | rw [narrowPure_field] at h
    | rw [narrowPure_incDec] at h
    | rw [narrowPure_newArr] at h
    | rw [narrowPure_ternary] at h
    | rw [narrowPure_modular] at h
    repeat' (obtain ⟨b, rb, h⟩ := bindOk h; have _ := ih _ (by omega) b rb)
    cases h
    simp only [height]
    omega
termination_by e.nodes
decreasing_by assumption

/-- The actual bottom-up narrow preprocessing has a uniform height bound. -/
theorem narrowPure_height (C : Contract) (unc : Bool) (Γ : ECtx) (e out : RawExpr)
    (success : narrowPure C unc Γ e = .ok out) : height out ≤ 11 * height e :=
  narrowPure_height_of_wrap C unc Γ (narrowWrapNode_height C unc Γ) e out success

end Solidity.ElabCallHeight

/-! Uniform bounds for arbitrary fresh-name spellings. -/
namespace Solidity.ElabNarrowBounds
open ElabCallHeight
variable [FreshNames]
mutual
private theorem traversal (C : Contract) (unc : Bool) (Γ : ECtx) (e : RawExpr) :
    Obs (narrowPure C unc Γ e) (fun out => height out ≤ 11 * height e) := by
  cases e with
  | binop op a b =>
    rw [narrowPure_binop]
    with_reducible apply obs_bind (traversal C unc Γ a)
    intro a' ha
    with_reducible apply obs_bind (traversal C unc Γ b)
    intro b' hb out hout
    have hw := narrowWrapNode_height_le_fresh C unc Γ (.binop op a' b') out hout
    simp only [height, wrapOverhead] at hw ⊢
    omega
  | unop op a =>
    rw [narrowPure_unop]
    with_reducible apply obs_bind (traversal C unc Γ a)
    intro a' ha out hout
    have hw := narrowWrapNode_height_le_fresh C unc Γ (.unop op a') out hout
    simp only [height, wrapOverhead] at hw ⊢
    omega
  | call f args =>
    rw [narrowPure_call]
    with_reducible apply obs_bind (traversal_list C unc Γ args)
    intro args' hs
    with_reducible apply obs_pure
    simp only [height]
    omega
  | named f ns args =>
    rw [narrowPure_named]
    with_reducible apply obs_bind (traversal_list C unc Γ args)
    intro args' hs
    with_reducible apply obs_pure
    simp only [height]
    omega
  | field a f =>
    rw [narrowPure_field]
    with_reducible apply obs_bind (traversal C unc Γ a)
    intro a' ha
    with_reducible apply obs_pure
    simp only [height]
    omega
  | incDec op a =>
    rw [narrowPure_incDec]
    with_reducible apply obs_bind (traversal C unc Γ a)
    intro a' ha
    with_reducible apply obs_pure
    simp only [height]
    omega
  | newArr t a =>
    rw [narrowPure_newArr]
    with_reducible apply obs_bind (traversal C unc Γ a)
    intro a' ha
    with_reducible apply obs_pure
    simp only [height]
    omega
  | ternary c a b =>
    rw [narrowPure_ternary]
    with_reducible apply obs_bind (traversal C unc Γ c)
    intro c' hc
    with_reducible apply obs_bind (traversal C unc Γ a)
    intro a' ha
    with_reducible apply obs_bind (traversal C unc Γ b)
    intro b' hb
    with_reducible apply obs_pure
    simp only [height]
    omega
  | modular op a b k =>
    rw [narrowPure_modular]
    with_reducible apply obs_bind (traversal C unc Γ a)
    intro a' ha
    with_reducible apply obs_bind (traversal C unc Γ b)
    intro b' hb
    with_reducible apply obs_bind (traversal C unc Γ k)
    intro k' hk
    with_reducible apply obs_pure
    simp only [height]
    omega
  | index a b =>
    rw [narrowPure_index]
    have hp : Obs (do pure (.index (← narrowPure C unc Γ a)
        (← narrowPure C unc Γ b)))
        (fun out => height out ≤ 11 * height (.index a b)) := by
      with_reducible apply obs_bind (traversal C unc Γ a)
      intro a' ha
      with_reducible apply obs_bind (traversal C unc Γ b)
      intro b' hb
      with_reducible apply obs_pure
      simp only [height]
      omega
    repeat' first
      | exact hp
      | (with_reducible apply obs_any; intro value)
      | split
  | num n | name n | bool n | env n | tuple n =>
    rw [narrowPure] <;> first
      | (with_reducible apply obs_pure; omega)
      | (intros; contradiction)
  | assign a b | opAssign op a b =>
    rw [narrowPure] <;> first
      | (with_reducible apply obs_pure; omega)
      | (intros; contradiction)
termination_by sizeOf e

private theorem traversal_list (C : Contract) (unc : Bool) (Γ : ECtx) (es : List RawExpr) :
    Obs (es.mapM (narrowPure C unc Γ)) (fun outs => heights outs ≤ 11 * heights es) := by
  cases es with
  | nil =>
    rw [List.mapM_nil]
    with_reducible apply obs_pure
    simp only [heights, Nat.mul_zero, Nat.le_refl]
  | cons a args =>
    rw [List.mapM_cons]
    with_reducible apply obs_bind (traversal C unc Γ a)
    intro a' ha
    with_reducible apply obs_bind (traversal_list C unc Γ args)
    intro args' hs
    with_reducible apply obs_pure
    simp only [heights]
    omega
termination_by sizeOf es
end

/-- The actual bottom-up traversal multiplies weighted height by at most eleven. -/
theorem narrowPure_height_le_fresh (C : Contract) (unc : Bool) (Γ : ECtx)
    (e out : RawExpr) (h : narrowPure C unc Γ e = .ok out) :
    height out ≤ (wrapOverhead + 1) * height e :=
  traversal C unc Γ e out h

/-- Argument traversal bounds the maximum, including empty and duplicated lists. -/
theorem narrowPure_heights_le_fresh (C : Contract) (unc : Bool) (Γ : ECtx)
    (es outs : List RawExpr) (h : es.mapM (narrowPure C unc Γ) = .ok outs) :
    heights outs ≤ (wrapOverhead + 1) * heights es :=
  traversal_list C unc Γ es outs h

end Solidity.ElabNarrowBounds
