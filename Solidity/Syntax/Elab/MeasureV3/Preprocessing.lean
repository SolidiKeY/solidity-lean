import Solidity.Syntax.Elab.MeasureV2
import Solidity.Syntax.Elab.CallMeasure
import Solidity.Syntax.Elab.CallOutput
import Solidity.Syntax.Elab.MeasureV3.Foundation
import Solidity.Syntax.Elab.MeasureV3.Narrow

/-!
# Weighted elaborator measure

Reexports the weighted expression foundation and the Stmt-free narrowing
bounds, and proves composable weighted-height bounds for function and byte preprocessing
for every `FreshNames` instance; the default-instance theorems are their wrappers.
The concrete rank and its every-call decrease proof remain open.
-/

namespace Solidity.ElabV3

open Semantics

private theorem bind_success {α β : Type} {x : Except String α}
    {f : α → Except String β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error err => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- The actual external receiver has smaller weighted height than its member.
The special spelling `this` becomes the equally high self-address leaf. -/
theorem extMember_height {C : Contract} {Γ : ECtx} {e r : RawExpr} {g : String}
    (h : extMember? C Γ e = some (r, g)) :
    ElabCallHeight.height r < ElabCallHeight.height e := FreshBounds.extMember_height h

/-- Rebuilding an external receiver adds one field level. Only the actual
receiver or unchanged input needs a recursive-output bound. -/
theorem fnPure_receiver_limit (C : Contract) (Γ : ECtx) (e out : RawExpr) (lim : Nat)
    (he : extMember? C Γ e = none → ∀ b,
      fnPure C Γ e = .ok b → ElabCallHeight.height b ≤ lim)
    (hr : ∀ r g, extMember? C Γ e = some (r, g) → ∀ b,
      fnPure C Γ r = .ok b → ElabCallHeight.height b ≤ lim)
    (h : (match extMember? C Γ e with
      | some (r, g) => do pure (RawExpr.field (← fnPure C Γ r) g)
      | none => fnPure C Γ e) = .ok out) :
    ElabCallHeight.height out ≤ lim + 1 := by
  split at h
  · rename_i r g hm
    obtain ⟨b, hb, h⟩ := bind_success h
    have := hr r g hm b hb
    cases h
    simp only [ElabCallHeight.height]
    omega
  · rename_i hm; have := he hm out h; omega

/-- Member preprocessing adds at most three levels over the actual recursive
outputs. No bound on unrelated smaller-node expressions is assumed. -/
theorem fnPure_field_limit (C : Contract) (Γ : ECtx) (e out : RawExpr) (m : String)
    (lim : Nat)
    (he : ∀ b, fnPure C Γ e = .ok b → ElabCallHeight.height b ≤ lim)
    (hr : ∀ r g, (extMember? C Γ e = some (r, g) ∨
        extMember? C Γ (.field e m) = some (r, g)) → ∀ b,
      fnPure C Γ r = .ok b → ElabCallHeight.height b ≤ lim)
    (h : fnPure C Γ (.field e m) = .ok out) :
    ElabCallHeight.height out ≤ lim + 3 := FreshBounds.fnPure_field_limit C Γ e out m lim he hr h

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
      return lowered) = .ok out) : ElabCallHeight.height out ≤ lim + 2 :=
  FreshBounds.fnPure_encodeArg_limit C Γ T a out lim ih h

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

/-- Every inserted ABI argument cast has a recognized primitive conversion name. -/
theorem encodeCallArg_primitive {C : Contract} {Γ : ECtx} {T : String}
    {a out : RawExpr} (h : encodeCallArg C Γ T a = .ok out) :
    out = a ∨ (out = .call T [a] ∧
      ((bytesTy? T).isSome ∨ (castTy? T).isSome ∨ T = "bool" ∨ T = "address")) :=
  FreshBounds.encodeCallArg_primitive h

/-- Distinct first characters rule out a nonempty prefix without traversing it. -/
private theorem startsWith_of_first_ne (s p : String)
    (hp : 0 < p.endPos.byteIdx) (hne : s.get 0 ≠ p.get 0) :
    s.startsWith p = false := by
  simp only [String.startsWith, Substring.hasBeq, Substring.beq, String.substrEq]
  run_tac
    let info ← Lean.getConstInfo ``String.substrEq
    let some body := info.value? | throwError "substring body unavailable"
    let some loop := body.find? (fun e => match e with
      | .const (.str _ "loop") _ => true
      | _ => false) | throwError "substring loop unavailable"
    Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent loop.constName!)))
  simp [Substring.take, String.toSubstring, Substring.bsize]
  intro h _ _
  exact ⟨h.symm ▸ hp, fun he => False.elim (hne he)⟩

private theorem narrowTy_none_of_prefixes (T : String)
    (hu : T.startsWith "uint" = false) (hi : T.startsWith "int" = false) :
    narrowTy? T = none := by
  unfold narrowTy?
  split
  rename_i p ds he
  simp only [hu, hi, Bool.false_eq_true, if_false, Prod.mk.injEq] at he
  rcases he with ⟨rfl, hd⟩
  split <;> rfl

private theorem primitive_reject (T : String)
    (hb : T.startsWith "bytes" = false) (hu : T.startsWith "uint" = false)
    (hi : T.startsWith "int" = false)
    (hn : T ∉ ["uint", "uint256", "int", "int256", "bool", "address"]) :
    ¬ ((bytesTy? T).isSome ∨ (castTy? T).isSome ∨ T = "bool" ∨ T = "address") := by
  have hw := narrowTy_none_of_prefixes T hu hi
  have hbyte : bytesTy? T = none := by rw [bytesTy?, hb]; rfl
  have hcast : castTy? T = none := by
    unfold castTy?
    rw [hw]
    dsimp only
    split <;> first | rfl | (exfalso; apply hn; simp)
  rw [hbyte, hcast]
  simp only [Option.isSome_none, Bool.false_eq_true, false_or]
  intro h
  apply hn
  rcases h with rfl | rfl <;> simp

/-- Primitive conversion names cannot carry the larger builtin-call reserves. -/
theorem primitive_cast_cost (T : String)
    (h : (bytesTy? T).isSome ∨ (castTy? T).isSome ∨ T = "bool" ∨ T = "address") :
    ElabCallHeight.cost T ≤ 2 := by
  unfold ElabCallHeight.cost
  split <;> try decide
  all_goals first
    | (split <;> decide)
    | exact False.elim (primitive_reject _
        (startsWith_of_first_ne _ _ (by decide) (by decide))
        (startsWith_of_first_ne _ _ (by decide) (by decide))
        (startsWith_of_first_ne _ _ (by decide) (by decide)) (by decide) h)

/-- A recognized primitive conversion adds at most two height levels. -/
theorem primitive_cast_height (T : String) (e : RawExpr)
    (h : (bytesTy? T).isSome ∨ (castTy? T).isSome ∨ T = "bool" ∨ T = "address") :
    ElabCallHeight.height (.call T [e]) ≤ ElabCallHeight.height e + 2 := by
  have := primitive_cast_cost T h
  simp only [ElabCallHeight.height, ElabCallHeight.heights, Nat.max_zero]
  omega

/-- Successful implicit ABI conversion adds at most two height levels
for any fresh-name spelling. -/
theorem FreshBounds.encodeCallArg_height [FreshNames] {C : Contract} {Γ : ECtx} {T : String}
    {a out : RawExpr} (h : encodeCallArg C Γ T a = .ok out) :
    ElabCallHeight.height out ≤ ElabCallHeight.height a + 2 := by
  rcases FreshBounds.encodeCallArg_primitive h with rfl | ⟨rfl, hp⟩
  · omega
  · exact primitive_cast_height T a hp

/-- Successful implicit ABI conversion adds at most two height levels. -/
theorem encodeCallArg_height {C : Contract} {Γ : ECtx} {T : String}
    {a out : RawExpr} (h : encodeCallArg C Γ T a = .ok out) :
    ElabCallHeight.height out ≤ ElabCallHeight.height a + 2 := FreshBounds.encodeCallArg_height h

/-- An ABI actual argument is no higher than its source tuple or singleton. -/
theorem encodeCallActual_height {t a : RawExpr}
    (h : a ∈ (match t with | .tuple xs => xs | a => [a])) :
    ElabCallHeight.height a ≤ ElabCallHeight.height t := by
  split at h
  · have := ElabCallHeight.mem_height_le h
    simp only [ElabCallHeight.height]; omega
  · cases List.mem_singleton.1 h; exact Nat.le_refl _

/-- The ABI call consumes only smaller nodes within its actual input-height
allowance, including successful implicit conversions. -/
theorem fnPure_encodeCall_limit (C : Contract) (Γ : ECtx) (f : String)
    (head : RawExpr) (args : List RawExpr) (out : RawExpr) (lim : Nat)
    (hf : (f == "abi.encodeCall") = true)
    (ih : ∀ a, a.nodes < (RawExpr.call f (head :: args)).nodes →
      ElabCallHeight.height a ≤ ElabCallHeight.heights (head :: args) + 2 → ∀ b,
      fnPure C Γ a = .ok b → ElabCallHeight.height b ≤ lim)
    (h : fnPure C Γ (.call f (head :: args)) = .ok out) :
    ElabCallHeight.height out ≤ lim + 11 :=
  FreshBounds.fnPure_encodeCall_limit C Γ ⟨FreshBounds.encodeCallArg_height, encodeCallActual_height⟩
    f head args out lim hf ih h

/-- The actual ABI call branch satisfies height induction, including casts. -/
theorem fnPure_encodeCall_height_step (C : Contract) (Γ : ECtx) (f : String)
    (head : RawExpr) (args : List RawExpr) (out : RawExpr) (k : Nat) (hk : 6 ≤ k)
    (hf : (f == "abi.encodeCall") = true)
    (ih : ∀ a, a.nodes < (RawExpr.call f (head :: args)).nodes → ∀ b,
      fnPure C Γ a = .ok b → ElabCallHeight.height b ≤ k * ElabCallHeight.height a)
    (h : fnPure C Γ (.call f (head :: args)) = .ok out) :
    ElabCallHeight.height out ≤ k * ElabCallHeight.height (.call f (head :: args)) := by
  have hb := fnPure_encodeCall_limit C Γ f head args out
    (k * (ElabCallHeight.heights (head :: args) + 2)) hf (by
      intro a hn hh b eb
      exact Nat.le_trans (ih a hn b eb) (Nat.mul_le_mul_left k hh)) h
  have hfEq : f = "abi.encodeCall" := by simpa only [beq_iff_eq] using hf
  have hc : ElabCallHeight.cost f = 4 := by rw [hfEq]; rfl
  simp only [ElabCallHeight.height, hc, Nat.mul_add] at hb ⊢
  omega

/-- Every nonempty call branch transports the weighted-height induction bound. -/
theorem fnPure_call_height_step (C : Contract) (Γ : ECtx) (f : String)
    (head : RawExpr) (args : List RawExpr) (out : RawExpr)
    (ih : ∀ a, a.nodes < (RawExpr.call f (head :: args)).nodes → ∀ b,
      fnPure C Γ a = .ok b → ElabCallHeight.height b ≤ 12 * ElabCallHeight.height a)
    (h : fnPure C Γ (.call f (head :: args)) = .ok out) :
    ElabCallHeight.height out ≤ 12 * ElabCallHeight.height (RawExpr.call f (head :: args)) :=
  FreshBounds.fnPure_call_height_step C Γ ⟨FreshBounds.encodeCallArg_height, encodeCallActual_height⟩
    f head args out ih h

/-- The same function-preprocessing bound for arbitrary fresh-name choices. -/
theorem fnPure_weighted_height_fresh [FreshNames] (C : Contract) (Γ : ECtx)
    (e out : RawExpr) (h : fnPure C Γ e = .ok out) :
    ElabCallHeight.height out ≤ 12 * ElabCallHeight.height e :=
  FreshBounds.fnPure_weighted_height C Γ
    ⟨FreshBounds.encodeCallArg_height, encodeCallActual_height⟩ e out h

/-- Function preprocessing is bounded by weighted source height, independently
of argument-list width and without contract or context validity premises. -/
theorem fnPure_weighted_height (C : Contract) (Γ : ECtx) (e out : RawExpr)
    (h : fnPure C Γ e = .ok out) : ElabCallHeight.height out ≤ 12 * ElabCallHeight.height e :=
  fnPure_weighted_height_fresh C Γ e out h

/-- Named-argument duplication followed by function preprocessing retains a
height bound independent of the number of selected arguments. -/
theorem orderNamed_fnPure_height (C : Contract) (Γ : ECtx)
    (funs : List (Name × FunDecl)) (e ordered out : RawExpr)
    (ho : e.orderNamed funs = .ok ordered) (hf : fnPure C Γ ordered = .ok out) :
    ElabCallHeight.height out ≤ 12 * ElabCallHeight.height e :=
  Nat.le_trans (fnPure_weighted_height C Γ ordered out hf)
    (Nat.mul_le_mul_left 12 (orderNamed_height funs e ordered ho))

/-- Byte widening adds at most one call reserve and one shift level. -/
theorem widenBytes_height (m n : Nat) (e : RawExpr) :
    ElabCallHeight.height (widenBytes m n e) ≤ ElabCallHeight.height e + 10 := by
  have := call_cost_le (tyName .uint (8 * n))
  have := ElabCallHeight.height_pos e
  simp only [widenBytes, ElabCallHeight.height, ElabCallHeight.heights]
  omega

/-- Successful implicit byte conversion adds at most ten height levels. -/
theorem toBytesAt_height (C : Contract) (Γ : ECtx) (n : Nat) (o e out : RawExpr)
    (h : toBytesAt C Γ n o e = .ok out) : ElabCallHeight.height out ≤ ElabCallHeight.height e + 10 :=
  ElabCallHeight.implicitByteCast_height C Γ (some n) o e out h

/-- Optional byte conversion retains the same height reserve. -/
theorem toBytesAt?_height (C : Contract) (Γ : ECtx) (n : Option Nat) (o e out : RawExpr)
    (h : toBytesAt? C Γ n o e = .ok out) : ElabCallHeight.height out ≤ ElabCallHeight.height e + 10 := by
  cases n with
  | none => cases h; omega
  | some n => exact toBytesAt_height C Γ n o e out h

/-- Byte indexing adds a bounded weighted-height wrapper to its operands. -/
theorem bytesAt_height (n : Nat) (b i out : RawExpr)
    (h : bytesAt n b i = .ok out) : ElabCallHeight.height out ≤ max (ElabCallHeight.height b) (ElabCallHeight.height i) + 15 := by
  have hb := call_cost_le "uint8"
  have hp := ElabCallHeight.height_pos b
  have hip := ElabCallHeight.height_pos i
  have hc : ElabCallHeight.cost bytesIndexName = 6 := rfl
  unfold bytesAt at h
  cases hi : i.litVal? with
  | none =>
    simp only [hi] at h
    cases h
    simp only [ElabCallHeight.height, ElabCallHeight.heights, hc]
    omega
  | some k =>
    simp only [hi] at h
    split at h
    · cases h
      simp only [ElabCallHeight.height, ElabCallHeight.heights]
      omega
    · cases h

/-- The byte binary arm pays for both implicit widenings with one source level. -/
theorem FreshBounds.bytesPure_binop_height_step [FreshNames] (C : Contract) (Γ : ECtx)
    (op : BinOp) (a b out : RawExpr)
    (ha : ∀ a', bytesPure C Γ a = .ok a' → ElabCallHeight.height a' ≤ 16 * ElabCallHeight.height a)
    (hb : ∀ b', bytesPure C Γ b = .ok b' → ElabCallHeight.height b' ≤ 16 * ElabCallHeight.height b)
    (h : bytesPure C Γ (.binop op a b) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.binop op a b) := by
  rw [bytesPure_binop] at h
  cases ea : bytesPure C Γ a with
  | error err => simp only [ea, bind, Except.bind] at h; cases h
  | ok a' =>
    cases eb : bytesPure C Γ b with
    | error err => simp only [ea, eb, bind, Except.bind] at h; cases h
    | ok b' =>
      have hna := ha a' ea
      have hnb := hb b' eb
      simp only [ea, eb, bind, Except.bind] at h
      have hwide (hw : (do
          let a'' ← toBytesAt? C Γ (joinBytes (bytesOf? C Γ a) (bytesOf? C Γ b)) a a'
          let b'' ← toBytesAt? C Γ (joinBytes (bytesOf? C Γ a) (bytesOf? C Γ b)) b b'
          pure (RawExpr.binop op a'' b'')) = .ok out) :
          ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.binop op a b) := by
        cases ca : toBytesAt? C Γ (joinBytes (bytesOf? C Γ a) (bytesOf? C Γ b)) a a' with
        | error err => simp only [ca, bind, Except.bind] at hw; cases hw
        | ok a'' =>
          cases cb : toBytesAt? C Γ (joinBytes (bytesOf? C Γ a) (bytesOf? C Γ b)) b b' with
          | error err => simp only [ca, cb, bind, Except.bind] at hw; cases hw
          | ok b'' =>
            simp only [ca, cb, bind, Except.bind, pure, Except.pure] at hw
            cases hw
            have hca := ElabCallHeight.implicitByteCast_height C Γ _ a a' a'' ca
            have hcb := ElabCallHeight.implicitByteCast_height C Γ _ b b' b'' cb
            simp only [ElabCallHeight.height]
            omega
      cases op <;> simp only [Bool.false_eq_true, if_true, if_false] at h
      all_goals first
        | exact hwide h
        | (cases h; simp only [ElabCallHeight.height]; omega)

/-- The default fresh-name instance of `FreshBounds.bytesPure_binop_height_step`. -/
theorem bytesPure_binop_height_step (C : Contract) (Γ : ECtx) (op : BinOp) (a b out : RawExpr)
    (ha : ∀ a', bytesPure C Γ a = .ok a' → ElabCallHeight.height a' ≤ 16 * ElabCallHeight.height a)
    (hb : ∀ b', bytesPure C Γ b = .ok b' → ElabCallHeight.height b' ≤ 16 * ElabCallHeight.height b)
    (h : bytesPure C Γ (.binop op a b) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.binop op a b) :=
  FreshBounds.bytesPure_binop_height_step C Γ op a b out ha hb h

/-- The byte index arm transports its actual operand height bounds. -/
theorem FreshBounds.bytesPure_index_height_step [FreshNames] (C : Contract) (Γ : ECtx)
    (b i out : RawExpr)
    (hb : ∀ b', bytesPure C Γ b = .ok b' → ElabCallHeight.height b' ≤ 16 * ElabCallHeight.height b)
    (hi : ∀ i', bytesPure C Γ i = .ok i' → ElabCallHeight.height i' ≤ 16 * ElabCallHeight.height i)
    (h : bytesPure C Γ (.index b i) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.index b i) := by
  have hk := call_cost_le "keccak256"
  rw [bytesPure_index] at h
  cases eb : bytesPure C Γ b with
  | error err => simp only [eb, bind, Except.bind] at h; cases h
  | ok b' =>
    cases ei : bytesPure C Γ i with
    | error err => simp only [eb, ei, bind, Except.bind] at h; cases h
    | ok i' =>
      have hnb := hb b' eb
      have hni := hi i' ei
      simp only [eb, ei, bind, Except.bind, pure, Except.pure] at h
      cases ew : bytesOf? C Γ b with
      | some n =>
        simp only [ew] at h
        split at h
        · cases h
        · cases ea : bytesAt n b' i' with
          | error err => simp only [ea] at h; cases h
          | ok a =>
            simp only [ea] at h
            have hn := bytesAt_height n b' i' a ea
            cases h
            simp only [ElabCallHeight.height]
            omega
      | none =>
        simp only [ew] at h
        split at h <;> split at h
        all_goals first
          | (cases h; simp only [ElabCallHeight.height, ElabCallHeight.heights]; omega)
          | skip
        all_goals
          split at h
          · cases h
          · rename_i v he
            have hn := ElabCallHeight.implicitByteCast_height C Γ _ i i' v he
            cases h
            simp only [ElabCallHeight.height]
            omega

/-- The default fresh-name instance of `FreshBounds.bytesPure_index_height_step`. -/
theorem bytesPure_index_height_step (C : Contract) (Γ : ECtx) (b i out : RawExpr)
    (hb : ∀ b', bytesPure C Γ b = .ok b' → ElabCallHeight.height b' ≤ 16 * ElabCallHeight.height b)
    (hi : ∀ i', bytesPure C Γ i = .ok i' → ElabCallHeight.height i' ≤ 16 * ElabCallHeight.height i)
    (h : bytesPure C Γ (.index b i) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.index b i) :=
  FreshBounds.bytesPure_index_height_step C Γ b i out hb hi h

/-- The byte ternary arm transports its actual operand height bounds. -/
theorem FreshBounds.bytesPure_ternary_height_step [FreshNames] (C : Contract) (Γ : ECtx)
    (c a b out : RawExpr)
    (hc : ∀ c', bytesPure C Γ c = .ok c' → ElabCallHeight.height c' ≤ 16 * ElabCallHeight.height c)
    (ha : ∀ a', bytesPure C Γ a = .ok a' → ElabCallHeight.height a' ≤ 16 * ElabCallHeight.height a)
    (hb : ∀ b', bytesPure C Γ b = .ok b' → ElabCallHeight.height b' ≤ 16 * ElabCallHeight.height b)
    (h : bytesPure C Γ (.ternary c a b) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.ternary c a b) := by
  rw [bytesPure_ternary] at h
  obtain ⟨c', ec, h⟩ := bind_success h
  obtain ⟨a', ea, h⟩ := bind_success h
  obtain ⟨a'', eaa, h⟩ := bind_success h
  obtain ⟨b', eb, h⟩ := bind_success h
  obtain ⟨b'', ebb, h⟩ := bind_success h
  have hnc := hc c' ec
  have hna := ha a' ea
  have hnb := hb b' eb
  have hnwa := ElabCallHeight.implicitByteCast_height C Γ _ a a' a'' eaa
  have hnwb := ElabCallHeight.implicitByteCast_height C Γ _ b b' b'' ebb
  cases h
  simp only [ElabCallHeight.height]
  omega

/-- The default fresh-name instance of `FreshBounds.bytesPure_ternary_height_step`. -/
theorem bytesPure_ternary_height_step (C : Contract) (Γ : ECtx) (c a b out : RawExpr)
    (hc : ∀ c', bytesPure C Γ c = .ok c' → ElabCallHeight.height c' ≤ 16 * ElabCallHeight.height c)
    (ha : ∀ a', bytesPure C Γ a = .ok a' → ElabCallHeight.height a' ≤ 16 * ElabCallHeight.height a)
    (hb : ∀ b', bytesPure C Γ b = .ok b' → ElabCallHeight.height b' ≤ 16 * ElabCallHeight.height b)
    (h : bytesPure C Γ (.ternary c a b) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.ternary c a b) :=
  FreshBounds.bytesPure_ternary_height_step C Γ c a b out hc ha hb h

/-- The byte assignment arm transports its actual operand height bounds. -/
theorem FreshBounds.bytesPure_assignment_height_step [FreshNames] (C : Contract) (Γ : ECtx)
    (l r : RawExpr)
    (hl : ∀ l', bytesPure C Γ l = .ok l' → ElabCallHeight.height l' ≤ 16 * ElabCallHeight.height l)
    (hr : ∀ r', bytesPure C Γ r = .ok r' → ElabCallHeight.height r' ≤ 16 * ElabCallHeight.height r) :
    (∀ out, bytesPure C Γ (.assign l r) = .ok out →
      ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.assign l r)) ∧
    (∀ op out, bytesPure C Γ (.opAssign op l r) = .ok out →
      ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.opAssign op l r)) := by
  constructor
  · intro out h
    rw [bytesPure_assign] at h
    obtain ⟨l', el, h⟩ := bind_success h
    obtain ⟨r', er, h⟩ := bind_success h
    obtain ⟨r'', err, h⟩ := bind_success h
    have hnl := hl l' el
    have hnr := hr r' er
    have hnwr := ElabCallHeight.implicitByteCast_height C Γ _ r r' r'' err
    cases h
    simp only [ElabCallHeight.height]
    omega
  · intro op out h
    rw [bytesPure_opAssign] at h
    obtain ⟨l', el, h⟩ := bind_success h
    obtain ⟨r', er, h⟩ := bind_success h
    obtain ⟨r'', err, h⟩ := bind_success h
    have hnl := hl l' el
    have hnr := hr r' er
    have hnwr := ElabCallHeight.implicitByteCast_height C Γ _ r r' r'' err
    cases h
    simp only [ElabCallHeight.height]
    omega

/-- The default fresh-name instance of `FreshBounds.bytesPure_assignment_height_step`. -/
theorem bytesPure_assignment_height_step (C : Contract) (Γ : ECtx) (l r : RawExpr)
    (hl : ∀ l', bytesPure C Γ l = .ok l' → ElabCallHeight.height l' ≤ 16 * ElabCallHeight.height l)
    (hr : ∀ r', bytesPure C Γ r = .ok r' → ElabCallHeight.height r' ≤ 16 * ElabCallHeight.height r) :
    (∀ out, bytesPure C Γ (.assign l r) = .ok out →
      ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.assign l r)) ∧
    (∀ op out, bytesPure C Γ (.opAssign op l r) = .ok out →
      ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.opAssign op l r)) :=
  FreshBounds.bytesPure_assignment_height_step C Γ l r hl hr

/-- The byte unop arm transports its actual operand height bounds. -/
theorem FreshBounds.bytesPure_unop_height_step [FreshNames] (C : Contract) (Γ : ECtx) (op : UnOp)
    (a out : RawExpr)
    (ha : ∀ a', bytesPure C Γ a = .ok a' → ElabCallHeight.height a' ≤ 16 * ElabCallHeight.height a)
    (h : bytesPure C Γ (.unop op a) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.unop op a) := by
  rw [bytesPure_unop] at h
  obtain ⟨a', ea, h⟩ := bind_success h
  have hn := ha a' ea
  split at h
  · split at h <;> cases h <;> simp only [ElabCallHeight.height] <;> omega
  · cases h; simp only [ElabCallHeight.height]; omega

/-- The default fresh-name instance of `FreshBounds.bytesPure_unop_height_step`. -/
theorem bytesPure_unop_height_step (C : Contract) (Γ : ECtx) (op : UnOp) (a out : RawExpr)
    (ha : ∀ a', bytesPure C Γ a = .ok a' → ElabCallHeight.height a' ≤ 16 * ElabCallHeight.height a)
    (h : bytesPure C Γ (.unop op a) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.unop op a) :=
  FreshBounds.bytesPure_unop_height_step C Γ op a out ha h

/-- The byte field arm transports its actual operand height bounds. -/
theorem FreshBounds.bytesPure_field_height_step [FreshNames] (C : Contract) (Γ : ECtx)
    (b out : RawExpr) (f : String)
    (hb : ∀ b', bytesPure C Γ b = .ok b' → ElabCallHeight.height b' ≤ 16 * ElabCallHeight.height b)
    (h : bytesPure C Γ (.field b f) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.field b f) := by
  have hfield (h : (do pure (RawExpr.field (← bytesPure C Γ b) f)) = .ok out) :
      ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.field b f) := by
    obtain ⟨b', eb, h⟩ := bind_success h
    have hn := hb b' eb
    cases h
    simp only [ElabCallHeight.height]
    omega
  by_cases hf : f = "length"
  · subst f
    rw [bytesPure_field_length] at h
    split at h
    · split at h
      · cases h
      · cases h; simp only [ElabCallHeight.height]; omega
    · exact hfield h
  · rw [bytesPure_field C Γ b f hf] at h
    exact hfield h

/-- The default fresh-name instance of `FreshBounds.bytesPure_field_height_step`. -/
theorem bytesPure_field_height_step (C : Contract) (Γ : ECtx) (b out : RawExpr) (f : String)
    (hb : ∀ b', bytesPure C Γ b = .ok b' → ElabCallHeight.height b' ≤ 16 * ElabCallHeight.height b)
    (h : bytesPure C Γ (.field b f) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.field b f) :=
  FreshBounds.bytesPure_field_height_step C Γ b out f hb h

/-- A rewritten tuple retains nine levels for later ABI argument markers. -/
theorem FreshBounds.bytesPure_tuple_height_reserve [FreshNames] (C : Contract) (Γ : ECtx)
    (args : List RawExpr) (out : RawExpr)
    (hb : ∀ a, a ∈ args → ∀ b, bytesPure C Γ a = .ok b →
      ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a)
    (h : bytesPure C Γ (.tuple args) = .ok out) :
    ElabCallHeight.height out + 9 ≤ 16 * ElabCallHeight.height (.tuple args) := by
  rw [bytesPure_tuple] at h
  obtain ⟨bs, hs, h⟩ := bind_success h
  have hm := mapM_height_limit (bytesPure C Γ) args bs (16 * ElabCallHeight.heights args) (by
    intro a ha b eb
    exact Nat.le_trans (hb a ha b eb)
      (Nat.mul_le_mul_left 16 (ElabCallHeight.mem_height_le ha))) hs
  cases h
  simp only [ElabCallHeight.height]
  omega

/-- The default fresh-name instance of `FreshBounds.bytesPure_tuple_height_reserve`. -/
theorem bytesPure_tuple_height_reserve (C : Contract) (Γ : ECtx)
    (args : List RawExpr) (out : RawExpr)
    (hb : ∀ a, a ∈ args → ∀ b, bytesPure C Γ a = .ok b →
      ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a)
    (h : bytesPure C Γ (.tuple args) = .ok out) :
    ElabCallHeight.height out + 9 ≤ 16 * ElabCallHeight.height (.tuple args) :=
  FreshBounds.bytesPure_tuple_height_reserve C Γ args out hb h

/-- Zipped postprocessing increases the output-list maximum by its wrapper bound. -/
theorem zip_map_height_bound {α : Type} (F : α → RawExpr → RawExpr) (extra : Nat)
    (hb : ∀ a b, ElabCallHeight.height (F a b) ≤ ElabCallHeight.height b + extra)
    (xs : List α) (args : List RawExpr) :
    ElabCallHeight.heights ((xs.zip args).map fun p => F p.1 p.2) ≤
      ElabCallHeight.heights args + extra := by
  induction xs generalizing args with
  | nil => simp only [List.zip_nil_left, List.map_nil, ElabCallHeight.heights]; omega
  | cons a xs ih =>
    cases args with
    | nil => simp only [List.zip_nil_right, List.map_nil, ElabCallHeight.heights]; omega
    | cons b args =>
      have := hb a b
      have := ih args
      simp only [List.zip_cons_cons, List.map_cons, ElabCallHeight.heights]
      omega

/-- Nested ABI tuple markers add one uniform reserve along each output path. -/
theorem bytes_marked_args_height (mark : RawExpr → RawExpr → RawExpr)
    (hm : ∀ a b, ElabCallHeight.height (mark a b) ≤ ElabCallHeight.height b + 9)
    (args outs : List RawExpr) :
    ElabCallHeight.heights ((args.zip outs).map fun p => match p.1, p.2 with
      | .tuple os, .tuple vs => .tuple ((os.zip vs).map fun p => mark p.1 p.2)
      | _, _ => mark p.1 p.2) ≤ ElabCallHeight.heights outs + 9 := by
  apply zip_map_height_bound (fun o a => match o, a with
    | .tuple os, .tuple vs => .tuple ((os.zip vs).map fun p => mark p.1 p.2)
    | _, _ => mark o a) 9 ?_ args outs
  intro a b
  dsimp only
  split
  · rename_i os vs
    have := zip_map_height_bound mark 9 hm os vs
    simp only [ElabCallHeight.height]
    omega
  · exact hm a b

/-- Function-parameter byte conversions fit a sixteenfold source-call bound. -/
theorem FreshBounds.bytesPure_call_args_height [FreshNames] {α : Type} (C : Contract) (Γ : ECtx)
    (f : String) (params : List α) (width : α → Option Nat)
    (args outs converted : List RawExpr)
    (hb : ∀ a, a ∈ args → ∀ b, bytesPure C Γ a = .ok b →
      ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a)
    (hs : args.mapM (bytesPure C Γ) = .ok outs)
    (hc : ((params.zip args).zip outs).mapM (fun p =>
      toBytesAt? C Γ (width p.1.1) p.1.2 p.2) = .ok converted) :
    ElabCallHeight.height (.call f converted) ≤ 16 * ElabCallHeight.height (.call f args) := by
  have hn := mapM_height_limit _ args outs (16 * ElabCallHeight.heights args) (by
    intro a ha b eb
    exact Nat.le_trans (hb a ha b eb) (Nat.mul_le_mul_left 16 (ElabCallHeight.mem_height_le ha))) hs
  have hw := mapM_height_limit _ _ converted (ElabCallHeight.heights outs + 10) (by
    intro p hp b eb
    have := ElabCallHeight.implicitByteCast_height C Γ (width p.1.1) p.1.2 p.2 b eb
    have := ElabCallHeight.mem_height_le (List.of_mem_zip hp).2
    omega) hc
  have hp := ElabCallHeight.height_pos (.call f [])
  simp only [ElabCallHeight.height, ElabCallHeight.heights, Nat.add_zero] at hp ⊢
  omega

/-- The default fresh-name instance of `FreshBounds.bytesPure_call_args_height`. -/
theorem bytesPure_call_args_height {α : Type} (C : Contract) (Γ : ECtx)
    (f : String) (params : List α) (width : α → Option Nat)
    (args outs converted : List RawExpr)
    (hb : ∀ a, a ∈ args → ∀ b, bytesPure C Γ a = .ok b →
      ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a)
    (hs : args.mapM (bytesPure C Γ) = .ok outs)
    (hc : ((params.zip args).zip outs).mapM (fun p =>
      toBytesAt? C Γ (width p.1.1) p.1.2 p.2) = .ok converted) :
    ElabCallHeight.height (.call f converted) ≤ 16 * ElabCallHeight.height (.call f args) :=
  FreshBounds.bytesPure_call_args_height C Γ f params width args outs converted hb hs hc

/-- Rebuilt byte-prefix wrappers fit the original call's height reserve. -/
theorem prefix_rebuild_height (f : String) (args : List RawExpr) (a b : RawExpr)
    (ha : ElabCallHeight.height a ≤ ElabCallHeight.heights args)
    (hb : ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a) :
    ElabCallHeight.height (.call f [.call "bytes" [b]]) ≤
      16 * ElabCallHeight.height (.call f args) := by
  have hc := call_cost_le "bytes"
  have hp := ElabCallHeight.height_pos (.call f [])
  simp only [ElabCallHeight.height, ElabCallHeight.heights, Nat.max_zero, Nat.add_zero] at hp ⊢
  omega

/-- A validated byte-prefix call rewrites only its witness's backing expression. -/
theorem FreshBounds.bytesPure_prefix_height_step [FreshNames] (C : Contract) (Γ : ECtx) (f : String)
    (args : List RawExpr) (out : RawExpr)
    (ih : ∀ a, a.nodes < (RawExpr.call f args).nodes → ∀ b,
      bytesPure C Γ a = .ok b → ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a)
    (h : (do
      let [witness] := args | throw "a fixed byte prefix takes one bytes argument"
      unless dynamicBytesExpr C Γ witness do
        throw "a fixed byte prefix takes bytes, not another reference type"
      let backing ← match witness with
        | .call "bytes" [value] => bytesPure C Γ value
        | value => bytesPure C Γ value
      pure (RawExpr.call f [.call "bytes" [backing]])) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.call f args) := by
  split at h
  · extract_lets rebuild go at h
    split at h
    · simp only [pure_bind] at h
      dsimp only [go] at h
      split at h <;> obtain ⟨b, eb, hb⟩ := bind_success h
      all_goals
        cases hb
        apply prefix_rebuild_height f _ _ b ?_ (ih _ ?_ b eb) <;>
          simp only [RawExpr.nodes, RawExpr.nodesList, ElabCallHeight.height, ElabCallHeight.heights] <;> omega
    · cases h
  · cases h

/-- The default fresh-name instance of `FreshBounds.bytesPure_prefix_height_step`. -/
theorem bytesPure_prefix_height_step (C : Contract) (Γ : ECtx) (f : String)
    (args : List RawExpr) (out : RawExpr)
    (ih : ∀ a, a.nodes < (RawExpr.call f args).nodes → ∀ b,
      bytesPure C Γ a = .ok b → ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a)
    (h : (do
      let [witness] := args | throw "a fixed byte prefix takes one bytes argument"
      unless dynamicBytesExpr C Γ witness do
        throw "a fixed byte prefix takes bytes, not another reference type"
      let backing ← match witness with
        | .call "bytes" [value] => bytesPure C Γ value
        | value => bytesPure C Γ value
      pure (RawExpr.call f [.call "bytes" [backing]])) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.call f args) :=
  FreshBounds.bytesPure_prefix_height_step C Γ f args out ih h

/-- Every non-array byte call transports the weighted-height induction bound. -/
theorem FreshBounds.bytesPure_call_nonarray_height_step [FreshNames] (C : Contract) (Γ : ECtx)
    (f : String)
    (args : List RawExpr) (out : RawExpr) (hf : f ≠ "#array")
    (ih : ∀ a, a.nodes < (RawExpr.call f args).nodes → ∀ b,
      bytesPure C Γ a = .ok b → ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a)
    (h : bytesPure C Γ (.call f args) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.call f args) := by
  have hcp : 0 < ElabCallHeight.cost f := by
    simpa only [ElabCallHeight.height, ElabCallHeight.heights, Nat.add_zero] using
      ElabCallHeight.height_pos (.call f [])
  have hbc : ElabCallHeight.cost "bytes" ≤ 2 := by
    change (if "bytes".startsWith "#bytesPrefix" then 2 else 1) ≤ 2
    split <;> decide
  have hargs (a : RawExpr) (ha : a ∈ args) := ih a (by
    have := RawExpr.nodes_lt_of_mem ha
    simp only [RawExpr.nodes]
    omega)
  rw [bytesPure_call C Γ f args hf] at h
  extract_lets mark body erc isBytes bytes strings rebuild prefixStep at h
  have hbody (u : PUnit) (hh : body u = .ok out) :
      ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.call f args) := by
    dsimp -zeta only [body] at hh
    obtain ⟨outs, hs, htail⟩ := bind_success hh
    have hn := mapM_height_limit (bytesPure C Γ) args outs (16 * ElabCallHeight.heights args) (by
      intro a ha b eb
      exact Nat.le_trans (hargs a ha b eb)
        (Nat.mul_le_mul_left 16 (ElabCallHeight.mem_height_le ha))) hs
    extract_lets user abi dyn at htail
    have hplain : ElabCallHeight.height (.call f outs) ≤ 16 * ElabCallHeight.height (.call f args) := by
      simp only [ElabCallHeight.height]
      omega
    have huser (u : PUnit) (hu : user u = .ok out) :
        ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.call f args) := by
      dsimp -zeta only [user] at hu
      split at hu
      · rename_i d hd
        extract_lets convert at hu
        split at hu
        · cases hu; exact hplain
        · simp only [pure_bind] at hu
          dsimp only [convert] at hu
          obtain ⟨converted, hc, hu⟩ := bind_success hu
          have hw := FreshBounds.bytesPure_call_args_height C Γ f d.params
            (fun p => lookupBy (p.1 ++ "#bytes") d.widths) args outs converted hargs hs hc
          cases hu
          exact hw
      · cases hu; exact hplain
    have habi (u : PUnit) (hb : abi u = .ok out) :
        ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.call f args) := by
      dsimp -zeta only [abi] at hb
      split at hb
      · have hm (a b : RawExpr) : ElabCallHeight.height (mark a b) ≤ ElabCallHeight.height b + 9 := by
          dsimp only [mark]
          split
          · rename_i n he
            have := call_cost_le (abiBytesMark n)
            simp only [ElabCallHeight.height, ElabCallHeight.heights]; omega
          · omega
        have hw := bytes_marked_args_height mark hm args outs
        cases hb
        simp only [ElabCallHeight.height]
        calc
          _ ≤ ElabCallHeight.cost f + (ElabCallHeight.heights outs + 9) :=
            Nat.add_le_add_left hw _
          _ ≤ _ := by omega
      · simp only [pure_bind] at hb
        exact huser PUnit.unit hb
    have hdyn (u : PUnit) (hd : dyn u = .ok out) :
        ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.call f args) := by
      dsimp -zeta only [dyn] at hd
      split at hd
      · split at hd
        · cases hd
          simp only [ElabCallHeight.heights, Nat.max_zero] at hn
          simp only [ElabCallHeight.height]
          omega
        · cases hd
      · simp only [pure_bind] at hd
        exact habi PUnit.unit hd
    split at htail
    · rename_i n hnbytes
      have hty := call_cost_le (tyName .uint (8 * n))
      have hprefixCost := call_cost_le ("#bytesPrefix" ++ toString n)
      split at htail
      · rename_i o a heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        extract_lets cast dynamic at htail
        have hcast (u : PUnit) (hc : cast u = .ok out) :
            ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.call f [o]) := by
          have hw (m n : Nat) := widenBytes_height m n a
          dsimp only [cast] at hc
          repeat' first
            | (cases hc; simp only [ElabCallHeight.height, ElabCallHeight.heights, Nat.max_zero] at hn ⊢; omega)
            | (cases hc; apply Nat.le_trans (widenBytes_height _ _ _) ?_
               simp only [ElabCallHeight.height, ElabCallHeight.heights, Nat.max_zero] at hn ⊢; omega)
            | split at hc
        have hdynamic (u : PUnit) (hd : dynamic u = .ok out) :
            ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.call f [o]) := by
          dsimp -zeta only [dynamic] at hd
          split at hd
          · cases hd
            simp only [ElabCallHeight.heights, Nat.max_zero] at hn
            simp only [ElabCallHeight.height, ElabCallHeight.heights]
            omega
          · simp only [pure_bind] at hd
            exact hcast PUnit.unit hd
        split at htail
        · obtain ⟨k, _, hk⟩ := bind_success htail
          cases hk
          simp only [ElabCallHeight.height, ElabCallHeight.heights]
          omega
        · simp only [pure_bind] at htail
          exact hdynamic PUnit.unit htail
      · cases htail
    · simp only [pure_bind] at htail
      exact hdyn PUnit.unit htail
  have herc (u : PUnit) (he : erc u = .ok out) :
      ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.call f args) := by
    dsimp -zeta only [erc] at he
    repeat' first
      | exact hbody PUnit.unit he
      | simp only [pure_bind] at he
      | split at he
      | cases he
  have hbytes (u : PUnit) (he : bytes u = .ok out) :
      ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.call f args) := by
    dsimp -zeta only [bytes] at he
    repeat' first
      | exact herc PUnit.unit he
      | simp only [pure_bind] at he
      | split at he
      | cases he
  have hstrings (u : PUnit) (he : strings u = .ok out) :
      ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.call f args) := by
    dsimp -zeta only [strings] at he
    repeat' first
      | exact hbytes PUnit.unit he
      | simp only [pure_bind] at he
      | split at he
      | cases he
  split at h
  · split at h
    · split at h
      · simp only [pure_bind] at h
        exact FreshBounds.bytesPure_prefix_height_step C Γ f args out ih h
      · cases h
    · cases h
  · simp only [pure_bind] at h
    exact hstrings PUnit.unit h

/-- The default fresh-name instance of `FreshBounds.bytesPure_call_nonarray_height_step`. -/
theorem bytesPure_call_nonarray_height_step (C : Contract) (Γ : ECtx) (f : String)
    (args : List RawExpr) (out : RawExpr) (hf : f ≠ "#array")
    (ih : ∀ a, a.nodes < (RawExpr.call f args).nodes → ∀ b,
      bytesPure C Γ a = .ok b → ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a)
    (h : bytesPure C Γ (.call f args) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.call f args) :=
  FreshBounds.bytesPure_call_nonarray_height_step C Γ f args out hf ih h

/-- Successful byte preprocessing multiplies weighted height by at most sixteen
for any fresh-name spelling, including calls of arbitrary arity. -/
theorem bytesPure_weighted_height_fresh [FreshNames] (C : Contract) (Γ : ECtx) (e out : RawExpr)
    (h : bytesPure C Γ e = .ok out) : ElabCallHeight.height out ≤ 16 * ElabCallHeight.height e := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) (b : RawExpr)
      (hb : bytesPure C Γ a = .ok b) := bytesPure_weighted_height_fresh C Γ a b hb
  cases e <;> simp only [RawExpr.nodes] at ih
  case num n => rw [(bytesPure_other C Γ).1 n] at h; cases h; simp only [ElabCallHeight.height]; decide
  case name x => rw [(bytesPure_other C Γ).2.1 x] at h; cases h; simp only [ElabCallHeight.height]; decide
  case bool b => rw [(bytesPure_other C Γ).2.2.1 b] at h; cases h; simp only [ElabCallHeight.height]; decide
  case env k => rw [(bytesPure_other C Γ).2.2.2 k] at h; cases h; simp only [ElabCallHeight.height]; decide
  case call f args =>
    by_cases hf : f = "#array"
    · subst f; rw [bytesPure_call_array] at h; cases h; omega
    · exact FreshBounds.bytesPure_call_nonarray_height_step C Γ f args out hf ih h
  case field a f => exact FreshBounds.bytesPure_field_height_step C Γ a out f (ih a (by omega)) h
  case index a b => exact FreshBounds.bytesPure_index_height_step C Γ a b out (ih a (by omega)) (ih b (by omega)) h
  case binop op a b => exact FreshBounds.bytesPure_binop_height_step C Γ op a b out (ih a (by omega)) (ih b (by omega)) h
  case unop op a => exact FreshBounds.bytesPure_unop_height_step C Γ op a out (ih a (by omega)) h
  case ternary c a b =>
    exact FreshBounds.bytesPure_ternary_height_step C Γ c a b out
      (ih c (by omega)) (ih a (by omega)) (ih b (by omega)) h
  case assign l r =>
    exact (FreshBounds.bytesPure_assignment_height_step C Γ l r (ih l (by omega)) (ih r (by omega))).1 out h
  case opAssign op l r =>
    exact (FreshBounds.bytesPure_assignment_height_step C Γ l r (ih l (by omega)) (ih r (by omega))).2 op out h
  case tuple args =>
    have ht := FreshBounds.bytesPure_tuple_height_reserve C Γ args out (fun a ha => ih a (by
      have := RawExpr.nodes_lt_of_mem ha; omega)) h
    omega
  case named f ns args =>
    rw [bytesPure_named] at h
    obtain ⟨bs, hs, h⟩ := bind_success h
    have hn := mapM_height_limit (bytesPure C Γ) args bs (16 * ElabCallHeight.heights args) (by
      intro a ha b eb
      have hi := ih a (by have := RawExpr.nodes_lt_of_mem ha; omega) b eb
      have hh := ElabCallHeight.mem_height_le ha
      omega) hs
    cases h
    simp only [ElabCallHeight.height]
    omega
  all_goals
    first | rw [bytesPure_incDec] at h | rw [bytesPure_newArr] at h | rw [bytesPure_modular] at h
    repeat' (obtain ⟨b, eb, h⟩ := bind_success h; have hn := ih _ (by omega) b eb)
    cases h
    simp only [ElabCallHeight.height]
    omega
termination_by e.nodes
decreasing_by assumption

/-- The complete byte pass has a height bound independent of argument-list width. -/
theorem bytesPure_weighted_height (C : Contract) (Γ : ECtx) (e out : RawExpr)
    (h : bytesPure C Γ e = .ok out) : ElabCallHeight.height out ≤ 16 * ElabCallHeight.height e :=
  bytesPure_weighted_height_fresh C Γ e out h

/-- The three expression passes compose without any intermediate node-size premise.
This does not cover intervening statement rewrites or their recursive edges. -/
theorem fnPure_bytes_narrow_height (C : Contract) (unc : Bool) (Γ : ECtx)
    (e fnOut byteOut out : RawExpr) (hf : fnPure C Γ e = .ok fnOut)
    (hb : bytesPure C Γ fnOut = .ok byteOut) (hn : narrowPure C unc Γ byteOut = .ok out) :
    ElabCallHeight.height out ≤ 2112 * ElabCallHeight.height e := by
  have := fnPure_weighted_height C Γ e fnOut hf
  have := bytesPure_weighted_height C Γ fnOut byteOut hb
  have := ElabCallHeight.narrowPure_height C unc Γ byteOut out hn
  omega

/-- Byte statement preprocessing bounds the maximum of its own expressions
for any fresh-name spelling, given the recursive byte-expression bound.
An expected-width conversion on a declaration, assignment or push adds at most
ten height units; nested statements are not counted by `exprs`. -/
theorem bytesStmt_weighted_height_of_byteHeight [FreshNames] (C : Contract) (Γ : ECtx)
    (byteHeight : ∀ a b, bytesPure C Γ a = .ok b →
      ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a)
    (s out : RawStmt) (h : bytesStmt C Γ s = .ok out) :
    ElabCallHeight.heights out.exprs ≤ 16 * ElabCallHeight.heights s.exprs + 10 := by
  unfold bytesStmt at h
  obtain ⟨mid, hm, h⟩ := bind_success h
  have hb := mapExprsM_weighted_height 16 (by decide) (bytesPure C Γ)
    byteHeight s mid hm
  split at h
  case h_5 => cases h; omega
  all_goals
    obtain ⟨converted, hc, h⟩ := bind_success h
    cases h
    have hcast := toBytesAt?_height_fresh C Γ _ _ _ converted hc
    simp only [RawStmt.exprs, ElabCallHeight.heights, Option.toList_some] at hb ⊢
    omega

/-- Byte statement preprocessing bounds the maximum of its own expressions.
An expected-width conversion on a declaration, assignment or push adds at most
ten height units; nested statements are not counted by `exprs`. -/
theorem bytesStmt_weighted_height (C : Contract) (Γ : ECtx) (s out : RawStmt)
    (h : bytesStmt C Γ s = .ok out) :
    ElabCallHeight.heights out.exprs ≤ 16 * ElabCallHeight.heights s.exprs + 10 :=
  bytesStmt_weighted_height_of_byteHeight C Γ (bytesPure_weighted_height C Γ) s out h

/-- The byte/narrow suffix bounds the own-expression maximum for any fresh-name
spelling, given the recursive byte-expression bound. -/
theorem bytesStmt_narrow_weighted_height_of_byteHeight [FreshNames]
    (C : Contract) (Γb Γn : ECtx) (unc : Bool)
    (byteHeight : ∀ a b, bytesPure C Γb a = .ok b →
      ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a)
    (s b out : RawStmt) (hb : bytesStmt C Γb s = .ok b)
    (hn : b.mapExprsM (narrowPure C unc Γn) = .ok out) :
    ElabCallHeight.heights out.exprs ≤ 176 * ElabCallHeight.heights s.exprs + 110 := by
  have := bytesStmt_weighted_height_of_byteHeight C Γb byteHeight s b hb
  have := mapExprsM_weighted_height 11 (by decide) (narrowPure C unc Γn)
    (ElabNarrowBounds.narrowPure_height_le_fresh C unc Γn) b out hn
  omega

/-- The actual byte/narrow suffix transports own-expression maximum height.
Contexts may differ; statement-generated output and nested blocks remain separate. -/
theorem bytesStmt_narrow_weighted_height (C : Contract) (Γb Γn : ECtx) (unc : Bool)
    (s b out : RawStmt) (hb : bytesStmt C Γb s = .ok b)
    (hn : b.mapExprsM (narrowPure C unc Γn) = .ok out) :
    ElabCallHeight.heights out.exprs ≤ 176 * ElabCallHeight.heights s.exprs + 110 := by
  have := bytesStmt_weighted_height C Γb s b hb
  have := mapExprsM_weighted_height 11 (by decide) (narrowPure C unc Γn)
    (ElabCallHeight.narrowPure_height C unc Γn) b out hn
  omega

/-- The explicit three-pass sequence bounds the own-expression maximum for any
fresh-name spelling. -/
theorem fnStmt_bytes_narrow_weighted_height_fresh [FreshNames]
    (C : Contract) (Γf Γb Γn : ECtx) (unc : Bool) (s f b out : RawStmt)
    (hf : s.mapExprsM (fnPure C Γf) = .ok f)
    (hb : bytesStmt C Γb f = .ok b)
    (hn : b.mapExprsM (narrowPure C unc Γn) = .ok out) :
    ElabCallHeight.heights out.exprs ≤ 2112 * ElabCallHeight.heights s.exprs + 110 := by
  have := mapExprsM_weighted_height 12 (by decide) (fnPure C Γf)
    (fnPure_weighted_height_fresh C Γf) s f hf
  have := bytesStmt_narrow_weighted_height_of_byteHeight C Γb Γn unc
    (bytesPure_weighted_height_fresh C Γb) f b out hb hn
  omega

/-- Mapping the function pass and then the byte/narrow suffix needs no bound
on intermediate AST node counts. This is only this explicit three-pass sequence,
not the intervening rewrites in the elaborator's statement functional. -/
theorem fnStmt_bytes_narrow_weighted_height (C : Contract) (Γf Γb Γn : ECtx) (unc : Bool)
    (s f b out : RawStmt) (hf : s.mapExprsM (fnPure C Γf) = .ok f)
    (hb : bytesStmt C Γb f = .ok b)
    (hn : b.mapExprsM (narrowPure C unc Γn) = .ok out) :
    ElabCallHeight.heights out.exprs ≤ 2112 * ElabCallHeight.heights s.exprs + 110 :=
  fnStmt_bytes_narrow_weighted_height_fresh C Γf Γb Γn unc s f b out hf hb hn

/-- The unchanged statement-call reserve, uniformly in fresh-name choices. -/
theorem fnPure_statement_call_height_fresh [FreshNames] (C : Contract) (Γ : ECtx)
    (f : String) (args : List RawExpr) (out : RawExpr)
    (h : fnPure C Γ (.call f args) = .ok out) :
    ElabCallHeight.heights
      (RawStmt.call (.name f) (match out with | .call _ as => as | _ => args)).exprs ≤
      12 * ElabCallHeight.heights (RawStmt.call (.name f) args).exprs + 108 := by
  have hh := fnPure_weighted_height_fresh C Γ (.call f args) out h
  have hc := call_cost_le f
  cases out <;> simp only [RawStmt.exprs, ElabCallHeight.height, ElabCallHeight.heights] at hh ⊢ <;>
    omega

/-- The special function-value statement branch retains only the rewritten
call arguments, or the original arguments if the expression ceased to be a call.
Its whole-expression reserve is bounded for every callee name. -/
theorem fnPure_statement_call_height (C : Contract) (Γ : ECtx) (f : String)
    (args : List RawExpr) (out : RawExpr) (h : fnPure C Γ (.call f args) = .ok out) :
    ElabCallHeight.heights
      (RawStmt.call (.name f) (match out with | .call _ as => as | _ => args)).exprs ≤
      12 * ElabCallHeight.heights (RawStmt.call (.name f) args).exprs + 108 := by
  have := fnPure_statement_call_height_fresh C Γ f args out h
  cases out <;> exact this

/-- The exact function-preprocessing split used by statement entry, after its
context is fixed. The `#callValue` branch processes the complete call; other
branches use the ordinary expression traversal. No shape premise is required. -/
theorem fnStmt_entry_height (C : Contract) (Γ : ECtx) (s out : RawStmt)
    (h : (match s with
      | .call (.name f) args =>
        if f == callValueName then do
          let e ← fnPure C Γ (.call f args)
          pure (RawStmt.call (.name f) (match e with | .call _ as => as | _ => args))
        else s.mapExprsM (fnPure C Γ)
      | _ => s.mapExprsM (fnPure C Γ)) = .ok out) :
    ElabCallHeight.heights out.exprs ≤ 12 * ElabCallHeight.heights s.exprs + 108 := by
  split at h
  · split at h
    · obtain ⟨e, he, h⟩ := bind_success h
      cases h
      have hh := fnPure_statement_call_height C Γ _ _ e he
      cases e <;> exact hh
    · have := mapExprsM_weighted_height 12 (by decide) (fnPure C Γ)
        (fnPure_weighted_height C Γ) _ out h
      omega
  · have := mapExprsM_weighted_height 12 (by decide) (fnPure C Γ)
      (fnPure_weighted_height C Γ) _ out h
    omega

/-- Named-argument ordering does not increase a statement's own-expression
maximum, even for an arbitrary function table from the active scope. -/
theorem orderNamed_statement_height (funs : List (Name × FunDecl)) (s out : RawStmt)
    (h : s.mapExprsM (RawExpr.orderNamed funs) = .ok out) :
    ElabCallHeight.heights out.exprs ≤ ElabCallHeight.heights s.exprs := by
  simpa only [Nat.one_mul] using mapExprsM_weighted_height 1 (by decide)
    (RawExpr.orderNamed funs)
    (fun a b hab => by simpa only [Nat.one_mul] using orderNamed_height funs a b hab) s out h

/-- Keeping a discarded builtin call whole costs at most its call reserve,
independently of the source statement's callee expression. -/
theorem call_statement_eval_height (f : String) (callee : RawExpr) (args : List RawExpr) :
    ElabCallHeight.heights (RawStmt.eval [.call f args]).exprs ≤
      ElabCallHeight.heights (RawStmt.call callee args).exprs + 9 := by
  have := call_cost_le f
  simp only [RawStmt.exprs, ElabCallHeight.height, ElabCallHeight.heights]
  omega

/-- The builtin/member dispatch performed before function preprocessing retains
all lookup guards and increases own-expression height by at most nine. -/
theorem builtin_statement_height (C : Contract) (s : RawStmt) :
    ElabCallHeight.heights (match s with
      | .call (.field (.name n) g) args =>
        if builtinMember n g then RawStmt.eval [.call (n ++ "." ++ g) args] else s
      | .call (.name f) args =>
        if (byteBuiltin f || f == "erc7201" || f.startsWith "#slice") && (lookupBy f C.funs).isNone then
          RawStmt.eval [.call f args]
        else s
      | _ => s).exprs ≤ ElabCallHeight.heights s.exprs + 9 := by
  split <;> (try split) <;> first | exact call_statement_eval_height _ _ _ | omega

/-- Moving a value callee into the argument list keeps precisely the same
own-expression maximum: the new marker name has height one. -/
theorem call_value_statement_height (callee : RawExpr) (args : List RawExpr) :
    ElabCallHeight.heights (RawStmt.call (.name callValueName) (callee :: args)).exprs =
      ElabCallHeight.heights (RawStmt.call callee args).exprs := by
  have := ElabCallHeight.height_pos callee
  simp only [RawStmt.exprs, ElabCallHeight.height, ElabCallHeight.heights]
  omega

/-- The exact value-call dispatch preserves own-expression maximum, including
its unchanged name, push, pop and transfer branches. -/
theorem value_call_statement_height (s : RawStmt) :
    ElabCallHeight.heights (match s with
      | .call (.name _) _ => s
      | .call e@(.field _ m) args =>
        if ["push", "pop", "transfer"].contains m then s
        else RawStmt.call (.name callValueName) (e :: args)
      | .call e args => RawStmt.call (.name callValueName) (e :: args)
      | _ => s).exprs = ElabCallHeight.heights s.exprs := by
  split <;> (try split) <;> first | rfl | exact call_value_statement_height _ _

/-- Expected-width conversion of custom-error arguments adds at most ten to
maximum height. This bound also holds for a truncated zip; the production
arity check remains a separate guard and is not removed by this lemma. -/
theorem errorArgs_conversion_height (C : Contract) (Γ : ECtx) (d : FunDecl)
    (args out : List RawExpr)
    (h : (d.params.zip args).mapM (fun ((n, _), a) =>
      toBytesAt? C Γ (lookupBy (n ++ "#bytes") d.widths) a a) = .ok out) :
    ElabCallHeight.heights out ≤ ElabCallHeight.heights args + 10 := by
  apply mapM_height_limit _ _ out _ _ h
  intro p hp converted hc
  have hw := toBytesAt?_height C Γ _ _ _ converted hc
  have ha := ElabCallHeight.mem_height_le (List.of_mem_zip hp).2
  omega

/-- The fixed-context `Except` slice of custom-error conversion retains both
lookup fallback and the production arity guard. The separate `ElabM` execution
connection is not asserted here. -/
theorem errorArgs_guarded_height (C : Contract) (Γ : ECtx) (e : String)
    (args out : List RawExpr)
    (h : (match lookupBy e C.errors with
      | none => pure args
      | some d => if d.params.length == args.length then
          (d.params.zip args).mapM (fun ((n, _), a) =>
            toBytesAt? C Γ (lookupBy (n ++ "#bytes") d.widths) a a)
        else .error s!"`{e}` takes {d.params.length} arguments, given {args.length}") =
      (Except.ok out : Except String (List RawExpr))) :
    ElabCallHeight.heights out ≤ ElabCallHeight.heights args + 10 := by
  split at h
  next => cases h; omega
  next d hd =>
    split at h
    next => exact errorArgs_conversion_height C Γ d args out h
    next => cases h

/-- `require(c, Err(args))` lowering with the actual lookup and data-retention
branches. `total` records a successful discardability test, not a premise that
all arguments are discardable. Child eval/revert statements are included in
height and control weight; source-loop count alone would miss their insertion. -/
theorem requireErr_lower_bounds (C : Contract) (c : RawExpr) (e : String)
    (args : List RawExpr) (self total : Bool) :
    let out := if (lookupBy e C.errors).isNone then RawStmt.requireReason c (.call e args)
      else if self then RawStmt.ite c (if total then [] else [.eval args]) [.revertErr e args]
      else if total then RawStmt.require c else RawStmt.requireWith c args
    ElabV2.stmtHeight out ≤ ElabV2.stmtHeight (.requireErr c e args) + 9 ∧
      ElabLoopMeasure.stmtCount out = 0 ∧ CalleeKernel.stmtWeight out ≤ 4 := by
  have hc := call_cost_le e
  cases self <;> cases total <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals split
  all_goals
    try dsimp only [RawStmt.requireWith]
    try split
    all_goals
      simp only [ElabV2.stmtHeight, ElabV2.listHeight, RawStmt.exprs,
        ElabCallHeight.height, ElabCallHeight.heights, ElabLoopMeasure.stmtCount,
        ElabLoopMeasure.listCount, CalleeKernel.stmtWeight, CalleeKernel.listWeight]
      simp only [true_and]
      omega

/-- The guarded custom-error bound for arbitrary fresh-name choices, retaining
lookup fallback, arity rejection and the observed context read. -/
theorem errorArgs_observed_height_fresh [FreshNames] (C : Contract) (e : String)
    (args : List RawExpr) :
    ElabControlProof.Obs (match lookupBy e C.errors with
      | none => pure args
      | some d => if d.params.length == args.length then do
          let Γ ← ctx
          (d.params.zip args).mapM (fun ((n, _), a) =>
            ElabM.lift (toBytesAt? C Γ (lookupBy (n ++ "#bytes") d.widths) a a))
        else throw s!"`{e}` takes {d.params.length} arguments, given {args.length}")
      (fun out => ElabCallHeight.heights out ≤ ElabCallHeight.heights args + 10) :=
  ElabControlProof.errorArgs_height C e args

/-- The guarded custom-error conversion, now observed in the elaborator monad.
The context is read during execution; the bound holds for every scope, state and
memo. This local computation is not yet a full `elabStmtPWith` prefix theorem. -/
theorem errorArgs_observed_height (C : Contract) (e : String) (args : List RawExpr) :
    ElabControlProof.Obs (match lookupBy e C.errors with
      | none => pure args
      | some d => if d.params.length == args.length then do
          let Γ ← ctx
          (d.params.zip args).mapM (fun ((n, _), a) =>
            ElabM.lift (toBytesAt? C Γ (lookupBy (n ++ "#bytes") d.widths) a a))
        else throw s!"`{e}` takes {d.params.length} arguments, given {args.length}")
      (fun out => ElabCallHeight.heights out ≤ ElabCallHeight.heights args + 10) :=
  errorArgs_observed_height_fresh C e args

/-- Compose guarded argument conversion with the actual discardability test
and custom-error lowering. `self` is the already captured retention flag; the
bound is uniform in it. This covers the local two-stage computation, not the
preceding statement-entry transformations or a recursive-call decrease. -/
theorem requireErr_preprocess_observed_bounds (C : Contract) (c : RawExpr)
    (e : String) (args : List RawExpr) (self : Bool) :
    ElabControlProof.Obs ((match lookupBy e C.errors with
        | none => pure args
        | some d =>
          if d.params.length == args.length then do
            let Γ ← ctx
            (d.params.zip args).mapM (fun ((n, _), a) =>
              ElabM.lift (toBytesAt? C Γ (lookupBy (n ++ "#bytes") d.widths) a a))
          else throw s!"`{e}` takes {d.params.length} arguments, given {args.length}") >>= fun converted => do
      if (lookupBy e C.errors).isNone then
        pure (RawStmt.requireReason c (.call e converted))
      else do
        let total ← converted.allM (canDiscardArg C)
        pure (if self then RawStmt.ite c (if total then [] else [.eval converted])
            [.revertErr e converted]
          else if total then RawStmt.require c else RawStmt.requireWith c converted))
      (fun out => ElabV2.stmtHeight out ≤ ElabV2.stmtHeight (.requireErr c e args) + 19 ∧
        ElabLoopMeasure.stmtCount out = 0 ∧ CalleeKernel.stmtWeight out ≤ 4) := by
  refine ElabControlProof.obs_bind (β := RawStmt) (errorArgs_observed_height C e args) ?_
  intro converted hc
  have hh : ElabV2.stmtHeight (.requireErr c e converted) ≤
      ElabV2.stmtHeight (.requireErr c e args) + 10 := by
    simp only [ElabV2.stmtHeight, RawStmt.exprs, ElabCallHeight.heights]
    omega
  have bound (total : Bool) :
      let out := if (lookupBy e C.errors).isNone then RawStmt.requireReason c (.call e converted)
        else if self then RawStmt.ite c (if total then [] else [.eval converted])
            [.revertErr e converted]
        else if total then RawStmt.require c else RawStmt.requireWith c converted
      ElabV2.stmtHeight out ≤ ElabV2.stmtHeight (.requireErr c e args) + 19 ∧
        ElabLoopMeasure.stmtCount out = 0 ∧ CalleeKernel.stmtWeight out ≤ 4 := by
    have hl := requireErr_lower_bounds C c e converted self total
    exact ⟨by omega, hl.2⟩
  split
  next h =>
    apply ElabControlProof.obs_pure
    simpa only [h, Bool.false_eq_true, ↓reduceIte] using bound false
  next h =>
    apply ElabControlProof.obs_any
    intro total
    apply ElabControlProof.obs_pure
    simpa only [h, Bool.false_eq_true, ↓reduceIte] using bound total

private theorem type_index_height (ts : List RawExpr) (i : Nat) :
    ElabCallHeight.height ts[i]! ≤ max 1 (ElabCallHeight.heights ts) := by
  by_cases h : i < ts.length
  · rw [getElem!_pos ts i h]
    exact Nat.le_trans (ElabCallHeight.mem_height_le (List.getElem_mem h)) (Nat.le_max_right _ _)
  · rw [getElem!_neg ts i h]
    exact Nat.le_max_left _ _

/-- The actual tuple-decoder component request decreases expression height,
for both an inline slice view and a captured data name. The numeric offsets
and head-word totals do not increase height. The bound also covers the default
index value; it does not remove the production tuple-arity check. -/
theorem abiDecodeHeads_component_lt (C : Contract) (x : String) (ts : List RawExpr)
    (d : RawExpr) (i : Nat) :
    ElabCallHeight.height ((abiDecodeHeads C x ts (if d.isSliceView then d else .name x)).2 i) <
      ElabCallHeight.height (.call "abi.decode" [d, .tuple ts]) := by
  have ht := type_index_height ts i
  have hd := ElabCallHeight.height_pos d
  have hh := ElabCallHeight.decode_request_lt C d (.tuple ts)
  simp only [abiDecodeHeads]
  split <;> simp only [ElabCallHeight.height, ElabCallHeight.heights] at hh ⊢ <;> omega

private theorem listHeight_lt_of_mem (ss : List RawStmt) (h : Nat) (hp : 0 < h)
    (hm : ∀ s ∈ ss, ElabV2.stmtHeight s < h) : ElabV2.listHeight ss < h := by
  induction ss with
  | nil => exact hp
  | cons s ss ih =>
    have hs := hm s (by simp)
    have ht := ih (fun t ht => hm t (List.mem_cons_of_mem _ ht))
    simp only [ElabV2.listHeight]
    omega

/-- The complete tuple-declaration decoder output, including the optional data
capture, is lower in statement-list height. This is a syntactic bound on the
production output; lookup and arity guards still govern whether it is emitted. -/
theorem abiDecode_tupleDecl_height (C : Contract) (x : String) (ts : List RawExpr)
    (d : RawExpr) (vs : List (Option (RawTy × String))) :
    let one := (abiDecodeHeads C x ts (if d.isSliceView then d else .name x)).2
    ElabV2.listHeight ((if d.isSliceView then [] else
        [RawStmt.declMemory (.named "bytes") x (some d)]) ++
      vs.zipIdx.filterMap (fun (v, i) => v.map (fun (T, y) =>
        match T with
        | .named t => if dynBytesTy t || (C.structName? t).isSome then
            RawStmt.declMemory T y (some (one i)) else RawStmt.decl T y (some (one i))
        | _ => RawStmt.declMemory T y (some (one i))))) <
      ElabV2.stmtHeight (.tupleDecl vs (.call "abi.decode" [d, .tuple ts])) := by
  dsimp only
  have hp := ElabCallHeight.height_pos (.call "abi.decode" [d, .tuple ts])
  simp only [ElabV2.stmtHeight, RawStmt.exprs, ElabCallHeight.heights, Nat.max_zero]
  apply listHeight_lt_of_mem _ _ hp
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · split at hs
    · cases hs
    · have he : s = .declMemory (.named "bytes") x (some d) := by simpa using hs
      subst s
      simp only [ElabV2.stmtHeight, RawStmt.exprs, Option.toList, ElabCallHeight.height,
        ElabCallHeight.heights, show ElabCallHeight.cost "abi.decode" = 2 from rfl]
      omega
  · rcases List.mem_filterMap.mp hs with ⟨⟨v, i⟩, _, he⟩
    cases v with
    | none => cases he
    | some v =>
      rcases v with ⟨T, y⟩
      simp only [Option.map] at he
      split at he <;> first
      | (cases he; simpa only [ElabV2.stmtHeight, RawStmt.exprs, Option.toList,
          ElabCallHeight.heights, Nat.max_zero] using abiDecodeHeads_component_lt C x ts d i)
      | (split at he <;> cases he <;>
          simpa only [ElabV2.stmtHeight, RawStmt.exprs, Option.toList,
            ElabCallHeight.heights, Nat.max_zero] using abiDecodeHeads_component_lt C x ts d i)

/-- Tuple assignment preserves possibly taller left-hand sides. Its decoder
output therefore does not increase statement-list height; the component
requests themselves still strictly decrease. This does not bypass arity checks. -/
theorem abiDecode_tupleAssign_height (C : Contract) (x : String) (ts : List RawExpr)
    (d : RawExpr) (ls : List (Option RawExpr)) :
    let one := (abiDecodeHeads C x ts (if d.isSliceView then d else .name x)).2
    ElabV2.listHeight ((if d.isSliceView then [] else
        [RawStmt.declMemory (.named "bytes") x (some d)]) ++
      ls.zipIdx.filterMap (fun (l, i) => l.map (fun l => RawStmt.assign l (one i)))) ≤
      ElabV2.stmtHeight (.tupleAssign ls (.call "abi.decode" [d, .tuple ts])) := by
  dsimp only
  let rhs := RawExpr.call "abi.decode" [d, .tuple ts]
  let es := ls.filterMap id ++ [rhs]
  have hr : ElabCallHeight.height rhs ≤ ElabCallHeight.heights es :=
    ElabCallHeight.mem_height_le (List.mem_append_right _ (by simp))
  have hd : ElabCallHeight.height d < ElabCallHeight.height rhs := by
    simp only [rhs, ElabCallHeight.height, ElabCallHeight.heights,
      show ElabCallHeight.cost "abi.decode" = 2 from rfl]
    omega
  suffices hh : ElabV2.listHeight ((if d.isSliceView then [] else
      [RawStmt.declMemory (.named "bytes") x (some d)]) ++
      ls.zipIdx.filterMap (fun (l, i) => l.map (fun l => RawStmt.assign l
        ((abiDecodeHeads C x ts (if d.isSliceView then d else .name x)).2 i)))) <
      ElabCallHeight.heights es + 1 by
    exact Nat.le_of_lt_succ hh
  apply listHeight_lt_of_mem _ _ (by omega)
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · split at hs
    · cases hs
    · have he : s = .declMemory (.named "bytes") x (some d) := by simpa using hs
      subst s
      simp only [ElabV2.stmtHeight, RawStmt.exprs, Option.toList,
        ElabCallHeight.heights, Nat.max_zero]
      omega
  · rcases List.mem_filterMap.mp hs with ⟨⟨l, i⟩, hi, he⟩
    cases l with
    | none => cases he
    | some l =>
      have hm : l ∈ es := List.mem_append_left _
        (List.mem_filterMap.mpr ⟨some l, List.fst_mem_of_mem_zipIdx hi, rfl⟩)
      have hl := ElabCallHeight.mem_height_le hm
      have hc := abiDecodeHeads_component_lt C x ts d i
      cases he
      simp only [ElabV2.stmtHeight, RawStmt.exprs, ElabCallHeight.heights, Nat.max_zero]
      change _ < ElabCallHeight.height rhs at hc
      omega

/-- Both branches of the actual function pass bound the whole statement at the
context read by that pass, including the direct callee's cost. -/
theorem fnStmt_entry_stmtHeight_fresh [FreshNames] (C : Contract) (Γ : ECtx) (s out : RawStmt)
    (run : (match s with
      | .call (.name f) args => if f == callValueName then do
          let e ← fnPure C Γ (.call f args)
          pure (RawStmt.call (.name f) (match e with | .call _ as => as | _ => args))
        else s.mapExprsM (fnPure C Γ)
      | _ => s.mapExprsM (fnPure C Γ)) = .ok out) :
    ElabV2.stmtHeight out ≤ 12 * ElabV2.stmtHeight s + 9 := by
  have mapped (a b : RawStmt) (h : a.mapExprsM (fnPure C Γ) = .ok b) :
      ElabV2.stmtHeight b ≤ 12 * ElabV2.stmtHeight a + 9 :=
    RawStmt.mapExprsM_stmtHeight (fnPure C Γ) a b h 12 0 (by decide)
      (fun a b h => by simpa only [Nat.add_zero] using fnPure_weighted_height_fresh C Γ a b h)
  split at run
  next f args =>
    split at run
    · obtain ⟨e, he, finish⟩ := bind_success run
      cases finish
      have measured := fnPure_weighted_height_fresh C Γ _ e he
      have reserve := call_cost_le f
      cases e <;> simp only [ElabV2.stmtHeight, ElabCallHeight.height] at measured ⊢ <;> omega
    · exact mapped _ _ run
  next => exact mapped _ _ run

/-- At the actual byte and narrow preprocessing boundary before hoisting, the
recursive byte-expression bound suffices for the whole statement. Child blocks
remain unchanged, and the bound includes the outgoing direct callee's cost. -/
theorem bytesStmt_narrow_stmtHeight_of_byteHeight [FreshNames]
    (C : Contract) (Γb Γn : ECtx) (unc : Bool) (s mid out : RawStmt)
    (bytes : bytesStmt C Γb s = .ok mid)
    (narrow : mid.mapExprsM (narrowPure C unc Γn) = .ok out)
    (byteHeight : ∀ a b, bytesPure C Γb a = .ok b →
      ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a) :
    ElabV2.stmtHeight out ≤ 176 * ElabV2.stmtHeight s + 119 := by
  have own := bytesStmt_narrow_weighted_height_of_byteHeight C Γb Γn unc byteHeight
    s mid out bytes narrow
  have input := ElabV2.exprs_le_stmtHeight s
  have blocks := (RawStmt.mapExprsM_blocks _ mid out narrow).trans
    (RawStmt.bytesStmt_blocks C Γb s mid bytes)
  have bound : ElabV2.stmtHeight out ≤ (176 * ElabV2.stmtHeight s + 110) + 9 :=
    RawStmt.stmtHeight_le_of_blocks_eq blocks (by omega) (by omega)
  omega

/-- Successful byte and narrow preprocessing bounds the whole statement
before hoisting for any fresh-name spelling. -/
theorem bytesStmt_narrow_stmtHeight_fresh [FreshNames]
    (C : Contract) (Γb Γn : ECtx) (unc : Bool) (s mid out : RawStmt)
    (bytes : bytesStmt C Γb s = .ok mid)
    (narrow : mid.mapExprsM (narrowPure C unc Γn) = .ok out) :
    ElabV2.stmtHeight out ≤ 176 * ElabV2.stmtHeight s + 119 :=
  bytesStmt_narrow_stmtHeight_of_byteHeight C Γb Γn unc s mid out bytes narrow
    (bytesPure_weighted_height_fresh C Γb)

/-- The explicit mapped-function, byte-statement and mapped-narrow sequence
bounds the whole statement for any fresh-name spelling. Child blocks
are preserved, so the direct-callee reserve is paid once. This does not cover
intervening statement rewrites or their recursive edges. -/
theorem fnStmt_bytes_narrow_stmtHeight_fresh [FreshNames]
    (C : Contract) (Γf Γb Γn : ECtx) (unc : Bool) (s f b out : RawStmt)
    (hf : s.mapExprsM (fnPure C Γf) = .ok f)
    (hb : bytesStmt C Γb f = .ok b)
    (hn : b.mapExprsM (narrowPure C unc Γn) = .ok out) :
    ElabV2.stmtHeight out ≤ 2112 * ElabV2.stmtHeight s + 119 := by
  have own := fnStmt_bytes_narrow_weighted_height_fresh C Γf Γb Γn unc s f b out hf hb hn
  have input := ElabV2.exprs_le_stmtHeight s
  have keep : out.blocks = s.blocks :=
    (RawStmt.mapExprsM_blocks _ b out hn).trans
      ((RawStmt.bytesStmt_blocks C Γb f b hb).trans
        (RawStmt.mapExprsM_blocks _ s f hf))
  have full : ElabV2.stmtHeight out ≤ (2112 * ElabV2.stmtHeight s + 110) + 9 := by
    apply RawStmt.stmtHeight_le_of_blocks_eq keep <;> omega
  omega

/-- The whole function stage before hoisting: the actual statement-entry function
pass, including its `#callValue` branch, then byte and narrow preprocessing,
bounds the whole statement for any fresh-name spelling. Child blocks are
unchanged by these passes, whose contexts may differ. -/
theorem fnStmt_entry_bytes_narrow_stmtHeight_fresh [FreshNames]
    (C : Contract) (Γf Γb Γn : ECtx) (unc : Bool) (s f mid out : RawStmt)
    (entry : (match s with
      | .call (.name g) args => if g == callValueName then do
          let e ← fnPure C Γf (.call g args)
          pure (RawStmt.call (.name g) (match e with | .call _ as => as | _ => args))
        else s.mapExprsM (fnPure C Γf)
      | _ => s.mapExprsM (fnPure C Γf)) = .ok f)
    (bytes : bytesStmt C Γb f = .ok mid)
    (narrow : mid.mapExprsM (narrowPure C unc Γn) = .ok out) :
    ElabV2.stmtHeight out ≤ 2112 * ElabV2.stmtHeight s + 1703 := by
  have := fnStmt_entry_stmtHeight_fresh C Γf s f entry
  have := bytesStmt_narrow_stmtHeight_fresh C Γb Γn unc f mid out bytes narrow
  omega

/-! Controls: the step bounds and the whole-stage bound on runs that succeed. -/

section Controls

private def controlContract : Contract :=
  { vars := [], funs := [("handler", { params := [("x", .prim .uint)], body := [] }),
      ("ping", { params := [], body := [] })] }

private def controlArgs (receiver : RawExpr) : List RawExpr :=
  [.field receiver "handler", .num 7]

private theorem controlCall_run :
    fnPure controlContract [] (.call callValueName (controlArgs (.name "this"))) =
      .ok (.call callValueName (controlArgs (.env .selfAddress))) := by
  have receiver : extMember? controlContract [] (.field (.name "this") "handler") =
      some (.env .selfAddress, "handler") := rfl
  unfold controlArgs
  rw [fnPure_callValue controlContract [] callValueName _ _ (by decide) (by decide) (by decide)]
  simp only [receiver, (fnPure_other controlContract []).2.2.2,
    (fnPure_other controlContract []).1, List.mapM_cons, List.mapM_nil, pure_bind] <;> rfl

/-- The call step holds on a call through `this.handler`, whose receiver is rewritten. -/
example : ElabCallHeight.height (.call callValueName (controlArgs (.env .selfAddress))) ≤
    12 * ElabCallHeight.height (.call callValueName (controlArgs (.name "this"))) :=
  fnPure_call_height_step controlContract [] callValueName _ _ _
    (fun a _ => fnPure_weighted_height controlContract [] a) controlCall_run

/-- The ABI step holds on `abi.encodeCall(this.ping, ())`, which succeeds. -/
example :
    let source := RawExpr.call "abi.encodeCall" [.field (.name "this") "ping", .tuple []]
    let out := RawExpr.call "abi.encodeCall" [.field (.env .selfAddress) "ping", .tuple []]
    fnPure controlContract [] source = .ok out ∧
      ElabCallHeight.height out ≤ 12 * ElabCallHeight.height source := by
  intro source out
  have receiver : extMember? controlContract [] (.field (.name "this") "ping") =
      some (.env .selfAddress, "ping") := rfl
  have types : encodeCallTypes? controlContract [] (.field (.name "this") "ping") = some [] := rfl
  have run : fnPure controlContract [] source = .ok out := by
    rw [fnPure_encodeCall controlContract [] _ _ _ (by decide)]
    simp only [receiver, types, (fnPure_other controlContract []).2.2.2, pure_bind] <;> rfl
  exact ⟨run, fnPure_encodeCall_height_step controlContract [] _ _ _ out 12 (by decide) (by decide)
    (fun a _ => fnPure_weighted_height controlContract [] a) run⟩

/-- The whole function stage runs its `#callValue` branch, then the byte and narrow
passes, and its bound applies to the resulting statement. -/
example :
    let source := RawStmt.call (.name callValueName) (controlArgs (.name "this"))
    let out := RawStmt.call (.name callValueName) (controlArgs (.env .selfAddress))
    bytesStmt controlContract [] out = .ok out ∧
      out.mapExprsM (narrowPure controlContract false []) = .ok out ∧
      ElabV2.stmtHeight out ≤ 2112 * ElabV2.stmtHeight source + 1703 := by
  intro source out
  have bytes : bytesStmt controlContract [] out = .ok out := by
    simp only [out, controlArgs, bytesStmt, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil,
      bytesPure_field controlContract [] _ "handler" (by decide),
      (bytesPure_other controlContract []).1, (bytesPure_other controlContract []).2.1,
      (bytesPure_other controlContract []).2.2.2, pure_bind] <;> rfl
  have narrow : out.mapExprsM (narrowPure controlContract false []) = .ok out := by
    simp only [out, controlArgs, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil,
      narrowPure_field, (narrowPure_other controlContract false []).1,
      (narrowPure_other controlContract false []).2.1,
      (narrowPure_other controlContract false []).2.2.2.1, pure_bind] <;> rfl
  refine ⟨bytes, narrow, fnStmt_entry_bytes_narrow_stmtHeight_fresh controlContract [] [] []
    false source out out out ?_ bytes narrow⟩
  change (do
    let e ← fnPure controlContract [] (.call callValueName (controlArgs (.name "this")))
    pure (RawStmt.call (.name callValueName) (match e with | .call _ as => as | _ => _))) = _
  rw [controlCall_run] <;> rfl

end Controls

end Solidity.ElabV3
