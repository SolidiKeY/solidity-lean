import Solidity.Syntax.Elab.MeasureV2
import Solidity.Syntax.Elab.CallMeasure
import Solidity.Syntax.Elab.CallOutput
import Solidity.Syntax.Elab.MeasureV3.Foundation
import Solidity.Syntax.Elab.MeasureV3.Narrow

/-!
# Weighted elaborator measure

Reexports the weighted expression foundation and the Stmt-free narrowing
bounds, and proves composable weighted-height bounds for function and byte preprocessing.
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
    ElabCallHeight.height out ≤ lim + 3 := by
  rw [fnPure_field] at h
  extract_lets base typed at h
  have hbase (u : PUnit) (hb : base u = .ok out) :
      ElabCallHeight.height out ≤ lim + 3 := by
    dsimp -zeta only [base] at hb
    split at hb
    · rename_i r g hm
      split at hb
      · obtain ⟨b, eb, hb⟩ := bind_success hb
        have hn := hr r g (Or.inr hm) b eb
        cases hb
        simp only [ElabCallHeight.height]
        omega
      · cases hb
    · obtain ⟨b, eb, hb⟩ := bind_success hb
      have hn := he b eb
      cases hb
      simp only [ElabCallHeight.height]
      omega
  have htyped (u : Unit) (hb : typed u = .ok out) :
      ElabCallHeight.height out ≤ lim + 3 := by
    dsimp -zeta only [typed] at hb
    split at hb
    · split at hb
      · obtain ⟨b, eb, hb⟩ := bind_success hb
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
      · obtain ⟨b, eb, h⟩ := bind_success h
        have hn := hr r g (Or.inl hm) b eb
        cases h
        omega
      · simp only [pure_bind] at h
        exact hselector PUnit.unit h
    · simp only [pure_bind] at h
      exact htyped () h
  · simp only [pure_bind] at h
    exact hbase PUnit.unit h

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
  obtain ⟨a', ea, h⟩ := bind_success h
  obtain ⟨b, eb, h⟩ := bind_success h
  have hn := ih a' ea b eb
  have hc := bytes24_cost_le
  split at h <;> cases h
  all_goals
    try simp only [ElabCallHeight.height, ElabCallHeight.heights]
    omega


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
      ((bytesTy? T).isSome ∨ (castTy? T).isSome ∨ T = "bool" ∨ T = "address")) := by
  unfold encodeCallArg at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h; first
    | done
    | exact Or.inl rfl
    | exact Or.inr ⟨rfl, by
        by_cases hb : T = "bool" <;> by_cases ha : T = "address" <;> simp_all⟩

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

/-- Successful implicit ABI conversion adds at most two height levels. -/
theorem encodeCallArg_height {C : Contract} {Γ : ECtx} {T : String}
    {a out : RawExpr} (h : encodeCallArg C Γ T a = .ok out) :
    ElabCallHeight.height out ≤ ElabCallHeight.height a + 2 := by
  rcases encodeCallArg_primitive h with rfl | ⟨rfl, hp⟩
  · omega
  · exact primitive_cast_height T a hp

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
          obtain ⟨outs, hs, h⟩ := bind_success h
          have hm : ElabCallHeight.heights outs ≤ lim + 2 := by
            apply mapM_height_limit _ _ outs (lim + 2) ?_ hs
            rintro ⟨T, a⟩ ha b hb
            apply fnPure_encodeArg_limit C Γ T a b lim ?_ hb
            intro a' ea b' eb
            have hm := encodeCallActual_nodes (List.of_mem_zip ha).2
            have hah := encodeCallActual_height (List.of_mem_zip ha).2
            have hac := encodeCallArg_height ea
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
    obtain ⟨b, eb, h⟩ := bind_success h
    simp only [pure_bind] at h
    apply hfinish (.field b g) ?_ h
    have hs := extMember?_nodes hr
    have hh := extMember_height hr
    have hn := ih r (by simp only [RawExpr.nodes, RawExpr.nodesList]; omega)
      (by simp only [ElabCallHeight.heights]; omega) b eb
    simp only [ElabCallHeight.height]
    omega
  · obtain ⟨b, eb, h⟩ := bind_success h
    apply hfinish b ?_ h
    have hn := ih head (by simp only [RawExpr.nodes, RawExpr.nodesList]; omega)
      (by simp only [ElabCallHeight.heights]; omega) b eb
    omega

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
  · exact fnPure_encodeCall_height_step C Γ f head args out 12 (by decide) hf ih h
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
      obtain ⟨outs, hs, h⟩ := bind_success h
      have hm := htail outs hs
      cases h
      simp only [ElabCallHeight.height, ElabCallHeight.heights]
      dsimp only [lim] at *; simp only [ElabCallHeight.heights] at *; omega
    split at h
    · rename_i r g hr
      obtain ⟨b, eb, h⟩ := bind_success h
      simp only [pure_bind] at h
      apply hfinish (.field b g) ?_ h
      have hn := extMember?_nodes hr
      have hh := extMember_height hr
      have hb := ih r (by simp only [RawExpr.nodes, RawExpr.nodesList]; omega) b eb
      simp only [ElabCallHeight.height, ElabCallHeight.heights] at *
      dsimp only [lim]
      simp only [ElabCallHeight.heights]
      omega
    · obtain ⟨b, eb, h⟩ := bind_success h
      have hn := hargs head (List.mem_cons_self ..) b eb
      exact hfinish b (by omega) h
  · rw [fnPure_call_cons C Γ f head args hf hb hv] at h
    obtain ⟨head', eh, h⟩ := bind_success h
    obtain ⟨outs, hs, h⟩ := bind_success h
    have hh := hargs head (List.mem_cons_self ..) head' eh
    have hm := htail outs hs
    cases h
    simp only [ElabCallHeight.height, ElabCallHeight.heights]
    dsimp only [lim] at *; simp only [ElabCallHeight.heights] at *; omega

/-- Function preprocessing is bounded by weighted source height, independently
of argument-list width and without contract or context validity premises. -/
theorem fnPure_weighted_height (C : Contract) (Γ : ECtx) (e out : RawExpr)
    (h : fnPure C Γ e = .ok out) : ElabCallHeight.height out ≤ 12 * ElabCallHeight.height e := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) (b : RawExpr)
      (hb : fnPure C Γ a = .ok b) := fnPure_weighted_height C Γ a b hb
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
    | cons a args => exact fnPure_call_height_step C Γ f a args out ih h
  case named f ns args | tuple args =>
    first | rw [fnPure_named] at h | rw [fnPure_tuple] at h
    obtain ⟨outs, hs, h⟩ := bind_success h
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
    obtain ⟨r', er, h⟩ := bind_success h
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
    repeat' (obtain ⟨b, eb, h⟩ := bind_success h; have hn := ih _ (by omega) b eb)
    cases h
    simp only [ElabCallHeight.height]
    omega
termination_by e.nodes
decreasing_by assumption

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
    (h : toBytesAt C Γ n o e = .ok out) : ElabCallHeight.height out ≤ ElabCallHeight.height e + 10 := by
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
        · cases h; exact widenBytes_height m n e
        · cases h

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
theorem bytesPure_binop_height_step (C : Contract) (Γ : ECtx) (op : BinOp) (a b out : RawExpr)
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
            have hca := toBytesAt?_height C Γ _ a a' a'' ca
            have hcb := toBytesAt?_height C Γ _ b b' b'' cb
            simp only [ElabCallHeight.height]
            omega
      cases op <;> simp only [Bool.false_eq_true, if_true, if_false] at h
      all_goals first
        | exact hwide h
        | (cases h; simp only [ElabCallHeight.height]; omega)

/-- The byte index arm transports its actual operand height bounds. -/
theorem bytesPure_index_height_step (C : Contract) (Γ : ECtx) (b i out : RawExpr)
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
            have hn := toBytesAt?_height C Γ _ i i' v he
            cases h
            simp only [ElabCallHeight.height]
            omega


/-- The byte ternary arm transports its actual operand height bounds. -/
theorem bytesPure_ternary_height_step (C : Contract) (Γ : ECtx) (c a b out : RawExpr)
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
  have hnwa := toBytesAt?_height C Γ _ a a' a'' eaa
  have hnwb := toBytesAt?_height C Γ _ b b' b'' ebb
  cases h
  simp only [ElabCallHeight.height]
  omega

/-- The byte assignment arm transports its actual operand height bounds. -/
theorem bytesPure_assignment_height_step (C : Contract) (Γ : ECtx) (l r : RawExpr)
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
    have hnwr := toBytesAt?_height C Γ _ r r' r'' err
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
    have hnwr := toBytesAt?_height C Γ _ r r' r'' err
    cases h
    simp only [ElabCallHeight.height]
    omega

/-- The byte unop arm transports its actual operand height bounds. -/
theorem bytesPure_unop_height_step (C : Contract) (Γ : ECtx) (op : UnOp) (a out : RawExpr)
    (ha : ∀ a', bytesPure C Γ a = .ok a' → ElabCallHeight.height a' ≤ 16 * ElabCallHeight.height a)
    (h : bytesPure C Γ (.unop op a) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.unop op a) := by
  rw [bytesPure_unop] at h
  obtain ⟨a', ea, h⟩ := bind_success h
  have hn := ha a' ea
  split at h
  · split at h <;> cases h <;> simp only [ElabCallHeight.height] <;> omega
  · cases h; simp only [ElabCallHeight.height]; omega

/-- The byte field arm transports its actual operand height bounds. -/
theorem bytesPure_field_height_step (C : Contract) (Γ : ECtx) (b out : RawExpr) (f : String)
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


/-- A rewritten tuple retains nine levels for later ABI argument markers. -/
theorem bytesPure_tuple_height_reserve (C : Contract) (Γ : ECtx)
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
theorem bytesPure_call_args_height {α : Type} (C : Contract) (Γ : ECtx)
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
    have := toBytesAt?_height C Γ (width p.1.1) p.1.2 p.2 b eb
    have := ElabCallHeight.mem_height_le (List.of_mem_zip hp).2
    omega) hc
  have hp := ElabCallHeight.height_pos (.call f [])
  simp only [ElabCallHeight.height, ElabCallHeight.heights, Nat.add_zero] at hp ⊢
  omega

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

/-- Every non-array byte call transports the weighted-height induction bound. -/
theorem bytesPure_call_nonarray_height_step (C : Contract) (Γ : ECtx) (f : String)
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
          have hw := bytesPure_call_args_height C Γ f d.params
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
        exact bytesPure_prefix_height_step C Γ f args out ih h
      · cases h
    · cases h
  · simp only [pure_bind] at h
    exact hstrings PUnit.unit h


/-- The complete byte pass has a height bound independent of argument-list width. -/
theorem bytesPure_weighted_height (C : Contract) (Γ : ECtx) (e out : RawExpr)
    (h : bytesPure C Γ e = .ok out) : ElabCallHeight.height out ≤ 16 * ElabCallHeight.height e := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) (b : RawExpr)
      (hb : bytesPure C Γ a = .ok b) := bytesPure_weighted_height C Γ a b hb
  cases e <;> simp only [RawExpr.nodes] at ih
  case num n => rw [(bytesPure_other C Γ).1 n] at h; cases h; simp only [ElabCallHeight.height]; decide
  case name x => rw [(bytesPure_other C Γ).2.1 x] at h; cases h; simp only [ElabCallHeight.height]; decide
  case bool b => rw [(bytesPure_other C Γ).2.2.1 b] at h; cases h; simp only [ElabCallHeight.height]; decide
  case env k => rw [(bytesPure_other C Γ).2.2.2 k] at h; cases h; simp only [ElabCallHeight.height]; decide
  case call f args =>
    by_cases hf : f = "#array"
    · subst f; rw [bytesPure_call_array] at h; cases h; omega
    · exact bytesPure_call_nonarray_height_step C Γ f args out hf ih h
  case field a f => exact bytesPure_field_height_step C Γ a out f (ih a (by omega)) h
  case index a b => exact bytesPure_index_height_step C Γ a b out (ih a (by omega)) (ih b (by omega)) h
  case binop op a b => exact bytesPure_binop_height_step C Γ op a b out (ih a (by omega)) (ih b (by omega)) h
  case unop op a => exact bytesPure_unop_height_step C Γ op a out (ih a (by omega)) h
  case ternary c a b =>
    exact bytesPure_ternary_height_step C Γ c a b out
      (ih c (by omega)) (ih a (by omega)) (ih b (by omega)) h
  case assign l r =>
    exact (bytesPure_assignment_height_step C Γ l r (ih l (by omega)) (ih r (by omega))).1 out h
  case opAssign op l r =>
    exact (bytesPure_assignment_height_step C Γ l r (ih l (by omega)) (ih r (by omega))).2 op out h
  case tuple args =>
    have ht := bytesPure_tuple_height_reserve C Γ args out (fun a ha => ih a (by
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

/-- Byte statement preprocessing bounds the maximum of its own expressions.
An expected-width conversion on a declaration, assignment or push adds at most
ten height units; nested statements are not counted by `exprs`. -/
theorem bytesStmt_weighted_height (C : Contract) (Γ : ECtx) (s out : RawStmt)
    (h : bytesStmt C Γ s = .ok out) :
    ElabCallHeight.heights out.exprs ≤ 16 * ElabCallHeight.heights s.exprs + 10 := by
  unfold bytesStmt at h
  obtain ⟨mid, hm, h⟩ := bind_success h
  have hb := mapExprsM_weighted_height 16 (by decide) (bytesPure C Γ)
    (bytesPure_weighted_height C Γ) s mid hm
  split at h
  case h_5 => cases h; omega
  all_goals
    obtain ⟨converted, hc, h⟩ := bind_success h
    cases h
    have hcast := toBytesAt?_height C Γ _ _ _ converted hc
    simp only [RawStmt.exprs, ElabCallHeight.heights, Option.toList_some] at hb ⊢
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

/-- Mapping the function pass and then the byte/narrow suffix needs no bound
on intermediate AST node counts. This is only this explicit three-pass sequence,
not the intervening rewrites in the elaborator's statement functional. -/
theorem fnStmt_bytes_narrow_weighted_height (C : Contract) (Γf Γb Γn : ECtx) (unc : Bool)
    (s f b out : RawStmt) (hf : s.mapExprsM (fnPure C Γf) = .ok f)
    (hb : bytesStmt C Γb f = .ok b)
    (hn : b.mapExprsM (narrowPure C unc Γn) = .ok out) :
    ElabCallHeight.heights out.exprs ≤ 2112 * ElabCallHeight.heights s.exprs + 110 := by
  have := mapExprsM_weighted_height 12 (by decide) (fnPure C Γf)
    (fnPure_weighted_height C Γf) s f hf
  have := bytesStmt_narrow_weighted_height C Γb Γn unc f b out hb hn
  omega

/-- The special function-value statement branch retains only the rewritten
call arguments, or the original arguments if the expression ceased to be a call.
Its whole-expression reserve is bounded for every callee name. -/
theorem fnPure_statement_call_height (C : Contract) (Γ : ECtx) (f : String)
    (args : List RawExpr) (out : RawExpr) (h : fnPure C Γ (.call f args) = .ok out) :
    ElabCallHeight.heights
      (RawStmt.call (.name f) (match out with | .call _ as => as | _ => args)).exprs ≤
      12 * ElabCallHeight.heights (RawStmt.call (.name f) args).exprs + 108 := by
  have hh := fnPure_weighted_height C Γ (.call f args) out h
  have hc := call_cost_le f
  cases out <;> simp only [RawStmt.exprs, ElabCallHeight.height, ElabCallHeight.heights] at hh ⊢ <;>
    omega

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

/-- Traversing checking steps in `ElabM` is the lift of the `Except`
traversal; in particular this introduces no scope, state or memo changes. -/
private theorem mapM_lift_eq {α β : Type} (f : α → Except String β) (xs : List α) :
    xs.mapM (fun a => ElabM.lift (f a)) = ElabM.lift (xs.mapM f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.mapM_cons, ih]
    funext sc st memo
    cases ha : f a <;> cases hs : xs.mapM f <;> rfl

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
      (fun out => ElabCallHeight.heights out ≤ ElabCallHeight.heights args + 10) := by
  split
  next => exact ElabControlProof.obs_pure (by omega)
  next d hd =>
    split
    next =>
      apply ElabControlProof.obs_any
      intro Γ
      rw [mapM_lift_eq]
      exact ElabControlProof.obs_lift (fun out h => errorArgs_conversion_height C Γ d args out h)
    next => exact ElabControlProof.obs_throw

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
      (fun out => ElabCallHeight.heights out ≤ ElabCallHeight.heights args + 10) := by
  split
  next => exact ElabControlProof.obs_pure (by omega)
  next d hd =>
    split
    next =>
      apply ElabControlProof.obs_any
      intro Γ
      rw [mapM_lift_eq]
      apply ElabControlProof.obs_lift
      intro out h
      apply mapM_height_limit _ _ out _ _ h
      intro p hp converted hc
      have := toBytesAt?_height_fresh C Γ _ _ _ converted hc
      have := ElabCallHeight.mem_height_le (List.of_mem_zip hp).2
      omega
    next => exact ElabControlProof.obs_throw

/-- The same function-preprocessing bound for arbitrary fresh-name choices. -/
theorem fnPure_weighted_height_fresh [FreshNames] (C : Contract) (Γ : ECtx)
    (e out : RawExpr) (h : fnPure C Γ e = .ok out) :
    ElabCallHeight.height out ≤ 12 * ElabCallHeight.height e := by
  apply FreshBounds.fnPure_weighted_height C Γ ⟨?_, encodeCallActual_height⟩ e out h
  intro T a out ha
  rcases FreshBounds.encodeCallArg_primitive ha with rfl | ⟨rfl, hp⟩
  · omega
  · exact primitive_cast_height T a hp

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

/-- Wrapping arithmetic, including constant folding, does not increase v2 height. -/
theorem uncheck_height_le (e out : RawExpr) (h : e.uncheck = .ok out) :
    ElabCallHeight.height out ≤ ElabCallHeight.height e := by
  unfold RawExpr.uncheck at h
  suffices exprPotential v2Weights out ≤ exprPotential v2Weights e by
    simpa only [exprPotential_v2Weights] using this
  apply mapM_potential v2Weights _ ?_ e out h
  intro a b hab
  obtain ⟨mid, hm, hab⟩ := bind_success hab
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
    obtain ⟨mid, hm, h⟩ := bind_success h
    cases mid <;> simp only [] at h
    all_goals repeat' (obtain ⟨_, _, h⟩ := bind_success h)
    all_goals cases h
    exact hf _ _ hm

/-- The unchecked rewrite cannot introduce a direct named-call callee. -/
theorem uncheck_name_of_output (e : RawExpr) (g : String)
    (h : e.uncheck = .ok (.name g)) : e = .name g := by
  unfold RawExpr.uncheck RawExpr.mapM at h
  apply mapMFuel_name_of_output _ ?_ _ e g h
  intro a f ha
  obtain ⟨mid, hm, ha⟩ := bind_success ha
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
  all_goals repeat' (obtain ⟨_, _, h⟩ := bind_success h)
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
  obtain ⟨a, ha, hb⟩ := bind_success h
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
