import Solidity.Syntax.Elab.MeasureV2
import Solidity.Syntax.Elab.CallMeasure
import Solidity.Syntax.Elab.CallOutput
import Solidity.Syntax.Elab.MeasureV3.Foundation
import Solidity.Syntax.Elab.MeasureV3.Narrow

/-!
# Weighted elaborator measure

Reexports the weighted expression foundation and the Stmt-free narrowing
bounds, and proves a weighted-height bound for function preprocessing.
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

end Solidity.ElabV3
