import Solidity.Examples.Stress.AmmRouter.Rules
import Solidity.Examples.Stress.AmmRouter.Variant

/-!
# The swap, against callees that may do anything

`swap_after`: in every callback run (`ExecP`) a committed `swapExactTokensForTokens` returned at
least `amountOutMin`, within the deadline, unpaused and unlocked at the start, unlocked at the end.
At each call the pairs and the token may call back and leave any storage in which `K` holds. `K` must
hold of every locked storage with the entry's owner, offer and pause flag (`enter`; `fun _ => True`
does), and is all that is known of these three afterwards. `swap_spec` is the source specification,
valid (`⊨ᶠ`, no derivation `⊢`) **over runs without callbacks**: a callee that reaches the owner can
pause the router. The body is cut along its calls to stay in the budget.
-/

namespace Solidity.Examples.Stress.AmmRouter
open MappingSum TotalSpecs.Support

local instance : InContract := ⟨AmmRouterTry⟩
open scoped Scoped
set_option Elab.async false

/-- The router's storage. -/ abbrev St := Storage AmmRouterTry
/-! The state variables of a storage. -/
abbrev paused (s : St) : Bool := (SFields.get (f := "paused") (T := .prim .bool) s rfl).view
abbrev locked (s : St) : Bool := (SFields.get (f := "locked") (T := .prim .bool) s rfl).view
abbrev owner (s : St) : PrimTy.uint.Denote := (SFields.get (f := "owner") (T := .prim .uint) s rfl).view
abbrev pendingOwner (s : St) : PrimTy.uint.Denote := (SFields.get (f := "pendingOwner") (T := .prim .uint) s rfl).view
abbrev swapCount (s : St) : PrimTy.uint.Denote := (SFields.get (f := "swapCount") (T := .prim .uint) s rfl).view
/-- `owner`, `pendingOwner` and `paused` are the same in both. -/
structure Same (s t : St) : Prop where
  owner : owner t = owner s
  pendingOwner : pendingOwner t = pendingOwner s
  paused : paused t = paused s
theorem Same.refl (s : St) : Same s s := ⟨rfl, rfl, rfl⟩
theorem Same.trans {s t u : St} (h : Same s t) (i : Same t u) : Same s u :=
  ⟨i.owner.trans h.owner, i.pendingOwner.trans h.pendingOwner, i.paused.trans h.paused⟩
/-- A write of another variable. -/
theorem Same.set (s : St) {f : Name} {T : Ty}
    (h : Semantics.lookupBy f AmmRouterTry.vars = some T) (y : SVal T)
    (ne : f ≠ "owner" ∧ f ≠ "pendingOwner" ∧ f ≠ "paused") : Same s (SFields.set s h y) :=
  ⟨congrArg SVal.view (SFields.get_set_ne _ _ _ ne.1 _),
    congrArg SVal.view (SFields.get_set_ne _ _ _ ne.2.1 _),
    congrArg SVal.view (SFields.get_set_ne _ _ _ ne.2.2 _)⟩
theorem locked_set (s : St) (h) (b : Bool) :
    locked (SFields.set (f := "locked") (T := .prim .bool) s h (SVal.prim (p := .bool) b)) = b :=
  congrArg SVal.view (SFields.get_set_same _ _ _)
/-- `K` of the storage, and the transaction unchanged. -/
abbrev Keep {Γ : Ctx} (K : St → Prop) (x : TTx) (u : State AmmRouterTry Γ) : Prop :=
  K u.storage ∧ u.tx = x
/-- What a committed swap checked and left, by its entry state `σ` (one word, then deadline, to,
amountOutMin, amountIn) and its final storage and transaction; `K` is what the callees keep. -/
structure Checked {l : LTy} (K : St → Prop)
    (σ : State AmmRouterTry [l, .val .uint, .val .uint, .val .uint, .val .uint])
    (t : St) (x : TTx) : Prop where
  input : 0 < Rules.uintAt σ (.there (.there (.there (.there .here))))
  receiver : 0 < Rules.uintAt σ (.there (.there .here))
  inTime : σ.tx.timestamp.1 ≤ Rules.uintAt σ (.there .here)
  notPaused : paused σ.storage = false
  notLocked : locked σ.storage = false
  unlocked : locked t = false
  kept : ∃ s, K s ∧ Same s t ∧ (swapCount t).1 = ((swapCount s).1 + 1) % Semantics.uintBound
  tx : x = σ.tx
/-- Statements that write locals only, their values forgotten; both branches of an `if`. -/
local macro "locals" : tactic => `(tactic| repeat' first
  | refine Rules.decl fun _ => ?_
  | refine Rules.localWrite fun _ => ?_
  | refine Rules.branch ?_ ?_
  | exact Rules.revert
  | refine AfterC.nil ?_)
/-- `if (c) revert E();`, with the fact past it. -/
local macro "guard" h:ident : tactic =>
  `(tactic| refine Rules.guard rfl (fun _ h => nomatch h) fun $h => ?_)
/-- A call of a function that is a `try` with a clause that writes locals only: `h` proves `K`. -/
local macro "outside " K:ident h:ident hx:ident : tactic => `(tactic|
  (intro b _
   refine Rules.tryStop $h fun st nt sb r hst => ?_
   replace hst : $K st := hst
   locals <;> exact ⟨hst, $hx⟩))
/-- `_swap`: one of the two orders of the amounts, then the call. -/
local macro "pays " h:ident hx:ident : tactic => `(tactic|
  (intro b _
   refine Rules.decl fun _ => Rules.decl fun _ => Rules.branch ?_ ?_ <;> locals <;>
     exact Rules.tryStop $h fun _ _ _ _ hst => AfterC.nil (AfterC.nil ⟨hst, $hx⟩)))
open Lean Elab Meta Term in
/-- `rest% n P`: the program `P` without its first `n` statements, as the elaborator has it. -/
elab "rest% " n:num P:term : term => do
  let mut p ← whnf (← elabTerm P none)
  for _ in [0:n.getNat] do
    unless p.isAppOf ``Prog.cons do throwError "rest%: the program has fewer statements"
    p ← whnf p.getAppArgs.back!
  return p
/-- The body of `swapExactTokensForTokens`, its modifiers inlined. -/
abbrev swapBody := call_part% 2 (Fml.modal .box
  sumCall[AmmRouterTry]{ swapExactTokensForTokens } .nil .tt)
/-- The body of `quoteExactInput`, as `swapExactTokensForTokens` inlines it. -/
abbrev quoteBody := call_part% 2 (Fml.modal .box swapBody .nil .tt)
/-- A quote reads the pairs twice; `K` is owed at both calls, and a committed quote had an input. -/
theorem quoteBody_after (K : St → Prop)
    (σ : State AmmRouterTry [.val .uint, .val .uint, .val .uint]) (h : K σ.storage) :
    AfterC ⟨fun s => K s.storage, true⟩ σ quoteBody
      (fun u => Keep K σ.tx u ∧ 0 < Rules.uintAt σ (.there (.there .here))) := by
  have hx : σ.tx = σ.tx := rfl
  refine Rules.decl fun _ => Rules.decl fun _ => Rules.callR (Keep K σ.tx) ?_ ?_
  · outside K h hx
  intro u ⟨hu, hx⟩ e r he _
  refine Rules.localWrite fun _ => Rules.localWrite fun _ =>
    Rules.callR (fun u => Keep K σ.tx u ∧ 0 < Rules.uintAt σ (.there (.there .here))) ?_ ?_
  · intro b hb; cases hb
    refine Rules.guard rfl (fun _ h => nomatch h) fun h1 => ?_
    have : 0 < Rules.uintAt σ (.there (.there .here)) := Int.lt_of_lt_of_le (Rules.positive h1)
      (Int.le_of_eq (congrArg Subtype.val (he .uint (.there (.there (.there (.there .here)))))))
    locals <;> exact ⟨⟨hu, hx⟩, this⟩
  rintro u ⟨⟨hu, hx⟩, h0⟩ e r he _
  refine Rules.decl fun _ => Rules.decl fun _ => Rules.callR (Keep K σ.tx) ?_ ?_
  · outside K hu hx
  intro u ⟨hu, hx⟩ e r he _
  refine Rules.localWrite fun _ => Rules.localWrite fun _ => Rules.callR (Keep K σ.tx) ?_ ?_
  · intro b hb; locals <;> exact ⟨hu, hx⟩
  exact fun u hu _ _ _ _ => AfterC.nil ⟨hu, h0⟩
/-- The three payments, the counter and the lock: `K` is owed at each call. -/
theorem payments_after (K : St → Prop) (τ : State AmmRouterTry _) (hu : K τ.storage) :
    AfterC ⟨fun s => K s.storage, true⟩ τ (rest% 11 swapBody) (fun u =>
      (TEnv.get (.there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))) u.env :
        PrimTy.uint.Denote) = TEnv.get (.there (.there (.there (.there .here)))) τ.env ∧
      u.tx = τ.tx ∧ locked u.storage = false ∧ ∃ s, K s ∧ Same s u.storage ∧
        (swapCount u.storage).1 = ((swapCount s).1 + 1) % Semantics.uintBound) := by
  generalize ho : (TEnv.get (.there (.there (.there (.there .here)))) τ.env : PrimTy.uint.Denote) = out
  have hx : τ.tx = τ.tx := rfl
  refine Rules.decl fun _ => Rules.decl fun _ => Rules.callR (Keep K τ.tx) ?_ ?_
  · outside K hu hx
  intro u ⟨hu, hx⟩ e r he _
  replace he : TEnv.get (.there (.there (.there (.there (.there (.there .here)))))) e = out := (he _ _).trans ho
  refine Rules.decl fun _ => Rules.decl fun _ => Rules.decl fun _ => Rules.callR (Keep K τ.tx) ?_ ?_
  · pays hu hx
  intro u ⟨hu, hx⟩ e' r he' _
  replace he' : TEnv.get (.there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))) e' = out :=
    (he' _ _).trans he
  refine Rules.callR (Keep K τ.tx) ?_ ?_
  · pays hu hx
  intro u ⟨hu, hx⟩ e r he _
  replace he : TEnv.get (.there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))) e = out :=
    (he _ _).trans he'
  refine Rules.step rfl fun o ho => ?_
  obtain ⟨n, hn, ho⟩ := tbind_ok_inv ho; cases ho
  refine Rules.step rfl fun o ho => ?_; cases ho
  refine AfterC.nil ⟨he, hx, locked_set _ rfl false, u.storage, hu, ?_, ?_⟩
  · exact (Same.set u.storage (f := "swapCount") rfl _ (by decide)).trans
      (Same.set _ (f := "locked") rfl _ (by decide))
  · refine (congrArg (fun v : SVal (.prim .uint) => (show PrimTy.uint.Denote from v.view).1)
      ((SFields.get_set_ne _ _ _ (by decide) _).trans (SFields.get_set_same _ _ _))).trans ?_
    obtain ⟨w, hw, rfl⟩ := tmap_ok_inv hn
    exact Rules.bumped rfl hw
/-- The body of a swap from its entry state `σ` (result, deadline, to, amountOutMin, amountIn). -/
theorem swapBody_after (K : St → Prop)
    (σ : State AmmRouterTry [.val .uint, .val .uint, .val .uint, .val .uint, .val .uint])
    (enter : ∀ s, Same σ.storage s → locked s = true → K s) :
    AfterC ⟨fun s => K s.storage, true⟩ σ swapBody (fun u =>
      Rules.uintAt σ (.there (.there (.there .here))) ≤ Rules.uintAt u
        (.there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))) ∧
      Checked K σ u.storage u.tx) := by
  have hx : σ.tx = σ.tx := rfl
  refine Rules.declVal fun v hv => ?_; cases hv
  guard h1
  replace h1 : σ.tx.timestamp.1 ≤ Rules.uintAt σ (.there .here) := by have := Rules.inTime h1; exact this
  guard h2
  replace h2 : paused σ.storage = false := Except.ok.inj h2
  guard h3
  replace h3 : locked σ.storage = false := Except.ok.inj h3
  refine Rules.step rfl fun o ho => ?_; cases ho
  guard h4
  replace h4 : 0 < Rules.uintAt σ (.there (.there .here)) := by have := Rules.positive h4; exact this
  have hk := enter _ (Same.set σ.storage (f := "locked") (T := .prim .bool) rfl
    (SVal.prim (p := .bool) true) (by decide)) (locked_set _ rfl true)
  refine Rules.decl fun _ => Rules.callR
    (fun u => Keep K σ.tx u ∧ 0 < Rules.uintAt σ (.there (.there (.there (.there .here))))) ?_ ?_
  · intro a ha; cases ha; exact quoteBody_after K _ hk
  rintro u ⟨⟨hu, hx⟩, h0⟩ e r he _
  refine Rules.localWrite fun _ => Rules.localWrite fun out => ?_
  guard h5
  have hm : Rules.uintAt σ (.there (.there (.there .here))) ≤ out.1 := Int.le_trans (Int.le_of_eq
    (congrArg Subtype.val (he .uint (.there (.there (.there (.there (.there .here)))))).symm)) (Rules.least h5)
  refine (payments_after K _ hu).mono ?_
  rintro w ⟨ho, hx', hl, hk⟩
  exact ⟨Int.le_trans hm (Int.le_of_eq (congrArg Subtype.val ho.symm)),
    h0, h4, h1, h2, h3, hl, hk, hx'.trans hx⟩

/-- Every committed swap, whatever the pairs and the token do between, `K` alone owed to them. -/
theorem swap_after (K : St → Prop) (σ : State AmmRouterTry _)
    (enter : ∀ s, Same σ.storage s → locked s = true → K s) :
    AfterC ⟨fun s => K s.storage, true⟩ σ sumCall[AmmRouterTry]{ swapExactTokensForTokens }
      (fun t => Rules.uintAt σ (.there (.there (.there .here))) ≤ Rules.uintAt t (.there .here) ∧
        Checked K σ t.storage t.tx ∧
        (∀ p (i : Idx _ (.val p)), TEnv.get (.there (.there i)) t.env = TEnv.get i σ.env) ∧
        ∀ i : Idx _ .old, (TEnv.get (.there (.there i)) t.env : St) = TEnv.get i σ.env) := by
  refine Rules.decl fun _ => Rules.call fun a ha => ?_; cases ha
  refine (swapBody_after K _ enter).mono ?_
  rintro w ⟨hm, hc⟩ e he ho
  refine Rules.localVal fun v hv => ?_; cases hv
  exact AfterC.nil ⟨hm, ⟨hc.1, hc.2, hc.3, hc.4, hc.5, hc.6, hc.7, hc.8⟩,
    fun p i => he p (.there i), fun i => ho (.there i)⟩
/-- **The source specification of the swap, valid over runs without callbacks**: `sol_prove` runs out
of its budget on the same formula. -/
theorem swap_spec : ⊨ᶠ spec!{ swapExactTokensForTokens } := by
  intro σ a m t d _
  refine Rules.snapshot (Rules.box rfl fun o ho => ?_)
  obtain ⟨hm, hc, he, hold⟩ := (swap_after (fun s => Same σ.storage s) _ (fun _ h _ => h)).run o ho
  obtain ⟨s, h1, h2, _⟩ := hc.kept; have h3 := h1.trans h2
  have hO : (TEnv.get (.there (.there .here)) o.st.env : St) = σ.storage := hold .here
  have rd {b : Bool} (h : b = false) : ¬ b = true := h ▸ Bool.false_ne_true
  refine ⟨⟨⟨?_, ?_⟩, fun h => ?_⟩, ⟨⟨?_, fun h => ?_⟩, fun h => ?_⟩, ⟨⟨fun h => ?_, fun h => ?_⟩, ?_⟩, ?_⟩
  · refine (holds_eq_of_eval rfl rfl).2 (decide_eq_true ?_)
    exact Int.le_trans (Int.le_of_eq (congrArg Subtype.val (he .uint (.there (.there (.there .here)))))) hm
  · refine (holds_eq_of_eval rfl rfl).2 (decide_eq_true ?_)
    exact Int.lt_of_lt_of_le hc.input
      (Int.le_of_eq (congrArg Subtype.val (he .uint (.there (.there (.there (.there .here)))))).symm)
  · have h0 := (congrArg Subtype.val (he .uint (.there (.there .here)))).symm.trans
      (congrArg Subtype.val ((holds_eq_of_eval rfl rfl).1 h))
    exact absurd h0 (Int.ne_of_gt hc.receiver)
  · refine (holds_eq_of_eval rfl rfl).2 (decide_eq_true ?_)
    exact Int.le_trans (Int.le_of_eq (congrArg (fun x : TTx => x.timestamp.1) hc.tx))
      (Int.le_trans hc.inTime (Int.le_of_eq (congrArg Subtype.val (he .uint (.there .here))).symm))
  · exact rd hc.notPaused ((congrArg paused hO).symm.trans ((holds_eq_of_eval rfl rfl).1 h))
  · exact rd hc.notLocked ((congrArg locked hO).symm.trans ((holds_eq_of_eval rfl rfl).1 h))
  · exact rd hc.unlocked ((holds_eq_of_eval rfl rfl).1 h)
  · exact rd (h3.paused.trans hc.notPaused) ((holds_eq_of_eval rfl rfl).1 h)
  · exact (holds_eq_of_eval rfl rfl).2 (h3.owner.trans (congrArg owner hO).symm)
  · exact (holds_eq_of_eval rfl rfl).2 (h3.pendingOwner.trans (congrArg pendingOwner hO).symm)
/-- A state under which a swap of 1000 through pairs of a million commits: 996 at the middle, 992 out. -/
def world : State AmmRouterTry [.old, .val .uint, .val .uint, .val .uint, .val .uint] :=
  let w (n : Int) (h : PrimTy.uint.inRange n = true := by decide) : PrimTy.uint.Denote := ⟨n, h⟩
  let set (s : St) (f) (h : Semantics.lookupBy f AmmRouterTry.vars = some (.prim .uint)) (n) : St :=
    SFields.set s h (.prim (p := .uint) n)
  let s := set (set (set (.init _) "tokenA" rfl (w 1)) "pairAB" rfl (w 2)) "pairBC" rfl (w 3)
  { storage := s, H := [], heap := Heap.empty, env := (s, w 5, w 9, w 990, w 1000, ())
    tx := { msgSender := w 7, selfAddress := w 8, timestamp := w 4, ext := [
      (⟨w 2, "getReserves", []⟩, .ok [w 1000000, w 1000000, w 0]),
      (⟨w 3, "getReserves", []⟩, .ok [w 1000000, w 1000000, w 0]),
      (⟨w 1, "transferFrom", [.uint (w 7), .uint (w 2), .uint (w 1000)]⟩, .ok [w 1]),
      (⟨w 2, "swap", [.uint (w 996), .uint (w 0), .uint (w 3)]⟩, .ok []),
      (⟨w 3, "swap", [.uint (w 992), .uint (w 0), .uint (w 9)]⟩, .ok [])] } }
/-- **The swap can succeed**: neither theorem is about a function that always reverts. -/
example : (Prog.run world sumCall[AmmRouterTry]{ swapExactTokensForTokens }).toOption.map
    (fun o => Rules.uintAt o.st (.there .here)) = some 992 := by decide +kernel

end Solidity.Examples.Stress.AmmRouter
