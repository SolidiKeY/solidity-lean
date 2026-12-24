import Solidity.Examples.Benchmark.TokenExtensions.RoleMint
import Solidity.Examples.TotalSpecs.Support
/-!
# Total specifications of role-gated granting and minting

`grantRole`, `_mint` and `mint` of the port `Benchmark/TokenExtensions/RoleMint.lean`: each
returns with the promised state exactly where its `requires` holds, and reverts elsewhere.

* `grantRole_total`: the caller has the admin role of the granted one.
* `mintCore_total`: the receiver is not zero and the new supply is a word. The credit is
  unchecked, so both word cases of the balance are in `ensures`.
* `mint_total`: both conditions of `_mint`, and the caller has the minter role.
* `grant_then_mint`: with `total_contract`, a caller with the admin role of the minter role grants
  itself that role and mints, at the diamond.
* `mint_port`: the port's obligation `mint_obligation`, by the same reading of the credit
  (`credit_cases`). `_mint`'s is `Benchmark.LeafExport.RoleMint.mint_proved`.
* `mint_not_total_without_role`: without the role condition no `ensures` and frame give a total
  specification of `mint`.

`TotalSpec.ofValid'` covers bodies without calls and branches, so `RevertOnly` below reads the
halting of these inlined bodies.
-/

namespace Solidity.Examples.TotalSpecs.RoleMint

open Solidity.Examples.Benchmark.TokenExtensions.RoleMint
open scoped Scoped

section General
variable {C : Contract} {Γ Γ₁ Γ₂ Γ' rs ps Γf : Ctx}

/-- A step that halts only by a revert. -/
def RevertOnly (s : TStep C Γ Γ₁) : Prop := ∀ σ, (s σ).RevertOnly

theorem RevertOnly.seq {s : TStep C Γ Γ₁} {P : TStep C Γ₁ Γ₂} (hs : RevertOnly s)
    (hP : RevertOnly P) : RevertOnly (TRun.seq s P) := by
  intro σ; have h := hs σ; unfold TRun.seq; revert h
  cases s σ with
  | ok o => exact fun _ => (hP o.st).map' _
  | error e => intro h e' he; cases he; exact h _ rfl

theorem RevertOnly.call {args : Args C Γ ps} {ret : CallRet Γ rs Γ'} {h : Ext (rs ++ ps) Γf}
    {b : TStep C (rs ++ ps) Γf} (hb : RevertOnly b) : RevertOnly (TRun.call args ret h b) :=
  fun σ => (Args.evalT_revertOnly σ args).bind fun _ => (hb _).bind fun _ => .ok _

theorem RevertOnly.ite {c : Val C Γ .bool} {h₁ : Ext Γ Γ₁} {h₂ : Ext Γ Γ₂} {a : TStep C Γ Γ₁}
    {b : TStep C Γ Γ₂} (ha : RevertOnly a) (hb : RevertOnly b) :
    RevertOnly (TRun.ite c h₁ a h₂ b) := by
  intro σ; refine (Val.evalT_revertOnly σ c).bind fun v => ?_
  split
  · exact (ha σ).map' _
  · exact (hb σ).map' _

theorem RevertOnly.assign {T : Ty} {l : Loc C Γ T} {r : Src C Γ T} :
    RevertOnly (TRun.assign l r) :=
  fun σ => (Src.valueT_revertOnly σ r).bind fun _ => (Loc.resolveT_revertOnly σ l).bind fun _ =>
    (TRes.RevertOnly.ofOpt _).bind fun _ => .ok _

theorem RevertOnly.nil : RevertOnly (TRun.nil (C := C) (Γ := Γ)) := fun _ => .ok _

theorem RevertOnly.declLocal {p : PrimTy} : RevertOnly (TRun.declLocal (C := C) (Γ := Γ) p none) :=
  fun _ => .ok _

theorem RevertOnly.stmt {s : Stmt C Γ Γ₁} (h : s.revOnly = true) : RevertOnly s.runC := by
  rw [← Stmt.runR_eq]; exact Stmt.run_revertOnly s h

theorem RevertOnly.assignLocal {p : PrimTy} {i : Idx Γ (.val p)} {r : Val C Γ p} :
    RevertOnly (TRun.assignLocal i r) := RevertOnly.stmt (s := .assignLocal i r) rfl

theorem RevertOnly.require {c : Val C Γ .bool} : RevertOnly (TRun.require c) :=
  RevertOnly.stmt (s := .require c) rfl

theorem RevertOnly.opAssign {op : BinOp} {p : PrimTy} {l : OpLoc C Γ p} {r : Val C Γ p} :
    RevertOnly (TRun.opAssign op l r) := fun σ =>
  (Val.evalT_revertOnly σ r).bind (OpLoc.storeT_revertOnly σ op l)

/-- A body of assignments, `require`, branches and calls halts only by a revert. -/
macro "revert_only" : tactic => `(tactic|
  (simp only [Prog.runC, Stmt.runC]
   repeat first
     | with_reducible exact RevertOnly.nil | with_reducible exact RevertOnly.declLocal | with_reducible exact RevertOnly.assignLocal
     | with_reducible exact RevertOnly.require | with_reducible exact RevertOnly.opAssign | with_reducible exact RevertOnly.assign
     | with_reducible apply RevertOnly.seq | with_reducible apply RevertOnly.call | with_reducible apply RevertOnly.ite))

/-- The parts of a specification proved apart: at the diamond, and at the box. -/
theorem normalOf {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf} {req : Fml C ps}
    {a b c : Fml C (rs ++ (Olds ++ ps))} (hd : FunContract ret body req a .diamond)
    (hb : FunContract ret body req b .box) (h : ∀ τ, holds τ a → holds τ b → holds τ c) :
    FunContract ret body req c .diamond := by
  intro σ hσ
  have h₁ := hd σ hσ; have h₂ := hb σ hσ
  revert h₁ h₂
  cases Prog.run (ret.enterT σ).st body with
  | ok o => exact fun h₁ h₂ => ⟨h _ h₁.1 h₂.1, nofun⟩
  | error e => exact fun h₁ _ => h₁

/-- A total specification of a function without results, at a call from any context: the diamond
contract, and the box one of `false` where `requires` fails, of a body that halts only by a revert. -/
theorem ofContracts {Δ : Ctx} {body : Prog C ([] ++ ps) Γf} {req : Fml C ps}
    {ens frame : Fml C ([] ++ (Olds ++ ps))} (hb : RevertOnly body.runC)
    (hn : FunContract (CallRet.none (Γ := Δ)) body req (.and ens frame) .diamond)
    (hr : FunContract (CallRet.none (Γ := Δ)) body (.not req) .ff .box) :
    TotalSpec (CallRet.none (Γ := Γ)) body req ens frame := by
  refine ⟨hn, fun σ hn => ?_⟩
  have h' := hr σ hn
  have hr : (Prog.run ((CallRet.none (Γ := Γ)).enterT σ).st body).RevertOnly := by
    unfold Prog.run; rw [Prog.runR_eq]; exact hb _
  change Modality.box.afterRunTR _ ((Prog.run ((CallRet.none (Γ := Γ)).enterT σ).st body).map _) at h'
  revert h' hr
  cases Prog.run ((CallRet.none (Γ := Γ)).enterT σ).st body with
  | ok o => exact fun _ h' => absurd h'.1 (fun hf => hf trivial)
  | error e => exact fun hr _ => ⟨e, rfl, .inl (hr e rfl)⟩

/-- Where `requires` fails, a total specification is a box contract of `false`. -/
theorem revertContract {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf} {req : Fml C ps}
    {ens frame : Fml C (rs ++ (Olds ++ ps))} (h : TotalSpec ret body req ens frame) :
    FunContract ret body (.not req) .ff .box := by
  intro σ hσ
  obtain ⟨e, he, hr⟩ := h.revert σ hσ
  rw [he]; exact Modality.afterRunTR_box_of_revert hr

/-- A conjunction under a context, its parts apart. -/
theorem validAnd (H : Hyps C [] Γ) {φ ψ : Fml C Γ} (h₁ : Fml.Valid (H.wrap φ))
    (h₂ : Fml.Valid (H.wrap ψ)) : Fml.Valid (H.wrap (.and φ ψ)) :=
  fun σ => H.wrap_and (χ := .and φ ψ) (fun _ a b => And.intro a b) σ (h₁ σ) (h₂ σ)

/-- A call's `requires`, its parts apart. -/
theorem preAnd (H : Hyps C [] Γ) {args : Args C Γ ps} {φ ψ : Fml C ps} {m : Modality}
    (h₁ : Fml.Valid (H.wrap (Fml.callPre args φ m))) (h₂ : Fml.Valid (H.wrap (Fml.callPre args ψ m))) :
    Fml.Valid (H.wrap (Fml.callPre args (.and φ ψ) m)) := fun σ =>
  H.wrap_and (χ := Fml.callPre args (.and φ ψ) m) (fun τ a b => by
    unfold Fml.callPre at a b ⊢
    rw [holds_modal_iff] at a b ⊢
    refine ⟨?_, a.2⟩
    have a := a.1; have b := b.1; revert a b
    split
    all_goals first | exact fun a b => And.intro a b | exact fun a _ => a) σ (h₁ σ) (h₂ σ)

/-- A total specification with a weaker `ensures`, at a body with other hidden names: the second
call of a program is inlined with fresh ones, which the semantics does not read. -/
theorem reuse {b b' : Prog C ([] ++ ps) Γf}
    {req : Fml C ps} {ens frame ens' : Fml C ([] ++ (Olds ++ ps))}
    (h : TotalSpec (CallRet.none (Γ := Γ)) b req ens frame)
    (he : ∀ τ, holds τ ens → holds τ frame → holds τ ens')
    (hr : b.runC = b'.runC) (hx : b.ext = b'.ext) :
    TotalSpec (CallRet.none (Γ := Γ)) b' req ens' .tt := by
  have hr' : ∀ σ, Prog.run σ b' = Prog.run σ b := fun σ => by
    unfold Prog.run; rw [Prog.runR_eq, Prog.runR_eq, hr]
  exact ⟨normalOf (fun σ hσ => by rw [hr', ← hx]; exact h.normal σ hσ)
    (fun σ hσ => by rw [hr', ← hx]; exact h.box σ hσ)
    fun τ (a : holds τ (.and ens frame)) _ => ⟨he τ a.1 a.2, trivial⟩,
    fun σ hσ => by rw [hr']; exact h.revert σ hσ⟩

open Lean Elab Tactic Meta Term in
/-- `at_context f`: `apply f H`, `H` the context of the goal `⊨ᶠ φ` up to its first modality or
connective. -/
elab "at_context " f:term : tactic => withMainContext do
  let ty ← whnfR (← instantiateMVars (← (← getMainGoal).getType))
  let_expr Fml.Valid C φ := ty | throwError "at_context: expected a goal `⊨ᶠ φ`, scoped"
  let nil := ctxE []
  let (H, _, _) ← Contract.peel C (mkApp2 (mkConst ``Hyps.nil) C nil) nil φ
  let H ← Term.exprToSyntax H
  evalTactic (← `(tactic| apply $f $H <;> dsimp only [Hyps.wrap]))

end General

local instance : InContract := ⟨RoleMint⟩

/-- The calls whose inlined bodies the specifications are about. -/
def grantRoleCall : Fml RoleMint [] := dl!{ [ grantRole(role, account); ] true }
def mintCoreCall : Fml RoleMint [] := dl!{ [ _mint(account, amount); ] true }
def mintCall : Fml RoleMint [] := dl!{ [ mint(to, amount); ] true }


/-- `requires` of `_mint(se1, se2)`: a nonzero receiver, and a new supply that is a word. -/
abbrev mintReq : Fml RoleMint [.val .uint, .val .uint] := cdlIn![uint se1, uint se2]{
  se1 != 0 ∧ _totalSupply <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 }
/-- The supply grows by the amount. -/
abbrev supplyEns : Fml RoleMint (Olds ++ [.val .uint, .val .uint]) := cdlIn![uint se1, uint se2, old, oldNet]{
  find(storage, _totalSupply) = find(old, _totalSupply) + se2 }
/-- The credit, where the new balance is a word and where it wraps. -/
abbrev creditEns : Fml RoleMint (Olds ++ [.val .uint, .val .uint]) := cdlIn![uint se1, uint se2, old, oldNet]{
  (find(old, _balances[se1]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 →
    find(storage, _balances[se1]) = find(old, _balances[se1]) + se2) ∧
  (find(old, _balances[se1]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 →
    find(storage, _balances[se1]) = find(old, _balances[se1]) - (115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2) - 1) }
/-- The credit as the body writes it. -/
abbrev creditW : Fml RoleMint (Olds ++ [.val .uint, .val .uint]) := cdlIn![uint se1, uint se2, old, oldNet]{
  find(storage, _balances[se1]) = find(old, _balances[se1]) +% se2 }
/-- Every other balance, every membership and every admin role are kept. -/
abbrev mintFrame : Fml RoleMint (Olds ++ [.val .uint, .val .uint]) := cdlIn![uint se1, uint se2, old, oldNet]{
  (∀ uint a; (a != se1 → find(storage, _balances[a]) = find(old, _balances[a]))) ∧
  (∀ uint r; ∀ uint a; find(storage, _members[r][a]) = find(old, _members[r][a])) ∧
  (∀ uint r; find(storage, _admin[r]) = find(old, _admin[r])) ∧
  find(storage, _minterRole) = find(old, _minterRole) }
/-- The caller has the minter role. -/
abbrev minterReq : Fml RoleMint [.val .uint, .val .uint] := cdlIn![uint se1, uint se2]{
  _members[_minterRole][msg.sender] == true }
/-- `requires` of `grantRole(se1, se2)`: the caller has the admin role of `se1`. -/
abbrev grantReq : Fml RoleMint [.val .uint, .val .uint] := cdlIn![uint se1, uint se2]{
  _members[_admin[se1]][msg.sender] == true }
/-- The account is a member. -/
abbrev grantEns : Fml RoleMint (Olds ++ [.val .uint, .val .uint]) := cdlIn![uint se1, uint se2, old, oldNet]{
  _members[se1][se2] == true }
/-- Every membership but `(se1, se2)`, every admin role, the supply and every balance are kept. -/
abbrev grantFrame : Fml RoleMint (Olds ++ [.val .uint, .val .uint]) := cdlIn![uint se1, uint se2, old, oldNet]{
  (∀ uint r; (r != se1 → ∀ uint a; find(storage, _members[r][a]) = find(old, _members[r][a]))) ∧
  (∀ uint r; ∀ uint a; (a != se2 → find(storage, _members[r][a]) = find(old, _members[r][a]))) ∧
  (∀ uint r; find(storage, _admin[r]) = find(old, _admin[r])) ∧
  find(storage, _minterRole) = find(old, _minterRole) ∧
  find(storage, _totalSupply) = find(old, _totalSupply) ∧
  (∀ uint a; find(storage, _balances[a]) = find(old, _balances[a])) }

/-! ## The wrapping credit -/

/-- A wrapping sum on values, in both cases of the carry; `m` is the largest word. -/
theorem word_cases {o a n m : PrimTy.uint.Denote} (hm : m.val = 115792089237316195423570985008687907853269984665640564039457584007913129639935)
    (h : some n = BinOp.evalT .addW rfl o a) :
    ((BinOp.evalT .sub rfl m a).bind (fun x => BinOp.evalT .le rfl o x) = some true → some n = BinOp.evalT .add rfl o a) ∧
    ((BinOp.evalT .sub rfl m a).bind (fun x => BinOp.evalT .gt rfl o x) = some true →
      some n = ((BinOp.evalT .sub rfl m a).bind fun x => BinOp.evalT .sub rfl o x).bind
        fun x => BinOp.evalT .sub rfl x (PrimTy.uint.ofLit 1 rfl)) := by
  obtain ⟨o, ho'⟩ := o; obtain ⟨a, ha'⟩ := a; obtain ⟨n, hn⟩ := n; obtain ⟨m, hm'⟩ := m
  have ho : 0 ≤ o ∧ o < ((2 ^ 256 : Nat) : Int) := by simpa [PrimTy.inRange] using ho'
  have ha : 0 ≤ a ∧ a < ((2 ^ 256 : Nat) : Int) := by simpa [PrimTy.inRange] using ha'
  have k {x : Int} (h : 0 ≤ x ∧ x < ((2 ^ 256 : Nat) : Int)) : PrimTy.uint.ofInt? x = some ⟨x, Decide.uint_inRange h.1 h.2⟩ :=
    Decide.uint_ofInt?_eq h.1 h.2
  have hb : 0 ≤ (o + a) % Semantics.uintBound ∧ (o + a) % Semantics.uintBound < ((2 ^ 256 : Nat) : Int) :=
    ⟨Int.emod_nonneg _ (by unfold Semantics.uintBound; omega),
            Int.emod_lt_of_pos _ (by unfold Semantics.uintBound; omega)⟩
  have h : n = (o + a) % Semantics.uintBound := congrArg Subtype.val (Option.some.inj (h.trans (k hb)))
  change m = _ at hm
  have e : BinOp.evalT (p := .uint) .sub rfl ⟨m, hm'⟩ ⟨a, ha'⟩ = some _ := k (x := m - a) (by omega)
  rw [e]
  simp only [Semantics.uintBound] at h
  constructor <;> intro hc
  · have hc : o ≤ m - a := of_decide_eq_true (Option.some.inj hc)
    refine Eq.symm ((k (x := o + a) (by omega)).trans (congrArg some (Subtype.ext ?_))); show o + a = n; omega
  · have hc : m - a < o := of_decide_eq_true (Option.some.inj hc)
    rw [Option.bind_some, show BinOp.evalT (p := .uint) .sub rfl ⟨o, ho'⟩ ⟨m - a, _⟩ = some _ from
      k (x := o - (m - a)) (by omega)]
    refine Eq.symm ((k (x := o - (m - a) - 1) (by omega)).trans (congrArg some (Subtype.ext ?_)))
    show o - (m - a) - 1 = n; omega

/-- The largest word less `a`. -/
abbrev room {Γ : Ctx} (a : Tm RoleMint Γ (.val .uint)) : Tm RoleMint Γ (.val .uint) :=
  .app2 (.binop .sub rfl) (.app0 (.lit (PrimTy.uint.ofLit 115792089237316195423570985008687907853269984665640564039457584007913129639935 rfl))) a
/-- `n` is `o + a` where that is a word. -/
abbrev fits {Γ : Ctx} (n o a : Tm RoleMint Γ (.val .uint)) : Fml RoleMint Γ :=
  .imp (.eq (.app2 (.binop .le rfl) o (room a)) (.app0 (.lit true))) (.eq n (.app2 (.binop .add rfl) o a))
/-- `n` is `o - (MAX - a) - 1` where `o + a` is no word. -/
abbrev wraps {Γ : Ctx} (n o a : Tm RoleMint Γ (.val .uint)) : Fml RoleMint Γ :=
  .imp (.eq (.app2 (.binop .gt rfl) o (room a)) (.app0 (.lit true)))
    (.eq n (.app2 (.binop .sub rfl) (.app2 (.binop .sub rfl) o (room a)) (.app0 (.lit (PrimTy.uint.ofLit 1 rfl)))))

/-- `n = o +% a` gives both word cases. -/
theorem credit_cases {Γ : Ctx} {τ : State RoleMint Γ} {n o a : Tm RoleMint Γ (.val .uint)}
    (h : holds τ (.eq n (.app2 (.binop .addW rfl) o a))) : holds τ (.and (fits n o a) (wraps n o a)) := by
  simp only [holds, Tm.denote, Op2.denote, Op0.denote, binopT, BinOp.shortT] at h ⊢
  revert h
  generalize n.denote τ = n; generalize o.denote τ = o; generalize a.denote τ = a
  intro h
  cases o with
  | none => exact ⟨nofun, nofun⟩
  | some o =>
    cases a with
    | none => exact ⟨nofun, nofun⟩
    | some a =>
      cases n with
      | none =>
        have hb : 0 ≤ (o.1 + a.1) % Semantics.uintBound ∧ (o.1 + a.1) % Semantics.uintBound <
            ((2 ^ 256 : Nat) : Int) :=
          ⟨Int.emod_nonneg _ (by unfold Semantics.uintBound; omega),
            Int.emod_lt_of_pos _ (by unfold Semantics.uintBound; omega)⟩
        cases h.trans (Decide.uint_ofInt?_eq hb.1 hb.2)
      | some n =>
        exact word_cases (m := PrimTy.uint.ofLit 115792089237316195423570985008687907853269984665640564039457584007913129639935 rfl) rfl h

/-- The port's clauses, from the credit as the body writes it. -/
theorem creditLeaf {Γ : Ctx} (H : Hyps RoleMint [] Γ) {A B E : Fml RoleMint Γ} {n o a : Tm RoleMint Γ (.val .uint)}
    (h : Fml.Valid (H.wrap (.and A (.and B (.and (.eq n (.app2 (.binop .addW rfl) o a)) E))))) :
    Fml.Valid (H.wrap (.and A (.and B (.and (fits n o a) (.and (wraps n o a) E))))) :=
  fun σ => H.wrap_mono (ψ := .and A (.and B (.and (fits n o a) (.and (wraps n o a) E)))) (fun τ (h : holds τ (.and A (.and B (.and (.eq n (.app2 (.binop .addW rfl) o a)) E)))) =>
    ⟨h.1, h.2.1, (credit_cases h.2.2.1).1, (credit_cases h.2.2.1).2, h.2.2.2⟩) σ (h σ)

/-! ## `grantRole` -/

theorem grantRole_normal : ⊨ᶠ Fml.allArgs (call_part% 0 grantRoleCall) (FunContract.obligation (call_part% 1 grantRoleCall)
    (call_part% 2 grantRoleCall) grantReq (.and grantEns grantFrame) .diamond) := by
  sol_prove
theorem grantRole_revert : ⊨ᶠ Fml.allArgs (call_part% 0 grantRoleCall) (FunContract.obligation (call_part% 1 grantRoleCall)
    (call_part% 2 grantRoleCall) (.not grantReq) .ff .box) := by
  sol_prove

/-- `grantRole(role, account)`, exactly where the caller has the admin role of `role`: the account
is a member, and every other membership, every admin role, the supply and every balance are kept. -/
theorem grantRole_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 grantRoleCall) grantReq grantEns grantFrame :=
  ofContracts (by revert_only) (FunContract.ofValid' grantRole_normal) (FunContract.ofValid' grantRole_revert)

/-! ## `_mint` -/

theorem mintCore_box : ⊨ᶠ Fml.allArgs (call_part% 0 mintCoreCall) (FunContract.obligation (call_part% 1 mintCoreCall)
    (call_part% 2 mintCoreCall) .tt (.and (.and supplyEns creditW) mintFrame) .box) := by
  sol_prove
theorem mintCore_returns : ⊨ᶠ Fml.allArgs (call_part% 0 mintCoreCall) (FunContract.obligation (call_part% 1 mintCoreCall)
    (call_part% 2 mintCoreCall) mintReq .tt .diamond) := by
  sol_symex; sol_close
theorem mintCore_revert : ⊨ᶠ Fml.allArgs (call_part% 0 mintCoreCall) (FunContract.obligation (call_part% 1 mintCoreCall)
    (call_part% 2 mintCoreCall) (.not mintReq) .ff .box) := by
  sol_symex; sol_close

/-- The box contract's clauses, its credit read in both word cases. -/
theorem mint_clauses {τ : State RoleMint (Olds ++ [.val .uint, .val .uint])}
    (h : holds τ (.and (.and supplyEns creditW) mintFrame)) :
    holds τ (.and (.and supplyEns creditEns) mintFrame) := ⟨⟨h.1.1, credit_cases h.1.2⟩, h.2⟩

/-- `_mint(account, amount)`, exactly where the account is not zero and the new supply is a word:
the supply and the credit in both word cases; every other balance and all roles are kept. -/
theorem mintCore_total {Γ : Ctx} : TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 mintCoreCall)
    mintReq (.and supplyEns creditEns) mintFrame :=
  ofContracts (by revert_only)
    (normalOf (FunContract.ofValid' mintCore_returns)
      (fun σ _ => FunContract.ofValid' mintCore_box σ trivial) fun _ _ h => mint_clauses h)
    (FunContract.ofValid' mintCore_revert)

/-! ## `mint` -/

theorem mint_box : ⊨ᶠ Fml.allArgs (call_part% 0 mintCall) (FunContract.obligation (call_part% 1 mintCall)
    (call_part% 2 mintCall) .tt (.and (.and supplyEns creditW) mintFrame) .box) := by
  sol_prove
theorem mint_returns : ⊨ᶠ Fml.allArgs (call_part% 0 mintCall) (FunContract.obligation (call_part% 1 mintCall)
    (call_part% 2 mintCall) (.and minterReq mintReq) .tt .diamond) := by
  iterate 18 sol_step
  at_context validAnd
  · total_contract .nonpayable (reuse (ens' := .tt) mintCore_total (fun _ _ _ => trivial) rfl rfl)
    · sol_prove
    · sol_symex; sol_close
  · sol_prove
theorem mint_revert : ⊨ᶠ Fml.allArgs (call_part% 0 mintCall) (FunContract.obligation (call_part% 1 mintCall)
    (call_part% 2 mintCall) (.not (.and minterReq mintReq)) .ff .box) := by
  iterate 18 sol_step
  at_context validAnd
  · at_context fun H => useContractC_of_valid (H := H) (μ := .nonpayable) (revertContract mintCore_total)
    · sol_symex; sol_close
    · sol_symex; sol_close
  · sol_prove

/-- `mint(to, amount)`, exactly where the caller has the minter role and `_mint`'s `requires`
holds: `_mint`'s `ensures` and frame. -/
theorem mint_total {Γ : Ctx} : TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 mintCall)
    (.and minterReq mintReq) (.and supplyEns creditEns) mintFrame :=
  ofContracts (by revert_only)
    (normalOf (FunContract.ofValid' mint_returns)
      (fun σ _ => FunContract.ofValid' mint_box σ trivial) fun _ _ h => mint_clauses h)
    (FunContract.ofValid' mint_revert)

/-- The port's obligation for `mint`, every clause as written there. -/
theorem mint_port : ⊢ mint_obligation := by
  sol_prove
  sol_leaf_keep
  at_context creditLeaf
  sol_prove

/-! ## A client -/

/-- What the client reads of `grantRole`: a grant of the minter role reaches the account. -/
abbrev grantRead : Fml RoleMint (Olds ++ [.val .uint, .val .uint]) := cdlIn![uint se1, uint se2, old, oldNet]{
  (se1 = find(old, _minterRole) → _members[_minterRole][se2] == true) ∧
  find(storage, _totalSupply) = find(old, _totalSupply) }
/-- What the client reads of `mint`: the supply, and that a minter stays one. -/
abbrev mintRead : Fml RoleMint (Olds ++ [.val .uint, .val .uint]) := cdlIn![uint se1, uint se2, old, oldNet]{
  find(storage, _totalSupply) = find(old, _totalSupply) + se2 ∧
  (find(old, _members[find(old, _minterRole)][msg.sender]) = true →
    find(storage, _members[find(storage, _minterRole)][msg.sender]) = true) }

theorem grantRead_of {τ : State RoleMint (Olds ++ [.val .uint, .val .uint])} (e : holds τ grantEns)
    (f : holds τ grantFrame) : holds τ grantRead := by
  refine ⟨?_, f.2.2.2.2.1⟩
  have f := f.2.2.2.1
  simp only [holds, Tm.denote] at e f ⊢
  intro h; rw [f, ← h]; exact e

theorem mintRead_of {τ : State RoleMint (Olds ++ [.val .uint, .val .uint])}
    (e : holds τ (.and supplyEns creditEns)) (f : holds τ mintFrame) : holds τ mintRead := by
  refine ⟨e.1, ?_⟩
  have q := f.2.2.2; have g := f.2.1
  simp only [holds, Tm.denote, Op2.denote, Op0.denote] at q g ⊢
  rw [q]; exact fun h => (g _ _).trans h

/-- Under `_mint`'s bounds, a caller with the admin role of the minter role grants itself the
minter role and then mints; both calls return, the supply grows and the caller is a minter. -/
theorem grant_then_mint : ⊨ᶠ dl!{
    _members[_admin[_minterRole]][msg.sender] == true ∧ to != 0 ∧ t == _totalSupply ∧
      t <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount →
    ⟨ grantRole(_minterRole, msg.sender); mint(to, amount); ⟩
      (_totalSupply == t + amount ∧ _members[_minterRole][msg.sender] == true) } := by
  total_contract .nonpayable (reuse grantRole_total (fun _ => grantRead_of) (by rfl) (by rfl))
  · sol_prove
  · iterate 5 sol_step
    total_contract .nonpayable (reuse mint_total (fun _ => mintRead_of) (by rfl) (by rfl))
    · refine preAnd _ ?_ ?_
      · sol_symex; sol_close
      · sol_symex; sol_close
    · sol_symex; sol_close

/-! ## Control -/

/-- The fresh state, entered by `mint(1, 0)`: nobody has a role. -/
def outsider : State RoleMint [.val .uint, .val .uint] :=
  (State.init RoleMint).withEnv (⟨0, by decide⟩, ⟨1, by decide⟩, ())

theorem outsider_bounds : holds outsider mintReq := by
  have h₁ : ¬ holds outsider cdlIn![uint se1, uint se2]{ se1 == 0 } :=
    fun h => absurd (Option.some.inj h) (by decide)
  have h₂ : holds outsider cdlIn![uint se1, uint se2]{
      _totalSupply <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 } := by simp only [holds]; rfl
  exact ⟨h₁, h₂⟩

theorem outsider_no_minter : ¬ holds outsider minterReq := by
  intro h
  have e : (Tm.denote outsider (.app2 .find (.app0 .storage) (.app2 (.at .map) (.app2 (.at .map) (.app0 (.root "_members" rfl))
    (.app2 .find (.app0 .storage) (.app0 (.root "_minterRole" rfl)))) (.app0 (.env .msgSender)))) : Option Bool) = some false := by
    first | rfl | (decide +kernel)
  cases e.symm.trans h

/-- Without the role condition `mint` has no total specification: `outsider` meets `_mint`'s
bounds, and the call reverts there. -/
theorem mint_not_total_without_role (ens frame : Fml RoleMint (Olds ++ [.val .uint, .val .uint])) :
    ¬ TotalSpec (CallRet.none (Γ := [])) (call_part% 2 mintCall) mintReq ens frame :=
  TotalSpec.not_of_reverts outsider outsider_bounds
    (mint_total.revert outsider fun h => outsider_no_minter h.1)

/-- info: 'Solidity.Examples.TotalSpecs.RoleMint.grantRole_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms grantRole_total
/-- info: 'Solidity.Examples.TotalSpecs.RoleMint.mintCore_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mintCore_total
/-- info: 'Solidity.Examples.TotalSpecs.RoleMint.mint_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mint_total
/-- info: 'Solidity.Examples.TotalSpecs.RoleMint.mint_port' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mint_port
/-- info: 'Solidity.Examples.TotalSpecs.RoleMint.grant_then_mint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms grant_then_mint
/-- info: 'Solidity.Examples.TotalSpecs.RoleMint.mint_not_total_without_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mint_not_total_without_role

end Solidity.Examples.TotalSpecs.RoleMint
