import Solidity.Examples.Benchmark.Tokens.ERC721
import Solidity.Examples.TotalSpecs.Benchmarks

/-!
# Total specifications of ERC721 `_mint`, `_burn` and `transferFrom`

`Benchmark/Tokens/ERC721.lean` proves box clauses, which hold of a call that
reverts.  `mint_total`, `burn_total` and `transfer_total` say when each call
returns, with the owners, balances and approvals it leaves, and that it reverts
otherwise.  `mint_returns` uses the first at a diamond call;
`unauthorized_not_total` refutes the third without its authorization clause.

One symbolic proof of `transferFrom` exceeds the budget.  Its guards, with the
call of `_isApprovedOrOwner`, are read off the run (`guards`); its four storage
writes are split on `holder == to` (`effects_total`).
-/

namespace Solidity.Examples.TotalSpecs.ERC721

open scoped Scoped
open Solidity.Examples.Benchmark.Tokens.ERC721
local instance : InContract := ⟨ERC721⟩

variable {C : Contract}

/-! ## Bodies that halt only by a revert

`Stmt.revOnly` has no declaration, storage write, `++` or `delete`. -/

theorem revertOnly_cons {Γ Γ₁ Γ₂ : Ctx} {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂}
    (hs : ∀ σ, (s.runR σ).RevertOnly) (hP : ∀ σ, (P.runR σ).RevertOnly) (σ : State C Γ) :
    ((Prog.cons s P).runR σ).RevertOnly := by
  have hs := hs σ; show (TRun.seq s.runR P.runR σ).RevertOnly
  unfold TRun.seq
  cases h : s.runR σ with
  | ok o => exact TRes.RevertOnly.map' (hP o.st) _
  | error e' => exact fun e he => by cases he; exact hs _ h

theorem revertOnly_assign {Γ : Ctx} {T : Ty} (l : Loc C Γ T) (r : Src C Γ T) (σ : State C Γ) :
    ((Stmt.assign l r).runR σ).RevertOnly :=
  (Src.valueT_revertOnly σ r).bind fun _ => (Loc.resolveT_revertOnly σ l).bind fun _ =>
    (TRes.RevertOnly.ofOpt _).bind fun _ => TRes.RevertOnly.ok _

theorem revertOnly_declLocal {Γ : Ctx} {p : PrimTy} (x : Var) (e : Val C Γ p) (σ : State C Γ) :
    ((Stmt.declLocal p x (some e)).runR σ).RevertOnly :=
  (Val.evalT_revertOnly σ e).bind fun _ => TRes.RevertOnly.ok _

theorem revertOnly_incDec {Γ : Ctx} {p : PrimTy} (op : IncDec) (hp : p.isNumeric = true)
    (l : OpLoc C Γ p) (σ : State C Γ) : ((Stmt.incDec op hp l).runR σ).RevertOnly :=
  (OpLoc.bumpT_revertOnly σ op l).bind fun _ => TRes.RevertOnly.ok _

theorem revertOnly_delete {Γ : Ctx} {T : Ty} (l : Loc C Γ T) (σ : State C Γ) :
    ((Stmt.delete l).runR σ).RevertOnly :=
  (Loc.resolveT_revertOnly σ l).bind fun _ =>
    (TRes.RevertOnly.ofOpt _).bind fun _ => TRes.RevertOnly.ok _

/-- Every statement of the body halts only by a revert. -/
macro "revert_only" : tactic => `(tactic| repeat first
  | exact fun _ => TRes.RevertOnly.ok _ | exact Stmt.run_revertOnly _ rfl
  | exact revertOnly_assign _ _ | exact revertOnly_declLocal _ _
  | exact revertOnly_incDec _ _ _ | exact revertOnly_delete _
  | refine revertOnly_cons ?_ ?_)

/-- A body that halts only by a revert, from its box contract with
`ensures false`: where `P` holds, it reverts. -/
theorem reverts_ofValid {Γ rs Γ' ps Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} {P : Fml C ps} (hb : ∀ σ, (Prog.runR body σ).RevertOnly)
    (hr : Fml.Valid (Fml.allArgs args (FunContract.obligation ret body P .ff .box)))
    (σ : State C ps) (hP : holds σ P) : ∃ e, Prog.run (ret.enterT σ).st body = .error e ∧
      (e = .revert ∨ ∃ d, e = .revertWith d) := by
  have h' := FunContract.ofValid' hr σ hP
  have hr : (Prog.run (ret.enterT σ).st body).RevertOnly := hb _
  revert h' hr
  cases Prog.run (ret.enterT σ).st body with
  | ok o => exact fun h' _ => absurd h'.1 (fun hf => hf trivial)
  | error e => exact fun _ hr => ⟨e, rfl, .inl (hr e rfl)⟩

/-- `TotalSpec.ofValid'` for a body shown to halt only by a revert. -/
theorem ofValid {Γ rs Γ' ps Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} {req : Fml C ps} {ens frame : Fml C (rs ++ (Olds ++ ps))}
    (hb : ∀ σ, (Prog.runR body σ).RevertOnly)
    (hn : Fml.Valid (Fml.allArgs args (FunContract.obligation ret body req (.and ens frame) .diamond)))
    (hr : Fml.Valid (Fml.allArgs args (FunContract.obligation ret body (.not req) .ff .box))) :
    TotalSpec ret body req ens frame :=
  ⟨FunContract.ofValid' hn, reverts_ofValid hb hr⟩

/-! ## `_mint` -/

def mintCall : Fml ERC721 [] := dl!{ [ _mint(to, id); ] true }

/-- For `to` not zero, `id` unowned and room in the balance of `to`: `to` owns `id`
and one token more; every other owner and balance, every approval and operator
approval kept; a revert otherwise. -/
theorem mint_total :
    TotalSpec (call_part% 1 mintCall) (call_part% 2 mintCall)
      cdlIn![uint se1, uint se2]{
        se1 != 0 ∧ _ownerOf[se2] == 0 ∧
          _balanceOf[se1] < 115792089237316195423570985008687907853269984665640564039457584007913129639935 }
      cdlIn![uint se1, uint se2, old, oldNet]{
        find(storage, _ownerOf[se2]) = se1 ∧
          find(storage, _balanceOf[se1]) = find(old, _balanceOf[se1]) + 1 ∧
          find(storage, _approvals[se2]) = find(old, _approvals[se2]) }
      cdlIn![uint se1, uint se2, old, oldNet]{
        (∀ uint k; (k != se2 → find(storage, _ownerOf[k]) = find(old, _ownerOf[k]))) ∧
          (∀ uint k; (k != se1 → find(storage, _balanceOf[k]) = find(old, _balanceOf[k]))) ∧
          (∀ uint k; find(storage, _approvals[k]) = find(old, _approvals[k])) ∧
          (∀ uint k; ∀ uint j;
            find(storage, isApprovedForAll[k][j]) = find(old, isApprovedForAll[k][j])) } := by
  refine ofValid (args := call_part% 0 mintCall) (by revert_only) ?_ ?_ <;> (sol_symex; sol_close)

/-- `to != 0 ∧ _ownerOf[id] == 0 ∧ _balanceOf[to] < type(uint).max →
⟨ _mint(to, id); ⟩ _ownerOf[id] == to`: the mint returns, by `mint_total`. -/
theorem mint_returns : ⊨ᶠ dl!{
    (to != 0 ∧ _ownerOf[id] == 0 ∧
        _balanceOf[to] < 115792089237316195423570985008687907853269984665640564039457584007913129639935) →
      ⟨ _mint(to, id); ⟩ _ownerOf[id] == to } := by
  total_contract .nonpayable mint_total
  all_goals (sol_symex; sol_close)

/-! ## `_burn` -/

def burnCall : Fml ERC721 [] := dl!{ [ _burn(id); ] true }

/-- For an owned `id` whose owner holds a token: `id` has no owner and no approval,
its old owner one token less; every other owner, balance and approval and every
operator approval kept; a revert otherwise. -/
theorem burn_total :
    TotalSpec (call_part% 1 burnCall) (call_part% 2 burnCall)
      cdlIn![uint se1]{ _ownerOf[se1] != 0 ∧ _balanceOf[_ownerOf[se1]] >= 1 }
      cdlIn![uint se1, old, oldNet]{
        find(storage, _ownerOf[se1]) = 0 ∧
          find(storage, _balanceOf[find(old, _ownerOf[se1])]) =
            find(old, _balanceOf[find(old, _ownerOf[se1])]) - 1 ∧
          find(storage, _approvals[se1]) = 0 }
      cdlIn![uint se1, old, oldNet]{
        (∀ uint k; (k != se1 → find(storage, _ownerOf[k]) = find(old, _ownerOf[k]))) ∧
          (∀ uint k; (¬k = find(old, _ownerOf[se1]) →
            find(storage, _balanceOf[k]) = find(old, _balanceOf[k]))) ∧
          (∀ uint k; (k != se1 → find(storage, _approvals[k]) = find(old, _approvals[k]))) ∧
          (∀ uint k; ∀ uint j;
            find(storage, isApprovedForAll[k][j]) = find(old, isApprovedForAll[k][j])) } := by
  refine ofValid (args := call_part% 0 burnCall) (by revert_only) ?_ ?_ <;> (sol_symex; sol_close)

/-! ## `transferFrom`: its body and clauses -/

def transferCall : Fml ERC721 [] := dl!{ [ transferFrom(holder, to, id); ] true }

/-- The parameters, innermost first: `id`, `to`, `holder`. -/
abbrev Params : Ctx := [.val .uint, .val .uint, .val .uint]
/-- `msg.sender` and the answer of `_isApprovedOrOwner` declared on them. -/
abbrev Past : Ctx := .val .bool :: .val .uint :: Params

abbrev trArgs := call_part% 0 transferCall
abbrev trRet := call_part% 1 transferCall
abbrev trBody := call_part% 2 transferCall

/-- The owner and approval of `id`, and the two balances: one moved between
distinct accounts, none for `holder == to`. -/
abbrev trEns : Fml ERC721 (Olds ++ Params) := cdlIn![uint se1, uint se2, uint se3, old, oldNet]{
    find(storage, _ownerOf[se3]) = se2 ∧
        (se1 != se2 →
          find(storage, _balanceOf[se1]) = find(old, _balanceOf[se1]) - 1 ∧
            find(storage, _balanceOf[se2]) = find(old, _balanceOf[se2]) + 1) ∧
        (se1 = se2 → find(storage, _balanceOf[se1]) = find(old, _balanceOf[se1])) ∧
        find(storage, _approvals[se3]) = 0 }

/-- Every other owner, balance and approval and every operator approval kept. -/
abbrev trFrame : Fml ERC721 (Olds ++ Params) := cdlIn![uint se1, uint se2, uint se3, old, oldNet]{
    (∀ uint k; (k != se3 → find(storage, _ownerOf[k]) = find(old, _ownerOf[k]))) ∧
        (∀ uint k; (k != se1 ∧ k != se2 → find(storage, _balanceOf[k]) = find(old, _balanceOf[k]))) ∧
        (∀ uint k; (k != se3 → find(storage, _approvals[k]) = find(old, _approvals[k]))) ∧
        (∀ uint k; ∀ uint j;
          find(storage, isApprovedForAll[k][j]) = find(old, isApprovedForAll[k][j])) }

open Lean Meta Elab Term in
/-- `modal_part% φ`: the program of the first modality of the scoped formula `φ`. -/
elab "modal_part% " φ:term : term => do
  let mut e ← whnf (← elabTerm φ none)
  while e.isAppOf ``Fml.all do e ← whnf e.appArg!
  unless e.isAppOf ``Fml.modal do throwError "modal_part%: expected a modality"
  return e.getAppArgs[e.getAppArgs.size - 3]!

/-- The four storage writes of `transferFrom`, without its guards. -/
abbrev effBody : Prog ERC721 ([] ++ Params) Params := modal_part% dl!{
  ∀ uint holder; ∀ uint to; ∀ uint id;
    [ _balanceOf[holder] -= 1; _balanceOf[to]++; _ownerOf[id] = to; delete _approvals[id]; ] true }

/-- `_balanceOf[holder] >= 1`. -/
abbrev funded : Fml ERC721 Params := cdlIn![uint se1, uint se2, uint se3]{ _balanceOf[se1] >= 1 }
/-- `holder != to -> _balanceOf[to] < type(uint).max`. -/
abbrev roomy : Fml ERC721 Params := cdlIn![uint se1, uint se2, uint se3]{
    se1 != se2 → _balanceOf[se2] < 115792089237316195423570985008687907853269984665640564039457584007913129639935 }
/-- `holder == to`. -/
abbrev same : Fml ERC721 Params := cdlIn![uint se1, uint se2, uint se3]{ se1 == se2 }
/-- `holder != to && _balanceOf[to] >= type(uint).max`. -/
abbrev crowded : Fml ERC721 Params := cdlIn![uint se1, uint se2, uint se3]{
    se1 != se2 ∧ ¬_balanceOf[se2] < 115792089237316195423570985008687907853269984665640564039457584007913129639935 }

/-! ## The four writes: five obligations, each in one closer budget -/

/-- Distinct accounts: one token moves. -/
theorem effects_distinct : ⊨ᶠ Fml.allArgs trArgs (FunContract.obligation trRet effBody
    (.and (.and funded roomy) (.not same)) (.and trEns trFrame) .diamond) := by sol_symex; sol_close

/-- `holder == to`: the balance is debited, then credited back. -/
theorem effects_same_ensures : ⊨ᶠ Fml.allArgs trArgs (FunContract.obligation trRet effBody
    (.and funded same) trEns .diamond) := by sol_symex; sol_close

/-- `holder == to`: the frame. -/
theorem effects_same_frame : ⊨ᶠ Fml.allArgs trArgs (FunContract.obligation trRet effBody
    (.and funded same) trFrame .diamond) := by sol_symex; sol_close

/-- A holder of no token: the debit reverts. -/
theorem effects_unfunded : ⊨ᶠ Fml.allArgs trArgs (FunContract.obligation trRet effBody
    (.not funded) .ff .box) := by sol_symex; sol_close

/-- A receiver at the uint maximum: the credit reverts. -/
theorem effects_overflow : ⊨ᶠ Fml.allArgs trArgs (FunContract.obligation trRet effBody
    crowded .ff .box) := by sol_symex; sol_close

/-! ## The run of the guards -/

/-- `require(c)`, its condition evaluated. -/
theorem run_require {Γ Γ₁ : Ctx} {c : Val C Γ .bool} {b : Bool} {σ : State C Γ}
    (h : c.evalT σ = .ok b) (P : Prog C Γ Γ₁) : Prog.run σ (.cons (.require c) P) = if b then Prog.run σ P else .error .revert := by
  show TRun.seq (TRun.require c) P.runR σ = _
  simp only [TRun.seq, TRun.require, h]
  cases b
  · rfl
  · show (P.runR σ).map _ = P.runR σ; cases P.runR σ <;> rfl

/-- A read through mappings returns what its term denotes. -/
theorem read_evalT {Γ : Ctx} {p : PrimTy} {l : Loc C Γ (.prim p)} {σ : State C Γ}
    {r : SRef C (.prim p)} (hr : l.resolveT σ = .ok r) (ht : r.path.total = true) :
    ∃ x, (Val.read l).evalT σ = .ok x ∧ (Val.read l).lower.denote σ = some x := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (Storage.find_ne_none_total σ.storage r ht)
  have he : (Val.read l).evalT σ = .ok v.view := by
    show (do let r ← l.resolveT σ; let v ← TRes.ofOpt (σ.storage.find r); pure v.view) = _
    rw [hr, ok_bind, hv]; rfl
  have h := Val.lower_evalT σ (.read l)
  rw [he] at h
  exact ⟨_, he, Tm.denote_eval σ _ _ h⟩

/-- A read `m[i]` of a mapping of the contract returns what its term denotes. -/
theorem read1 {Γ : Ctx} {p k : PrimTy} {m : Name}
    (hm : C.rootType m = some (.ref (.mapping k (.prim p)))) (i : Simple C Γ k) (σ : State C Γ) :
    let v : Val C Γ p := .read (.index .map (.loc (.root m hm)) (.simple i))
    ∃ x, v.evalT σ = .ok x ∧ v.lower.denote σ = some x :=
  read_evalT (r := (SRef.ofRoot m hm).append (.key (i.evalT σ) .nil)) (by
      simp only [Loc.resolveT, SPath.resolveT, Val.evalT, ok_bind, TRes.ofOpt, Path.index_map,
        CloseS.checkIndex_map_root, CloseS.index_append]; rfl)
    (CloseS.total_ofRoot_append m hm _ (by simp only [Path.total]))

/-- A read `m[i][j]`. -/
theorem read2 {Γ : Ctx} {p k j : PrimTy} {m : Name}
    (hm : C.rootType m = some (.ref (.mapping k (.ref (.mapping j (.prim p))))))
    (i : Simple C Γ k) (i' : Simple C Γ j) (σ : State C Γ) :
    let v : Val C Γ p :=
      .read (.index .map (.loc (.index .map (.loc (.root m hm)) (.simple i))) (.simple i'))
    ∃ x, v.evalT σ = .ok x ∧ v.lower.denote σ = some x :=
  read_evalT (r := (SRef.ofRoot m hm).append (.key (i.evalT σ) (.key (i'.evalT σ) .nil))) (by
      simp only [Loc.resolveT, SPath.resolveT, Val.evalT, pure_bind, ok_bind, TRes.ofOpt, Path.index_map,
        CloseS.checkIndex_map_root, CloseS.checkIndex_map_total, CloseS.index_append, Path.total,
        SRef.append_append, Path.append_key, Path.append_nil]; rfl)
    (CloseS.total_ofRoot_append m hm _ (by simp only [Path.total]))

theorem eq_evalT {Γ : Ctx} {σ : State C Γ} {a b : Val C Γ .uint} {x y : PrimTy.uint.Denote}
    (ha : a.evalT σ = .ok x) (hb : b.evalT σ = .ok y) :
    (Val.binop .eqB rfl rfl a b).evalT σ = .ok (decide (x = y)) := by
  simp only [Val.evalT, ha, hb, ok_bind, BinOp.shortT, BinOp.evalT, BinOp.evalNum]
  exact congrArg _ (decide_eq_decide.2 ⟨Subtype.ext, congrArg _⟩)

theorem ne_evalT {Γ : Ctx} {σ : State C Γ} {a b : Val C Γ .uint} {x y : PrimTy.uint.Denote}
    (ha : a.evalT σ = .ok x) (hb : b.evalT σ = .ok y) :
    (Val.binop .neB rfl rfl a b).evalT σ = .ok (!decide (x = y)) := by
  simp only [Val.evalT, ha, hb, ok_bind, BinOp.shortT, BinOp.evalT, BinOp.evalNum]
  exact congrArg _ (congrArg _ (decide_eq_decide.2 ⟨Subtype.ext, congrArg _⟩))

theorem or_evalT {Γ : Ctx} {σ : State C Γ} {a b : Val C Γ .bool} {x y : Bool}
    (ha : a.evalT σ = .ok x) (hb : b.evalT σ = .ok y) : (Val.binop .or rfl rfl a b).evalT σ = .ok (x || y) := by
  simp only [Val.evalT, ha, hb, ok_bind]; cases x <;> rfl

/-- The guards: `holder` owns `id`, `to` is not zero, the caller is authorized. -/
abbrev allowed : Fml ERC721 Params := cdlIn![uint se1, uint se2, uint se3]{
    se1 == _ownerOf[se3] ∧ se2 != 0 ∧ (msg.sender == se1 ∨
      isApprovedForAll[se1][msg.sender] == true ∨ msg.sender == _approvals[se3]) }

/-- What `trBody` runs past its guards: `effBody` under two more locals. -/
abbrev tail := (effBody.wk (.drop (.drop .refl) : Thin Params Past)).2.2

/-- The state the guards leave: `msg.sender` and the helper's answer pushed. -/
abbrev past (σ : State ERC721 Params) (b : Bool) : State ERC721 Past :=
  (σ.push (t := .val .uint) (Simple.evalT σ (.env .msgSender rfl))).push (t := .val .bool) b

theorem run_decl {Γ Γ₁ : Ctx} {p : PrimTy} (x : Var) (e : Option (Simple C Γ p)) (σ : State C Γ)
    (P : Prog C (.val p :: Γ) Γ₁) :
    Prog.run σ (.cons (.declLocal p x (e.map .simple)) P) =
      Prog.run (σ.push (t := .val p) ((e.map (Simple.evalT σ)).getD p.dflt)) P := by
  generalize h : (e.map (Simple.evalT σ)).getD p.dflt = w
  rw [Prog.run_cons_ok (σ := σ) (o := ⟨σ.push w, List.prefix_refl _⟩) (by cases e <;> cases h <;> rfl)]
  show Except.map _ (Prog.run (σ.push _) P) = Prog.run (σ.push _) P
  cases Prog.run (σ.push _) P <;> rfl

theorem run_assignLocal {Γ : Ctx} {p : PrimTy} {i : Idx Γ (.val p)} {v : Val C Γ p} {x : p.Denote}
    {σ : State C Γ} (h : v.evalT σ = .ok x) :
    Prog.run σ (.cons (.assignLocal i v) .nil) = .ok ⟨σ.setLocal i x, List.prefix_refl _⟩ := by
  rw [Prog.run_cons_ok (σ := σ) (o := ⟨σ.setLocal i x, List.prefix_refl _⟩)
    (by show TRun.assignLocal i v σ = _; unfold TRun.assignLocal; rw [h]; rfl)]; rfl

theorem run_call {Γ Γ' ps rs Γf : Ctx} {f : Name} {args : Args C Γ ps} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} {σ : State C Γ} {a : TEnv C σ.H ps} {o}
    (ha : args.evalT σ = .ok a) (hb : Prog.run (ret.enterT (σ.withEnv a)).st body = .ok o) :
    Stmt.run σ (.call f args ret body) =
      .ok (TRun.callLeave ret body.ext σ (ret.enterT (σ.withEnv a)) o) := by
  show TRun.call args ret body.ext body.runR σ = _
  rw [TRun.call_eq, ha, ok_bind, TRun.callFrom_eq]
  rw [show body.runR (ret.enterT (σ.withEnv a)).st = .ok o from hb]; rfl

theorem eq_iff {α : Type} {u v : Option α} {x y : α} (hu : u = some x) (hv : v = some y) :
    u = v ↔ x = y := by subst hu hv; exact Option.some_inj

theorem or_iff {A B D : Prop} : ¬ (¬ A ∧ ¬ ¬ (¬ B ∧ ¬ D)) ↔ A ∨ B ∨ D := by
  by_cases A <;> by_cases B <;> simp_all

/-- Either the guards hold and the body runs its writes, or it reverts. -/
theorem guards (σ : State ERC721 Params) :
    (holds σ allowed ∧ Prog.run σ trBody = Prog.run (past σ true) tail) ∨
      (¬ holds σ allowed ∧ Prog.run σ trBody = .error .revert) := by
  obtain ⟨o, ho, ho'⟩ := read1 (C := ERC721) (p := .uint) (m := "_ownerOf") rfl
    (.local (Γ := Params) .here) σ
  let s := Simple.evalT σ (.env .msgSender rfl)
  -- the frame of `_isApprovedOrOwner(holder, msg.sender, id)`
  let τ' : State ERC721 (.val .bool :: Params) := σ.withEnv
    (show TEnv ERC721 σ.H (.val .bool :: Params) from (false, σ.env.1, s, σ.env.2.2.1, PUnit.unit))
  obtain ⟨p, hp, hp'⟩ := read1 (C := ERC721) (p := .uint) (m := "_approvals") rfl
    (.local (Γ := .val .bool :: Params) (.there .here)) τ'
  obtain ⟨q, hq, hq'⟩ := read2 (C := ERC721) (p := .bool) (m := "isApprovedForAll") rfl
    (.local (Γ := .val .bool :: Params) (.there (.there (.there .here))))
    (.local (.there (.there .here))) τ'
  have h : Prog.run σ trBody = if decide (σ.env.2.2.1 = o) then
      (if !decide (σ.env.2.1 = uintOfNat 0) then
        (if (decide (s = σ.env.2.2.1) || (q || decide (s = p))) then Prog.run (past σ true) tail
          else .error .revert)
        else .error .revert) else .error .revert := by
    refine (run_require (by exact eq_evalT rfl ho) _).trans ?_
    congr 1
    refine Eq.trans (run_require (by exact ne_evalT rfl rfl) _) ?_
    congr 1
    have hv := or_evalT
      (eq_evalT (σ := τ') (a := .simple (.local (.there (.there .here))))
        (b := .simple (.local (.there (.there (.there .here))))) rfl rfl)
      (or_evalT hq (eq_evalT (a := .simple (.local (.there (.there .here)))) rfl hp))
    change _ = Except.ok (decide (s = σ.env.2.2.1) || (q || decide (s = p))) at hv
    generalize (decide (s = σ.env.2.2.1) || (q || decide (s = p))) = b at hv ⊢
    refine (run_decl (p := .uint) _ (some (.env .msgSender rfl)) σ _).trans ?_
    refine (run_decl (p := .bool) _ none _ _).trans ?_
    refine (Prog.run_cons_ok (σ := past σ false) (o := ⟨past σ b, List.prefix_refl _⟩) ?_).trans ?_
    · exact (run_call (σ := past σ false) (a := τ'.env.2) (by exact rfl)
        (by exact run_assignLocal (σ := τ') hv)).trans rfl
    · refine (congrArg (Except.map _) (run_require (c := .simple (.local .here)) (b := b) rfl _)).trans ?_
      cases b
      · rfl
      · show Except.map _ (Prog.run (past σ true) tail) = Prog.run (past σ true) tail
        cases Prog.run (past σ true) tail <;> rfl
  have e : holds σ allowed ↔ σ.env.2.2.1 = o ∧ ¬ σ.env.2.1 = uintOfNat 0 ∧
      (s = σ.env.2.2.1 ∨ q = true ∨ s = p) :=
    and_congr (eq_iff rfl ho') (and_congr (not_congr (eq_iff rfl rfl))
      (or_iff.trans (or_congr (eq_iff rfl rfl) (or_congr (eq_iff hq' rfl) (eq_iff rfl hp')))))
  rw [h, e]
  simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  by_cases g : σ.env.2.2.1 = o ∧ ¬ σ.env.2.1 = uintOfNat 0 ∧ (s = σ.env.2.2.1 ∨ q = true ∨ s = p)
  · exact .inl ⟨g, by rw [if_pos g.1, if_pos g.2.1, if_pos g.2.2]⟩
  · refine .inr ⟨g, ?_⟩
    repeat' split
    · exact absurd ⟨‹_›, ‹_›, ‹_›⟩ g
    all_goals rfl

/-! ## `transferFrom` -/

/-- Two postconditions of one run. -/
theorem afterRunTR_and {α : Type} {m : Modality} {p q : α → Prop} {r : TRes α}
    (hp : m.afterRunTR p r) (hq : m.afterRunTR q r) : m.afterRunTR (fun a => p a ∧ q a) r :=
  match r, hp, hq with | .ok _, hp, hq => ⟨⟨hp.1, hq.1⟩, hp.2⟩ | .error _, hp, _ => ⟨hp.1, hp.2⟩

/-- The total specification of the four writes. -/
theorem effects_total : TotalSpec trRet effBody (.and funded roomy) trEns trFrame := by
  refine ⟨fun σ h => ?_, fun σ h => ?_⟩
  · by_cases e : holds σ same
    · exact afterRunTR_and (FunContract.ofValid' effects_same_ensures σ ⟨h.1, e⟩)
        (FunContract.ofValid' effects_same_frame σ ⟨h.1, e⟩)
    · exact FunContract.ofValid' effects_distinct σ ⟨h, e⟩
  · have hb : ∀ σ, (Prog.runR effBody σ).RevertOnly := by revert_only
    by_cases f : holds σ funded
    · exact reverts_ofValid hb effects_overflow σ
        ⟨fun n => h ⟨f, fun d => absurd n d⟩, fun l => h ⟨f, fun _ => l⟩⟩
    · exact reverts_ofValid hb effects_unfunded σ f

/-- Past the guards the body runs as `effBody`, the pushed locals dropped. -/
theorem tail_drop (σ : State ERC721 Params) :
    (Prog.run (past σ true) tail).map (fun o => o.st.drop trBody.ext) =
      (Prog.run σ effBody).map fun o => o.st.drop effBody.ext := by
  have h := Prog.run_wk effBody (.drop (.drop .refl)) σ (past σ true).env
  change TWkRel _ _ (Prog.run σ effBody) (Prog.run (past σ true) tail) at h
  revert h
  cases Prog.run σ effBody <;> cases Prog.run (past σ true) tail <;> intro h
  · exact congrArg Except.error (Eq.symm h)
  iterate 2 exact h.elim
  · obtain ⟨d, _, rfl⟩ := h; rfl

/-- `holder` owns `id`, `to` is not zero, the caller is `holder`, its operator or
approved for `id`, and the balances move without under- or overflow: then
`trEns` and `trFrame` hold; a revert otherwise. -/
theorem transfer_total : TotalSpec trRet trBody
      cdlIn![uint se1, uint se2, uint se3]{
        se1 == _ownerOf[se3] ∧ se2 != 0 ∧ (msg.sender == se1 ∨
          isApprovedForAll[se1][msg.sender] == true ∨ msg.sender == _approvals[se3]) ∧
          _balanceOf[se1] >= 1 ∧ (se1 != se2 →
            _balanceOf[se2] < 115792089237316195423570985008687907853269984665640564039457584007913129639935) }
      trEns trFrame := by
  refine ⟨fun σ h => ?_, fun σ h => ?_⟩
  · have r := ((guards σ).resolve_right fun g => g.1 ⟨h.1, h.2.1, h.2.2.1⟩).2
    have n := effects_total.normal σ h.2.2.2
    change Modality.afterRunTR _ _ ((Prog.run σ effBody).map _) at n
    change Modality.afterRunTR _ _ ((Prog.run σ trBody).map _)
    rw [r]
    exact (tail_drop σ).symm ▸ n
  · rcases guards σ with ⟨g, r⟩ | ⟨-, r⟩
    · obtain ⟨e, he, hr⟩ := effects_total.revert σ fun b => h ⟨g.1, g.2.1, g.2.2, b⟩
      change Prog.run σ effBody = _ at he
      have d := tail_drop σ
      rw [he] at d
      refine ⟨e, r.trans ?_, hr⟩
      revert d
      cases Prog.run (past σ true) tail with
      | ok o => exact fun d => nomatch d
      | error e' => exact fun d => congrArg Except.error (Except.error.inj d)
    · exact ⟨.revert, r, .inl rfl⟩

/-! ## The control -/

/-- `_ownerOf[5] += 1; _balanceOf[1] += 1; _approvals[5] += 1;` from the empty
storage and a caller other than `1`: token `5` is held by `1`, the caller not
authorized. -/
theorem unauthorized_reached : ⊨ᶠ dl!{
    (_ownerOf[5] == 0 ∧ _balanceOf[1] == 0 ∧ _balanceOf[2] == 0 ∧ _approvals[5] == 0 ∧
        isApprovedForAll[1][msg.sender] == false ∧ msg.sender != 1) →
      ⟨ _ownerOf[5] += 1; _balanceOf[1] += 1; _approvals[5] += 1; ⟩
        (_ownerOf[5] == 1 ∧ _balanceOf[1] >= 1 ∧
          _balanceOf[2] < 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧
          ¬(msg.sender == 1 ∨ isApprovedForAll[1][msg.sender] == true ∨
            msg.sender == _approvals[5])) } := by
  sol_symex; sol_close

/-- Without the authorization clause the specification is false: a stranger's
`transferFrom(1, 2, 5)` reverts. -/
theorem unauthorized_not_total : ¬ TotalSpec trRet trBody
      cdlIn![uint se1, uint se2, uint se3]{
        se1 == _ownerOf[se3] ∧ se2 != 0 ∧ _balanceOf[se1] >= 1 ∧ (se1 != se2 →
            _balanceOf[se2] < 115792089237316195423570985008687907853269984665640564039457584007913129639935) }
      trEns trFrame := by
  have h : holds (State.init ERC721) dl!{ _ownerOf[5] == 0 ∧ _balanceOf[1] == 0 ∧
      _balanceOf[2] == 0 ∧ _approvals[5] == 0 ∧ isApprovedForAll[1][msg.sender] == false } := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine (holds_eq_of_eval ?_ rfl).2 rfl <;>
      simp only [Tm.eval_app2, Tm.eval_app0, Op0.eval_eq_evalM, Op0.evalM, Op2.eval_eq_evalM,
        Op2.evalM, Option.bind_eq_bind, Option.bind_some, Storage.atT, CloseS.checkIndex_map_root,
        CloseS.checkIndex_map_total, CloseS.index_append, Path.index_map, Path.total] <;>
      refine congrArg (Option.bind · _) (Storage.find_init_total _ ?_) <;>
      simp only [CloseS.path_append, CloseS.path_ofRoot, Path.append_nil, Path.append_key, Path.total]
  obtain ⟨τ, o, f, l, n⟩ := Benchmarks.AlwaysReverts.exists_of_diamond rfl _
    (unauthorized_reached (State.init ERC721) ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2,
      fun e => nomatch (show some (uintOfNat 0) = some (uintOfNat 1) from e)⟩)
  let σ : State ERC721 Params := τ.withEnv
    (show TEnv ERC721 τ.H Params from (uintOfNat 5, uintOfNat 2, uintOfNat 1, PUnit.unit))
  have r := ((guards σ).resolve_left fun g => n g.1.2.2).2
  refine TotalSpec.not_of_reverts σ ⟨o.symm, ?_, f, fun _ => l⟩ ⟨.revert, r, .inl rfl⟩
  exact fun h => nomatch (show some (uintOfNat 2) = some (uintOfNat 0) from h)

/-- info: 'Solidity.Examples.TotalSpecs.ERC721.mint_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mint_total
/-- info: 'Solidity.Examples.TotalSpecs.ERC721.burn_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms burn_total
/-- info: 'Solidity.Examples.TotalSpecs.ERC721.transfer_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transfer_total
/-- info: 'Solidity.Examples.TotalSpecs.ERC721.mint_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mint_returns
/-- info: 'Solidity.Examples.TotalSpecs.ERC721.unauthorized_not_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unauthorized_not_total

end Solidity.Examples.TotalSpecs.ERC721
