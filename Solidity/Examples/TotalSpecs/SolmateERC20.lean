import Solidity.Calculus.LabelledOld.Inductive
import Solidity.Calculus.LeafExport.Tactic
import Solidity.Examples.Benchmark.Tokens.SolmateERC20
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of the Solmate token

`TotalSpec` of the five functions of `Examples/Benchmark/Tokens/SolmateERC20.lean`: where
`requires` holds the call returns with `ensures` and the frame, otherwise it reverts.  Each
unchecked write is specified in both word cases, for arbitrary typed stores (no assumption that
a balance is at most `totalSupply`), and each frame keeps the rest of the storage.

A specification is proved in three parts (`totalOfParts`), `approve`'s in one.  `sol_close`
does not close the two-key frame, nor a `+%` or `-%` against the word cases: those leaves are
exported (`sol_export`) and closed as integer goals, the wrapped write read by
`wrapped_add_cases` or `wrapped_sub_cases`.
`transferFrom`'s three writes exceed one declaration's heartbeats: its body is cut after the
allowance step (`cutBody`).

`finite_not_total` is the control: `transferFrom` specified without the unlimited allowance.
-/
namespace Solidity.Examples.TotalSpecs.SolmateERC20

open Solidity.Examples.Benchmark.Tokens.SolmateERC20
open scoped Scoped

local instance : InContract := ⟨SolmateERC20⟩

/-! ## Parts of a total specification -/

/-- Statement sequences that halt only by a revert: `Prog.revOnly`'s statements, storage
assignments (`balanceOf[to] = se +% amount`), value declarations and `if`. -/
inductive RevertSeq {C : Contract} : {Γ Γ' : Ctx} → Prog C Γ Γ' → Prop
  | nil {Γ : Ctx} : RevertSeq (.nil : Prog C Γ Γ)
  | step {Γ Γ₁ Γ₂ : Ctx} {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂} (h : s.revOnly = true) :
      RevertSeq P → RevertSeq (.cons s P)
  | assign {Γ Γ₂ : Ctx} {T : Ty} {l : Loc C Γ T} {r : Src C Γ T} {P : Prog C Γ Γ₂} :
      RevertSeq P → RevertSeq (.cons (.assign l r) P)
  | decl {Γ Γ₂ : Ctx} {p : PrimTy} {x : Var} {e : Val C Γ p} {P : Prog C (.val p :: Γ) Γ₂} :
      RevertSeq P → RevertSeq (.cons (.declLocal p x (some e)) P)
  | ite {Γ Γ₁ Γ₂ Γ₃ : Ctx} {c : Val C Γ .bool} {thn : Prog C Γ Γ₁} {els : Prog C Γ Γ₂}
      {P : Prog C Γ Γ₃} : RevertSeq thn → RevertSeq els → RevertSeq P →
      RevertSeq (.cons (.ite c thn els) P)

/-- Such a sequence returns or reverts. -/
theorem RevertSeq.run {C : Contract} {Γ Γ' : Ctx} {P : Prog C Γ Γ'} (h : RevertSeq P) :
    ∀ σ : State C Γ, (Prog.run σ P).RevertOnly := by
  have seq {Γ Γ₁ Γ₂ : Ctx} {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂} {σ : State C Γ}
      (hs : (s.runR σ).RevertOnly) (hP : ∀ σ, (Prog.run σ P).RevertOnly) :
      (Prog.run σ (.cons s P)).RevertOnly := by
    show (TRun.seq s.runR P.runR σ).RevertOnly
    unfold TRun.seq
    revert hs
    cases s.runR σ with
    | ok o => exact fun _ => TRes.RevertOnly.map' (hP o.st) _
    | error e' => intro hs e he; cases he; exact hs _ rfl
  induction h with
  | nil => exact fun _ => TRes.RevertOnly.ok _
  | step h _ ih => exact fun σ => seq (Stmt.run_revertOnly _ h σ) ih
  | @assign _ _ _ l r _ _ ih =>
    exact fun σ => seq ((Src.valueT_revertOnly σ r).bind fun _ =>
      (Loc.resolveT_revertOnly σ l).bind fun _ => (TRes.RevertOnly.ofOpt _).bind fun _ =>
        TRes.RevertOnly.ok _) ih
  | @decl _ _ _ _ e _ _ ih =>
    exact fun σ => seq ((Val.evalT_revertOnly σ e).bind fun _ => TRes.RevertOnly.ok _) ih
  | @ite _ _ _ _ c thn els _ _ _ _ iht ihe ih =>
    refine fun σ => seq ((Val.evalT_revertOnly σ c).bind fun v => ?_) ih
    show (if boolT v then _ else _ : TRes _).RevertOnly
    split
    · exact TRes.RevertOnly.map' (iht σ) _
    · exact TRes.RevertOnly.map' (ihe σ) _

/-- A total specification from three obligations: `ensures` and the frame at the box, a return
where `requires` holds (`⟨ … ⟩ true`), no return where it fails (`[ … ] false`). -/
theorem totalOfParts {C : Contract} {Γ rs Γ' ps Γf : Ctx}
    {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf} {req : Fml C ps}
    {ens frame : Fml C (rs ++ (Olds ++ ps))} (hb : RevertSeq body)
    (hbox : FunContract ret body req (.and ens frame) .box)
    (hret : FunContract ret body req .tt .diamond)
    (hrev : FunContract ret body (.not req) .ff .box) :
    TotalSpec ret body req ens frame := by
  refine ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩
  · have h₁ := hbox σ hσ
    have h₂ := hret σ hσ
    revert h₁ h₂
    cases Prog.run (ret.enterT σ).st body with
    | ok o => exact fun h₁ _ => h₁
    | error e => exact fun _ h₂ => h₂
  · have h := hrev σ hσ
    have hr := hb.run (ret.enterT σ).st
    revert h hr
    cases Prog.run (ret.enterT σ).st body with
    | ok o => exact fun h _ => absurd h.1 (fun hf => hf trivial)
    | error e => exact fun _ hr => ⟨e, rfl, .inl (hr e rfl)⟩

/-- `RevertSeq` of a concrete body. -/
macro "revert_seq" : tactic => `(tactic| repeat first
  | exact .nil | refine .step rfl ?_ | refine .assign ?_ | refine .decl ?_ | refine .ite ?_ ?_ ?_)

/-- `2^256` and `type(uint).max`, as an exported leaf writes them. -/
local notation "WORD" => (115792089237316195423570985008687907853269984665640564039457584007913129639936 : Int)
local notation "MAXW" => (115792089237316195423570985008687907853269984665640564039457584007913129639935 : Int)

/-! ## Word cases and the two-key frame -/

/-- `a +% b` in the port's two word cases. -/
theorem wrapped_add_cases {a b : Int} (ha : 0 ≤ a ∧ a < WORD)
    (hb : 0 ≤ b ∧ b < WORD) :
    (a + b) % WORD =
      if a ≤ MAXW - b then a + b
      else a - (MAXW - b) - 1 := by
  split <;> omega

/-- `a -% b` in the port's two word cases. -/
theorem wrapped_sub_cases {a b : Int} (ha : 0 ≤ a ∧ a < WORD)
    (hb : 0 ≤ b ∧ b < WORD) :
    (a - b) % WORD =
      if b ≤ a then a - b
      else MAXW - (b - a) + 1 := by
  split <;> omega

/-- **An unchecked sum never reverts**, and is the port's two word cases. -/
theorem addW_cases (a b : PrimTy.uint.Denote) :
    ∃ v : PrimTy.uint.Denote, BinOp.evalT .addW (p := .uint) rfl a b = some v ∧ v.val =
      if a.val ≤ MAXW - b.val then a.val + b.val else a.val - (MAXW - b.val) - 1 := by
  exact ⟨⟨(a.val + b.val) % WORD, (LeafExport.uint_inRange_iff _).2 (by omega)⟩, dif_pos _,
    wrapped_add_cases (LeafExport.uint_range a) (LeafExport.uint_range b)⟩

/-- **An unchecked difference never reverts**, and is the port's two word cases. -/
theorem subW_cases (a b : PrimTy.uint.Denote) :
    ∃ v : PrimTy.uint.Denote, BinOp.evalT .subW (p := .uint) rfl a b = some v ∧ v.val =
      if b.val ≤ a.val then a.val - b.val else MAXW - (b.val - a.val) + 1 := by
  exact ⟨⟨(a.val - b.val) % WORD, (LeafExport.uint_inRange_iff _).2 (by omega)⟩, dif_pos _,
    wrapped_sub_cases (LeafExport.uint_range a) (LeafExport.uint_range b)⟩

/-- **The two-key allowance frame**: a write at `allowance[h][s]` keeps every other pair (stated
alone: the specifications below frame the exported leaf directly). -/
theorem allowance_frame : ⊨ᶠ dl!{ (¬ (k == h ∧ j == s) ∧ x == allowance[k][j]) →
    [ allowance[h][s] = v; ] (allowance[h][s] == v ∧ allowance[k][j] == x) } := by
  sol_symex; sol_export; grind

/-- The unchecked write of an exported leaf, `x = (a ± b) % 2^256`, read in the port's two word
cases (`wrapped_add_cases`, `wrapped_sub_cases`), then the leaf closed by `sol_plain`. -/
macro "close_wrapped" : tactic => `(tactic| (
  first
    | (rename _ = (_ + _) % (_ : Int) => hc; rw [wrapped_add_cases] at hc)
    | (rename _ = (_ - _) % (_ : Int) => hc; rw [wrapped_sub_cases] at hc)
  rotate_left; solve_by_elim; solve_by_elim
  sol_plain))

open Lean Elab Tactic Meta in
/-- `sol_export`, then the exported goal, closed over its variables, handed to `l`. -/
elab "export_to " l:ident : tactic => do
  evalTactic (← `(tactic| sol_export))
  liftMetaTactic fun g => g.withContext do
    let xs := (← getLCtx).decls.toArray.filterMap id |>.filter fun d =>
      !d.isImplementationDetail && d.userName != l.getId
    return [(← g.revert (xs.map (·.fvarId))).2]
  evalTactic (← `(tactic| exact $l))

/-- **A cut inside a body**: an assertion `ψ` after the body's first two statements splits the
obligation of a value-returning function in the two statements and the rest. -/
theorem cutBody {C : Contract} {Γ ps Γf : Ctx} {q : PrimTy} {x : Var} {res : Option (Idx Γ (.val q))}
    {args : Args C Γ ps} {body : Prog C (.val q :: ps) Γf} {req : Fml C ps}
    {ens : Fml C (.val q :: (Olds ++ ps))} {m : Modality} {Γ₁ Γ₂ Γ₃ : Ctx}
    {d : Stmt C (.val q :: (Olds ++ ps)) Γ₁} {i : Stmt C Γ₁ Γ₂} {R : Prog C Γ₂ Γ₃} (ψ : Fml C Γ₂)
    {t : Thin Γf Γ₃} (hb : body.wk (thinOlds [.val q] ps) = ⟨Γ₃, t, .cons d (.cons i R)⟩)
    (h₁ : Fml.Valid (Fml.allArgs args (.imp req (.upd .box snapOld
      (.modal m (.cons (.declLocal q x none) (.cons d (.cons i .nil))) .nil ψ)))))
    (h₂ : Fml.Valid ((LabelledOld.anyState Γ₂).wrap
      (.imp ψ (.modal m R (.pop .block (Prog.cons d (.cons i R)).ext .nil) ens)))) :
    FunContract (.val q x res) body req ens m := by
  refine FunContract.ofValid fun σ hσ => holds_upd_mono (fun τ hτ => ?_) σ (holds_allArgs args h₁ σ hσ)
  show holds τ (.modal m (.cons (.declLocal q x none)
    (.cons (.block (body.wk (thinOlds [.val q] ps)).2.2) .nil)) .nil ens)
  rw [hb]
  rw [holds_modal_cons_iff] at hτ ⊢
  refine Modality.afterRunTR_imp hτ fun υ hυ => ?_
  suffices h : holds υ (.modal m (.cons d (.cons i R)) (.pop .block (Prog.cons d (.cons i R)).ext .nil) ens) by
    rw [holds_modal_iff] at h ⊢
    rw [runSt_cons_frames, Stmt.runSt_block]
    revert h
    cases Prog.runSt υ (.cons d (.cons i R)) <;> exact id
  rw [holds_modal_cons_iff] at hυ ⊢
  exact Modality.afterRunTR_imp hυ fun ω hω => (holds_modal_cons_iff ..).2
    (Modality.afterRunTR_imp ((holds_modal_cons_iff ..).1 hω) fun ω' hω' =>
      LabelledOld.holds_anyState h₂ ω' ((holds_modal_iff ..).1 hω').1)

/-! ## The specifications -/

def approveCall : Fml SolmateERC20 [] := dl!{ [ bool ok = approve(s, amount); ] true }
def transferCall : Fml SolmateERC20 [] := dl!{ [ bool ok = transfer(to, amount); ] true }
def transferFromCall : Fml SolmateERC20 [] := dl!{ [ bool ok = transferFrom(holder, to, amount); ] true }
def mintCall : Fml SolmateERC20 [] := dl!{ [ _mint(to, amount); ] true }
def burnCall : Fml SolmateERC20 [] := dl!{ [ _burn(holder, amount); ] true }

/-- `approve` returns from every state (`requires true`): `true`, the slot written, every other
pair of keys, every balance and the supply kept. -/
theorem approve_total :
    TotalSpec (call_part% 1 approveCall) (call_part% 2 approveCall)
      cdlIn![uint se1, uint se2]{ true }
      cdlIn![uint se1, uint se2, old, oldNet, bool r]{
        r == true ∧ find(storage, allowance[msg.sender][se1]) = se2 }
      cdlIn![uint se1, uint se2, old, oldNet, bool r]{
        find(storage, totalSupply) = find(old, totalSupply) ∧
        (∀ uint k; find(storage, balanceOf[k]) = find(old, balanceOf[k])) ∧
        (∀ uint k; ∀ uint j; (¬ (k == msg.sender ∧ j == se1) →
          find(storage, allowance[k][j]) = find(old, allowance[k][j]))) } := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 approveCall) ?_, fun _ h => absurd trivial h⟩
  sol_symex; sol_export; grind

/-- `transfer`'s `ensures`: the debit, the credit in both word cases, a self-transfer neutral. -/
abbrev transferEns : Fml SolmateERC20 [.val .bool, .oldNet, .old, .val .uint, .val .uint] :=
  cdlIn![uint se1, uint se2, old, oldNet, bool r]{
    r == true ∧ find(old, balanceOf[msg.sender]) >= se2 ∧
    (msg.sender != se1 →
      find(storage, balanceOf[msg.sender]) = find(old, balanceOf[msg.sender]) - se2) ∧
    (msg.sender != se1 ∧ find(old, balanceOf[se1]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 →
      find(storage, balanceOf[se1]) = find(old, balanceOf[se1]) + se2) ∧
    (msg.sender != se1 ∧ find(old, balanceOf[se1]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 →
      find(storage, balanceOf[se1]) = find(old, balanceOf[se1]) - (115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2) - 1) ∧
    (msg.sender == se1 → find(storage, balanceOf[se1]) = find(old, balanceOf[se1])) }

abbrev transferFrame : Fml SolmateERC20 [.val .bool, .oldNet, .old, .val .uint, .val .uint] :=
  cdlIn![uint se1, uint se2, old, oldNet, bool r]{
    find(storage, totalSupply) = find(old, totalSupply) ∧
    (∀ uint k; (k != msg.sender ∧ k != se1 →
      find(storage, balanceOf[k]) = find(old, balanceOf[k]))) ∧
    (∀ uint k; ∀ uint j; find(storage, allowance[k][j]) = find(old, allowance[k][j])) }

theorem transfer_box : FunContract (call_part% 1 transferCall) (call_part% 2 transferCall)
    cdlIn![uint se1, uint se2]{ se2 <= balanceOf[msg.sender] } (.and transferEns transferFrame) .box := by
  refine FunContract.ofValid' (args := call_part% 0 transferCall) ?_
  sol_symex; sol_export; close_wrapped

/-- `transfer` returns exactly where the caller's balance covers `amount`. -/
theorem transfer_total : TotalSpec (call_part% 1 transferCall) (call_part% 2 transferCall)
    cdlIn![uint se1, uint se2]{ se2 <= balanceOf[msg.sender] } transferEns transferFrame := by
  refine totalOfParts (by revert_seq) transfer_box
    (FunContract.ofValid' (args := call_part% 0 transferCall) ?_)
    (FunContract.ofValid' (args := call_part% 0 transferCall) ?_) <;> (sol_symex; sol_close)

/-- `transferFrom`'s `requires`: an unlimited or covering allowance, and a covering balance. -/
abbrev fromReq : Fml SolmateERC20 [.val .uint, .val .uint, .val .uint] :=
  cdlIn![uint se1, uint se2, uint se3]{
    (find(storage, allowance[se1][msg.sender]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∨
      se3 <= find(storage, allowance[se1][msg.sender])) ∧ se3 <= balanceOf[se1] }

/-- `transferFrom`'s `ensures` on balances, `transfer`'s from `holder`. -/
abbrev fromMoved : Fml SolmateERC20 [.val .bool, .oldNet, .old, .val .uint, .val .uint, .val .uint] :=
  cdlIn![uint se1, uint se2, uint se3, old, oldNet, bool r]{
    r == true ∧ find(old, balanceOf[se1]) >= se3 ∧
    (se1 != se2 → find(storage, balanceOf[se1]) = find(old, balanceOf[se1]) - se3) ∧
    (se1 != se2 ∧ find(old, balanceOf[se2]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se3 →
      find(storage, balanceOf[se2]) = find(old, balanceOf[se2]) + se3) ∧
    (se1 != se2 ∧ find(old, balanceOf[se2]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se3 →
      find(storage, balanceOf[se2]) = find(old, balanceOf[se2]) - (115792089237316195423570985008687907853269984665640564039457584007913129639935 - se3) - 1) ∧
    (se1 == se2 → find(storage, balanceOf[se2]) = find(old, balanceOf[se2])) }

/-- …and on the allowance: an unlimited one is kept, any other debited. -/
abbrev fromSpent : Fml SolmateERC20 [.val .bool, .oldNet, .old, .val .uint, .val .uint, .val .uint] :=
  cdlIn![uint se1, uint se2, uint se3, old, oldNet, bool r]{
    (find(old, allowance[se1][msg.sender]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
      find(storage, allowance[se1][msg.sender]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935) ∧
    (¬ (find(old, allowance[se1][msg.sender]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935) →
      find(old, allowance[se1][msg.sender]) >= se3 ∧
      find(storage, allowance[se1][msg.sender]) = find(old, allowance[se1][msg.sender]) - se3) }

abbrev fromFrame : Fml SolmateERC20 [.val .bool, .oldNet, .old, .val .uint, .val .uint, .val .uint] :=
  cdlIn![uint se1, uint se2, uint se3, old, oldNet, bool r]{
    find(storage, totalSupply) = find(old, totalSupply) ∧
    (∀ uint k; (k != se1 ∧ k != se2 → find(storage, balanceOf[k]) = find(old, balanceOf[k]))) ∧
    (∀ uint k; ∀ uint j; (¬ (k == se1 ∧ j == msg.sender) →
      find(storage, allowance[k][j]) = find(old, allowance[k][j]))) }

/-- The locals of `transferFrom`'s body past the allowance step, `allowed` on top. -/
abbrev FromCtx : Ctx := [.val .uint, .val .bool, .oldNet, .old, .val .uint, .val .uint, .val .uint]

/-- What holds after the allowance step: the allowance clauses, the rest of the storage kept. -/
abbrev fromMid : Fml SolmateERC20 FromCtx :=
  cdlIn![uint se1, uint se2, uint se3, old, oldNet, bool r, uint a]{
    find(old, balanceOf[se1]) >= se3 ∧
    (find(old, allowance[se1][msg.sender]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
      find(storage, allowance[se1][msg.sender]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935) ∧
    (¬ (find(old, allowance[se1][msg.sender]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935) →
      find(old, allowance[se1][msg.sender]) >= se3 ∧
      find(storage, allowance[se1][msg.sender]) = find(old, allowance[se1][msg.sender]) - se3) ∧
    find(storage, totalSupply) = find(old, totalSupply) ∧
    (∀ uint k; find(storage, balanceOf[k]) = find(old, balanceOf[k])) ∧
    (∀ uint k; ∀ uint j; (¬ (k == se1 ∧ j == msg.sender) →
      find(storage, allowance[k][j]) = find(old, allowance[k][j]))) }

/-- `transferFrom`'s contracts from their two halves, cut after the allowance step. -/
def fromCut (req : Fml SolmateERC20 [.val .uint, .val .uint, .val .uint])
    (ens : Fml SolmateERC20 [.val .bool, .oldNet, .old, .val .uint, .val .uint, .val .uint])
    (m : Modality) (ψ : Fml SolmateERC20 FromCtx) : (A : Prop) ×' (B : Prop) ×' (A → B →
      FunContract (call_part% 1 transferFromCall) (call_part% 2 transferFromCall) req ens m) :=
  ⟨_, _, fun a b => cutBody (args := call_part% 0 transferFromCall) ψ rfl a b⟩

abbrev fromBox := fromCut fromReq (.and (.and fromMoved fromSpent) fromFrame) .box fromMid

theorem fromBox_spend : fromBox.1 := by show Fml.Valid _; sol_prove <;> (sol_export; sol_plain)

def fromBoxLeaf : (L : Prop) ×' (L → fromBox.2.1) := by
  apply PSigma.mk; intro l; show Fml.Valid _; sol_prove; export_to l

theorem fromBox_move : fromBoxLeaf.1 := by intro _; intros; close_wrapped

abbrev fromRet := fromCut fromReq .tt .diamond
  cdlIn![uint se1, uint se2, uint se3, old, oldNet, bool r, uint a]{ se3 <= balanceOf[se1] }

theorem fromRet_spend : fromRet.1 := by show Fml.Valid _; sol_symex; sol_close
theorem fromRet_move : fromRet.2.1 := by show Fml.Valid _; sol_symex; sol_close

abbrev fromRev := fromCut (.not fromReq) .ff .box
  cdlIn![uint se1, uint se2, uint se3, old, oldNet, bool r, uint a]{
    ¬ (se3 <= find(storage, balanceOf[se1])) }

theorem fromRev_spend : fromRev.1 := by show Fml.Valid _; sol_symex; sol_close
theorem fromRev_move : fromRev.2.1 := by show Fml.Valid _; sol_symex; sol_close

/-- `transferFrom` returns exactly where the allowance is unlimited or covers `amount` and the
holder's balance covers it. -/
theorem transferFrom_total :
    TotalSpec (call_part% 1 transferFromCall) (call_part% 2 transferFromCall)
      fromReq (.and fromMoved fromSpent) fromFrame :=
  totalOfParts (by revert_seq) (fromBox.2.2 fromBox_spend (fromBoxLeaf.2 fromBox_move))
    (fromRet.2.2 fromRet_spend fromRet_move) (fromRev.2.2 fromRev_spend fromRev_move)

abbrev supplyFrame : Fml SolmateERC20 [.oldNet, .old, .val .uint, .val .uint] :=
  cdlIn![uint se1, uint se2, old, oldNet]{
    (∀ uint k; (k != se1 → find(storage, balanceOf[k]) = find(old, balanceOf[k]))) ∧
    (∀ uint k; ∀ uint j; find(storage, allowance[k][j]) = find(old, allowance[k][j])) }

/-- `_mint` returns where the new supply is within `uint`, and nowhere else. -/
theorem mint_returns :
    let req := cdlIn![uint se1, uint se2]{ totalSupply <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 }
    FunContract (call_part% 1 mintCall) (call_part% 2 mintCall) req .tt .diamond ∧
      FunContract (call_part% 1 mintCall) (call_part% 2 mintCall) (.not req) .ff .box := by
  constructor <;> refine FunContract.ofValid' (args := call_part% 0 mintCall) ?_ <;>
    (sol_symex; sol_close)

/-- `_mint` returns exactly where the new supply is within `uint`: the supply's checked sum, the
credit in both word cases. -/
theorem mint_total : TotalSpec (call_part% 1 mintCall) (call_part% 2 mintCall)
    cdlIn![uint se1, uint se2]{ totalSupply <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 }
    cdlIn![uint se1, uint se2, old, oldNet]{
      find(storage, totalSupply) = find(old, totalSupply) + se2 ∧
      (find(old, balanceOf[se1]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 →
        find(storage, balanceOf[se1]) = find(old, balanceOf[se1]) + se2) ∧
      (find(old, balanceOf[se1]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 →
        find(storage, balanceOf[se1]) = find(old, balanceOf[se1]) - (115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2) - 1) } supplyFrame := by
  refine totalOfParts (by revert_seq) (FunContract.ofValid' (args := call_part% 0 mintCall) ?_)
    mint_returns.1 mint_returns.2
  sol_symex; sol_export; close_wrapped

/-- `_burn` returns exactly where the holder's balance covers `amount`: the balance's checked
difference, the supply in both word cases. -/
theorem burn_total : TotalSpec (call_part% 1 burnCall) (call_part% 2 burnCall)
    cdlIn![uint se1, uint se2]{ se2 <= balanceOf[se1] }
    cdlIn![uint se1, uint se2, old, oldNet]{
      find(old, balanceOf[se1]) >= se2 ∧
      find(storage, balanceOf[se1]) = find(old, balanceOf[se1]) - se2 ∧
      (find(old, totalSupply) >= se2 →
        find(storage, totalSupply) = find(old, totalSupply) - se2) ∧
      (find(old, totalSupply) < se2 →
        find(storage, totalSupply) = 115792089237316195423570985008687907853269984665640564039457584007913129639935 - (se2 - find(old, totalSupply)) + 1) } supplyFrame := by
  refine totalOfParts (by revert_seq) (FunContract.ofValid' (args := call_part% 0 burnCall) ?_)
    (FunContract.ofValid' (args := call_part% 0 burnCall) ?_)
    (FunContract.ofValid' (args := call_part% 0 burnCall) ?_) <;> sol_symex
  · sol_export; close_wrapped
  all_goals sol_close

/-! ## Control: `transferFrom` without the unlimited allowance -/

/-- `fromReq` without its unlimited case. -/
abbrev finiteReq : Fml SolmateERC20 [.val .uint, .val .uint, .val .uint] :=
  cdlIn![uint se1, uint se2, uint se3]{
    se3 <= find(storage, allowance[se1][msg.sender]) ∧ se3 <= balanceOf[se1] }

/-- `fromSpent` without its unlimited case: every allowance is debited. -/
abbrev finiteSpent : Fml SolmateERC20 [.val .bool, .oldNet, .old, .val .uint, .val .uint, .val .uint] :=
  cdlIn![uint se1, uint se2, uint se3, old, oldNet, bool r]{
    find(storage, allowance[se1][msg.sender]) = find(old, allowance[se1][msg.sender]) - se3 }

/-- The state of the control: an unlimited allowance, `amount` 1 and a balance covering it. -/
abbrev unlimited : Fml SolmateERC20 [.val .uint, .val .uint, .val .uint] :=
  .and finiteReq cdlIn![uint se1, uint se2, uint se3]{
    find(storage, allowance[se1][msg.sender]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧ se3 == 1 }

theorem unlimitedRun : ⊨ᶠ dl!{
  ⟨ uint h = 3; uint t = 2; uint a = 1; allowance[h][msg.sender] = 115792089237316195423570985008687907853269984665640564039457584007913129639935; balanceOf[h] = 1; ⟩
    ((a <= find(storage, allowance[h][msg.sender]) ∧ a <= balanceOf[h]) ∧
      find(storage, allowance[h][msg.sender]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧ a == 1) } := by sol_symex; sol_close

/-- A typed state with an unlimited allowance is reached. -/
theorem unlimited_state : ∃ σ : State SolmateERC20 [.val .uint, .val .uint, .val .uint],
    holds σ unlimited := by
  have reach := fun (P : Prog SolmateERC20 [] [.val .uint, .val .uint, .val .uint])
      (hP : RevertSeq P) (h : holds (State.init _) (.modal .diamond P .nil unlimited)) => by
    have hr := hP.run (State.init _)
    rw [holds_modal_iff] at h
    unfold Prog.runSt at h
    revert h hr
    cases Prog.run (State.init _) P with
    | ok o => exact fun h _ => (⟨o.st, h.1⟩ : ∃ σ, holds σ unlimited)
    | error e => exact fun h hr => nomatch (hr e rfl).symm.trans h.1
  exact reach _ (by revert_seq) (unlimitedRun _)

abbrev keptCut := fromCut unlimited (.not finiteSpent) .box
  cdlIn![uint se1, uint se2, uint se3, old, oldNet, bool r, uint a]{
    find(old, allowance[se1][msg.sender]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧
      find(storage, allowance[se1][msg.sender]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧ se3 == 1 }

theorem kept_spend : keptCut.1 := by show Fml.Valid _; sol_prove <;> (sol_export; sol_plain)
theorem kept_move : keptCut.2.1 := by show Fml.Valid _; sol_prove; sol_export; sol_plain

/-- **Without the unlimited case the specification is no total one**: from `unlimited_state`
a return keeps the allowance, not debited (and the body returns: `transferFrom_total`). -/
theorem finite_not_total :
    ¬ TotalSpec (call_part% 1 transferFromCall) (call_part% 2 transferFromCall)
      finiteReq (.and fromMoved finiteSpent) fromFrame := by
  intro ht
  obtain ⟨σ, hσ⟩ := unlimited_state
  have hn := ht.normal σ hσ.1
  have hk := keptCut.2.2 kept_spend kept_move σ hσ
  have hr := RevertSeq.run (P := call_part% 2 transferFromCall) (by revert_seq)
    (CallRet.enterT (call_part% 1 transferFromCall) σ).st
  revert hn hk hr
  cases Prog.run (CallRet.enterT (call_part% 1 transferFromCall) σ).st
      (call_part% 2 transferFromCall) with
  | ok o => exact fun hn hk _ => hk.1 hn.1.1.2
  | error e => exact fun hn _ hr => nomatch (hr e rfl).symm.trans hn.1

/-- The two `requires` agree (a maximal allowance covers every `amount`), so the control
differs from `transferFrom_total` in `ensures` alone. -/
theorem finiteReq_iff (σ : State SolmateERC20 [.val .uint, .val .uint, .val .uint]) :
    holds σ finiteReq ↔ holds σ fromReq := by
  refine ⟨fun h => ⟨fun hn => hn.2 h.1, h.2⟩,
    LabelledOld.holds_anyState (φ := .imp fromReq finiteReq) ?_ σ⟩
  show Fml.Valid _; sol_export; sol_plain

/-! ## The port's obligations

Each is the port's own, unchanged.  Four are proved in the calculus (`⊢`, the form the census
reads) by the same exported leaves; `transferFrom`'s holds (`⊨ᶠ`) by its total specification. -/

theorem approve_proved : ⊢ approve_obligation := by
  sol_prove; sol_export; grind

def transferLeaf : (L : Prop) ×' (L → ⊢ transfer_obligation) := by
  apply PSigma.mk; intro l; sol_prove; export_to l

theorem transfer_proved : ⊢ transfer_obligation :=
  transferLeaf.2 (by intro _; intros; close_wrapped)

def mintLeaf : (L : Prop) ×' (L → ⊢ mint_obligation) := by
  apply PSigma.mk; intro l; sol_prove; export_to l

theorem mint_proved : ⊢ mint_obligation := mintLeaf.2 (by intro _; intros; close_wrapped)

theorem burn_proved : ⊢ burn_obligation := by sol_prove; sol_export; close_wrapped

/-- A total specification at any other caller: only the entry frame matters. -/
theorem anyCaller {C : Contract} {Γ Γ' Δ Δ' rs ps Γf : Ctx} {ret : CallRet Γ rs Γ'}
    {ret' : CallRet Δ rs Δ'} {body : Prog C (rs ++ ps) Γf} {req : Fml C ps}
    {ens frame : Fml C (rs ++ (Olds ++ ps))} (h : TotalSpec ret body req ens frame)
    (e : ∀ σ : State C ps, (ret'.enterT σ).st = (ret.enterT σ).st := by exact fun _ => rfl) :
    TotalSpec ret' body req ens frame :=
  ⟨fun σ hσ => by rw [e]; exact h.normal σ hσ, fun σ hσ => by rw [e]; exact h.revert σ hσ⟩

/-- `transferFrom`'s obligation by `transferFrom_total` at the box: what "post" leaves. -/
def fromPost : (L : Prop) ×' (L → ⊨ᶠ transferFrom_obligation) := by
  apply PSigma.mk; intro l
  unfold transferFrom_obligation
  sol_step
  total_contract .nonpayable (anyCaller transferFrom_total)
  · sol_symex; sol_close
  · sol_symex; exact l

def fromPostPlain : (L : Prop) ×' (L → fromPost.1) := by
  apply PSigma.mk; intro l; show Fml.Valid _; export_to l

theorem transferFrom_valid : ⊨ᶠ transferFrom_obligation :=
  fromPost.2 (fromPostPlain.2 (by intro _; intros; and_intros <;> assumption))

-- `#print axioms` of every headline theorem: the three standard axioms, no other.
open Lean Elab Command in run_elab do
  for decl in [``addW_cases, ``subW_cases, ``allowance_frame, ``approve_total, ``transfer_total,
    ``transferFrom_total, ``mint_total, ``burn_total, ``finite_not_total, ``approve_proved,
    ``transfer_proved, ``mint_proved, ``burn_proved, ``transferFrom_valid] do
    let deps ← collectAxioms decl
    unless deps.qsort Name.lt == #[``Classical.choice, ``propext, ``Quot.sound].qsort Name.lt do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.SolmateERC20
