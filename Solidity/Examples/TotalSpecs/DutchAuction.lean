import Solidity.Examples.Benchmark.Governance.DutchAuction
import Solidity.Examples.TotalSpecs.Support
import Solidity.Semantics.Deploy

/-! Total specification of the Dutch auction's `getPrice` and its uses: `getPrice` returns
exactly where `priceReq` holds (`getPrice_total`, `getPrice_returns_iff`); a constructor run
that returns leaves the storage `Priced` (`constructor_priced`), and on such a storage
`getPrice` returns from `startAt` to `expiresAt`, never a higher price later
(`priced_schedule`); after `expiresAt` it may revert (`expired_reverts`), so `requires
block.timestamp >= startAt` is not enough (`started_not_total`). -/

namespace Solidity.Examples.TotalSpecs.DutchAuction

open Solidity.Examples.Benchmark.Governance.DutchAuction
open scoped Scoped

local instance : InContract := ⟨DutchAuction⟩

/-! ## The storage as integers -/

/-- `type(uint).max`. -/
abbrev maxUint : Int :=
  115792089237316195423570985008687907853269984665640564039457584007913129639935

/-- The value of the `uint` state variable `x`. -/
def num (st : Storage DutchAuction) (x : Name)
    (h : DutchAuction.rootType x = some (.prim .uint) := by rfl) : Int :=
  (st.get h).view.val

/-- `startingPrice - discountRate * (t - startAt)`, on the integers. -/
def price (st : Storage DutchAuction) (t : Int) : Int :=
  num st "startingPrice" - num st "discountRate" * (t - num st "startAt")

/-- At `t` the auction has started and the discount is at most the starting price. -/
def Affordable (st : Storage DutchAuction) (t : Int) : Prop :=
  num st "startAt" ≤ t ∧ num st "discountRate" * (t - num st "startAt") ≤ num st "startingPrice"

/-- **The relation the constructor establishes**: `startAt <= expiresAt`, and the discount at
`expiresAt` is at most `startingPrice`. -/
def Priced (st : Storage DutchAuction) : Prop :=
  num st "startAt" ≤ num st "expiresAt" ∧
    num st "discountRate" * (num st "expiresAt" - num st "startAt") ≤ num st "startingPrice"

theorem num_range (st : Storage DutchAuction) (x : Name) (h) :
    0 ≤ num st x h ∧ num st x h ≤ maxUint := by
  have := (st.get h).view.2
  simp only [PrimTy.inRange, decide_eq_true_eq] at this
  unfold num maxUint
  omega

/-- A later discount is no smaller. -/
theorem discount_mono (st : Storage DutchAuction) {t t' : Int} (h : t ≤ t') :
    num st "discountRate" * (t - num st "startAt") ≤
      num st "discountRate" * (t' - num st "startAt") :=
  Int.mul_le_mul_of_nonneg_left (by omega) (num_range st _ _).1

theorem denote_num {Γ : Ctx} (τ : State DutchAuction Γ) (x : Name)
    (h : DutchAuction.rootType x = some (.prim .uint)) :
    Tm.denote τ (.app2 .find (.app0 .storage) (.app0 (.root x h))) =
      some (τ.storage.get h).view := by
  refine congrArg some ?_
  show SVal.wordOf (SVal.findM (τ.storage.get h) .nil) = _
  cases τ.storage.get h
  rfl

/-! ## (1) The total specification -/

def priceCall : Fml DutchAuction [] := dl!{ [ uint r = getPrice(); ] true }

/-- `requires block.timestamp >= startAt; requires discountRate * (block.timestamp - startAt)`
within `uint`, by a quotient that cannot overflow, and at most `startingPrice`. -/
def priceReq : Fml DutchAuction [] := cdlIn![]{
  startAt <= block.timestamp ∧
    (discountRate != 0 → block.timestamp - startAt <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 / discountRate) ∧
    discountRate * (block.timestamp - startAt) <= startingPrice }

/-- `priceReq` without the quotient, a checked product out of `uint` making its comparison
false: the form `sol_close` takes. -/
def checkedReq : Fml DutchAuction [] := cdlIn![]{
  startAt <= block.timestamp ∧ discountRate * (block.timestamp - startAt) <= startingPrice }

/-- `ensures \result == \old(startingPrice) - \old(discountRate) * (block.timestamp -
\old(startAt));`. -/
abbrev priceEns : Fml DutchAuction [.val .uint, .oldNet, .old] := cdlIn![old, oldNet, uint r]{
  r = find(old, startingPrice) - find(old, discountRate) * (block.timestamp - find(old, startAt)) }

/-- `assignable \nothing;`: each of the contract's seven state variables is unchanged. -/
abbrev priceFrame : Fml DutchAuction [.val .uint, .oldNet, .old] := cdlIn![old, oldNet, uint r]{
  find(storage, seller) = find(old, seller) ∧
    find(storage, startingPrice) = find(old, startingPrice) ∧
    find(storage, startAt) = find(old, startAt) ∧
    find(storage, expiresAt) = find(old, expiresAt) ∧
    find(storage, discountRate) = find(old, discountRate) ∧
    find(storage, sold) = find(old, sold) ∧
    find(storage, winner) = find(old, winner) }

theorem le_maxUint_div {d x : Int} (h : 0 < d) : x ≤ Int.tdiv maxUint d ↔ d * x ≤ maxUint := by
  rw [Int.tdiv_eq_ediv_of_nonneg (by decide), Int.le_ediv_iff_mul_le h, Int.mul_comm]

/-- The checked comparison `d * (t - s) <= p`, for `s <= t`, on the integers. -/
theorem checked_discount {s t d p : PrimTy.uint.Denote} (h : s.1 ≤ t.1) :
    (((if 0 ≤ t.1 - s.1 ∧ t.1 - s.1 <
            115792089237316195423570985008687907853269984665640564039457584007913129639936 then
          some (CloseS.uintOf (t.1 - s.1)) else none).bind fun b =>
        if 0 ≤ d.1 * b.1 ∧ d.1 * b.1 <
            115792089237316195423570985008687907853269984665640564039457584007913129639936 then
          some (CloseS.uintOf (d.1 * b.1)) else none).bind
      fun x => some (decide (x.1 ≤ p.1))) = some true ↔ d.1 * (t.1 - s.1) ≤ p.1 := by
  obtain ⟨s, hs⟩ := s; obtain ⟨t, ht⟩ := t; obtain ⟨d, hd⟩ := d; obtain ⟨p, hp⟩ := p
  simp only [PrimTy.inRange, decide_eq_true_eq] at hs ht hd hp
  dsimp only at h ⊢
  have h1 : 0 ≤ t - s ∧ t - s <
      115792089237316195423570985008687907853269984665640564039457584007913129639936 := by omega
  rw [if_pos h1, Option.bind_some, CloseS.uintOf_val h1]
  have h0 : 0 ≤ d * (t - s) := Int.mul_nonneg hd.1 h1.1
  split
  · rename_i h2
    rw [Option.bind_some, CloseS.uintOf_val h2, Option.some.injEq, decide_eq_true_eq]
  · exact ⟨nofun, fun _ => by omega⟩

/-- `le_maxUint_div` on the checked quotient. -/
theorem checked_quotient {s t d : PrimTy.uint.Denote} (h : s.1 ≤ t.1) (h0 : d.1 ≠ 0) :
    ((if 0 ≤ t.1 - s.1 ∧ t.1 - s.1 <
            115792089237316195423570985008687907853269984665640564039457584007913129639936 then
          some (CloseS.uintOf (t.1 - s.1)) else none).bind fun x =>
        ((if d.1 = 0 then none else some (Int.tdiv maxUint d.1)).bind PrimTy.uint.ofInt?).bind
          fun b => some (decide (x.1 ≤ b.1))) = some true ↔ d.1 * (t.1 - s.1) ≤ maxUint := by
  obtain ⟨s, hs⟩ := s; obtain ⟨t, ht⟩ := t; obtain ⟨d, hd⟩ := d
  simp only [PrimTy.inRange, decide_eq_true_eq] at hs ht hd
  dsimp only at h h0 ⊢
  have h1 : 0 ≤ t - s ∧ t - s <
      115792089237316195423570985008687907853269984665640564039457584007913129639936 := by omega
  have h2 : PrimTy.uint.inRange (Int.tdiv maxUint d) = true := by
    have h3 : 0 ≤ Int.tdiv maxUint d := Int.tdiv_nonneg (by decide) hd.1
    have h4 : Int.tdiv maxUint d ≤ maxUint := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by decide)]; exact Int.ediv_le_self d (by decide)
    simp only [PrimTy.inRange, decide_eq_true_eq]
    unfold maxUint at *
    omega
  rw [if_pos h1, if_neg h0, Option.bind_some, Option.bind_some, CloseS.uintOf_val h1]
  simp only [PrimTy.ofInt?, h2, dite_true, Option.bind_some, Option.some.injEq, decide_eq_true_eq]
  exact le_maxUint_div (by omega)

theorem checkedReq_iff (σ : State DutchAuction []) :
    holds σ checkedReq ↔ Affordable σ.storage σ.tx.timestamp.1 := by
  unfold checkedReq
  sol_close_eval
  simp only [denote_num, Option.bind_some]
  rw [Option.some.injEq, decide_eq_true_eq]
  exact and_congr_right checked_discount

/-- **`priceReq` is the three bounds on the integers.** -/
theorem priceReq_iff (σ : State DutchAuction []) :
    holds σ priceReq ↔ num σ.storage "startAt" ≤ σ.tx.timestamp.1 ∧
      num σ.storage "discountRate" * (σ.tx.timestamp.1 - num σ.storage "startAt") ≤ maxUint ∧
      num σ.storage "discountRate" * (σ.tx.timestamp.1 - num σ.storage "startAt") ≤
        num σ.storage "startingPrice" := by
  unfold priceReq
  sol_close_eval
  simp only [denote_num, Option.bind_some]
  rw [Option.some.injEq, decide_eq_true_eq]
  refine and_congr_right fun h => and_congr ?_ (checked_discount h)
  by_cases h0 : num σ.storage "discountRate" = 0
  · rw [h0, Int.zero_mul]
    exact iff_of_true (fun hn => absurd (congrArg some (Subtype.ext h0)) hn) (by decide)
  · exact (forall_prop_of_true fun e => h0 (congrArg Subtype.val (Option.some.inj e))).trans
      (checked_quotient h h0)

theorem priceReq_iff_affordable (σ : State DutchAuction []) :
    holds σ priceReq ↔ Affordable σ.storage σ.tx.timestamp.1 := by
  have := (num_range σ.storage "startingPrice" rfl).2
  rw [priceReq_iff]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, Int.le_trans h.2 this, h.2⟩⟩

theorem cons_revertOnly {Γ Γ' Γ'' : Ctx} {s : Stmt DutchAuction Γ Γ'}
    {P : Prog DutchAuction Γ' Γ''} {σ : State DutchAuction Γ} (hs : (Stmt.run σ s).RevertOnly)
    (hP : ∀ τ, (Prog.run τ P).RevertOnly) : (Prog.run σ (.cons s P)).RevertOnly := by
  show (TRun.seq s.runR P.runR σ).RevertOnly
  unfold TRun.seq
  change (s.runR σ).RevertOnly at hs
  revert hs
  cases s.runR σ with
  | ok o => exact fun _ => TRes.RevertOnly.map' (hP o.st) _
  | error e => intro hs e' he; cases he; exact hs _ rfl

theorem call_revertOnly {ps rs Γ Γ' Γf : Ctx} {ret : CallRet Γ rs Γ'}
    {body : Prog DutchAuction (rs ++ ps) Γf} (hb : ∀ σ, (Prog.run σ body).RevertOnly) (f : Name)
    (args : Args DutchAuction Γ ps) (σ : State DutchAuction Γ) :
    (Stmt.run σ (.call f args ret body)).RevertOnly := by
  show (TRun.call args ret body.ext body.runR σ).RevertOnly
  rw [TRun.call_eq]
  refine (args.evalT_revertOnly σ).bind fun a => ?_
  unfold TRun.callFrom
  exact TRes.RevertOnly.bind (hb _) fun _ => TRes.RevertOnly.ok _

theorem cons_error {Γ Γ' Γ'' : Ctx} {s : Stmt DutchAuction Γ Γ'} {P : Prog DutchAuction Γ' Γ''}
    {σ : State DutchAuction Γ} {e : THalt} (h : Stmt.run σ s = .error e) :
    Prog.run σ (.cons s P) = .error e := by
  show TRun.seq s.runR P.runR σ = _
  unfold TRun.seq
  rw [show s.runR σ = .error e from h]

theorem decl_revertOnly {Γ : Ctx} {p : PrimTy} (x : Var) (e : Val DutchAuction Γ p)
    (σ : State DutchAuction Γ) : (Stmt.run σ (.declLocal p x (some e))).RevertOnly :=
  (Val.evalT_revertOnly σ e).bind fun _ => TRes.RevertOnly.ok _

/-- `getPrice`'s body halts only by a revert (`Prog.revOnly` has no case for its
`uint x = e;`). -/
theorem body_revertOnly (σ : State DutchAuction [.val .uint]) :
    (Prog.run σ (call_part% 2 priceCall)).RevertOnly :=
  cons_revertOnly (decl_revertOnly _ _ _) fun _ => cons_revertOnly (decl_revertOnly _ _ _)
    fun τ => Prog.run_revertOnly _ rfl τ

theorem getPrice_normal : Fml.Valid (FunContract.obligation (call_part% 1 priceCall)
    (call_part% 2 priceCall) checkedReq (.and priceEns priceFrame) .diamond) := by
  unfold checkedReq
  sol_symex; sol_close

theorem getPrice_exceptional : Fml.Valid (FunContract.obligation (call_part% 1 priceCall)
    (call_part% 2 priceCall) (.not checkedReq) .ff .box) := by
  unfold checkedReq
  sol_symex; sol_close

/-- **The total specification of `getPrice`**, for a call in any context `Γ`: where `priceReq`
holds it returns the exact price and storage is unchanged, elsewhere it reverts. -/
theorem getPrice_total {Γ : Ctx} (res : Option (Idx Γ (.val .uint))) :
    TotalSpec (.val .uint (.fresh "se" 1) res) (call_part% 2 priceCall)
      priceReq priceEns priceFrame := by
  have hq σ : holds σ priceReq ↔ holds σ checkedReq :=
    (priceReq_iff_affordable σ).trans (checkedReq_iff σ).symm
  have hn : FunContract (.val .uint (.fresh "se" 1) res) (call_part% 2 priceCall) checkedReq
      (.and priceEns priceFrame) .diamond :=
    by refine FunContract.ofValid ?_; exact getPrice_normal
  have hr : FunContract (.val .uint (.fresh "se" 1) res) (call_part% 2 priceCall)
      (.not checkedReq) .ff .box :=
    by refine FunContract.ofValid ?_; exact getPrice_exceptional
  refine ⟨fun σ h => hn σ ((hq σ).1 h), fun σ hσ => ?_⟩
  have h' := hr σ (fun h => hσ ((hq σ).2 h))
  have hr := body_revertOnly (CallRet.enterT (.val .uint (.fresh "se" 1) res) σ).st
  revert h' hr
  cases Prog.run (CallRet.enterT (.val .uint (.fresh "se" 1) res) σ).st (call_part% 2 priceCall) with
  | ok o => exact fun h' _ => absurd h'.1 (fun hf => hf trivial)
  | error e => exact fun _ hr => ⟨e, rfl, .inl (hr e rfl)⟩

/-! ## (2) The constructor -/

def ctorCall : Fml DutchAuction [] := dl!{ [ constructor(p, r, d); ] true }

/-- `constructor(p, r, d);` with the locals `p`, `r`, `d` (newest first). -/
def ctorProg : Prog DutchAuction [.val .uint, .val .uint, .val .uint]
    [.val .uint, .val .uint, .val .uint] :=
  .cons (.call "constructor" (call_part% 0 ctorCall) (call_part% 1 ctorCall)
    (call_part% 2 ctorCall)) .nil

theorem ctor_exact : ⊢ dl!{ [ constructor(p, r, d); ]
    (startingPrice == p && discountRate == r && startAt == block.timestamp &&
      expiresAt == block.timestamp + d && p >= r * d) } := by
  sol_prove

theorem ctor_exact_priced : ⊨ᶠ dl!{
    (startingPrice == p && discountRate == r && startAt == block.timestamp &&
      expiresAt == block.timestamp + d && p >= r * d) →
    (startAt <= expiresAt && discountRate * (expiresAt - startAt) <= startingPrice) } := by
  sol_close

/-- `[ constructor(p, r, d); ] (startAt <= expiresAt && discountRate * (expiresAt - startAt) <=
startingPrice)`, from any storage. -/
theorem ctor_priced : ⊨ᶠ dl!{ [ constructor(p, r, d); ]
    (startAt <= expiresAt && discountRate * (expiresAt - startAt) <= startingPrice) } :=
  fun σ d r p => Modality.afterRunTR_imp (ctor_exact.fmlValid σ d r p) fun τ h =>
    ctor_exact_priced (τ.withEnv ()) τ.env.2.2.1 τ.env.2.1 τ.env.1 h

theorem priced_iff (σ : State DutchAuction []) :
    holds σ cdlIn![]{ startAt <= expiresAt ∧
      discountRate * (expiresAt - startAt) <= startingPrice } ↔ Priced σ.storage := by
  sol_close_eval
  simp only [denote_num, Option.bind_some]
  rw [Option.some.injEq, decide_eq_true_eq]
  exact and_congr_right checked_discount

/-- **A constructor run that returns leaves the storage `Priced`.** -/
theorem constructor_priced (σ : State DutchAuction [.val .uint, .val .uint, .val .uint]) {o}
    (h : Prog.run σ ctorProg = .ok o) : Priced o.st.storage := by
  have h1 := (holds_modal_iff _ _ _ _).1
    (ctor_priced (σ.withEnv ()) σ.env.2.2.1 σ.env.2.1 σ.env.1)
  have h2 : Prog.runSt σ ctorProg = .ok o.st := by unfold Prog.runSt; rw [h]; rfl
  change Modality.box.afterRunTR _ ((Prog.runSt σ ctorProg).bind _) at h1
  rw [h2] at h1
  exact (priced_iff (o.st.withEnv ())).1 h1.1

/-! ## (4) The specification at a diamond call -/

/-- `requires → ⟨ r = getPrice(); ⟩ r = startingPrice - discountRate * (block.timestamp -
startAt)`, by `getPrice_total`. -/
theorem getPrice_call : ⊨ᶠ dl!{
    startAt <= block.timestamp && discountRate * (block.timestamp - startAt) <= startingPrice →
    ⟨ r = getPrice(); ⟩ r = startingPrice - discountRate * (block.timestamp - startAt) } := by
  total_contract .view (getPrice_total _)
  · exact fun σ _ h => ⟨(priceReq_iff_affordable (σ.withEnv ())).2
      ((checkedReq_iff (σ.withEnv ())).1 h), nofun⟩
  · sol_symex; sol_close

/-! ## (3) From `startAt` to `expiresAt` -/

/-- `r = getPrice();` with the local `r`. -/
def priceProg : Prog DutchAuction [.val .uint] [.val .uint] :=
  .cons (.call "getPrice" .nil (.val .uint (.fresh "se" 1) (some .here))
    (call_part% 2 priceCall)) .nil

/-- The state `σ` in a block at time `t`. -/
def atTime {Γ : Ctx} (σ : State DutchAuction Γ) (t : PrimTy.uint.Denote) : State DutchAuction Γ :=
  { σ with tx := { σ.tx with timestamp := t } }

/-- `r = getPrice();` at time `t` returns, with `r == v`. -/
def Returns (σ : State DutchAuction [.val .uint]) (t v : PrimTy.uint.Denote) : Prop :=
  ∃ o, Prog.run (atTime σ t) priceProg = .ok o ∧ TEnv.get (t := .val .uint) .here o.st.env = v

theorem priceProg_revertOnly (σ : State DutchAuction [.val .uint]) :
    (Prog.run σ priceProg).RevertOnly :=
  cons_revertOnly (call_revertOnly body_revertOnly _ _ σ) fun _ => TRes.RevertOnly.ok _

theorem ens_price (τ : State DutchAuction [.val .uint])
    (h : holds τ cdlIn![uint r]{
      r = startingPrice - discountRate * (block.timestamp - startAt) }) :
    (TEnv.get (t := .val .uint) .here τ.env : PrimTy.uint.Denote).1 =
      price τ.storage τ.tx.timestamp.1 := by
  revert h
  sol_close_eval
  simp only [denote_num, Option.bind_some]
  intro h
  split at h
  · rename_i h1
    simp only [Option.bind_some, CloseS.uintOf_val h1] at h
    split at h
    · rename_i h2
      simp only [Option.bind_some, CloseS.uintOf_val h2] at h
      split at h
      · rename_i h3
        exact (congrArg Subtype.val (Option.some.inj h)).trans (CloseS.uintOf_val h3)
      · cases h
    · cases h
  · cases h

/-- **When `getPrice` returns, and what**, from any state: exactly where the auction has started
and the discount is at most `startingPrice`, and then the exact price. -/
theorem getPrice_returns_iff (σ : State DutchAuction [.val .uint]) (t v : PrimTy.uint.Denote) :
    Returns σ t v ↔ Affordable σ.storage t.1 ∧ v.1 = price σ.storage t.1 := by
  have ok (ha : Affordable σ.storage t.1) :
      ∃ w : PrimTy.uint.Denote, Returns σ t w ∧ w.1 = price σ.storage t.1 := by
    have h := (holds_modal_iff _ _ _ _).1 (getPrice_call (σ.withEnv () |> (atTime · t)) σ.env.1
      ((checkedReq_iff (atTime (σ.withEnv ()) t)).2 ha))
    change Modality.diamond.afterRunTR _ ((Prog.runSt (atTime σ t) priceProg).bind _) at h
    have hr := priceProg_revertOnly (atTime σ t)
    unfold Prog.runSt at h
    cases e : Prog.run (atTime σ t) priceProg with
    | error e' =>
      rw [e] at h
      exact nomatch (hr e' e).symm.trans h.1
    | ok o =>
      rw [e] at h
      have hf := (Prog.run_frame priceProg (μ := .view) rfl 0 e).1
      have hp := ens_price o.st h.1
      rw [(hf.keeps (by decide)).1, hf.tx] at hp
      exact ⟨_, ⟨o, e, rfl⟩, hp⟩
  constructor
  · rintro ⟨o, ho, hv⟩
    have ha : Affordable σ.storage t.1 := by
      refine Classical.byContradiction fun hn => ?_
      obtain ⟨e, he, -⟩ := (getPrice_total (Γ := [.val .uint]) (some .here)).revert.call_reverts
        "getPrice" (args := .nil) (σ := atTime σ t) (a := ()) rfl
        (fun h => hn ((priceReq_iff_affordable _).1 h))
      rw [show Prog.run (atTime σ t) priceProg = .error e from cons_error he] at ho
      cases ho
    obtain ⟨w, ⟨o', ho', hw⟩, hp⟩ := ok ha
    rw [ho] at ho'
    cases ho'
    exact ⟨ha, by rw [← hv, hw, hp]⟩
  · rintro ⟨ha, hv⟩
    obtain ⟨w, hw, hp⟩ := ok ha
    rwa [show v = w from Subtype.ext (hv.trans hp.symm)]

/-- Any two returned prices of one storage, `Priced` or not: the later is not higher. -/
theorem later_not_higher (σ : State DutchAuction [.val .uint]) {t t' v v' : PrimTy.uint.Denote}
    (ht : t.1 ≤ t'.1) (h : Returns σ t v) (h' : Returns σ t' v') : v'.1 ≤ v.1 := by
  have h := ((getPrice_returns_iff ..).1 h).2
  have h' := ((getPrice_returns_iff ..).1 h').2
  have := discount_mono σ.storage ht
  unfold price at h h'
  omega

/-- **On a `Priced` storage `getPrice` returns at every time from `startAt` to `expiresAt`**, and
the price at the later of two such times is not higher. -/
theorem priced_schedule (σ : State DutchAuction [.val .uint]) (h : Priced σ.storage)
    (t t' : PrimTy.uint.Denote) (hs : num σ.storage "startAt" ≤ t.1) (ht : t.1 ≤ t'.1)
    (he : t'.1 ≤ num σ.storage "expiresAt") :
    ∃ v v', Returns σ t v ∧ Returns σ t' v' ∧ v'.1 ≤ v.1 := by
  have ret (u : PrimTy.uint.Denote) (hu : num σ.storage "startAt" ≤ u.1)
      (hu' : u.1 ≤ num σ.storage "expiresAt") : ∃ v, Returns σ u v := by
    have h1 := Int.le_trans (discount_mono σ.storage hu') h.2
    have h0 := Int.mul_nonneg (num_range σ.storage "discountRate" rfl).1 (Int.sub_nonneg.2 hu)
    have hp := num_range σ.storage "startingPrice" rfl
    have hr : PrimTy.uint.inRange (price σ.storage u.1) = true := by
      simp only [PrimTy.inRange, decide_eq_true_eq]
      unfold price
      unfold maxUint at hp
      omega
    exact ⟨⟨_, hr⟩, (getPrice_returns_iff ..).2 ⟨⟨hu, h1⟩, rfl⟩⟩
  obtain ⟨v, hv⟩ := ret t hs (Int.le_trans ht he)
  obtain ⟨v', hv'⟩ := ret t' (Int.le_trans hs ht) he
  exact ⟨v, v', hv, hv', later_not_higher σ ht hv hv'⟩

/-! ## (5) Control: after the expiry -/

/-- `constructor(10, 1, 10);` deployed at time 5, read at time 16. -/
def expired : State DutchAuction [] :=
  match Contract.deployT DutchAuction (sol{ constructor(10, 1, 10); }) { timestamp := ⟨5, rfl⟩ } with
  | .ok τ => atTime τ ⟨16, rfl⟩
  | .error _ => State.init _

/-- The deployment returned, and `expired` is after `expiresAt`. -/
theorem expired_values : num expired.storage "startingPrice" = 10 ∧
    num expired.storage "discountRate" = 1 ∧ num expired.storage "startAt" = 5 ∧
    num expired.storage "expiresAt" = 15 ∧ expired.tx.timestamp.1 = 16 := by
  decide +kernel

theorem expired_priced : Priced expired.storage := by
  obtain ⟨h1, h2, h3, h4, -⟩ := expired_values
  unfold Priced
  rw [h1, h2, h3, h4]; decide

/-- `getPrice` reverts after the expiry: the discount 11 exceeds the price 10. -/
theorem expired_reverts : ∃ e, Prog.run (CallRet.enterT (call_part% 1 priceCall) expired).st
    (call_part% 2 priceCall) = .error e ∧ (e = .revert ∨ ∃ d, e = .revertWith d) := by
  refine (getPrice_total _).revert expired fun h => ?_
  obtain ⟨h1, h2, h3, -, h5⟩ := expired_values
  have := ((priceReq_iff_affordable _).1 h).2
  rw [h1, h2, h3, h5] at this
  exact absurd this (by decide)

/-- **`requires block.timestamp >= startAt;` alone gives no total specification of `getPrice`**,
whatever the `ensures` and the frame. -/
theorem started_not_total (ens frame : Fml DutchAuction [.val .uint, .oldNet, .old]) :
    ¬ TotalSpec (call_part% 1 priceCall) (call_part% 2 priceCall)
      cdlIn![]{ block.timestamp >= startAt } ens frame := by
  refine TotalSpec.not_of_reverts expired ?_ expired_reverts
  sol_close_eval
  simp only [denote_num, Option.bind_some]
  rw [Option.some.injEq, decide_eq_true_eq]
  obtain ⟨-, -, h3, -, h5⟩ := expired_values
  show num expired.storage "startAt" ≤ _
  rw [h3, h5]; decide

/-- info: 'Solidity.Examples.TotalSpecs.DutchAuction.getPrice_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms getPrice_total
/-- info: 'Solidity.Examples.TotalSpecs.DutchAuction.constructor_priced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms constructor_priced
/-- info: 'Solidity.Examples.TotalSpecs.DutchAuction.getPrice_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms getPrice_call
/-- info: 'Solidity.Examples.TotalSpecs.DutchAuction.getPrice_returns_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms getPrice_returns_iff
/-- info: 'Solidity.Examples.TotalSpecs.DutchAuction.priced_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms priced_schedule
/-- info: 'Solidity.Examples.TotalSpecs.DutchAuction.later_not_higher' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms later_not_higher
/-- info: 'Solidity.Examples.TotalSpecs.DutchAuction.started_not_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms started_not_total

end Solidity.Examples.TotalSpecs.DutchAuction
