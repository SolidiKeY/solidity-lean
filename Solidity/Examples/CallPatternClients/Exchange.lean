import Solidity.Semantics.ExternalTryWitness
import Solidity.Examples.SumInvariants.Vault
import Solidity.Examples.SumInvariants.FeeOnTransfer

namespace Solidity.Examples.CallPatternClients.Exchange
open Solidity.CallPatterns Solidity.MappingSum Solidity.Lifetime
open Semantics (ExtResult)
open SumInvariants.Accounting (checked)
open SumInvariants.FeeOnTransfer (word read_root)

def Exchange : Contract := contract!{
  uint immutable tokenA;
  uint immutable tokenB;
  uint bookedA;
  uint bookedB;
  constructor(uint a, uint b) { tokenA = a; tokenB = b; }
  function exchange(uint v) public {
    try I(tokenA).transferFrom(msg.sender, address(this), v) returns (bool ok) {
      require(ok);
    } catch { revert(); }
    bookedA += v;
    bookedB -= v;
    try I(tokenB).transfer (msg.sender, v) returns (bool ok) {
      require(ok);
    } catch { revert(); }
  }
  function exchangeSwallowing(uint v) public {
    try I(tokenA).transferFrom(msg.sender, address(this), v) returns (bool ok) {
      require(ok);
    } catch { revert(); }
    bookedA += v;
    bookedB -= v;
    try I(tokenB).transfer (msg.sender, v) returns (bool ok) { } catch { }
  }
}

/-- `tokenA`. -/ abbrev tokenA : SRef Exchange (.prim .uint) := .ofRoot "tokenA" rfl
/-- `tokenB`. -/ abbrev tokenB : SRef Exchange (.prim .uint) := .ofRoot "tokenB" rfl
/-- `bookedA`. -/ abbrev bookedA : SRef Exchange (.prim .uint) := .ofRoot "bookedA" rfl
/-- `bookedB`. -/ abbrev bookedB : SRef Exchange (.prim .uint) := .ofRoot "bookedB" rfl

/-- The locals at the second call: the captured `tokenB` and `tokenA`, and `v`. -/
abbrev Frame : Ctx := [.val .uint, .val .uint, .val .uint]
/-- The states `exchange(v)` is called in: `v` is the only local. -/
abbrev Entry := State Exchange [.val .uint]
/-- The argument `v`. -/ abbrev amount (σ : Entry) : Word := σ.env.1

/-- `tokenA.safeTransferFrom(msg.sender, address(this), v)`. -/
def pull : SafeCall Exchange [.val .uint, .val .uint] :=
  ⟨.local .here, .transferFrom (.env .msgSender rfl) (.env .selfAddress rfl) (.local (.there .here))⟩
/-- `tokenB.safeTransfer(msg.sender, v)`. -/
def pay : SafeCall Exchange Frame :=
  ⟨.local .here, .transfer (.env .msgSender rfl) (.local (.there (.there .here)))⟩
/-- `exchange` up to its second call, then `k`: the pull, both bookings, `tokenB` read. -/
def booking {Δ : Ctx} (k : Prog Exchange Frame Δ) :
    Prog Exchange [.val .uint] Δ :=
  .cons (.declLocal .uint (.user "a") (some (.read (.root "tokenA" rfl)))) <| .cons pull.stmt <|
  .cons (.opAssign .add rfl rfl (.root "bookedA" rfl) (.simple (.local (.there .here)))) <|
  .cons (.opAssign .sub rfl rfl (.root "bookedB" rfl) (.simple (.local (.there .here)))) <|
  .cons (.declLocal .uint (.user "b") (some (.read (.root "tokenB" rfl)))) k

/-- The state of the first call: `tokenA` read into a local. -/
def atPull (σ : Entry) : State Exchange [.val .uint, .val .uint] :=
  σ.push (t := .val .uint) (word σ.storage tokenA)
/-- The second call's locals and transaction: `tokenB` read into a local. The call is made in this
state with the booked storage (`booking_run`); its outcome does not depend on the storage. -/
def atPay (σ : Entry) : State Exchange Frame :=
  (atPull σ).push (t := .val .uint) (word σ.storage tokenB)

/-- What a completed exchange of `v` does to the storage. -/
structure Booked (v : Int) (s t : Storage Exchange) : Prop where
  a : readWord t bookedA = readWord s bookedA + v
  b : readWord t bookedB = readWord s bookedB - v
  tokenA : word t tokenA = word s tokenA
  tokenB : word t tokenB = word s tokenB

/-- The bookings are defined: `bookedA` does not overflow, `bookedB` covers `v`. -/
def Fits (σ : Entry) : Prop :=
  readWord σ.storage bookedA + (amount σ).val < Semantics.uintBound ∧
    (amount σ).val ≤ readWord σ.storage bookedB

theorem read_run {Γ : Ctx} (σ : State Exchange Γ) {n : Name} {x : Var}
    (h : Exchange.rootType n = some (.prim .uint)) :
    (Stmt.declLocal .uint x (some (.read (.root n h)))).runR σ =
      .ok ⟨σ.push (t := .val .uint) (word σ.storage (.ofRoot n h)), List.prefix_refl _⟩ := by
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1
    (Storage.find_ne_none_total σ.storage (.ofRoot n h) rfl)
  cases w with
  | prim w =>
    have e : word σ.storage (.ofRoot n h) = w := by
      apply Subtype.ext; show readWord _ _ = _; unfold readWord; rw [hw]
    rw [e]
    have hr : (Loc.root n h : Loc Exchange Γ _).resolveT σ = .ok (.ofRoot n h) := rfl
    have run : (Stmt.declLocal .uint x (some (.read (.root n h))) : Stmt Exchange Γ _).runR σ =
        TRun.declLocal .uint (some (.read (.root n h))) σ := rfl
    rw [run]
    simp only [TRun.declLocal, Val.evalT, hr, hw, TRes.ofOpt, bind, Except.bind, pure, Except.pure]
    rfl

/-- A checked `n += x` or `n -= x`: the new word written, or a revert out of range. -/
theorem book_run {Γ : Ctx} (σ : State Exchange Γ) {op : BinOp} {n : Name}
    {h : Exchange.rootType n = some (.prim .uint)} {x : Simple Exchange Γ .uint} {d : Int}
    {ha : op.hasCompoundAssign = true} {hq : PrimTy.uint.isNumeric = true}
    (hop : BinOp.arithInt op (readWord σ.storage (.ofRoot n h)) (x.evalT σ).val =
        some (readWord σ.storage (.ofRoot n h) + d)) :
    (∃ (v : Word) (t : Storage Exchange), v.val = readWord σ.storage (.ofRoot n h) + d ∧
      σ.storage.save (.ofRoot n h) (.prim v) = some t ∧
      (Stmt.opAssign op ha hq (.root n h) (.simple x)).runR σ = .ok ⟨σ.withStorage t, List.prefix_refl _⟩) ∨
    (¬ (0 ≤ readWord σ.storage (.ofRoot n h) + d ∧
        readWord σ.storage (.ofRoot n h) + d < Semantics.uintBound) ∧
      (Stmt.opAssign op ha hq (.root n h) (.simple x)).runR σ = .error .revert) := by
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1
    (Storage.find_ne_none_total σ.storage (.ofRoot n h) rfl)
  cases w with
  | prim w =>
    have e : w.val = readWord σ.storage (.ofRoot n h) := by unfold readWord; rw [hw]
    have run : (Stmt.opAssign op ha hq (.root n h) (.simple x)).runR σ =
        opStoreT σ op (.ofRoot n h) (x.evalT σ) := rfl
    have c : compoundT op .uint (PrimTy.key (p := .uint) (SVal.view (.prim w))) (PrimTy.key (x.evalT σ)) =
        PrimTy.uint.ofInt? (readWord σ.storage (.ofRoot n h) + d) := by
      show (BinOp.arithInt op w.val (x.evalT σ).val).bind _ = _
      rw [e, hop]; rfl
    rw [run]; unfold opStoreT; rw [hw]
    simp only [TRes.ofOpt, bind, Except.bind, c]
    cases hv : PrimTy.uint.ofInt? (readWord σ.storage (.ofRoot n h) + d) with
    | none =>
      refine .inr ⟨fun hr => ?_, rfl⟩
      have e : PrimTy.uint.ofInt? _ = some _ := dif_pos (decide_eq_true hr)
      rw [e] at hv; cases hv
    | some v =>
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1
        (Storage.save_ne_none_total σ.storage (.ofRoot n h) rfl (.prim v))
      refine .inl ⟨v, t, checked hv, ht, ?_⟩
      simp only [ht]; rfl

theorem word_eq {s t : Storage Exchange} {p : SRef Exchange (.prim .uint)}
    (h : readWord t p = readWord s p) : word t p = word s p := Subtype.ext h

theorem cons_ok {Γ Δ Ξ : Ctx} {s : Stmt Exchange Γ Δ} {P : Prog Exchange Δ Ξ}
    {σ : State Exchange Γ} {o : Out Exchange σ.H Δ} (h : s.runR σ = .ok o) :
    Prog.run σ (.cons s P) = (Prog.run o.st P).map fun p => ⟨p.st, o.ext.trans p.ext⟩ := by
  show TRun.seq s.runR P.runR σ = _
  unfold TRun.seq; rw [h]
theorem cons_error {Γ Δ Ξ : Ctx} {s : Stmt Exchange Γ Δ} {P : Prog Exchange Δ Ξ}
    {σ : State Exchange Γ} {e : THalt} (h : s.runR σ = .error e) :
    Prog.run σ (.cons s P) = .error e := by
  show TRun.seq s.runR P.runR σ = _
  unfold TRun.seq; rw [h]

/-- `exchange` up to its second call: it gets there, with both amounts booked, exactly when the
first call is accepted and the bookings are defined. -/
theorem booking_run {Δ : Ctx} (k : Prog Exchange Frame Δ)
    (σ : Entry) :
    ((strictAccepts (pull.outcome (atPull σ)) = true ∧ Fits σ) ∧
      ∃ t, Booked (amount σ).val σ.storage t ∧ Prog.run σ (booking k) =
        (Prog.run ((atPay σ).withStorage t) k).map fun o => ⟨o.st, o.ext⟩) ∨
    (¬ (strictAccepts (pull.outcome (atPull σ)) = true ∧ Fits σ) ∧
      Prog.run σ (booking k) = .error .revert) := by
  have hv := PrimTy.uint_nonneg (amount σ)
  have ha := bounds σ.storage bookedA
  have hb := bounds σ.storage bookedB
  have start {x} (h : ∀ f : Out Exchange σ.H _ → Out Exchange σ.H Δ, (∀ o, (f o).st = o.st) →
      Except.map f (Prog.run (atPull σ) _) = x) : Prog.run σ (booking k) = x :=
    (cons_ok (read_run σ rfl)).trans (h _ fun _ => rfl)
  by_cases hp : strictAccepts (pull.outcome (atPull σ)) = true
  case neg =>
    refine .inr ⟨fun h => hp h.1, start fun f _ => ?_⟩
    rw [cons_error (e := .revert)]; · rfl
    rw [SafeCall.run]; unfold SafeCall.resultBy; rw [if_neg hp]
  have r : pull.stmt.runR (atPull σ) = .ok ⟨atPull σ, List.prefix_refl _⟩ := by
    rw [SafeCall.run]; unfold SafeCall.resultBy; rw [if_pos hp]
  rcases (book_run (atPull σ) (op := .add) (n := "bookedA") (h := rfl) (ha := rfl) (hq := rfl)
    (x := .local (.there .here)) (d := (amount σ).val) rfl).symm with
    ⟨no, r₁⟩ | ⟨v₁, s₁, c₁, w₁, r₁⟩
  · refine .inr ⟨fun h => no ⟨Int.add_nonneg ha.1 hv, h.2.1⟩, start fun f _ => ?_⟩
    rw [cons_ok r, cons_error r₁]; rfl
  replace w₁ : σ.storage.save bookedA (.prim v₁) = some s₁ := w₁
  have hb₁ : readWord s₁ bookedB = readWord σ.storage bookedB := read_root (by decide) w₁
  rcases (book_run ((atPull σ).withStorage s₁) (op := .sub) (n := "bookedB") (h := rfl)
    (ha := rfl) (hq := rfl) (x := .local (.there .here)) (d := -(amount σ).val)
    (congrArg some Int.sub_eq_add_neg)).symm with ⟨no, r₂⟩ | ⟨v₂, s₂, c₂, w₂, r₂⟩
  · refine .inr ⟨fun h => no ?_, start fun f _ => ?_⟩
    · have := h.2.2; change 0 ≤ readWord s₁ bookedB + _ ∧ readWord s₁ bookedB + _ < _
      rw [hb₁]; omega
    rw [cons_ok r, cons_ok r₁, cons_error r₂]; rfl
  replace w₂ : s₁.save bookedB (.prim v₂) = some s₂ := w₂
  change v₁.val = readWord σ.storage bookedA + _ at c₁
  change v₂.val = readWord s₁ bookedB + _ at c₂
  have b₁ := word_bounds v₁; have b₂ := word_bounds v₂
  have kept {p : SRef Exchange (.prim .uint)} (h₁ : "bookedA" ≠ p.root) (h₂ : "bookedB" ≠ p.root) :
      word s₂ p = word σ.storage p := word_eq ((read_root h₂ w₂).trans (read_root h₁ w₁))
  have hB := kept (p := tokenB) (by decide) (by decide)
  refine .inl ⟨⟨hp, c₁ ▸ b₁.2, by omega⟩, s₂,
    ⟨?_, ?_, kept (by decide) (by decide), hB⟩, start fun f hf => ?_⟩
  · rw [read_root (by decide) w₂, read_save w₁, c₁]
  · rw [read_save w₂, c₂, hb₁]; omega
  rw [cons_ok r, cons_ok r₁, cons_ok r₂, cons_ok (read_run _ rfl)]
  show Except.map f (Except.map _ (Except.map _ (Except.map _ (Except.map _ (Prog.run
    ((((atPull σ).withStorage s₁).withStorage s₂).push (t := .val .uint) (word s₂ tokenB)) k))))) = _
  generalize word s₂ tokenB = w at hB ⊢; subst hB
  show Except.map f (Except.map _ (Except.map _ (Except.map _ (Except.map _ (Prog.run
    ((atPay σ).withStorage s₂) k))))) = _
  cases Prog.run ((atPay σ).withStorage s₂) k with
  | error => rfl
  | ok o =>
    refine congrArg Except.ok ?_
    have e := hf ⟨o.st, o.ext⟩
    show f ⟨o.st, o.ext⟩ = _
    revert e; generalize f ⟨o.st, o.ext⟩ = y
    intro e; cases y; cases e; rfl

/-- A call of either function, by its last statement `last`: `booking`, `last`, the locals popped. -/
def callWith (last : Stmt Exchange Frame Frame) :
    Prog Exchange [.val .uint] [.val .uint] :=
  .cons (.call "exchange" (Args.nil.snoc .uint (.user "v") (.simple (.local .here))) (.rets .nil)
    (booking (.cons last .nil))) .nil

theorem callWith_run (last : Stmt Exchange Frame Frame) (σ : Entry) : Prog.run σ (callWith last) =
    (Prog.run σ (booking (.cons last .nil))).map
      fun o => ⟨o.st.withEnv (TEnv.wk o.ext _ σ.env), o.ext⟩ := by
  have c : Stmt.runR (.call "exchange" (Args.nil.snoc .uint (.user "v") (.simple (.local .here)))
      (.rets .nil) (booking (.cons last .nil))) σ =
      (Prog.run σ (booking (.cons last .nil))).map
        fun o => ⟨o.st.withEnv (TEnv.wk o.ext _ σ.env), o.ext⟩ := by
    show (Prog.run σ (booking (.cons last .nil)) >>= _) = _
    cases Prog.run σ (booking (.cons last .nil)) <;> rfl
  cases h : Prog.run σ (booking (.cons last .nil)) with
  | error => rw [h] at c; exact cons_error c
  | ok => rw [h] at c; exact cons_ok c

/-- The compiled `exchange` runs as `booking`, then the SafeERC20 pattern `pay`. -/
theorem exchange_calls (σ : Entry) :
    Prog.run σ sumCall[Exchange]{ exchange } = Prog.run σ (callWith pay.stmt) := rfl

instance (σ : Entry) : Decidable (Fits σ) := inferInstanceAs (Decidable (_ ∧ _))
/-- Both calls are accepted and the bookings are defined. -/
def Settles (accepts : Option ExtResult → Bool) (σ : Entry) : Prop :=
  (accepts (pull.outcome (atPull σ)) = true ∧ Fits σ) ∧ accepts (pay.outcome (atPay σ)) = true

instance (accepts) (σ : Entry) : Decidable (Settles accepts σ) := inferInstanceAs (Decidable (_ ∧ _))

/-- What `exchange` does, with no premise, by what the modelled `try` accepts. -/
theorem exchange_run (σ : Entry) :
    (Settles strictAccepts σ ∧ ∃ t, Booked (amount σ).val σ.storage t ∧
      Prog.run σ sumCall[Exchange]{ exchange } = .ok ⟨σ.withStorage t, List.prefix_refl _⟩) ∨
    (¬ Settles strictAccepts σ ∧ Prog.run σ sumCall[Exchange]{ exchange } = .error .revert) := by
  rw [exchange_calls, callWith_run]
  rcases booking_run (.cons pay.stmt .nil) σ with ⟨hs, t, hb, hr⟩ | ⟨no, hr⟩
  · rw [hr]
    by_cases hp : strictAccepts (pay.outcome (atPay σ)) = true
    · refine .inl ⟨⟨hs, hp⟩, t, hb, ?_⟩
      have r : pay.stmt.runR ((atPay σ).withStorage t) =
          .ok ⟨(atPay σ).withStorage t, List.prefix_refl _⟩ := by
        rw [SafeCall.run]; exact if_pos hp
      rw [cons_ok r]; rfl
    · refine .inr ⟨fun h => hp h.2, ?_⟩
      have r : pay.stmt.runR ((atPay σ).withStorage t) = .error .revert := by
        rw [SafeCall.run]; exact if_neg hp
      rw [cons_error r]; rfl
  · exact .inr ⟨fun h => no h.1, by rw [hr]; rfl⟩

/-- The premises of the exchange: neither token's call succeeds with empty return data. -/
def exchangePremises (σ : Entry) : List ProtocolPremise :=
  pull.safePremises (atPull σ) ++ pay.safePremises (atPay σ)

/-- Without callbacks, `exchange` returns with both amounts booked exactly when SafeERC20 accepts
both calls and the bookings are defined, and reverts otherwise. -/
theorem exchange_outcome (σ : Entry) : ProtocolProof (exchangePremises σ)
    ((Settles safeAccepts σ ∧ ∃ t, Booked (amount σ).val σ.storage t ∧
      Prog.run σ sumCall[Exchange]{ exchange } = .ok ⟨σ.withStorage t, List.prefix_refl _⟩) ∨
    (¬ Settles safeAccepts σ ∧ Prog.run σ sumCall[Exchange]{ exchange } = .error .revert)) := by
  intro holds
  have h₁ : pull.StandardReturn (atPull σ) := holds _ (List.Mem.head _)
  have h₂ : pay.StandardReturn (atPay σ) := holds _ (List.Mem.tail _ (List.Mem.head _))
  have e : Settles strictAccepts σ = Settles safeAccepts σ := by
    unfold Settles
    rw [strictAccepts_eq_safeAccepts _ h₁, strictAccepts_eq_safeAccepts _ h₂]
  rw [← e]; exact exchange_run σ

/-! ## Transactions -/

/-- The contract deployed with two token addresses, and `exchange(v)` as its only entry. -/
def system : System Exchange (Word × Word) Word where
  deploy d := .cons (.block (.cons (.declLocal .uint (.user "a") (some (.simple (.lit d.1.1 d.1.2))))
    (.cons (.declLocal .uint (.user "b") (some (.simple (.lit d.2.1 d.2.2))))
      sumCall[Exchange]{ constructor }))) .nil
  call v := .cons (.block (.cons (.declLocal .uint (.user "v") (some (.simple (.lit v.1 v.2))))
    sumCall[Exchange]{ exchange })) .nil

/-- The state a transaction calls `exchange(v)` in. -/
def entered (w : World Exchange) (v : Word) (tx : TTx) : Entry :=
  ({ w.observe with tx := tx } : State Exchange []).push (t := .val .uint) v

theorem entered_storage (w : World Exchange) (v : Word) (tx : TTx) :
    (entered w v tx).storage = w.storage := Storage.resetTransient_none _ rfl

theorem system_run (w : World Exchange) (v : Word) (tx : TTx) (zero : tx.msgValue.1 = 0) :
    system.run w v tx = (Prog.run (entered w v tx) sumCall[Exchange]{ exchange }).map
      fun o => World.ofState (o.st.drop (.push .refl)) := by
  have b : Stmt.runR (.block (.cons (.declLocal .uint (.user "v") (some (.simple (.lit v.1 v.2))))
      sumCall[Exchange]{ exchange })) ({ w.observe with tx := tx } : State Exchange []) =
      (Prog.run (entered w v tx) sumCall[Exchange]{ exchange }).map
        fun o => ⟨o.st.drop (.push .refl), o.ext⟩ := by
    show Except.map _ (Except.map _ (Prog.run (entered w v tx) sumCall[Exchange]{ exchange })) = _
    cases Prog.run (entered w v tx) sumCall[Exchange]{ exchange } <;> rfl
  unfold System.run
  rw [World.enter_zero w tx zero, zero]
  show ((system.call v).run ({ w.observe with tx := tx } : State Exchange []) >>= _) = _
  cases h : Prog.run (entered w v tx) sumCall[Exchange]{ exchange } with
  | error =>
    rw [h] at b
    rw [show (system.call v).run _ = _ from cons_error b]; rfl
  | ok =>
    rw [h] at b
    rw [show (system.call v).run _ = _ from cons_ok b]; rfl

/-- **A completed transaction books both amounts or neither.** -/
theorem exchange_step {w t : World Exchange} {v : Word} {tx : TTx} (zero : tx.msgValue.1 = 0)
    (h : Step system w (.call v tx) t) : ProtocolProof (exchangePremises (entered w v tx))
      ((Settles safeAccepts (entered w v tx) ∧ Booked v.val w.storage t.storage) ∨
        (¬ Settles safeAccepts (entered w v tx) ∧ t.storage = w.storage)) := by
  intro holds
  have hr := system_run w v tx zero
  rcases exchange_outcome (entered w v tx) holds with ⟨hs, u, hb, e⟩ | ⟨no, e⟩ <;> rw [e] at hr
  · refine .inl ⟨hs, ?_⟩
    cases h with
    | commit _ _ run =>
      rw [hr] at run; cases run
      show Booked _ _ (Storage.resetTransient u)
      rw [Storage.resetTransient_none _ rfl, ← entered_storage w v tx]; exact hb
    | rollback _ _ run => rw [hr] at run; cases run
  · refine .inr ⟨no, ?_⟩
    cases h with
    | commit _ _ run => rw [hr] at run; cases run
    | rollback => rfl

/-- **A failure of the second call undoes the bookkeeping of the first.** -/
theorem second_failure_undoes {w : World Exchange} {v : Word} {tx : TTx} (zero : tx.msgValue.1 = 0)
    (first : strictAccepts (pull.outcome (atPull (entered w v tx))) = true ∧ Fits (entered w v tx))
    (second : strictAccepts (pay.outcome (atPay (entered w v tx))) = false) :
    (∃ s, Booked v.val w.storage s ∧ Prog.run (entered w v tx) (booking .nil) =
      .ok ⟨(atPay (entered w v tx)).withStorage s, List.prefix_refl _⟩) ∧
    Prog.run (entered w v tx) sumCall[Exchange]{ exchange } = .error .revert ∧
    ∀ t, Step system w (.call v tx) t → t.storage = w.storage := by
  have e : Prog.run (entered w v tx) sumCall[Exchange]{ exchange } = .error .revert := by
    rcases exchange_run (entered w v tx) with ⟨hs, _⟩ | ⟨_, e⟩
    · rw [hs.2] at second; cases second
    · exact e
  refine ⟨?_, e, fun t h => ?_⟩
  · rcases booking_run .nil (entered w v tx) with ⟨_, s, hb, hr⟩ | ⟨no, _⟩
    · exact ⟨s, entered_storage w v tx ▸ hb, hr⟩
    · exact absurd first no
  · have hr := system_run w v tx zero
    rw [e] at hr
    cases h with
    | commit _ _ run => rw [hr] at run; cases run
    | rollback => rfl

/-! ## The ghost ledger -/

/-- The move an accepted `pull` makes on the ledger of `tokenA`. -/
def moveIn (σ : Entry) (pre post : TokenLedger) (credit : Nat) : TokenMove :=
  ⟨pre, post, σ.tx.msgSender.1.toNat, σ.tx.selfAddress.1.toNat, (amount σ).1.toNat, credit⟩
/-- The move an accepted `pay` makes on the ledger of `tokenB`. -/
def moveOut (σ : Entry) (pre post : TokenLedger) (credit : Nat) : TokenMove :=
  ⟨pre, post, σ.tx.selfAddress.1.toNat, σ.tx.msgSender.1.toNat, (amount σ).1.toNat, credit⟩
theorem pull_move (σ : Entry) (pre post : TokenLedger) (credit : Nat) :
    pull.move (atPull σ) pre post credit = some (moveIn σ pre post credit) := rfl
theorem pay_move (σ : Entry) (pre post : TokenLedger) (credit : Nat) :
    pay.move (atPay σ) pre post credit = some (moveOut σ pre post credit) := rfl

/-- A run that returns books both amounts. -/
theorem returned {σ : Entry} {o} (h : Prog.run σ sumCall[Exchange]{ exchange } = .ok o) :
    Booked (amount σ).val σ.storage o.st.storage := by
  rcases exchange_run σ with ⟨_, t, hb, e⟩ | ⟨_, e⟩ <;> rw [e] at h <;> cases h
  exact hb

/-- `tokenA` alone, its ledger held fixed by the second call: the contract's balance covers
`bookedA` after a return if it did before. -/
theorem tokenA_covered (σ : Entry) {a₀ a₁ a₂ : TokenLedger} {credit : Nat}
    (before : readWord σ.storage bookedA ≤ a₀ σ.tx.selfAddress.1.toNat) :
    ProtocolProof [(moveIn σ a₀ a₁ credit).accountingPremise, (moveIn σ a₀ a₁ credit).feePremise,
        ⟨.balanceAccounting, a₂ = a₁⟩]
      (∀ o, Prog.run σ sumCall[Exchange]{ exchange } = .ok o →
        readWord o.st.storage bookedA ≤ a₂ σ.tx.selfAddress.1.toNat) := by
  intro holds o h
  have held : a₂ = a₁ := holds _ (.tail _ (.tail _ (.head _)))
  have m := (moveIn σ a₀ a₁ credit).mirror_in _ rfl fun p hp => holds p (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; exact hp.imp_right .inl)
  change a₁ σ.tx.selfAddress.1.toNat = a₀ σ.tx.selfAddress.1.toNat + (amount σ).1.toNat at m
  have := PrimTy.uint_nonneg (amount σ)
  rw [(returned h).a, held, m]; omega

/-- `tokenB` alone, its ledger held fixed by the first call: the contract's balance covers
`bookedB` after a return if it did before. A fee on this transfer is the caller's loss. -/
theorem tokenB_covered (σ : Entry) {b₀ b₁ b₂ : TokenLedger} {credit : Nat}
    (before : readWord σ.storage bookedB ≤ b₀ σ.tx.selfAddress.1.toNat) :
    ProtocolProof [⟨.balanceAccounting, b₁ = b₀⟩, (moveOut σ b₁ b₂ credit).accountingPremise]
      (∀ o, Prog.run σ sumCall[Exchange]{ exchange } = .ok o →
        readWord o.st.storage bookedB ≤ b₂ σ.tx.selfAddress.1.toNat) := by
  intro holds o h
  have held : b₁ = b₀ := holds _ (.head _)
  have m := (moveOut σ b₁ b₂ credit).mirror_out _ rfl fun p hp => holds p (.tail _ hp)
  change b₂ σ.tx.selfAddress.1.toNat = b₁ σ.tx.selfAddress.1.toNat - (amount σ).1.toNat at m
  have := PrimTy.uint_nonneg (amount σ)
  rw [(returned h).b, m, held]; omega

/-- One ledger for each token address. -/
abbrev Ledgers := Nat → TokenLedger
/-- The address in a token variable. -/
def addr (s : Storage Exchange) (p : SRef Exchange (.prim .uint)) : Nat := (word s p).1.toNat
/-- A call of the token at `a` moves no other token. `TokenMove.Accounting` does not say this. -/
def OnlyMoves (a : Nat) (L L' : Ledgers) : Prop := ∀ b, b ≠ a → L' b = L b
/-- The balances of the contract at `self` in both tokens are at least the booked amounts. -/
def Covered (self : Nat) (s : Storage Exchange) (L : Ledgers) : Prop :=
  readWord s bookedA ≤ L (addr s tokenA) self ∧ readWord s bookedB ≤ L (addr s tokenB) self

/-- The premises on two tokens, `L₀` before the exchange, `L₁` between the calls, `L₂` after. -/
def tokenPremises (σ : Entry) (L₀ L₁ L₂ : Ledgers) (c d : Nat) : List ProtocolPremise :=
  let a := addr σ.storage tokenA
  let b := addr σ.storage tokenB
  [(moveIn σ (L₀ a) (L₁ a) c).accountingPremise, (moveIn σ (L₀ a) (L₁ a) c).feePremise,
    ⟨.balanceAccounting, OnlyMoves a L₀ L₁⟩,
    (moveOut σ (L₁ b) (L₂ b) d).accountingPremise, ⟨.balanceAccounting, OnlyMoves b L₁ L₂⟩]

/-- **Two different tokens**: both balances stay at least the booked amounts. -/
theorem tokens_covered (σ : Entry) {L₀ L₁ L₂ : Ledgers} {c d : Nat}
    (ne : addr σ.storage tokenA ≠ addr σ.storage tokenB)
    (before : Covered σ.tx.selfAddress.1.toNat σ.storage L₀) :
    ProtocolProof (tokenPremises σ L₀ L₁ L₂ c d)
      (∀ o, Prog.run σ sumCall[Exchange]{ exchange } = .ok o →
        Covered σ.tx.selfAddress.1.toNat o.st.storage L₂) := by
  intro holds o h
  simp only [tokenPremises, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at holds
  obtain ⟨m₁, fee, only₁, m₂, only₂⟩ := holds
  have hb := returned h
  unfold Covered addr; rw [hb.tokenA, hb.tokenB]
  refine ⟨tokenA_covered (a₁ := L₁ (addr σ.storage tokenA)) (credit := c) σ before.1 ?_ o h,
    tokenB_covered (b₁ := L₁ (addr σ.storage tokenB)) (credit := d) σ before.2 ?_ o h⟩
  · exact List.forall_mem_cons.2 ⟨m₁, List.forall_mem_cons.2 ⟨fee, List.forall_mem_cons.2
      ⟨only₂ _ ne, nofun⟩⟩⟩
  · exact List.forall_mem_cons.2 ⟨only₁ _ ne.symm, List.forall_mem_cons.2 ⟨m₂, nofun⟩⟩

/-- **One token at both addresses**: the balance has to cover the sum of the booked amounts. That
sum is what an exchange keeps, and it implies the claim for each amount. -/
theorem same_token_covered (σ : Entry) {L₀ L₁ L₂ : Ledgers} {c d : Nat}
    (same : addr σ.storage tokenB = addr σ.storage tokenA)
    (before : readWord σ.storage bookedA + readWord σ.storage bookedB ≤
      L₀ (addr σ.storage tokenA) σ.tx.selfAddress.1.toNat) :
    ProtocolProof
      [(moveIn σ (L₀ (addr σ.storage tokenA)) (L₁ (addr σ.storage tokenA)) c).accountingPremise,
        (moveIn σ (L₀ (addr σ.storage tokenA)) (L₁ (addr σ.storage tokenA)) c).feePremise,
        (moveOut σ (L₁ (addr σ.storage tokenA)) (L₂ (addr σ.storage tokenA)) d).accountingPremise]
      (∀ o, Prog.run σ sumCall[Exchange]{ exchange } = .ok o →
        readWord o.st.storage bookedA + readWord o.st.storage bookedB ≤
          L₂ (addr σ.storage tokenA) σ.tx.selfAddress.1.toNat ∧
        Covered σ.tx.selfAddress.1.toNat o.st.storage L₂) := by
  intro holds o h
  have hb := returned h
  have m := (moveIn σ _ _ c).mirror_in _ rfl fun p hp => holds p (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; exact hp.imp_right .inl)
  have n := (moveOut σ _ _ d).mirror_out _ rfl fun p hp => holds p (.tail _ (.tail _ hp))
  have := PrimTy.uint_nonneg (amount σ)
  have ha := (bounds o.st.storage bookedA).1; have hb' := (bounds o.st.storage bookedB).1
  have key : readWord o.st.storage bookedA + readWord o.st.storage bookedB ≤
      L₂ (addr σ.storage tokenA) σ.tx.selfAddress.1.toNat := by
    simp only [moveIn] at m; simp only [moveOut] at n
    rw [n, m, hb.a, hb.b]; omega
  refine ⟨key, ?_⟩
  unfold Covered addr; rw [hb.tokenA, hb.tokenB]
  change _ ≤ (L₂ (addr σ.storage tokenA) _ : Int) ∧ _ ≤ (L₂ (addr σ.storage tokenB) _ : Int)
  rw [same]; omega

/-! ## Concrete states -/

/-- Caller `5` exchanges `1` at contract `9`; tokens `a` and `b` reply `r₁` and `r₂`. -/
def start (a b x y : Word) (r₁ r₂ : ExtResult) : Entry :=
  { storage := ((((Storage.init Exchange).save tokenA (.prim a)).bind
      (·.save tokenB (.prim b))).bind (·.save bookedA (.prim x))).bind
      (·.save bookedB (.prim y)) |>.getD (Storage.init Exchange)
    H := [], heap := Heap.empty, env := (⟨1, rfl⟩, ())
    tx := { msgSender := ⟨5, rfl⟩, selfAddress := ⟨9, rfl⟩, ext := [
      (⟨a, "transferFrom", [.uint ⟨5, rfl⟩, .uint ⟨9, rfl⟩, .uint ⟨1, rfl⟩]⟩, r₁),
      (⟨b, "transfer", [.uint ⟨5, rfl⟩, .uint ⟨1, rfl⟩]⟩, r₂)] } }

/-- The reply `true`. -/ abbrev yes : ExtResult := .ok [⟨1, rfl⟩]

/-- **Both premises of `exchange_outcome` are used**: if one token returns no data where SafeERC20
accepts, and the other is standard, SafeERC20 would settle and the model reverts. -/
theorem standard_needed :
    (let σ := start ⟨7, rfl⟩ ⟨8, rfl⟩ ⟨0, rfl⟩ ⟨1, rfl⟩ (.ok []) yes;
      pay.StandardReturn (atPay σ) ∧ Settles safeAccepts σ ∧
        Prog.run σ sumCall[Exchange]{ exchange } = .error .revert) ∧
    (let σ := start ⟨7, rfl⟩ ⟨8, rfl⟩ ⟨0, rfl⟩ ⟨1, rfl⟩ yes (.ok []);
      pull.StandardReturn (atPull σ) ∧ Settles safeAccepts σ ∧
        Prog.run σ sumCall[Exchange]{ exchange } = .error .revert) := by
  have standard {r} (h : strictAccepts r = true) : r ≠ some (.ok []) := fun e => by rw [e] at h; cases h
  have reverts {σ : Entry} (h : ¬ Settles strictAccepts σ) :
      Prog.run σ sumCall[Exchange]{ exchange } = .error .revert :=
    (exchange_run σ).elim (fun g => absurd g.1 h) (fun g => g.2)
  exact ⟨⟨standard (by decide +kernel), by decide +kernel, reverts (by decide +kernel)⟩,
    standard (by decide +kernel), by decide +kernel, reverts (by decide +kernel)⟩

/-- Balances of one token in which the caller `5` and the contract `9` hold `x` and `y`. -/
def holding (x y : Nat) : TokenLedger := fun a => if a = 5 then x else if a = 9 then y else 0

/-- A standard pull of `1` out of balances `1` and `1`, and a standard payment of `1` back. -/
theorem sample_moves {a b x y : Word} {r₁ r₂ : ExtResult} :
    (moveIn (start a b x y r₁ r₂) (holding 1 1) (holding 0 2) 1).Accounting ∧
    (moveOut (start a b x y r₁ r₂) (holding 0 2) (holding 1 1) 1).Accounting := by
  refine ⟨⟨(by decide : (5 : Nat) ≠ 9), rfl, rfl, fun z h₁ h₂ => ?_⟩,
    (by decide : (9 : Nat) ≠ 5), rfl, rfl, fun z h₁ h₂ => ?_⟩
  · change z ≠ 5 at h₁; change z ≠ 9 at h₂
    show holding 0 2 z = holding 1 1 z
    simp only [holding, if_neg h₁, if_neg h₂]
  · change z ≠ 9 at h₁; change z ≠ 5 at h₂
    show holding 1 1 z = holding 0 2 z
    simp only [holding, if_neg h₁, if_neg h₂]

/-- **With one token at both addresses `Covered` is not kept.** The balance `1` covers
`bookedA == 1` and `bookedB == 1`, but not their sum. Every premise of `tokens_covered` holds and
`exchange(1)` returns; the balance is still `1` and `bookedA` is `2`. -/
theorem same_token_not_covered : ∃ (σ : Entry) (L₀ L₁ L₂ : Ledgers) (c d : Nat) (o : _),
    addr σ.storage tokenA = addr σ.storage tokenB ∧ Covered σ.tx.selfAddress.1.toNat σ.storage L₀ ∧
    (∀ p ∈ exchangePremises σ ++ tokenPremises σ L₀ L₁ L₂ c d, p.claim) ∧
    Prog.run σ sumCall[Exchange]{ exchange } = .ok o ∧
    ¬ Covered σ.tx.selfAddress.1.toNat o.st.storage L₂ := by
  have hs : Settles strictAccepts (start ⟨7, rfl⟩ ⟨7, rfl⟩ ⟨1, rfl⟩ ⟨1, rfl⟩ yes yes) := by
    decide +kernel
  have ha : addr (start ⟨7, rfl⟩ ⟨7, rfl⟩ ⟨1, rfl⟩ ⟨1, rfl⟩ yes yes).storage tokenA = 7 := by
    decide +kernel
  have hb : addr (start ⟨7, rfl⟩ ⟨7, rfl⟩ ⟨1, rfl⟩ ⟨1, rfl⟩ yes yes).storage tokenB = 7 := by
    decide +kernel
  have x : readWord (start ⟨7, rfl⟩ ⟨7, rfl⟩ ⟨1, rfl⟩ ⟨1, rfl⟩ yes yes).storage bookedA = 1 := by
    decide +kernel
  have y : readWord (start ⟨7, rfl⟩ ⟨7, rfl⟩ ⟨1, rfl⟩ ⟨1, rfl⟩ yes yes).storage bookedB = 1 := by
    decide +kernel
  have standard {r} (h : strictAccepts r = true) : r ≠ some (.ok []) :=
    fun e => by rw [e] at h; cases h
  rcases exchange_run (start ⟨7, rfl⟩ ⟨7, rfl⟩ ⟨1, rfl⟩ ⟨1, rfl⟩ yes yes) with ⟨_, t, bk, e⟩ | ⟨no, _⟩
  case inr => exact absurd hs no
  refine ⟨_, fun _ => holding 1 1, fun z => if z = 7 then holding 0 2 else holding 1 1,
    fun _ => holding 1 1, 1, 1, _, ha.trans hb.symm, ?_, ?_, e, fun h => ?_⟩
  · unfold Covered; rw [x, y]; exact ⟨by decide, by decide⟩
  · simp only [exchangePremises, SafeCall.safePremises, tokenPremises, ha, hb, List.cons_append,
      List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨standard hs.1.1, standard hs.2, sample_moves.1, rfl, fun z hz => if_neg hz,
      sample_moves.2, fun z hz => (if_neg hz).symm⟩
  · have h : readWord t bookedA ≤ 1 := h.1
    rw [bk.a, x] at h; exact absurd h (by decide)

/-! ## Control: the second failure swallowed -/

/-- `exchangeSwallowing`'s second call: a `false` reply and a failed call are both ignored. -/
def swallow : Stmt Exchange Frame Frame :=
  .tryCall pay.ext SafeCall.okBinder .nil .nil .none .nil .nil .nil .nil false

theorem swallowing_calls (σ : Entry) :
    Prog.run σ sumCall[Exchange]{ exchangeSwallowing } = Prog.run σ (callWith swallow) := rfl

/-- If the second call replies `false` or reverts, `exchangeSwallowing` returns with both amounts
booked where `exchange` reverts. -/
theorem swallowing_returns (σ : Entry)
    (first : strictAccepts (pull.outcome (atPull σ)) = true ∧ Fits σ)
    (second : pay.outcome (atPay σ) = some (.ok [⟨0, rfl⟩]) ∨
      ∃ data, pay.outcome (atPay σ) = some (.other data)) :
    (∃ t, Booked (amount σ).val σ.storage t ∧ Prog.run σ sumCall[Exchange]{ exchangeSwallowing } =
      .ok ⟨σ.withStorage t, List.prefix_refl _⟩) ∧
    Prog.run σ sumCall[Exchange]{ exchange } = .error .revert := by
  constructor
  · rw [swallowing_calls, callWith_run]
    rcases booking_run (.cons swallow .nil) σ with ⟨_, t, hb, hr⟩ | ⟨no, _⟩
    · refine ⟨t, hb, ?_⟩
      have r : swallow.runR ((atPay σ).withStorage t) =
          .ok ⟨(atPay σ).withStorage t, List.prefix_refl _⟩ := by
        have nz : (pay.ext.addr.evalT ((atPay σ).withStorage t)).1 ≠ 0 := fun z => by
          have o : pay.outcome (atPay σ) = none := if_pos z
          rw [o] at second; rcases second with h | ⟨_, h⟩ <;> cases h
        have l : pay.outcome (atPay σ) = _ := if_neg nz
        rw [l] at second
        rcases second with h | ⟨d, h⟩
        · exact TRun.externalTry_ok pay.ext SafeCall.okBinder .nil .nil .none .nil .nil .nil .nil _
            _ [] (false, ()) rfl nz h
        · exact TRun.externalTry_other pay.ext SafeCall.okBinder .nil .nil .none .nil .nil .nil .nil
            _ d nz h
      rw [hr, cons_ok r]; rfl
    · exact absurd first no
  · rcases exchange_run σ with ⟨hs, _⟩ | ⟨_, e⟩
    · have := hs.2
      rcases second with h | ⟨_, h⟩ <;> rw [h] at this <;> cases this
    · exact e

/-- **The caller pays and receives nothing.** Tokens `7` and `8` are different, the pull keeps every
premise, the payment reverts and so moves nothing. `exchangeSwallowing(1)` returns with both amounts
booked, the caller has lost its one `7` and gained no `8`; `exchange(1)` reverts instead. -/
theorem caller_paid_for_nothing : ∃ (σ : Entry) (L₀ L₁ : Ledgers) (o : _),
    addr σ.storage tokenA = 7 ∧ addr σ.storage tokenB = 8 ∧
    pay.outcome (atPay σ) = some (.other []) ∧
    (moveIn σ (L₀ 7) (L₁ 7) 1).Accounting ∧ (moveIn σ (L₀ 7) (L₁ 7) 1).FeeFree ∧ OnlyMoves 7 L₀ L₁ ∧
    Prog.run σ sumCall[Exchange]{ exchangeSwallowing } = .ok o ∧
    Booked 1 σ.storage o.st.storage ∧
    L₀ 7 σ.tx.msgSender.1.toNat = 1 ∧ L₁ 7 σ.tx.msgSender.1.toNat = 0 ∧
    L₁ 8 σ.tx.msgSender.1.toNat = L₀ 8 σ.tx.msgSender.1.toNat ∧
    Prog.run σ sumCall[Exchange]{ exchange } = .error .revert := by
  have second : pay.outcome (atPay (start ⟨7, rfl⟩ ⟨8, rfl⟩ ⟨1, rfl⟩ ⟨1, rfl⟩ yes (.other []))) =
      some (.other []) := by decide +kernel
  obtain ⟨⟨t, bk, e⟩, r⟩ := swallowing_returns
    (start ⟨7, rfl⟩ ⟨8, rfl⟩ ⟨1, rfl⟩ ⟨1, rfl⟩ yes (.other [])) (by decide +kernel) (.inr ⟨_, second⟩)
  exact ⟨_, fun _ => holding 1 1, fun z => if z = 7 then holding 0 2 else holding 1 1, _,
    by decide +kernel, by decide +kernel, second, sample_moves.1, rfl, fun z hz => if_neg hz, e, bk,
    rfl, rfl, rfl, r⟩

end Solidity.Examples.CallPatternClients.Exchange
