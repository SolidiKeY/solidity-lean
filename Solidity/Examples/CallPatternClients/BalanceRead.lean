import Solidity.Calculus.CallPatterns.Sound
import Solidity.Calculus.Surface

/-!
# A share price read from `balanceOf` can be moved by a donation

A client of `Solidity.Goals.externalCallPatterns`. `Vault` prices one share in two
ways: `priceByBalance` divides the token balance it reads with the `balanceOf`
pattern by `shares`, `priceByBooked` divides the counter `booked`.

* The run of each is exact and needs no premise (`balancePrice_run`,
  `bookedPrice_run`): the first word the call returns decides `priceByBalance`; a
  call that fails, has no recorded outcome or returns no word reverts
  (`balancePrice_unanswered`), and both revert when `shares` is 0.
* A token move to the vault from someone else, between two states with the same
  vault storage, raises `priceByBalance` when the amount is at least `shares`
  (`donation_raises`; `donation_raises_iff` is the exact condition) and leaves
  `priceByBooked` as it was (`bookedPrice_later`, with no ledger premise).
* The two prices agree when the token balance is `booked` (`prices_agree`); they
  differ in the state `after`, reached from `before` by a donation (`prices_differ`).

**The ledger is an assumption about the token, not state of the model.** The
semantics keeps no state of another contract: a call's outcome is read from the
transaction's table (`TTx.ext`). `TokenLedger` is a ghost, and what ties it to the
run is the premise `answersPremise`: `balanceOf(address(this))` returns the ghost
balance. `donationPremises` lists every ledger premise of the donation theorems:
that answer before and after the move, `TokenMove.Accounting` and `TokenMove.FeeFree`.

The runs are those without callbacks (`Prog.runR`): the callee changes nothing of
the vault. A price read while a callback is open is not covered.
-/

namespace Solidity.Examples.CallPatternClients.BalanceRead

open Solidity.CallPatterns Semantics

def Vault : Contract := contract!{
  uint shares;
  uint booked;
  function priceByBalance(uint token) returns (uint price) {
    uint bal;
    try I(token).balanceOf(address(this)) returns (uint b) { bal = b; } catch { revert(); }
    require(shares != 0);
    price = bal / shares;
  }
  function priceByBooked(uint token) returns (uint price) {
    require(shares != 0);
    price = booked / shares;
  }
}

local instance : InContract := ⟨Vault⟩

open scoped Scoped

/-! ## The two functions -/

/-- A function's frame: the return variable `price`, then the parameter `token`. -/
abbrev Frame : Ctx := [.val .uint, .val .uint]

/-- `try token.balanceOf(address(this)) returns (uint b) { bal = b; } catch { revert(); }`
under the declaration of `bal`. -/
def ownBalance : BalanceOf Vault (.val .uint :: Frame) :=
  ⟨.local (.there (.there .here)), .env .selfAddress rfl, .here⟩

/-- `require(shares != 0);` -/
def requireShares {Γ : Ctx} : Stmt Vault Γ Γ :=
  .require (.binop .neB rfl rfl (.read (.root "shares" rfl)) (.simple (.lit 0 rfl)))

/-- The body of `priceByBalance`, its call the `balanceOf` pattern. -/
def balancePrice : Prog Vault Frame (.val .uint :: Frame) :=
  .cons (.declLocal .uint (.fresh "se" 3) none)
    (.cons ownBalance.stmt
      (.cons requireShares
        (.cons (.assignLocal (.there .here)
          (.binop .div rfl rfl (.simple (.local .here)) (.read (.root "shares" rfl)))) .nil)))

/-- The body of `priceByBooked`. -/
def bookedPrice : Prog Vault Frame Frame :=
  .cons requireShares
    (.cons (.assignLocal .here
      (.binop .div rfl rfl (.read (.root "booked" rfl)) (.read (.root "shares" rfl)))) .nil)

/-- `uint t = 7; uint r = f(t);`, the body of `f` inlined. -/
def callOf (f : Name) {Γ : Ctx} (body : Prog Vault Frame Γ) :
    Prog Vault [] [.val .uint, .val .uint] :=
  .cons (.declLocal .uint (.user "t") (some (.simple (.lit 7 rfl))))
    (.cons (.declLocal .uint (.user "r") none)
      (.cons (.call f (Args.nil.snoc .uint (.fresh "se" 1) (.simple (.local (.there .here))))
        (.val .uint (.fresh "se" 2) (some .here)) body) .nil))

/-- The Solidity call of `priceByBalance` runs `balancePrice`. The elaborated `try`
differs from the pattern only in what no run reads: the name of `b` and the call mode. -/
theorem source_balance (σ : State Vault []) :
    (sol{ uint t = 7; uint r = priceByBalance(t); } : Prog Vault [] _).runR σ =
      (callOf "priceByBalance" balancePrice).runR σ := rfl

/-- The Solidity call of `priceByBooked` is the call of `bookedPrice`. -/
theorem source_booked : (sol{ uint t = 7; uint r = priceByBooked(t); } : Prog Vault [] _) =
    callOf "priceByBooked" bookedPrice := rfl

/-! ## Their exact results -/

def sharesOf {Γ : Ctx} (σ : State Vault Γ) : PrimTy.uint.Denote :=
  SVal.view (σ.storage.get (f := "shares") (T := .prim .uint) rfl)

def bookedOf {Γ : Ctx} (σ : State Vault Γ) : PrimTy.uint.Denote :=
  SVal.view (σ.storage.get (f := "booked") (T := .prim .uint) rfl)

/-- Division rounding down, on words. -/
def quot (a s : PrimTy.uint.Denote) : PrimTy.uint.Denote :=
  ⟨a.1 / s.1, by
    have ha := a.2
    have hs := PrimTy.uint_nonneg s
    simp only [PrimTy.inRange, decide_eq_true_eq] at ha ⊢
    exact ⟨Int.ediv_nonneg ha.1 hs, Int.lt_of_le_of_lt (Int.ediv_le_self _ ha.1) ha.2⟩⟩

theorem div_evalT (a s : PrimTy.uint.Denote) (hs : s.1 ≠ 0) :
    BinOp.evalT .div (p := .uint) rfl a s = some (quot a s) := by
  show (if s.1 = 0 then none else some (Int.tdiv a.1 s.1)).bind PrimTy.uint.ofInt? = _
  rw [if_neg hs, Int.tdiv_eq_ediv_of_nonneg (PrimTy.uint_nonneg a)]
  exact dif_pos (quot a s).2

/-- What the vault's `balanceOf` call returned, from the entry of `priceByBalance`. -/
def answer (σ : State Vault Frame) : Option ExtResult :=
  ownBalance.outcome (σ.push (t := .val .uint) (PrimTy.dflt .uint))

/-- The exact result of `priceByBalance`: the first word returned, over `shares`. -/
def balanceResult (σ : State Vault Frame) : TRes (Out Vault σ.H (.val .uint :: Frame)) :=
  match answer σ with
  | some (.ok (w :: _)) =>
    if (sharesOf σ).1 = 0 then .error .revert
    else .ok ⟨(σ.setLocal .here (quot w (sharesOf σ))).push (t := .val .uint) w, List.prefix_refl _⟩
  | _ => .error .revert

/-- The exact result of `priceByBooked`. -/
def bookedResult (σ : State Vault Frame) : TRes (Out Vault σ.H Frame) :=
  if (sharesOf σ).1 = 0 then .error .revert
  else .ok ⟨σ.setLocal .here (quot (bookedOf σ) (sharesOf σ)), List.prefix_refl _⟩

theorem requireShares_run {Γ : Ctx} (σ : State Vault Γ) : requireShares.runR σ =
    if (sharesOf σ).1 = 0 then .error .revert else .ok ⟨σ, List.prefix_refl _⟩ := by
  show (if boolT (!decide ((sharesOf σ).1 = 0)) then _ else _) = _
  by_cases h : (sharesOf σ).1 = 0
  · rw [if_pos h, decide_eq_true h]; rfl
  · rw [if_neg h, decide_eq_false h]; rfl

/-- `price = a / shares;` where `a` evaluates to `x` and `shares` is not 0. -/
theorem assignPrice_run {Γ : Ctx} (σ : State Vault Γ) (i : Idx Γ (.val .uint))
    (a : Val Vault Γ .uint) (x : PrimTy.uint.Denote) (ha : a.evalT σ = .ok x)
    (hs : (sharesOf σ).1 ≠ 0) :
    (Stmt.assignLocal i (.binop .div rfl rfl a (.read (.root "shares" rfl)))).runR σ =
      .ok ⟨σ.setLocal i (quot x (sharesOf σ)), List.prefix_refl _⟩ := by
  have hv : (Val.binop .div rfl rfl a (.read (.root "shares" rfl)) : Val Vault Γ .uint).evalT σ =
      .ok (quot x (sharesOf σ)) := by
    show (a.evalT σ >>= fun x => TRes.ofOpt (BinOp.evalT .div (p := .uint) rfl x (sharesOf σ))) = _
    rw [ha]
    show TRes.ofOpt (BinOp.evalT .div (p := .uint) rfl x (sharesOf σ)) = _
    rw [div_evalT x _ hs]; rfl
  show ((Val.evalT σ _ : TRes PrimTy.uint.Denote) >>= fun v =>
    pure (⟨σ.setLocal i v, List.prefix_refl _⟩ : Out Vault σ.H Γ)) = _
  rw [hv]; rfl

/-- `require(shares != 0); price = a / shares;`, the end of both functions. -/
theorem price_run {Γ : Ctx} (σ : State Vault Γ) (i : Idx Γ (.val .uint))
    (a : Val Vault Γ .uint) (x : PrimTy.uint.Denote) (ha : a.evalT σ = .ok x) :
    (Prog.cons requireShares (.cons (.assignLocal i
      (.binop .div rfl rfl a (.read (.root "shares" rfl)))) .nil)).runR σ =
      if (sharesOf σ).1 = 0 then .error .revert
      else .ok ⟨σ.setLocal i (quot x (sharesOf σ)), List.prefix_refl _⟩ := by
  show TRun.seq requireShares.runR (TRun.seq (Stmt.runR (.assignLocal i
    (.binop .div rfl rfl a (.read (.root "shares" rfl))))) TRun.nil) σ = _
  unfold TRun.seq
  rw [requireShares_run]
  by_cases h : (sharesOf σ).1 = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    dsimp only
    rw [assignPrice_run σ i a x ha h]; rfl

/-- **`priceByBalance` runs as its specification, with no premise**, from the
`balanceOf` part of `externalCallPatterns`. -/
theorem balancePrice_run (σ : State Vault Frame) : balancePrice.runR σ = balanceResult σ := by
  have hb := externalCallPatterns_sound.2.2.2.1 Vault _ ownBalance
    (σ.push (t := .val .uint) (PrimTy.dflt .uint))
  show (TRun.seq ownBalance.stmt.runR (Prog.runR (.cons requireShares (.cons (.assignLocal
    (.there .here) (.binop .div rfl rfl (.simple (.local .here)) (.read (.root "shares" rfl))))
    .nil))) (σ.push (t := .val .uint) (PrimTy.dflt .uint))).map _ = _
  unfold balanceResult answer TRun.seq
  rw [hb]
  unfold BalanceOf.result
  rcases ownBalance.outcome (σ.push (t := .val .uint) (PrimTy.dflt .uint)) with
    _ | ((_ | ⟨w, ws⟩) | _ | _ | _) <;> try rfl
  dsimp only
  rw [price_run _ _ _ w rfl, show sharesOf ((σ.push (t := .val .uint) (PrimTy.dflt .uint)).setLocal
    ownBalance.into w) = sharesOf σ from rfl]
  by_cases h : (sharesOf σ).1 = 0
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl

/-- **`priceByBooked` runs as its specification**; it calls nobody. -/
theorem bookedPrice_run (σ : State Vault Frame) : bookedPrice.runR σ = bookedResult σ :=
  price_run σ .here (.read (.root "booked" rfl)) (bookedOf σ) rfl

/-! ## The value returned -/

/-- What a call of `priceByBalance` returns: `price` where its body ends. -/
def priceByBalance (σ : State Vault Frame) : TRes PrimTy.uint.Denote :=
  (balancePrice.runR σ).map fun o => TEnv.get (.there .here) o.st.env

/-- What a call of `priceByBooked` returns. -/
def priceByBooked (σ : State Vault Frame) : TRes PrimTy.uint.Denote :=
  (bookedPrice.runR σ).map fun o => TEnv.get .here o.st.env

/-- The first word returned decides the price; later words are not read. -/
theorem balancePrice_answered {σ : State Vault Frame} {w : Word} {ws : List Word}
    (h : answer σ = some (.ok (w :: ws))) : priceByBalance σ =
      if (sharesOf σ).1 = 0 then .error .revert else .ok (quot w (sharesOf σ)) := by
  unfold priceByBalance
  rw [balancePrice_run, balanceResult, h]
  dsimp only
  split <;> rfl

/-- A call with no word to read reverts, whatever `shares` is: a failure of any
kind, empty return data, no recorded outcome, or the token at address 0. -/
theorem balancePrice_unanswered {σ : State Vault Frame}
    (h : ∀ w ws, answer σ ≠ some (.ok (w :: ws))) : balancePrice.runR σ = .error .revert := by
  rw [balancePrice_run, balanceResult]
  split
  · next w ws hw => exact absurd hw (h w ws)
  · rfl

/-- With no shares `priceByBalance` reverts, whatever the call returned. -/
theorem balancePrice_noShares {σ : State Vault Frame} (h : (sharesOf σ).1 = 0) :
    balancePrice.runR σ = .error .revert := by
  rw [balancePrice_run, balanceResult]
  split
  · rw [if_pos h]
  · rfl

theorem bookedPrice_value (σ : State Vault Frame) : priceByBooked σ =
    if (sharesOf σ).1 = 0 then .error .revert else .ok (quot (bookedOf σ) (sharesOf σ)) := by
  unfold priceByBooked
  rw [bookedPrice_run, bookedResult]
  split <;> rfl

/-! ## A donation on the ghost ledger -/

/-- The vault's address, as a ledger names it. -/
def self (σ : State Vault Frame) : Nat := σ.tx.selfAddress.1.toNat

/-- The same call in a later transaction `tx`, no code of the vault run in
between: its storage, address and arguments are as they were, what the token
answers (`tx.ext`) is `tx`'s. -/
def later (σ : State Vault Frame) (tx : TTx) : State Vault Frame :=
  { σ with tx := { tx with selfAddress := σ.tx.selfAddress } }

/-- The token answers `balanceOf(address(this))` with the vault's balance on `L`. -/
def Answers (σ : State Vault Frame) (L : TokenLedger) : Prop :=
  ∃ w ws, answer σ = some (.ok (w :: ws)) ∧ w.1.toNat = L (self σ)

/-- `Answers` as a premise about the token's books, so under `balanceAccounting`. -/
def answersPremise (σ : State Vault Frame) (L : TokenLedger) : ProtocolPremise :=
  ⟨.balanceAccounting, Answers σ L⟩

/-- Every ledger premise of the donation theorems: the token answers with its
ledger before and after the move, debits and credits, and takes no fee. -/
def donationPremises (σ : State Vault Frame) (tx : TTx) (m : TokenMove) : List ProtocolPremise :=
  [answersPremise σ m.pre, answersPremise (later σ tx) m.post, m.accountingPremise, m.feePremise]

example (σ : State Vault Frame) (tx : TTx) (m : TokenMove) :
    ProtocolPremise.reportKeys (donationPremises σ tx m) =
      ["balanceAccounting", "balanceAccounting", "balanceAccounting", "noFeeOnTransfer"] := rfl

/-- Under `Answers` the price is the ledger balance over `shares`. -/
theorem balancePrice_ledger {σ : State Vault Frame} {L : TokenLedger} (h : Answers σ L)
    (hs : (sharesOf σ).1 ≠ 0) :
    ∃ p, priceByBalance σ = .ok p ∧ p.1 = (L (self σ) : Int) / (sharesOf σ).1 := by
  obtain ⟨w, ws, hw, hL⟩ := h
  refine ⟨_, (balancePrice_answered hw).trans (if_neg hs), ?_⟩
  rw [← hL, Int.toNat_of_nonneg (PrimTy.uint_nonneg w)]; rfl

/-- **The prices before and after a move to the vault**, whose sender is then
someone else; that the vault did not start the move is `later`. -/
theorem donation_prices (σ : State Vault Frame) (tx : TTx) (m : TokenMove)
    (hdst : m.dst = self σ) (hs : (sharesOf σ).1 ≠ 0) :
    ProtocolProof (donationPremises σ tx m) (m.src ≠ self σ ∧
      ∃ p q, priceByBalance σ = .ok p ∧ priceByBalance (later σ tx) = .ok q ∧
        p.1 = (m.pre (self σ) : Int) / (sharesOf σ).1 ∧
        q.1 = ((m.pre (self σ) + m.amount : Nat) : Int) / (sharesOf σ).1) := by
  intro holds
  have before : Answers σ m.pre := holds _ (.head _)
  have after : Answers (later σ tx) m.post := holds _ (.tail _ (.head _))
  have books : m.Accounting := holds _ (.tail _ (.tail _ (.head _)))
  have gained : m.post (self σ) = m.pre (self σ) + m.amount :=
    externalCallPatterns_sound.2.2.2.2.1 m _ hdst fun x hx => holds x (.tail _ (.tail _ hx))
  obtain ⟨p, hp, ep⟩ := balancePrice_ledger before hs
  obtain ⟨q, hq, eq⟩ := balancePrice_ledger after hs
  exact ⟨hdst ▸ books.1, p, q, hp, hq, ep, gained ▸ eq⟩

/-- **When a donation raises the price**: exactly when the amount fills up the
remainder the division dropped. -/
theorem donation_raises_iff (σ : State Vault Frame) (tx : TTx) (m : TokenMove)
    (hdst : m.dst = self σ) (hs : (sharesOf σ).1 ≠ 0) :
    ProtocolProof (donationPremises σ tx m) (∃ p q, priceByBalance σ = .ok p ∧
      priceByBalance (later σ tx) = .ok q ∧
      (p.1 < q.1 ↔ (sharesOf σ).1 ≤ (m.pre (self σ) : Int) % (sharesOf σ).1 + m.amount)) := by
  intro holds
  obtain ⟨-, p, q, hp, hq, ep, eq⟩ := donation_prices σ tx m hdst hs holds
  refine ⟨p, q, hp, hq, ?_⟩
  have pos : 0 < (sharesOf σ).1 := by have := PrimTy.uint_nonneg (sharesOf σ); omega
  rw [ep, eq, Int.lt_iff_add_one_le, Int.le_ediv_iff_mul_le pos, Int.add_mul, Int.one_mul]
  have := Int.emod_add_mul_ediv (m.pre (self σ) : Int) (sharesOf σ).1
  rw [Int.mul_comm] at this
  omega

/-- **A donation of at least `shares` raises the price read from the balance**. -/
theorem donation_raises (σ : State Vault Frame) (tx : TTx) (m : TokenMove)
    (hdst : m.dst = self σ) (hs : (sharesOf σ).1 ≠ 0) (large : (sharesOf σ).1 ≤ m.amount) :
    ProtocolProof (donationPremises σ tx m) (∃ p q, priceByBalance σ = .ok p ∧
      priceByBalance (later σ tx) = .ok q ∧ p.1 < q.1) := by
  intro holds
  obtain ⟨p, q, hp, hq, h⟩ := donation_raises_iff σ tx m hdst hs holds
  exact ⟨p, q, hp, hq, h.2 (by have := Int.emod_nonneg (m.pre (self σ) : Int) hs; omega)⟩

/-- **No later transaction changes `priceByBooked`** while the vault's storage
stays, so no donation does: no premise about the token is used. -/
theorem bookedPrice_later (σ : State Vault Frame) (tx : TTx) :
    priceByBooked (later σ tx) = priceByBooked σ := by
  rw [bookedPrice_value, bookedPrice_value]; rfl

/-! ## Where the two prices agree -/

/-- The prices agree when the word returned is `booked`; with no shares both revert. -/
theorem prices_agree_word {σ : State Vault Frame} {ws : List Word}
    (h : answer σ = some (.ok (bookedOf σ :: ws))) : priceByBalance σ = priceByBooked σ := by
  rw [balancePrice_answered h, bookedPrice_value]

/-- **The prices agree when the token balance is `booked`**, under the one
premise that the token answers with its ledger. -/
theorem prices_agree (σ : State Vault Frame) (L : TokenLedger)
    (h : L (self σ) = (bookedOf σ).1.toNat) :
    ProtocolProof [answersPremise σ L] (priceByBalance σ = priceByBooked σ) := by
  intro holds
  obtain ⟨w, ws, hw, hL⟩ : Answers σ L := holds _ (.head _)
  have : w = bookedOf σ := Subtype.ext (by
    have := PrimTy.uint_nonneg w
    have := PrimTy.uint_nonneg (bookedOf σ)
    omega)
  exact prices_agree_word (this ▸ hw)

/-! ## A donation, run -/

/-- The table in which the token 7 answers `balanceOf(1)` with `r`. -/
def table (r : ExtResult) : TTx :=
  { selfAddress := ⟨1, rfl⟩, ext := [(⟨⟨7, rfl⟩, "balanceOf", [.uint ⟨1, rfl⟩]⟩, r)] }

/-- The vault at address 1 with `shares` and `booked` both 10, called with
the token 7, which answers `r`. -/
def vault (r : ExtResult) : State Vault Frame where
  storage := ((Storage.init Vault).set (f := "shares") (T := .prim .uint) rfl
    (.prim (⟨10, rfl⟩ : PrimTy.uint.Denote))).set (f := "booked") (T := .prim .uint) rfl
      (.prim (⟨10, rfl⟩ : PrimTy.uint.Denote))
  H := []
  heap := Heap.empty
  env := (⟨0, rfl⟩, ⟨7, rfl⟩, ())
  tx := table r

/-- The balance is `booked`. -/
def before : State Vault Frame := vault (.ok [⟨10, rfl⟩])

/-- The vault's storage as in `before`, ten more tokens answered. -/
def after : State Vault Frame := later before (table (.ok [⟨20, rfl⟩]))

/-- Address 2 sends the vault ten tokens. -/
def gift : TokenMove :=
  ⟨fun _ => 10, fun a => if a = 1 then 20 else if a = 2 then 0 else 10, 2, 1, 10, 10⟩

/-- The premises of the donation theorems hold together. -/
theorem gift_premises :
    ∀ x ∈ donationPremises before (table (.ok [⟨20, rfl⟩])) gift, x.claim := by
  intro x hx
  simp only [donationPremises, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨⟨10, rfl⟩, [], rfl, rfl⟩
  · exact ⟨⟨20, rfl⟩, [], rfl, rfl⟩
  · refine ⟨by decide, rfl, rfl, fun a h2 h1 => ?_⟩
    have h2 : a ≠ 2 := h2
    have h1 : a ≠ 1 := h1
    simp only [gift, h1, h2, if_false]
  · rfl

/-- The no-fee premise is needed: a token that debits ten and credits nothing
keeps its books and answers with them, and the price stays. -/
theorem fee_needed : ∃ m : TokenMove, m.dst = self before ∧ m.Accounting ∧
    (sharesOf before).1 ≤ m.amount ∧ Answers before m.pre ∧
    Answers (later before (table (.ok [⟨10, rfl⟩]))) m.post ∧
    priceByBalance (later before (table (.ok [⟨10, rfl⟩]))) = priceByBalance before := by
  refine ⟨⟨fun _ => 10, fun a => if a = 2 then 0 else 10, 2, 1, 10, 0⟩, rfl,
    ⟨by decide, rfl, rfl, fun a h2 _ => if_neg h2⟩, by decide,
    ⟨⟨10, rfl⟩, [], rfl, rfl⟩, ⟨⟨10, rfl⟩, [], rfl, rfl⟩, rfl⟩

/-- **The prices differ in `after`**: 2 by the balance, 1 by `booked`; in
`before` both are 1. -/
theorem prices_differ :
    priceByBalance before = .ok ⟨1, rfl⟩ ∧ priceByBooked before = .ok ⟨1, rfl⟩ ∧
    priceByBalance after = .ok ⟨2, rfl⟩ ∧ priceByBooked after = .ok ⟨1, rfl⟩ ∧
    priceByBalance after ≠ priceByBooked after := by
  have hb : priceByBalance after = .ok ⟨2, rfl⟩ :=
    balancePrice_answered (w := ⟨20, rfl⟩) (ws := []) rfl
  have hk : priceByBooked after = .ok ⟨1, rfl⟩ := bookedPrice_value after
  refine ⟨balancePrice_answered (w := ⟨10, rfl⟩) (ws := []) rfl, bookedPrice_value before,
    hb, hk, fun h => ?_⟩
  rw [hb, hk] at h
  exact absurd (congrArg Subtype.val (Except.ok.inj h)) (by decide)

/-- The division hides a small donation: one token more is still a price of 1. -/
example : priceByBalance (later before (table (.ok [⟨11, rfl⟩]))) = priceByBalance before :=
  .trans (b := .ok ⟨1, rfl⟩) (balancePrice_answered (w := ⟨11, rfl⟩) (ws := []) rfl)
    prices_differ.1.symm

/-- Empty return data, a failed call and a call with no recorded outcome revert. -/
example : balancePrice.runR (vault (.ok [])) = .error .revert :=
  balancePrice_unanswered fun _ _ h => by cases h
example : balancePrice.runR (vault (.error [])) = .error .revert :=
  balancePrice_unanswered fun _ _ h => by cases h
example : balancePrice.runR (later before {}) = .error .revert :=
  balancePrice_unanswered fun _ _ h => by cases h

/-- info: 'Solidity.Examples.CallPatternClients.BalanceRead.source_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_balance

/-- info: 'Solidity.Examples.CallPatternClients.BalanceRead.source_booked' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms source_booked

/-- info: 'Solidity.Examples.CallPatternClients.BalanceRead.balancePrice_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms balancePrice_run

/-- info: 'Solidity.Examples.CallPatternClients.BalanceRead.bookedPrice_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bookedPrice_run

/-- info: 'Solidity.Examples.CallPatternClients.BalanceRead.balancePrice_unanswered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms balancePrice_unanswered

/-- info: 'Solidity.Examples.CallPatternClients.BalanceRead.donation_raises_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms donation_raises_iff

/-- info: 'Solidity.Examples.CallPatternClients.BalanceRead.donation_raises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms donation_raises

/-- info: 'Solidity.Examples.CallPatternClients.BalanceRead.bookedPrice_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bookedPrice_later

/-- info: 'Solidity.Examples.CallPatternClients.BalanceRead.prices_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prices_agree

/-- info: 'Solidity.Examples.CallPatternClients.BalanceRead.fee_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fee_needed

/-- info: 'Solidity.Examples.CallPatternClients.BalanceRead.prices_differ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prices_differ

end Solidity.Examples.CallPatternClients.BalanceRead
