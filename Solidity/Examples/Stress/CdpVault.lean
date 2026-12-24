import Solidity.Examples.Stress.CdpVault.Blockers
import Solidity.Examples.Stress.CdpVault.Liquidate
import Solidity.Examples.Stress.CdpVault.Run
import Solidity.Examples.Stress.CdpVault.Specs
/-!
# CdpVault: collateralized debt positions under an oracle price

A stress test. `Contract.lean` has the source and what the import refuses, `Specs.lean` and `Liquidate.lean`
what the standard automation proves, `Blockers.lean` most of what stopped it, in small. Here is the
contract-wide property, for `CdpVaultTry` and committed runs of one call, by hand: after `mint` or
`withdraw` every open position meets the ratio at the stored price `lastPrice`, provided the
positions of the others met it at that price (`mint_all`, `withdraw_all`). Without that premise
it is false (`others_can_be_unsafe`). `mint_run` and `withdraw_run` also give the caller's new
position and that no other position moved; not the totals, the flags, or that `lastPrice` is what
the oracle said. A withdrawal without debt asks no price and leaves the old one. The runs are
those of `Prog.run`, without callbacks, so the reentrancy guard is not tested here.
-/
namespace Solidity.Examples.Stress.CdpVault.Runs
open MappingSum
open SumInvariants.PaymentSplitter (weaken assignValue called read_ok)
attribute [local semireducible] Path.append Path.index
/-- `mint(amount)`: the caller's debt grows by `amount` and the caller's position meets the ratio. -/
theorem mint_run (σ : State V _) : After σ sumCall[V]{ mint }.runC fun u =>
    Post σ.storage u.storage σ.tx.msgSender (coll σ.storage σ.tx.msgSender)
      (debt σ.storage σ.tx.msgSender + σ.env.2.1.val) := by
  obtain ⟨st, H, hp, ⟨_, ⟨a, ⟨⟩⟩⟩, net, sb, tx⟩ := σ
  simp only [Prog.runC, Stmt.runC]; apply seq; apply called; intro x hx; cases hx; past_guard; intro _
  writes (.ofRoot "entered" rfl); intro _ s1 _ h1; past_guard; intro _; past_guard; intro _
  apply seq; apply declRef; intro r hr; cases posV hr; clear hr; apply seq; apply SumInvariants.ERC721Ownership.declare; intro d hd
  apply seq; apply decl; intro t; apply seq; apply decl; intro _; past_guard; intro _; past_guard; intro _
  apply seq; apply decl; intro _; apply seq; apply called; intro x hx; cases hx
  refine weaken (fetch_run _) fun u ⟨p, h2, hpr, htx⟩ e => ?_
  obtain ⟨s2, H2, hp2, ⟨o2, q2, ⟨⟩⟩, net2, sb2, tx2⟩ := u
  cases hpr; cases htx; apply seq; apply SumInvariants.ERC721Ownership.declare; intro c hc; apply seq; apply called; intro x hx; cases hx
  refine weaken (safe_run _) fun u ⟨hs, htx, safe⟩ e => ?_
  obtain ⟨s3, H3, hp3, env3, net3, sb3, tx3⟩ := u
  cases hs; cases htx; writes (cell tx.msgSender "debt" rfl); intro _ s4 h h4; cases h
  writes (.ofRoot "totalDebt" rfl); intro _ s5 h h5; cases h; apply seq; apply decl; intro _
  past_try; intro r; apply done
  writes (.ofRoot "entered" rfl); intro _ s6 _ h6; apply done; intro e; apply done
  obtain ⟨x, y, hx, hy, hd⟩ := numV (.inl rfl) hd; cases hy
  replace hx := read_ok (r := cell tx.msgSender "debt" rfl) rfl hx
  replace hc := read_ok (r := cell tx.msgSender "collateral" rfl) rfl hc
  replace hd := SumInvariants.Accounting.checked hd
  exact ((mint_writes h1 h2 h4 hx hd hc safe).write h5 (by decide) (by decide) (by decide)).write h6
    (by decide) (by decide) (by decide)
/-- `withdraw(amount)`: the caller's collateral falls by `amount`; if the caller has debt, the ratio is met. -/
theorem withdraw_run (σ : State V _) : After σ sumCall[V]{ withdraw }.runC fun u =>
    Post σ.storage u.storage σ.tx.msgSender (coll σ.storage σ.tx.msgSender - σ.env.2.1.val)
      (debt σ.storage σ.tx.msgSender) := by
  obtain ⟨st, H, hp, ⟨_, ⟨a, ⟨⟩⟩⟩, net, sb, tx⟩ := σ
  simp only [Prog.runC, Stmt.runC]; apply seq; apply called; intro x hx; cases hx; past_guard; intro _
  writes (.ofRoot "entered" rfl); intro _ s1 _ h1; past_guard; intro _
  apply seq; apply declRef; intro r hr; cases posV hr; clear hr; apply seq; apply SumInvariants.ERC721Ownership.declare; intro c hc
  past_guard; intro hg; writes (cell tx.msgSender "collateral" rfl); intro v s2 hv h2
  apply seq; apply SumInvariants.Operations.rootOp; intro t s3 _ h3
  obtain ⟨x, y, hx, hy, hv⟩ := numV (.inr (.inr rfl)) hv; cases hx; cases hy
  replace hc := read_ok (r := cell tx.msgSender "collateral" rfl) rfl hc
  have k := withdraw_writes (a := a) (v := v) h1 hc h2 (within hg hv) h3
  apply seq
  refine weaken (Q := fun t => Post st t.storage tx.msgSender (coll st tx.msgSender - a.val) (debt st tx.msgSender)) ?_ ?_
  · apply iteV
    · apply seq; apply decl; intro _
      apply seq; apply called; intro x hx; cases hx
      refine weaken (fetch_run _) fun u ⟨p, h4, hpr, htx⟩ e => ?_
      obtain ⟨s4, H2, hp2, ⟨o2, q2, ⟨⟩⟩, net2, sb2, tx2⟩ := u
      cases hpr; cases htx; apply seq; apply SumInvariants.ERC721Ownership.declare; intro x hx; apply seq; apply SumInvariants.ERC721Ownership.declare; intro y hy
      apply seq; apply called; intro z hz; cases hz
      refine weaken (safe_run _) fun u ⟨hs, htx, safe⟩ e => ?_
      apply done
      replace hx := read_ok (r := cell tx.msgSender "collateral" rfl) rfl hx
      replace hy := read_ok (r := cell tx.msgSender "debt" rfl) rfl hy
      obtain ⟨s5, H5, hp5, env5, net5, sb5, tx5⟩ := u
      cases hs; exact checked_price k h4 hx hy safe
    · intro hz; apply done
      exact ⟨k.1, k.2.1, k.2.2.1, k.2.2.2, fun hn => (hn (noDebt (me := tx.msgSender) rfl hz)).elim⟩
  · intro t ht
    apply seq; apply decl; intro _; apply seq; apply called; intro x hx; clear hx; apply seq; apply decl; intro _
    apply seq; apply sendV; intro u hu; past_guard; intro _; apply done; intro e
    writes (.ofRoot "entered" rfl); intro _ s6 _ h6; apply done; intro e; apply done
    exact Post.write (hu ▸ ht) h6 (by decide) (by decide) (by decide)
/-- After `mint` every open position is safe, if those of the others were at the price now stored. -/
theorem mint_all (σ : State V _) : After σ sumCall[V]{ mint }.runC fun u =>
    OthersSafe σ.storage u.storage σ.tx.msgSender → Safe u.storage :=
  weaken (mint_run σ) fun _ k => k.all
/-- The same after `withdraw`. -/
theorem withdraw_all (σ : State V _) : After σ sumCall[V]{ withdraw }.runC fun u =>
    OthersSafe σ.storage u.storage σ.tx.msgSender → Safe u.storage :=
  weaken (withdraw_run σ) fun _ k => k.all
/-! ## The premise is needed -/
/-- A word literal. -/
def word (n : Nat) (h : PrimTy.uint.inRange n = true := by decide) : Word := ⟨n, h⟩
/-- The storage after a call from `who` with `value` wei, with the oracle (address 1) at price `p`; the
token (address 2) answers a `mint` of 100 tokens. `env` gives the arguments, last first, after the slot of `\old`. -/
def call {Γ Δ : Ctx} (P : Prog V Γ Δ) (env : Storage V → TEnv V [] Γ) (who value p : Word) (s : Storage V) :
    Option (Storage V) :=
  match Prog.run { State.init V with
    storage := s, env := env s, tx := { msgSender := who, msgValue := value, timestamp := word 5, ext := [
      (⟨word 1, "latestPrice", []⟩, .ok [p, word 5]),
      (⟨word 2, "mint", [.uint who, .uint (word (100 * 10 ^ 18))]⟩, .ok [])] } } P with
  | .ok o => some o.st.storage | .error _ => none
/-- `who` locks `value` wei and mints 100 tokens, both at price `p`. -/
def openAt (who value p : Word) (s : Storage V) : Option (Storage V) :=
  (call sumCall[V]{ deposit } (fun s => (s, ())) who value p s).bind
    (call sumCall[V]{ mint } (fun s => (s, word (100 * 10 ^ 18), ())) who (word 0) p)
/-- Deployment with ratio 1.5; account 11 opens on 1 ETH at price 150, then account 12 on 2 ETH at price 100. -/
def history : Option (Storage V) :=
  ((call sumCall[V]{ «constructor» } (fun _ => (word (10 ^ 24), word (15 * 10 ^ 17), word 2, word 1, ()))
      (word 9) (word 0) (word 0) (Storage.init V)).bind
    (openAt (word 11) (word (10 ^ 18)) (word (150 * 10 ^ 18)))).bind
    (openAt (word 12) (word (2 * 10 ^ 18)) (word (100 * 10 ^ 18)))
/-- "Every open position meets the ratio after a successful `mint`" is false: the price fell between the two
calls, and the `mint` of 12 does not look at the position of 11. -/
theorem others_can_be_unsafe : ∃ s, history = some s ∧ debt s (word 11) ≠ 0 ∧
    coll s (word 11) * price s < debt s (word 11) * ratio s := by
  have h : history.map (fun s => decide (debt s (word 11) ≠ 0 ∧ coll s (word 11) * price s <
    debt s (word 11) * ratio s)) = some true := by decide +kernel
  obtain ⟨s, hs, h⟩ := Option.map_eq_some_iff.1 h
  exact ⟨s, hs, of_decide_eq_true h⟩
/-- info: 'Solidity.Examples.Stress.CdpVault.Runs.mint_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mint_all
/-- info: 'Solidity.Examples.Stress.CdpVault.Runs.withdraw_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_all
/-- info: 'Solidity.Examples.Stress.CdpVault.Runs.others_can_be_unsafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms others_can_be_unsafe
end Solidity.Examples.Stress.CdpVault.Runs
