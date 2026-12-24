import Solidity.Examples.Benchmark.Algorithms.Gcd
import Solidity.Examples.TotalSpecs.UniswapV2Library

/-!
# A total specification of Euclid's algorithm

`gcd` of `Examples/Benchmark/Algorithms/Gcd.lean`, a remainder loop, whose port proves the box.

* `gcd_run`, `gcd_returns`: every run returns `Nat.gcd a b` and changes nothing else. The guard
  `y != 0` excludes the zero modulus, the only halt of the body (`step_go`); the induction on `y`
  is `loop_run`.
* `gcd_total`: `requires true`, the port's two `ensures` (`port_ensures`), the ledger kept.
  `gcd_total_of`: any frame that holds where the storage and the ledger are kept. `Gcd` declares no
  state variable, so no clause reads its storage; `gcd_run` says that it is the entry storage.
* `gcd_zero_right`: `⟨ z = gcd(a, 0); ⟩ z == a`, from `gcd_total` (exhaustion aside, as below).
* `gcd_comm_run`: `gcd(a, b)` and `gcd(b, a)` return the same value.
* `Reverting.box_not_enough`: the control, a body that always reverts.

**Exhaustion**: a diamond accepts a run that ends `exhausted`, so `gcd_total` alone does not
exclude one. `gcd_run` does: the run is `.ok`, neither exhausted, diverging nor reverting.

`TotalSpec.ofValid'` takes no body with a loop (`Stmt.revOnly`), so both halves are proved here:
the normal one from the run, the exceptional one void, as `requires` is `true`.
-/

namespace Solidity.Examples.TotalSpecs.Gcd

open Solidity.Examples.Benchmark.Algorithms.Gcd
open Solidity.Examples.TotalSpecs.UniswapV2Library (range)
open scoped Scoped
local instance : InContract := ⟨Gcd⟩

/-- The parameters `b` and `a`, the last one first. -/
abbrev Ps : Ctx := [.val .uint, .val .uint]
/-- The frame of an `ensures`: the result, the snapshots, the parameters. -/
abbrev Es : Ctx := .val .uint :: .oldNet :: .old :: Ps
/-- The loop's frame: `y`, `x`, the result, `b`, `a`. -/
abbrev Ls : Ctx := .val .uint :: .val .uint :: .val .uint :: Ps

/-- `gcd`'s return and body, read off a call of it (`call_part%`). -/
def gcdCall : Fml Gcd [] := dl!{ [ uint z = gcd(a, b); ] true }

/-- The natural number a `uint` holds. -/
def nat (a : PrimTy.uint.Denote) : Nat := a.val.toNat

theorem nat_cast (a : PrimTy.uint.Denote) : (nat a : Int) = a.val := Decide.uint_toNat_cast a

/-- A natural number at most a `uint`, as a `uint`. -/
def natU (n : Nat) (a : PrimTy.uint.Denote) (h : n ≤ nat a) : PrimTy.uint.Denote :=
  ⟨n, by have := range a; have := nat_cast a; exact CloseS.inRange_uint_of (by omega) (by omega)⟩

/-- `Nat.gcd a b`, as a `uint`. -/
def gcdU (a b : PrimTy.uint.Denote) : PrimTy.uint.Denote :=
  if h : 0 < nat a then natU _ a (Nat.gcd_le_left (nat b) h) else b

theorem gcdU_val (a b : PrimTy.uint.Denote) : (gcdU a b).val = Nat.gcd (nat a) (nat b) := by
  unfold gcdU
  split
  · rfl
  · rename_i h
    rw [Nat.eq_zero_of_not_pos h, Nat.gcd_zero_left, nat_cast]

theorem gcdU_comm (a b : PrimTy.uint.Denote) : gcdU a b = gcdU b a :=
  Subtype.ext (by rw [gcdU_val, gcdU_val, Nat.gcd_comm])

/-- `x % y`, as a `uint`. -/
def modU (x y : PrimTy.uint.Denote) : PrimTy.uint.Denote := natU (nat x % nat y) x (Nat.mod_le ..)

theorem modU_val (x y : PrimTy.uint.Denote) : (modU x y).val = x.val.tmod y.val := by
  rw [← nat_cast x, ← nat_cast y]; rfl

theorem ofInt?_mod (x y : PrimTy.uint.Denote) :
    PrimTy.uint.ofInt? (x.val.tmod y.val) = some (modU x y) :=
  Decide.uint_ofInt?_of_val (modU_val x y)

/-- The loop's guard `y != 0`. -/
def loopCond : Val Gcd Ls .bool :=
  .binop .neB rfl rfl (.simple (.local .here)) (.simple (.lit 0 rfl))

/-- The loop's body `uint r = x % y; x = y; y = r;`. -/
def loopBody : Prog Gcd Ls (.val .uint :: Ls) :=
  .cons (.declLocal .uint (.fresh "se" 6)
      (some (.binop .mod rfl rfl (.simple (.local (.there .here))) (.simple (.local .here)))))
    (.cons (.assignLocal (.there (.there .here)) (.simple (.local (.there .here))))
      (.cons (.assignLocal (.there .here) (.simple (.local .here))) .nil))

/-- One turn of the loop, as `Stmt.run_loop` iterates it. -/
abbrev turn {H : HTy} (o : Out Gcd H Ls) : TRes (Out Gcd H Ls) :=
  (Prog.run o.st loopBody).map fun o' => ⟨o'.st.drop loopBody.ext, o.ext.trans o'.ext⟩

/-- **A turn at `y != 0` goes on** at `(y, x % y)`: the modulus is not zero, so nothing halts. -/
theorem step_go {H : HTy} (σ : State Gcd Ls) (e : H <+: σ.H) (h : σ.env.1.val ≠ 0) :
    TLoop.step turn (fun o => loopCond.evalT o.st) ⟨σ, e⟩ =
      .inl ⟨σ.withEnv (Γ := Ls) (modU σ.env.2.1 σ.env.1, σ.env.1, σ.env.2.2), e⟩ := by
  obtain ⟨st, H, hp, ⟨y, x, r, b, a, ⟨⟩⟩, nt, sb, tx⟩ := σ
  simp only at h
  eval_run [TLoop.step, turn, loopCond, loopBody, h, ofInt?_mod]
  rfl

/-- At `y == 0` the loop ends where it is. -/
theorem step_stop {H : HTy} (σ : State Gcd Ls) (e : H <+: σ.H) (h : σ.env.1.val = 0) :
    TLoop.step turn (fun o => loopCond.evalT o.st) ⟨σ, e⟩ = .inr (.ok ⟨σ, e⟩) := by
  obtain ⟨st, H, hp, ⟨y, x, r, b, a, ⟨⟩⟩, nt, sb, tx⟩ := σ
  simp only at h
  eval_run [TLoop.step, loopCond, h]

/-- **The loop**, by strong induction on `y`: from `(x, y)` it ends with `x` at their gcd. -/
theorem loop_run {H : HTy} (n : Nat) : ∀ (σ : State Gcd Ls) (e : H <+: σ.H), nat σ.env.1 = n →
    ∃ y, TLoop.run turn (fun o => loopCond.evalT o.st) ⟨σ, e⟩ =
      .ok ⟨σ.withEnv (Γ := Ls) (y, gcdU σ.env.2.1 σ.env.1, σ.env.2.2), e⟩ := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro σ e hn
    have hy := nat_cast σ.env.1
    rw [TLoop.run_unfold]
    by_cases h : σ.env.1.val = 0
    · have hg : gcdU σ.env.2.1 σ.env.1 = σ.env.2.1 := Subtype.ext (by
        rw [gcdU_val, show nat σ.env.1 = 0 by omega, Nat.gcd_zero_right, nat_cast])
      rw [step_stop σ e h, hg]
      exact ⟨σ.env.1, rfl⟩
    · have hm : nat (modU σ.env.2.1 σ.env.1) = nat σ.env.2.1 % nat σ.env.1 := rfl
      have hg : gcdU σ.env.1 (modU σ.env.2.1 σ.env.1) = gcdU σ.env.2.1 σ.env.1 := Subtype.ext (by
        rw [gcdU_val, gcdU_val, hm, Nat.gcd_comm _ (_ % _), ← Nat.gcd_rec, Nat.gcd_comm])
      rw [step_go σ e h, ← hg]
      exact ih (nat (modU σ.env.2.1 σ.env.1)) (by rw [← hn, hm]; exact Nat.mod_lt _ (by omega))
        (σ.withEnv (Γ := Ls) (modU σ.env.2.1 σ.env.1, σ.env.1, σ.env.2.2)) e rfl

/-- `uint x = a; uint y = b; while (y != 0) { … } return x;`, the loop's annotation `ann`. -/
def gcdBody (ann : LoopAnn Gcd Ls) : Prog Gcd (.val .uint :: Ps) Ls :=
  .cons (.declLocal .uint (.fresh "se" 4) (some (.simple (.local (.there (.there .here))))))
    (.cons (.declLocal .uint (.fresh "se" 5) (some (.simple (.local (.there (.there .here))))))
      (.cons (.loop ann loopCond loopBody)
        (.cons (.assignLocal (.there (.there .here)) (.simple (.local (.there .here)))) .nil)))

/-- The body returns the gcd and leaves the rest of its frame alone. -/
theorem gcdBody_run (ann : LoopAnn Gcd Ls) (σ : State Gcd (.val .uint :: Ps)) :
    (Prog.run σ (gcdBody ann)).map (fun o => o.st.drop (gcdBody ann).ext) =
      .ok (σ.withEnv (Γ := .val .uint :: Ps) (gcdU σ.env.2.2.1 σ.env.2.1, σ.env.2)) := by
  let σ₁ : State Gcd (.val .uint :: .val .uint :: Ps) := σ.withEnv (σ.env.2.2.1, σ.env)
  let σ₂ : State Gcd Ls := σ.withEnv (σ.env.2.1, σ.env.2.2.1, σ.env)
  obtain ⟨y, hl⟩ := loop_run _ σ₂ (List.prefix_refl _) rfl
  have hl := (Stmt.run_loop σ₂ ann loopCond loopBody).trans hl
  unfold gcdBody
  rw [Prog.run_cons_ok (σ := σ) (o := ⟨σ₁, List.prefix_refl _⟩) rfl,
    Prog.run_cons_ok (σ := σ₁) (o := ⟨σ₂, List.prefix_refl _⟩) rfl, Prog.run_cons_ok hl]
  rfl

/-- **`gcd` returns `Nat.gcd a b`**, from every state and for all arguments; the state is
otherwise the one entered (storage, heap, ledger, funds, parameters). -/
theorem gcd_run (σ : State Gcd Ps) :
    (Prog.run ((call_part% 1 gcdCall).enterT σ).st (call_part% 2 gcdCall)).map
        (fun o => o.st.drop (Prog.ext (call_part% 2 gcdCall))) =
      .ok (σ.push (t := .val .uint) (gcdU σ.env.2.1 σ.env.1)) :=
  gcdBody_run _ ((call_part% 1 gcdCall).enterT σ).st

/-- `gcd_run` with the value read as a natural number. -/
theorem gcd_returns (σ : State Gcd Ps) : ∃ r : PrimTy.uint.Denote,
    r.val = Nat.gcd σ.env.2.1.val.toNat σ.env.1.val.toNat ∧
      (Prog.run ((call_part% 1 gcdCall).enterT σ).st (call_part% 2 gcdCall)).map
          (fun o => o.st.drop (Prog.ext (call_part% 2 gcdCall))) =
        .ok (σ.push (t := .val .uint) r) :=
  ⟨_, gcdU_val _ _, gcd_run σ⟩

/-- What the body returns, or how it halts. -/
noncomputable def gcdResult (σ : State Gcd Ps) : TRes PrimTy.uint.Denote :=
  ((Prog.run ((call_part% 1 gcdCall).enterT σ).st (call_part% 2 gcdCall)).map
    (fun o => o.st.drop (Prog.ext (call_part% 2 gcdCall)))).map (·.env.1)

/-- **`gcd(a, b)` and `gcd(b, a)` return**, and the same value. -/
theorem gcd_comm_run (σ : State Gcd Ps) :
    ∃ r, gcdResult σ = .ok r ∧
      gcdResult (σ.withEnv (Γ := Ps) (σ.env.2.1, σ.env.1, ())) = .ok r := by
  unfold gcdResult
  rw [gcd_run, gcd_run]
  exact ⟨_, rfl, congrArg Except.ok (gcdU_comm σ.env.1 σ.env.2.1)⟩

/-! ## The clauses

The clause syntax prints `%` and does not parse it, so the `ensures` are written as terms;
`port_ensures` checks them against the port's. -/

section Clauses

variable {C : Contract} {Γ : Ctx}

/-- `i = 0`. -/
abbrev isZero (i : Idx Γ (.val .uint)) : Fml C Γ := .eq (.pvV i) (.app0 (.lit ⟨0, rfl⟩))

/-- `i % d = 0`, `d` the innermost local. -/
abbrev divides (i : Idx Γ (.val .uint)) : Fml C (.val .uint :: Γ) :=
  .eq (.app2 (.binop .mod rfl) (.pvV i.there) (.pvV .here)) (.app0 (.lit ⟨0, rfl⟩))

/-- `φ ↔ ψ`, as `dl!{ … }` reads it. -/
abbrev iff (φ ψ : Fml C Γ) : Fml C Γ := .and (.imp φ ψ) (.imp ψ φ)

/-- The port's two `ensures`, `r == 0 <-> a == 0 && b == 0` and
`\forall uint d; d > 0 -> ((a % d == 0 && b % d == 0) <-> r % d == 0)`, of three locals. -/
abbrev ensAt (r a b : Idx Γ (.val .uint)) : Fml C Γ :=
  .and (iff (isZero r) (.and (isZero a) (isZero b)))
    (.all (.user "d") .uint
      (.imp (.eq (.app2 (.binop .gt rfl) (.pvV .here) (.app0 (.lit ⟨0, rfl⟩))) (.app0 (.lit true)))
        (iff (.and (divides a) (divides b)) (divides r))))

end Clauses

/-- `ensAt` is the postcondition of the port's `spec!{ gcd }`, read there over a captured local,
`result`, `b` and `a`. -/
theorem port_ensures : ∃ R, ∃ P : Prog Gcd Ps (.val .uint :: .val .uint :: Ps), spec!{ gcd } =
    .bind .box (.user "a") (.val .uint) (.bind .box (.user "b") (.val .uint) (.imp R
      (.modal .box P .nil (ensAt (.there .here) (.there (.there (.there .here))) (.there (.there .here)))))) :=
  ⟨_, _, rfl⟩

/-- The port's `ensures` in the frame of a contract. -/
abbrev gcdEns : Fml Gcd Es :=
  ensAt .here (.there (.there (.there (.there .here)))) (.there (.there (.there .here)))
/-- The ledger is kept: the frame a clause can state of a contract without state variables. -/
abbrev gcdFrame : Fml Gcd Es :=
  cdlIn![uint se1, uint se2, old, oldNet, uint res]{ ∀ uint k; net(k) = net(oldNet, k) }

/-- `x % d = 0`, as `eval_fml` leaves it, is divisibility. -/
theorem mod_eq_zero (x d : PrimTy.uint.Denote) {h} :
    PrimTy.uint.ofInt? (x.val.tmod d.val) = some ⟨0, h⟩ ↔ nat d ∣ nat x := by
  rw [ofInt?_mod, Option.some.injEq, Subtype.ext_iff, modU_val, ← nat_cast x, ← nat_cast d,
    ← Int.dvd_iff_tmod_eq_zero, Int.ofNat_dvd]

/-- `Nat.gcd a b` satisfies the port's two `ensures`. -/
theorem ens_holds (st H hp nt sb tx n o) (b a : PrimTy.uint.Denote) :
    holds (Γ := Es) ⟨st, H, hp, (gcdU a b, n, o, b, a, ()), nt, sb, tx⟩ gcdEns := by
  have hr := gcdU_val a b
  have ha := nat_cast a
  have hb := nat_cast b
  have hz : (gcdU a b).val = 0 ↔ a.val = 0 ∧ b.val = 0 := by
    rw [hr, ← ha, ← hb]
    simp only [Int.natCast_eq_zero, Nat.gcd_eq_zero_iff]
  have hd (d : PrimTy.uint.Denote) : nat d ∣ nat (gcdU a b) ↔ nat d ∣ nat a ∧ nat d ∣ nat b := by
    rw [show nat (gcdU a b) = Nat.gcd (nat a) (nat b) by rw [nat, hr]; rfl, Nat.dvd_gcd_iff]
  eval_fml []
  refine ⟨hz.1, fun h h' => hz.2 ⟨h, h'⟩, fun d h₀ h₁ h => ?_⟩
  have m (x : PrimTy.uint.Denote) {h} := mod_eq_zero x ⟨d, CloseS.inRange_uint_of h₀ h₁⟩ (h := h)
  simp only [Int.ne_of_gt h, if_false, Option.bind_some, m, hd]
  exact ⟨fun p q => ⟨p, q⟩, id⟩

/-- **`gcd`'s total specification with any frame** that holds where the storage and the ledger are
those of the entry, whatever the result. -/
theorem gcd_total_of {frame : Fml Gcd Es}
    (hf : ∀ (σ : State Gcd Ps) (r : PrimTy.uint.Denote),
      holds (σ.withEnv (r, σ.net, σ.storage, σ.env) : State Gcd Es) frame) :
    TotalSpec (call_part% 1 gcdCall) (call_part% 2 gcdCall) .tt gcdEns frame := by
  refine ⟨fun σ _ => ?_, fun _ h => absurd trivial h⟩
  rw [gcd_run]
  exact ⟨⟨ens_holds .., hf σ _⟩, nofun⟩

/-- **`requires true; ensures` the port's two clauses**, the ledger kept: `gcd` returns
(exhaustion aside; `gcd_run` excludes it). No clause of `Gcd` reads the storage: that it is kept
is `gcd_run`. -/
theorem gcd_total :
    TotalSpec (call_part% 1 gcdCall) (call_part% 2 gcdCall) .tt gcdEns gcdFrame :=
  gcd_total_of fun σ r k => (holds_eq ..).2 (by
    simp [Tm.denote, Op2.denote, Op1.denote, Op0.denote, State.push, State.withEnv, State.glob,
      TEnv.get, BinOp.cmpZ])

/-- **`gcd(a, 0)` returns `a`** (exhaustion aside), by `gcd_total` at the diamond: the second
`ensures` at `d = a` and at `d = z` makes each divide the other. -/
theorem gcd_zero_right : ⊨ᶠ dl!{ ∀ uint a; ⟨ z = gcd(a, 0); ⟩ z == a } := by
  total_contract .pure ⟨gcd_total.normal, gcd_total.revert⟩
  · sol_symex; sol_close
  · sol_symex
    sol_close_unwrap_th; intro σ; sol_close_eval
    repeat intro _
    rename_i a ha haM _ _ _ _ _ _ _ _ _ z hz hzM h1 h2 h _ _
    by_cases ha' : a = 0
    · rw [h2 ha', ha']
    · have pa : 0 < a := by omega
      have pz : 0 < z := by omega
      have h3 := (h a ha haM pa).1
      have h4 := (h z hz hzM pz).2
      simp [Int.tmod_self, ha', Int.ne_of_gt pz] at h3 h4
      exact Int.le_antisymm (Int.le_of_dvd pa (Int.dvd_of_tmod_eq_zero (h4.1 h4.2.1 h4.2.2)))
        (Int.le_of_dvd pz (Int.dvd_of_tmod_eq_zero (h3.1 h3.2.1 h3.2.2)))

/-! ## The box contract is not enough -/

namespace Reverting

def RevGcd : Contract := contract!{
  function gcd(uint a, uint b) public pure returns (uint) { revert(); }
}

local instance : InContract := ⟨RevGcd⟩

def revCall : Fml RevGcd [] := dl!{ [ uint z = gcd(a, b); ] true }

/-- The ledger is kept, as `gcdFrame`. -/
abbrev revFrame : Fml RevGcd Es :=
  cdlIn![uint se1, uint se2, old, oldNet, uint res]{ ∀ uint k; net(k) = net(oldNet, k) }

/-- `gcd`'s `ensures` and frame. -/
abbrev revPost : Fml RevGcd Es :=
  .and (ensAt .here (.there (.there (.there (.there .here)))) (.there (.there (.there .here))))
    revFrame

/-- `revert();` meets the box contract with `gcd`'s `ensures` and frame. -/
theorem box_spec :
    FunContract (call_part% 1 revCall) (call_part% 2 revCall) .tt revPost .box :=
  FunContract.of_reverts fun _ => ⟨.revert, rfl, .inl rfl⟩

/-- …and no total specification with `requires true`, whatever `ensures` and frame. -/
theorem not_total {ens frame} :
    ¬ TotalSpec (call_part% 1 revCall) (call_part% 2 revCall) .tt ens frame :=
  TotalSpec.not_of_reverts
    ((State.init _).withEnv (Γ := []) (PrimTy.dflt .uint, PrimTy.dflt .uint, ()))
    trivial ⟨.revert, rfl, .inl rfl⟩

/-- `gcd_zero_right`'s formula fails of it: the call does not return. -/
theorem not_returns : ¬ (⊨ᶠ dl!{ ∀ uint a; ⟨ z = gcd(a, 0); ⟩ z == a }) := by
  intro h
  have h := ((holds_modal_iff ..).1 (h (State.init _) (PrimTy.dflt .uint) (PrimTy.dflt .uint))).1
  exact nomatch h

/-- **Control**: a body that meets the box contract with `gcd`'s `ensures` and fails
`gcd_zero_right`'s formula. -/
theorem box_not_enough :
    FunContract (call_part% 1 revCall) (call_part% 2 revCall) .tt revPost .box ∧
      ¬ (⊨ᶠ dl!{ ∀ uint a; ⟨ z = gcd(a, 0); ⟩ z == a }) :=
  ⟨box_spec, not_returns⟩

end Reverting

/-- info: 'Solidity.Examples.TotalSpecs.Gcd.gcd_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gcd_returns

/-- info: 'Solidity.Examples.TotalSpecs.Gcd.gcd_total_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gcd_total_of

/-- info: 'Solidity.Examples.TotalSpecs.Gcd.gcd_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gcd_total

/-- info: 'Solidity.Examples.TotalSpecs.Gcd.gcd_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gcd_zero_right

/-- info: 'Solidity.Examples.TotalSpecs.Gcd.gcd_comm_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gcd_comm_run

/-- info: 'Solidity.Examples.TotalSpecs.Gcd.port_ensures' depends on axioms: [propext] -/
#guard_msgs in
#print axioms port_ensures

/-- info: 'Solidity.Examples.TotalSpecs.Gcd.Reverting.box_not_enough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Reverting.box_not_enough

/-- info: 'Solidity.Examples.TotalSpecs.Gcd.Reverting.not_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Reverting.not_total

end Solidity.Examples.TotalSpecs.Gcd
