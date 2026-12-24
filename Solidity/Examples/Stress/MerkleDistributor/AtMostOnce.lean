import Solidity.Examples.Stress.MerkleDistributor.Runs
import Solidity.Calculus.CheckedLinear
import Solidity.Calculus.CloseFrame
import Solidity.Calculus.TermLaws

/-!
# `MerkleDistributor`: each index is paid at most once

The contract is the sibling `MerkleDistributorTry.sol`: `MerkleDistributor.sol` with its three
token calls moved into `try`, the form the frontend accepts (`Stress/MerkleDistributor.lean` pins
the refusal of the original form).

* `claim_ok`: a successful `claim` found the contract unpaused, the deadline not past and the bit of
  `index` unset, its own proof check returned true, and it left storage as `Paid` says: that bit
  set, `amount` added to `totalClaimed`.
* `Trace.at_most_once`: in any sequence of successful calls of the six external functions no index
  is paid twice, and none is paid whose bit was set before.

The proof is by inversion of the typed run, not by `sol_prove`: the loop rule closes `_verify`'s
loop, whose body allocates, to `false`.

What it does not say. `ValidProof` is the run of the contract's own hashing and `_verify` ending in
`true`; it is not related to a Merkle tree, and no collision freedom is claimed.  An external call is
an answer of the transaction's table (`Tx.ext`): a token that calls back is outside the statement.
A failing call has no `Step`, its storage being the one before it.
-/

namespace Solidity.Examples.Stress.MerkleDistributor

variable {C : Contract} {Γ Γ₁ Γ₂ : Ctx}

abbrev U := PrimTy.uint.Denote

/-! ## The bitmap -/

def nat (x : U) : Nat := x.val.toNat

theorem nat_cast (x : U) : ((nat x : Nat) : Int) = x.val :=
  Int.toNat_of_nonneg (Decide.uint_val_nonneg x)

theorem nat_inj {x y : U} (h : nat x = nat y) : x = y :=
  Subtype.ext (by rw [← nat_cast x, ← nat_cast y, h])

theorem ofInt_val {n : Int} {w : U} (h : PrimTy.uint.ofInt? n = some w) : w.val = n :=
  (Decide.PrimTy.ofInt?_eq_some_iff rfl n w).1 h

theorem bits_ok {f : Nat → Nat → Nat} {x y z : U}
    (h : PrimTy.uint.ofInt? (Semantics.uintBitwise f x.val y.val) = some z) : nat z = f (nat x) (nat y) := by
  rw [← nat_cast x, ← nat_cast y, Semantics.uintBitwise_natCast] at h
  exact Int.ofNat_inj.1 ((nat_cast z).trans (ofInt_val h))

/-- `i >> 8` is `i / 256`. -/
theorem word_ok {σ : State C Γ} {i : Idx Γ (.val .uint)} {k : U}
    (h : (Val.binop (p := .uint) .shr rfl rfl (.simple (.local i)) (.simple (.lit 8 rfl))).evalT σ = .ok k) :
    nat k = nat (TEnv.get i σ.env) / 256 := by
  obtain ⟨x, y, hx, hy, h⟩ := bin_ok .shr (p := .uint) (fun _ => rfl) h
  cases hx; cases hy
  have h : k.val = (TEnv.get i σ.env : U).val / 256 := ofInt_val h
  have := Decide.uint_val_nonneg (TEnv.get i σ.env)
  unfold nat; omega

/-- `1 << (i & 0xff)` is `2 ^ (i % 256)`. -/
theorem mask_ok {σ : State C Γ} {i : Idx Γ (.val .uint)} {m : U}
    (h : (Val.binop (p := .uint) .shl rfl rfl (.simple (.lit 1 rfl))
      (.binop (p := .uint) .band rfl rfl (.simple (.local i)) (.simple (.lit 255 rfl)))).evalT σ = .ok m) :
    nat m = 2 ^ (nat (TEnv.get i σ.env) % 256) := by
  obtain ⟨one, b, h1, hb, h⟩ := bin_ok .shl (p := .uint) (fun _ => rfl) h
  cases h1
  obtain ⟨x, y, hx, hy, hb⟩ := bin_ok .band (p := .uint) (fun _ => rfl) hb
  cases hx; cases hy
  have hb : nat b = nat (TEnv.get i σ.env) &&& (2 ^ 8 - 1) := bits_ok hb
  rw [Nat.and_two_pow_sub_one_eq_mod] at hb
  have hlt : nat b < 256 := by omega
  have h : PrimTy.uint.ofInt? (if b.val < 256 then 1 * 2 ^ nat b % Semantics.uintBound else 0) = some m := h
  rw [if_pos (by have := nat_cast b; omega), Int.one_mul] at h
  have h := ofInt_val h
  have e : (2 : Int) ^ nat b % Semantics.uintBound = ((2 ^ nat b % 2 ^ 256 : Nat) : Int) := by
    rw [Int.natCast_emod, Int.natCast_pow]; rfl
  rw [e, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hlt), ← nat_cast] at h
  rw [← hb]
  exact Int.ofNat_inj.1 h

/-- The reference `claimedBitMap[k]`. -/
def slot (k : U) : SRef A (.prim .uint) :=
  (SRef.ofRoot "claimedBitMap" (T := .ref (.mapping .uint (.prim .uint))) rfl).index .map k

/-- What a program reads at a reference. -/
def rd {p : PrimTy} (st : Storage A) (r : SRef A (.prim p)) : Option p.Denote :=
  (st.find r).map (·.view)

/-- Index `i` has been paid: bit `i % 256` of `claimedBitMap[i / 256]` is set. -/
def Claimed (st : Storage A) (i : Nat) : Prop :=
  ∃ k w, nat k = i / 256 ∧ rd st (slot k) = some w ∧ (nat w).testBit (i % 256) = true

def total : SRef A (.prim .uint) := .ofRoot "totalClaimed" rfl

/-- What a successful `claim(i, …, a, …)` does to storage: the bit of `i` ored into its word, then
`totalClaimed += a`. -/
def Paid (i a : U) (st st' : Storage A) : Prop :=
  ∃ k w w' s t t', nat k = nat i / 256 ∧ rd st (slot k) = some w ∧
    nat w' = nat w ||| 2 ^ (nat i % 256) ∧ st.save (slot k) (.prim w') = some s ∧
    rd s total = some t ∧ nat t' = nat t + nat a ∧ s.save total (.prim t') = some st'

theorem slot_diverges {k k' : U} (h : k ≠ k') :
    Theory.diverges (slot k).labels (slot k').labels = true := by
  have e : (Semantics.Selector.key ⟨.uint, k⟩) ≠ .key ⟨.uint, k'⟩ := by
    intro e; injection e with e; injection e with _ e; exact h e
  have l (k : U) : (slot k).labels = [.root "claimedBitMap", .key ⟨.uint, k⟩] := by
    simp [slot, SRef.index, CloseS.labels_append, CloseS.labels_ofRoot, Path.index,
      Path.labels_key, Path.labels_nil]
  simp only [l, Theory.diverges, if_true, if_neg e]

theorem total_diverges (k : U) : Theory.diverges total.labels (slot k).labels = true := by
  simp [slot, total, SRef.labels, SRef.index, SRef.ofRoot, SRef.append, Theory.diverges]

/-- `Paid` sets the bit of `i` and no other. -/
theorem Paid.claimed {i a : U} {st st' : Storage A} (h : Paid i a st st') (j : Nat) :
    Claimed st' j ↔ Claimed st j ∨ j = nat i := by
  obtain ⟨k, w, w', s, t, t', hk, hw, hw', hs, -, -, hs'⟩ := h
  have h1 : rd st' (slot k) = some w' := by
    rw [rd, Storage.find_save_frame (total_diverges k) hs', Storage.find_save_same hs]; rfl
  have h2 {k' : U} (hne : k ≠ k') : rd st' (slot k') = rd st (slot k') := by
    rw [rd, Storage.find_save_frame (total_diverges k') hs',
      Storage.find_save_frame (slot_diverges hne) hs]; rfl
  have bit (l : Nat) : (nat w').testBit l = ((nat w).testBit l || decide (nat i % 256 = l)) := by
    rw [hw', Nat.testBit_or, Nat.testBit_two_pow]
  constructor
  · rintro ⟨k', v, hk', hv, hb⟩
    by_cases e : k = k'
    · subst e
      cases h1.symm.trans hv
      rw [bit, Bool.or_eq_true, decide_eq_true_eq] at hb
      rcases hb with hb | hb
      · exact .inl ⟨k, w, hk', hw, hb⟩
      · exact .inr (by omega)
    · exact .inl ⟨k', v, hk', (h2 e).symm.trans hv, hb⟩
  · rintro (⟨k', v, hk', hv, hb⟩ | rfl)
    · by_cases e : k = k'
      · subst e
        cases hw.symm.trans hv
        exact ⟨k, w', hk', h1, by rw [bit, hb]; rfl⟩
      · exact ⟨k', v, hk', (h2 e).trans hv, hb⟩
    · exact ⟨k, w', hk, h1, by rw [bit]; simp⟩

/-! ## `claim` -/

open Lean Elab Term Meta in
/-- Statements `lo` to `hi` of the body of `claim`, as an explicit program. -/
elab "claim% " lo:num hi:num : term => do
  let mut e ← whnf (mkConst ``Adapted.MerkleDistributor.claim)
  let mut s := e
  while e.isAppOf ``Prog.cons do
    s ← whnf e.appFn!.appArg!
    e ← whnf e.appArg!
  e ← whnf s.appArg!
  let mut ss := #[]
  for k in [0:hi.getNat] do
    unless e.isAppOf ``Prog.cons do break
    if lo.getNat ≤ k then ss := ss.push e
    e ← whnf e.appArg!
  let ty := (← whnf (← inferType e)).getAppArgs
  let nil := mkApp2 (mkConst ``Prog.nil) ty[0]! ty[1]!
  instantiateMVars <| ss.foldr (init := nil) fun x r =>
    mkAppN x.getAppFn (x.getAppArgs.set! 3 ty[1]! |>.set! 5 r)

/-- `whenNotPaused`, the deadline and `isClaimed(index)`. -/
def guards := claim% 0 5
/-- `leaf = keccak256(abi.encodePacked(index, account, amount))` and
`_verify(merkleProof, merkleRoot, leaf)`. -/
def verify := claim% 5 189
/-- `if (!valid) revert`, `_setClaimed(index)`, `totalClaimed += amount` and the token call. -/
def pay := claim% 189 400

/-- The locals of `claim`, the last parameter first. -/
abbrev Params : Ctx := [.mem bytesR, .val .uint, .val .uint, .val .uint]
/-- The `index` argument. -/
def index (σ : State A Params) : U := TEnv.get (.there (.there (.there .here))) σ.env
/-- The `amount` argument. -/
def amount (σ : State A Params) : U := TEnv.get (.there .here) σ.env

/-- `claim`'s own proof check, run on its arguments, returns `true`. -/
def ValidProof (σ : State A Params) : Prop :=
  ∃ ρ, Prog.runSt (σ.push (t := .val .bool) false) verify = .ok ρ ∧ TEnv.get .here ρ.env = true

theorem guards_ok {σ : State A Params} {τ} (h : Prog.runSt σ guards = .ok τ) :
    τ = σ.push (t := .val .bool) false ∧ rd σ.storage (.ofRoot "paused" rfl) = some false ∧
    (∃ d : U, rd σ.storage (.ofRoot "claimDeadline" rfl) = some d ∧ σ.tx.timestamp.val ≤ d.val) ∧
    ¬ Claimed σ.storage (nat (index σ)) := by
  obtain ⟨hp, h⟩ := guard_ok halts_revert h
  obtain ⟨hd, h⟩ := guard_ok halts_decl h
  obtain ⟨_, h₁, h⟩ := cons_ok h
  cases h₁
  obtain ⟨a, ⟨ost, oext⟩, ha, hr, h⟩ := call_ok h
  cases ha
  obtain ⟨k, hk, hr⟩ := decl_ok hr
  obtain ⟨m, hm, hr⟩ := decl_ok hr
  rw [Prog.runSt_single] at hr
  obtain ⟨o', h₁, he⟩ := tmap_ok_inv hr
  obtain ⟨z, hz, h₂⟩ := bind_ok h₁
  cases h₂
  dsimp only at he
  subst he
  obtain ⟨hz', h⟩ := guard_ok halts_decl h
  cases hz'
  cases h
  have hk : nat k = nat (index σ) / 256 := word_ok hk
  have hm : nat m = 2 ^ (nat (index σ) % 256) := mask_ok hm
  obtain ⟨x, y, hx, hy, hz⟩ := bin_ok .eqB (p := .uint) (fun _ => rfl) hz
  cases hy
  obtain ⟨w, y, hw, hy, hx⟩ := bin_ok .band (p := .uint) (fun _ => rfl) hx
  cases hy
  obtain ⟨t, d, ht, hd, hle⟩ := bin_ok .gt (p := .uint) (fun _ => rfl) hd
  cases ht
  obtain ⟨_, hr, hw⟩ := read_ok hw; cases hr
  obtain ⟨_, hr, hp⟩ := read_ok hp; cases hr
  obtain ⟨_, hr, hd⟩ := read_ok hd; cases hr
  refine ⟨?_, hp, ⟨d, hd, ?_⟩, ?_⟩
  · exact congrArg (fun e => (σ.withEnv e).push (t := .val .bool) false)
      (TEnv.wk_self (List.prefix_refl _) _ σ.env)
  · have hle : some (decide (d.val < σ.tx.timestamp.val)) = some false := hle
    simpa using hle
  · rintro ⟨k', w', hk', hw', hb⟩
    cases nat_inj (hk'.trans hk.symm)
    obtain rfl : w' = w := Option.some_inj.1 (hw'.symm.trans hw)
    have hz : some (decide (x.val = m.val)) = some false := hz
    have hx : nat x = nat w' &&& nat m := bits_ok hx
    have : x = m := nat_inj (hx.trans (by
      rw [hm]
      refine Nat.eq_of_testBit_eq fun l => ?_
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases e : nat (index σ) % 256 = l
      · rw [← e, hb]; simp
      · simp [e]))
    simp [this] at hz

/-- The rest of `claim`, for any locals: `i`, `a` where `index`, `amount` are. -/
theorem pay_ok {ρ : Ctx} {i a : Idx Γ (.val .uint)} {f : Name} {P : Prog A (.val .bool :: Γ) Γ₁}
    (hP : Halts P) {x y v₁ v₂ z₁ z₂ z₃ : Var} {T : Val A (.val .bool :: Γ) .uint}
    {c c₁ c₂ c₃ : ExtCall A (.val .uint :: .val .bool :: Γ)} {b b₁ b₂ b₃ : Binders ρ}
    {k₁ k₂ k₃ : CatchKind} {ok : Prog A (ρ ++ .val .uint :: .val .bool :: Γ) Γ₂} {d₁ d₂ d₃}
    (hok : ok.withinW .view = true) {σ τ}
    (h : Prog.runSt σ
      (.cons (.ite (.unop .not rfl rfl (.simple (.local .here))) P .nil)
      (.cons (.call f (.snoc .nil .uint x (.simple (.local (.there i)))) .none
        (.cons (.declLocal .uint v₁
          (some (.binop (p := .uint) .shr rfl rfl (.simple (.local .here)) (.simple (.lit 8 rfl)))))
        (.cons (.declLocal .uint v₂ (some (.binop (p := .uint) .shl rfl rfl (.simple (.lit 1 rfl))
          (.binop (p := .uint) .band rfl rfl (.simple (.local (.there .here))) (.simple (.lit 255 rfl))))))
        (.cons (.assign (.index .map (.loc (.root "claimedBitMap" rfl)) (.simple (.local (.there .here))))
          (.val (.binop (p := .uint) .bor rfl rfl
            (.read (.index .map (.loc (.root "claimedBitMap" rfl)) (.simple (.local (.there .here)))))
            (.simple (.local .here))))) .nil))))
      (.cons (.opAssign .add rfl rfl (.root "totalClaimed" rfl) (.simple (.local (.there a))))
      (.cons (.declLocal .uint y (some T))
      (.cons (.tryCall c b ok (bubble c₁ b₁ k₁ z₁ d₁) .none (bubble c₂ b₂ k₂ z₂ d₂)
        (bubble c₃ b₃ k₃ z₃ d₃) (ps := []) .nil .nil false) .nil))))) = .ok τ) :
    TEnv.get .here σ.env = true ∧
      Paid (TEnv.get (.there i) σ.env) (TEnv.get (.there a) σ.env) σ.storage τ.storage := by
  obtain ⟨hv, h⟩ := guard_ok hP h
  obtain ⟨_, ⟨ost, oext⟩, ha, hr, h⟩ := call_ok h
  cases ha
  obtain ⟨k, hk, hr⟩ := decl_ok hr
  obtain ⟨m, hm, hr⟩ := decl_ok hr
  have hk : nat k = nat (TEnv.get (.there i) σ.env) / 256 := word_ok hk
  have hm : nat m = 2 ^ (nat (TEnv.get (.there i) σ.env) % 256) := mask_ok hm
  rw [Prog.runSt_single] at hr
  obtain ⟨o', h₁, he⟩ := tmap_ok_inv hr
  obtain ⟨_, hz, h₂⟩ := bind_ok h₁
  obtain ⟨_, hr, h₃⟩ := bind_ok h₂
  cases hr
  obtain ⟨s, hs, h₄⟩ := bind_ok h₃
  cases h₄
  dsimp only at he
  subst he
  obtain ⟨w', hw', h₅⟩ := bind_ok hz
  cases h₅
  obtain ⟨w, y, hw, hy, hw'⟩ := bin_ok .bor (p := .uint) (fun _ => rfl) hw'
  cases hy
  obtain ⟨_, hr, hw⟩ := read_ok hw; cases hr
  obtain ⟨_, h₁, h⟩ := cons_ok h
  obtain ⟨o, h₂, rfl⟩ := tmap_ok_inv h₁
  obtain ⟨t', ht, h₃⟩ := bind_ok h₂
  obtain ⟨s', hs', h₄⟩ := bind_ok h₃
  cases h₄
  obtain ⟨_, -, h⟩ := decl_ok h
  obtain ⟨_, e, h⟩ := try_ok hok h
  cases h
  refine ⟨?_, k, w, w', s, _, t', hk, hw, ?_, TRes.ofOpt_ok hs, rfl, ?_, ?_⟩
  · have hv : (Except.ok (!(TEnv.get .here σ.env : Bool)) : TRes Bool) = .ok false := hv
    simpa using hv
  · rw [← hm]; exact bits_ok hw'
  · have hn : t'.val = ((SFields.get s (f := "totalClaimed") rfl).view : U).val +
        (TEnv.get (.there a) (TEnv.wk (List.prefix_refl σ.H) _ σ.env) : U).val :=
      ofInt_val (TRes.ofOpt_ok ht)
    rw [TEnv.wk_self] at hn
    rw [← Int.natCast_inj, Int.natCast_add, nat_cast, nat_cast, nat_cast]
    exact hn
  · rw [e]; exact TRes.ofOpt_ok hs'

theorem verify_view : verify.withinW .view = true ∧ (LTy.val .uint, 4) ∉ verify.writesAt 0 ∧
    (LTy.val .uint, 2) ∉ verify.writesAt 0 := by decide +kernel

/-- The proof check keeps storage, `index` and `amount`. -/
theorem verify_ok {σ : State A Params} {ρ}
    (h : Prog.runSt (σ.push (t := .val .bool) false) verify = .ok ρ) : ρ.storage = σ.storage ∧
      TEnv.get (Idx.ext (.there (.there (.there (.there .here)))) verify.ext) ρ.env = index σ ∧
      TEnv.get (Idx.ext (.there (.there .here)) verify.ext) ρ.env = amount σ := by
  obtain ⟨hw, hi, ha⟩ := verify_view
  obtain ⟨hs, hl⟩ := view_ok hw h
  exact ⟨hs, hl (.there (.there (.there (.there .here)))) hi, hl (.there (.there .here)) ha⟩

/-- What a successful `claim` found and did (header). -/
def Claims (σ : State A Params) (st : Storage A) : Prop :=
  rd σ.storage (.ofRoot "paused" rfl) = some false ∧
  (∃ d : U, rd σ.storage (.ofRoot "claimDeadline" rfl) = some d ∧ σ.tx.timestamp.val ≤ d.val) ∧
  ¬ Claimed σ.storage (nat (index σ)) ∧ ValidProof σ ∧ Paid (index σ) (amount σ) σ.storage st

set_option maxRecDepth 4000 in
theorem body_ok {σ : State A Params} {τ} (h : Prog.runSt σ (app guards (app verify pay)) = .ok τ) :
    Claims σ τ.storage := by
  obtain ⟨_, h₁, h⟩ := app_ok _ h
  obtain ⟨rfl, hp, hd, hc⟩ := guards_ok h₁
  obtain ⟨ρ, h₂, h⟩ := app_ok _ h
  obtain ⟨hs, hi, ha⟩ := verify_ok h₂
  have ht := pay_ok halts_decl (by decide +kernel) h
  rw [hs] at ht
  refine ⟨hp, hd, hc, ⟨ρ, h₂, ht.1⟩, ?_⟩
  rw [← hi, ← ha]
  exact ht.2

/-- **A successful `claim`**: its body ran on its arguments. -/
theorem claim_ok {σ : State A Params} {τ} (h : Prog.runSt σ Adapted.MerkleDistributor.claim = .ok τ) :
    Claims σ τ.storage := by
  obtain ⟨_, hx, h⟩ := decl_ok h; cases hx
  obtain ⟨_, hx, h⟩ := decl_ok h; cases hx
  obtain ⟨_, hx, h⟩ := decl_ok h; cases hx
  obtain ⟨_, h₁, h⟩ := cons_ok h
  rw [Stmt.runSt_declMem] at h₁
  obtain ⟨r, hr, rfl⟩ := tmap_ok_inv h₁
  obtain ⟨_, o, ha, hb, h⟩ := call_ok h
  cases ha; cases h
  have hr : (TEnv.get .here σ.env : Option (HRef σ.H bytesR)) = some r := by
    unfold MPath.mvalT at hr
    split at hr
    · next hr' => cases hr; exact hr'
    · cases hr
  have e : State.withEnv (Δ := Params) σ (some r, (TEnv.get (.there .here) σ.env,
      (TEnv.get (.there (.there .here)) σ.env, (index σ, ())))) = σ := by rw [← hr]; rfl
  exact body_ok (Eq.trans (congrArg (Prog.runSt · (app guards (app verify pay))) e.symm) hb)

/-! ## Sequences of calls -/

theorem kept_of_storeAt {P : Prog A Γ Γ₁} {L : List Name} (hP : Prog.storeAt P = some L)
    (hL : "claimedBitMap" ∉ L) {σ τ} (h : Prog.runSt σ P = .ok τ) (j : Nat) :
    Claimed τ.storage j ↔ Claimed σ.storage j := by
  obtain ⟨o, h, rfl⟩ := tmap_ok_inv h
  have hk := Prog.run_keeps P ‹Prog.run σ P = .ok o›
  rw [hP] at hk
  have hf (k : U) : rd o.st.storage (slot k) = rd σ.storage (slot k) :=
    congrArg (Option.map fun v : SVal (.prim .uint) => v.view)
      (Storage.Framed.find_eq hk.1 (r := slot k) hL)
  simp only [Claimed, hf]

/-- `sweep` keeps storage: its two token calls are the only effects. -/
theorem sweep_ok {σ τ} (h : Prog.runSt σ Adapted.MerkleDistributor.sweep = .ok τ) :
    τ.storage = σ.storage := by
  obtain ⟨_, o, -, hb, h⟩ := call_ok h
  cases h
  obtain ⟨_, e₁, h⟩ := view_step (by decide +kernel) hb
  obtain ⟨_, e₂, h⟩ := view_step (by decide +kernel) h
  obtain ⟨_, e₃, h⟩ := view_step (by decide +kernel) h
  obtain ⟨_, e₄, h⟩ := view_step (by decide +kernel) h
  obtain ⟨_, e₅, h⟩ := view_step (by decide +kernel) h
  obtain ⟨_, e₆, h⟩ := try_ok (by decide +kernel) h
  obtain ⟨_, e₇, h⟩ := view_step (by decide +kernel) h
  obtain ⟨_, e₈, h⟩ := try_ok (by decide +kernel) h
  cases h
  change o.st.storage = _
  rw [e₈, e₇, e₆, e₅, e₄, e₃, e₂, e₁]; rfl

/-- A successful external call: storage before, the index it pays, if any, storage after. -/
inductive Step : Storage A → Option Nat → Storage A → Prop
  | claim {σ τ} : Prog.runSt σ Adapted.MerkleDistributor.claim = .ok τ →
      Step σ.storage (some (nat (index σ))) τ.storage
  | isClaimed {σ τ} : Prog.runSt σ Adapted.MerkleDistributor.isClaimed = .ok τ →
      Step σ.storage none τ.storage
  | setPaused {σ τ} : Prog.runSt σ Adapted.MerkleDistributor.setPaused = .ok τ →
      Step σ.storage none τ.storage
  | transferOwnership {σ τ} : Prog.runSt σ Adapted.MerkleDistributor.transferOwnership = .ok τ →
      Step σ.storage none τ.storage
  | acceptOwnership {σ τ} : Prog.runSt σ Adapted.MerkleDistributor.acceptOwnership = .ok τ →
      Step σ.storage none τ.storage
  | sweep {σ τ} : Prog.runSt σ Adapted.MerkleDistributor.sweep = .ok τ →
      Step σ.storage none τ.storage

/-- Successful external calls in a row, and the indices they pay, in order. -/
inductive Trace : Storage A → List Nat → Storage A → Prop
  | nil {st} : Trace st [] st
  | cons {st st₁ st₂ i l} : Step st i st₁ → Trace st₁ l st₂ → Trace st (i.toList ++ l) st₂

theorem Step.claimed {st i st'} (h : Step st i st') :
    (∀ j, i = some j → ¬ Claimed st j) ∧ ∀ j, Claimed st' j ↔ Claimed st j ∨ i = some j := by
  have other {st st'} (h : ∀ j, Claimed st' j ↔ Claimed st j) :
      (∀ j, (none : Option Nat) = some j → ¬ Claimed st j) ∧
      ∀ j, Claimed st' j ↔ Claimed st j ∨ none = some j := ⟨nofun, fun j => by simp [h j]⟩
  cases h with
  | claim h =>
    obtain ⟨-, -, hc, -, hp⟩ := claim_ok h
    exact ⟨fun j e => by cases e; exact hc, fun j => by
      rw [hp.claimed, Option.some_inj, eq_comm (a := j)]⟩
  | isClaimed h => exact other fun j => by rw [(view_ok (by decide +kernel) h).1]
  | setPaused h => exact other (kept_of_storeAt (L := ["paused"]) rfl (by decide) h)
  | transferOwnership h => exact other (kept_of_storeAt (L := ["pendingOwner"]) rfl (by decide) h)
  | acceptOwnership h =>
    exact other (kept_of_storeAt (L := ["owner", "pendingOwner"]) rfl (by decide) h)
  | sweep h => exact other fun j => by rw [sweep_ok h]

/-- **An index is paid only with a valid proof**: on the storage the call found. -/
theorem Step.valid {st i st'} (h : Step st (some i) st') :
    ∃ σ, σ.storage = st ∧ nat (index σ) = i ∧ ValidProof σ := by
  cases h with
  | claim h => exact ⟨_, rfl, rfl, (claim_ok h).2.2.2.1⟩

/-- **Each index is paid at most once**, in any sequence of successful external calls. -/
theorem Trace.at_most_once {st l st'} (h : Trace st l st') :
    l.Nodup ∧ (∀ j ∈ l, ¬ Claimed st j) ∧ ∀ j, Claimed st' j ↔ Claimed st j ∨ j ∈ l := by
  induction h with
  | nil => simp
  | @cons st st₁ st₂ i l hs _ ih =>
    obtain ⟨hn, hf, hc⟩ := ih
    obtain ⟨h₁, h₂⟩ := hs.claimed
    cases i with
    | none =>
      simp only [reduceCtorEq, or_false] at h₂
      simp only [h₂] at hf hc
      exact ⟨hn, hf, hc⟩
    | some i =>
      refine ⟨List.nodup_cons.2 ⟨fun hi => hf i hi ((h₂ i).2 (.inr rfl)), hn⟩, fun j hj => ?_,
        fun j => by rw [hc, h₂, or_assoc]; simp [eq_comm]⟩
      rcases List.mem_cons.1 hj with rfl | hj
      · exact h₁ _ rfl
      · exact fun hc' => hf j hj ((h₂ j).2 (.inl hc'))

/-- info: 'Solidity.Examples.Stress.MerkleDistributor.claim_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms claim_ok
/-- info: 'Solidity.Examples.Stress.MerkleDistributor.Step.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Step.valid
/-- info: 'Solidity.Examples.Stress.MerkleDistributor.Trace.at_most_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Trace.at_most_once

end Solidity.Examples.Stress.MerkleDistributor
