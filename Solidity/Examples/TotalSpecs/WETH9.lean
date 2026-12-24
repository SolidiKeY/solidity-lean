import Solidity.Examples.TotalSpecs.Support
import Solidity.Examples.Benchmark.SolkeyMisc.WETH9
import Solidity.Calculus.Sum.Update
import Solidity.Tools.Counterexample

/-!
# WETH9: `approve`, `transferFrom`, `transfer` and `withdraw`, totally

What each call of the port `Benchmark/SolkeyMisc/WETH9.lean` returns on, and what it
leaves.  `approve` has a `TotalSpec` (`approve_total`).  The other three bodies branch,
call or pay, so they are not `Prog.revOnly` and are specified at run level (`Exact`):
the call returns exactly where a condition holds, in the state given, and reverts
elsewhere.

* `transferFrom_exact`, its cases `transferFrom_own` (caller is the source),
  `transferFrom_unlimited`, `transferFrom_limited`, `transferFrom_self` (source is the
  destination), and the control `unlimited_kept`;
* `transfer_exact`, from `transferFrom`'s run;
* `withdraw_exact`, the condition with the model's funding test `Funded`, and `pay_other`,
  `pay_self` for the ether it books.  The port's own `transfer(dst, wad)` shadows
  `address.transfer` in the front end, which refuses the port's `withdraw`.  The theorem is
  about the typed body `withdrawBody C`, of any contract with that `balanceOf`; the front
  end reads the port's `withdraw` as that body in `Port`, the port without its function
  `transfer` (`withdraw_body`).

The two targets the port records as unknown: `transferFrom`'s obligation is valid
(`transferFrom_valid`), `withdraw`'s, stated in `Port`, is not (`withdraw_refuted`): a
contract that withdraws from itself books no net debit.
-/

namespace Solidity.Examples.TotalSpecs.WETH9

open MappingSum Support Solidity.Examples.Benchmark.SolkeyMisc.WETH9
open scoped Scoped

attribute [local semireducible] Path.append Path.index

local instance : InContract := ⟨WETH9⟩

variable {C : Contract} {Γ Δ Ξ : Ctx}

/-! ## `approve` -/

def approveCall : Fml WETH9 [] := dl!{ [ bool ok = approve(guy, wad); ] true }

/-- `requires true; ensures ok && allowance[msg.sender][guy] == wad;`, every other allowance,
every balance and `decimals` kept: `approve` never reverts. -/
theorem approve_total :
    TotalSpec (call_part% 1 approveCall) (call_part% 2 approveCall)
      cdlIn![uint guy, uint wad]{ true }
      cdlIn![uint guy, uint wad, old, oldNet, bool ok]{
        ok = true ∧ find(storage, allowance[msg.sender][guy]) = wad }
      cdlIn![uint guy, uint wad, old, oldNet, bool ok]{
        (∀ uint a; ∀ uint b; (a != msg.sender →
            find(storage, allowance[a][b]) = find(old, allowance[a][b]))) ∧
          (∀ uint a; ∀ uint b; (b != guy →
            find(storage, allowance[a][b]) = find(old, allowance[a][b]))) ∧
          (∀ uint a; find(storage, balanceOf[a]) = find(old, balanceOf[a])) ∧
          find(storage, decimals) = find(old, decimals) } :=
  ⟨FunContract.ofValid' (args := call_part% 0 approveCall) (by sol_symex; sol_close),
    fun _ h => absurd trivial h⟩

/-! ## Runs, statement by statement -/

/-- The run `r` ends in `τ` where `c` holds and reverts elsewhere. -/
def Ends {α} (r : TRes α) (c : Prop) (τ : α) : Prop := (c → r = .ok τ) ∧ (¬ c → r = .error .revert)
/-- The state `P` leaves from `σ`; `sres` the state a statement leaves. -/
def res (P : Prog C Γ Δ) (σ : State C Γ) : TRes (State C Δ) := (Prog.run σ P).map Out.st
def sres (s : Stmt C Γ Δ) (σ : State C Γ) : TRes (State C Δ) := (Stmt.run σ s).map Out.st

theorem Ends.iff {α} {r : TRes α} {c d : Prop} {τ : α} (h : Ends r c τ) (e : c ↔ d) : Ends r d τ :=
  ⟨fun k => h.1 (e.2 k), fun k => h.2 fun x => k (e.1 x)⟩
theorem Ends.ok {α} {r : TRes α} {τ : α} (h : r = .ok τ) : Ends r True τ :=
  ⟨fun _ => h, fun k => absurd trivial k⟩
theorem Ends.map {α β} {r : TRes α} {c : Prop} {τ : α} (h : Ends r c τ) (g : α → β) :
    Ends (r.map g) c (g τ) := ⟨fun k => by rw [h.1 k]; rfl, fun k => by rw [h.2 k]; rfl⟩
theorem Ends.cons {s : Stmt C Γ Δ} {P : Prog C Δ Ξ} {σ : State C Γ} {τ : State C Δ} {ρ : State C Ξ}
    {c d : Prop} (h : Ends (sres s σ) c τ) (hP : c → Ends (res P τ) d ρ) :
    Ends (res (.cons s P) σ) (c ∧ d) ρ := by
  have key : res (.cons s P) σ = (sres s σ).bind (res P) := by
    show (TRun.seq s.runR P.runR σ).map _ = ((s.runR σ).map _).bind _
    unfold TRun.seq; cases s.runR σ with
    | error e => rfl
    | ok o => show ((P.runR o.st).map _).map _ = (P.runR o.st).map _; cases P.runR o.st <;> rfl
  rw [key]
  refine ⟨fun k => by rw [h.1 k.1]; exact (hP k.1).1 k.2, fun k => ?_⟩
  by_cases hc : c
  · rw [h.1 hc]; exact (hP hc).2 fun hd => k ⟨hc, hd⟩
  · rw [h.2 hc]; rfl

theorem ends_require {c : Val C Γ .bool} {σ : State C Γ} {p : Prop} [Decidable p]
    (h : c.evalT σ = .ok (decide p)) : Ends (sres (.require c) σ) p σ := by
  show Ends ((TRun.require c σ).map _) _ _
  unfold TRun.require; rw [h]
  exact ⟨fun k => by rw [decide_eq_true k]; rfl, fun k => by rw [decide_eq_false k]; rfl⟩
theorem ends_if {c : Val C Γ .bool} {P : Prog C Γ Δ} {σ ρ : State C Γ} {τ : State C Δ} {p d : Prop}
    [Decidable p] (h : c.evalT σ = .ok (decide p)) (hP : p → Ends (res P σ) d τ)
    (h1 : p → τ.drop P.ext = ρ) (h2 : ¬ p → σ = ρ) : Ends (sres (.ite c P .nil) σ) (p → d) ρ := by
  show Ends ((TRun.ite c P.ext P.runR _ _ σ).map _) _ _
  unfold TRun.ite; rw [h]
  by_cases k : p
  · have e := (hP k).map (·.drop P.ext)
    rw [h1 k] at e
    have e := e.iff (d := p → d) ⟨fun x _ => x, fun x => x k⟩
    unfold res Prog.run at e
    simp only [ok_bind, decide_eq_true k, boolT, if_true]
    cases hr : P.runR σ <;> (rw [hr] at e; exact e)
  · rw [decide_eq_false k, ← h2 k]
    exact ⟨fun _ => rfl, fun x => absurd (fun y => absurd y k) x⟩
theorem ends_call {ps rs Γf Γ' : Ctx} {f : Name} {args : Args C Γ ps} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} {σ : State C Γ} {a : TEnv C σ.H ps} {c : Prop} {τf} {τ : State C Γ'}
    (ha : args.evalT σ = .ok a) (hr : Ends (res body (ret.enterT (σ.withEnv a)).st) c τf)
    (hτ : ∀ e, τf.withEnv (ret.leaveT (TEnv.wk ((ret.enterT (σ.withEnv a)).ext.trans e) Γ σ.env)
      (TEnv.take rs (TEnv.drop body.ext τf.env))) = τ) :
    Ends (sres (.call f args ret body) σ) c τ := by
  show Ends ((TRun.call args ret body.ext body.runR σ).map _) _ _
  unfold TRun.call; rw [ha, ok_bind]
  unfold res Prog.run at hr; dsimp only
  cases h : body.runR (ret.enterT (σ.withEnv a)).st with
  | error e => rw [h] at hr; exact ⟨fun k => (nomatch hr.1 k), fun k => by cases hr.2 k; rfl⟩
  | ok o =>
    rw [h] at hr
    refine ⟨fun k => ?_, fun k => (nomatch hr.2 k)⟩
    cases hr.1 k; exact congrArg _ (hτ o.ext)
theorem box_of_ends {P : Prog C Γ Δ} {σ : State C Γ} {τ : State C Δ} {φ : Fml C Δ} {c : Prop}
    (h : Ends (res P σ) c τ) (hφ : c → holds τ φ) : holds σ (.modal .box P .nil φ) := by
  show Modality.afterRunTR _ _ (Prog.runFrames σ P .nil)
  unfold Prog.runFrames; unfold res at h
  cases hr : Prog.run σ P with
  | error e =>
    rw [hr] at h
    by_cases k : c
    · exact nomatch h.1 k
    · cases h.2 k; exact ⟨trivial, nofun⟩
  | ok o =>
    rw [hr] at h
    by_cases k : c
    · cases h.1 k; exact ⟨hφ k, nofun⟩
    · exact nomatch h.2 k

/-! ## Words in storage -/

/-- `type(uint256).max`. -/
abbrev maxU : Int := 115792089237316195423570985008687907853269984665640564039457584007913129639935
/-- `maxU` as a word: the unlimited allowance. -/
abbrev maxW : Word := PrimTy.ofLit .uint maxU rfl
/-- `n` is a `uint256`. -/
abbrev Fits (n : Int) : Prop := 0 ≤ n ∧ n ≤ maxU

theorem fits_iff {n : Int} : Fits n ↔ 0 ≤ n ∧ n < Semantics.uintBound := by
  unfold Fits maxU Semantics.uintBound; omega
theorem word_fits (w : Word) : Fits w.val := fits_iff.2 (word_bounds w)
theorem read_fits (s : Storage C) (r) : Fits (readWord s r) := fits_iff.2 (bounds s r)

/-- The word `r` holds in `s`. -/
def rd (s : Storage C) (r : SRef C (.prim .uint)) : Word := CloseS.uintOf (readWord s r)
/-- `s` with `n` written at `r`. -/
def wr (s : Storage C) (r : SRef C (.prim .uint)) (n : Int) : Storage C :=
  (s.save r (.prim (CloseS.uintOf n))).getD s

theorem rd_val (s : Storage C) (r) : (rd s r).val = readWord s r := CloseS.uintOf_val (bounds s r)
theorem find_rd (s : Storage C) (r : SRef C (.prim .uint)) (h : r.path.total = true) :
    s.find r = some (.prim (rd s r)) := by
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (Storage.find_ne_none_total s r h)
  cases a with
  | prim v => rw [ha, show rd s r = v from Subtype.ext ((rd_val s r).trans (by unfold readWord; rw [ha]))]

/-- `t` is `s` with the word at `r` set to `n`. -/
structure Wrote (s t : Storage C) (r : SRef C (.prim .uint)) (n : Int) : Prop where
  same : readWord t r = n
  frame : ∀ {T : Ty} (q : SRef C T), Theory.diverges r.labels q.labels = true → t.find q = s.find q

theorem wr_save (s : Storage C) (r : SRef C (.prim .uint)) (n : Int) (h : r.path.total = true) :
    s.save r (.prim (CloseS.uintOf n)) = some (wr s r n) := by
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 (Storage.save_ne_none_total s r h (.prim (CloseS.uintOf n)))
  unfold wr; rw [ht]; rfl
theorem wrote (s : Storage C) {r : SRef C (.prim .uint)} {n : Int} (h : r.path.total = true)
    (hn : Fits n) : Wrote s (wr s r n) r n :=
  ⟨(read_save (wr_save s r n h)).trans (CloseS.uintOf_val (fits_iff.1 hn)),
    fun _ hq => Storage.find_save_frame hq (wr_save s r n h)⟩
theorem Wrote.read {s t : Storage C} {r q : SRef C (.prim .uint)} {n : Int} (h : Wrote s t r n)
    (hd : Theory.diverges r.labels q.labels = true) : readWord t q = readWord s q := by
  unfold readWord; rw [h.frame q hd]

theorem ends_op {op : BinOp} {R : RefTy} {it : IndexTy R .uint (.prim .uint)} {b : SPath C Γ (.ref R)}
    {i e : Simple C Γ .uint} {ho : op.hasCompoundAssign = true} {hp : PrimTy.uint.isNumeric = true}
    {σ : State C Γ} {r : SRef C (.prim .uint)} {n : Int}
    (hl : (Loc.index it b (.simple i)).resolveT σ = .ok r) (h : r.path.total = true)
    (hop : BinOp.arithInt op (readWord σ.storage r) (e.evalT σ).val = some n) :
    Ends (sres (.opAssign op ho hp (.index it b i) (.simple e)) σ) (Fits n)
      (σ.withStorage (wr σ.storage r n)) := by
  show Ends (((Loc.index it b (.simple i)).resolveT σ >>= fun r => opStoreT σ op r (e.evalT σ)).map _) _ _
  have hc : compoundT op .uint (PrimTy.key (p := .uint)
      (SVal.view (.prim (rd σ.storage r) : SVal (.prim .uint)))) (PrimTy.key (e.evalT σ)) =
      if 0 ≤ n ∧ n < Semantics.uintBound then some (CloseS.uintOf n) else none := by
    show (BinOp.arithInt op (rd σ.storage r).val (e.evalT σ).val).bind _ = _
    rw [rd_val, hop]; exact CloseS.ofInt?_uint n
  rw [hl, ok_bind]; unfold opStoreT
  rw [find_rd _ _ h]; simp only [TRes.ofOpt, ok_bind, hc]
  exact ⟨fun k => by rw [if_pos (fits_iff.1 k)]; simp only [ok_bind, wr_save _ _ _ h]; rfl,
    fun k => by rw [if_neg fun x => k (fits_iff.2 x)]; rfl⟩

/-! ## Values -/

theorem read_eval {σ : State C Γ} {l : Loc C Γ (.prim .uint)} {r : SRef C (.prim .uint)}
    (hl : l.resolveT σ = .ok r) (h : r.path.total = true) :
    (Val.read l).evalT σ = .ok (rd σ.storage r) := by
  unfold Val.evalT; rw [hl]; simp only [ok_bind, find_rd _ _ h, TRes.ofOpt]; rfl
theorem ge_eval {σ : State C Γ} {a b : Val C Γ .uint} {x y : Word} (hx : a.evalT σ = .ok x)
    (hy : b.evalT σ = .ok y) :
    (Val.binop (p := .uint) .ge rfl rfl a b).evalT σ = .ok (decide (y.val ≤ x.val)) := by
  unfold Val.evalT; rw [hx, hy]; rfl
theorem ne_eval {σ : State C Γ} {a b : Val C Γ .uint} {x y : Word} (hx : a.evalT σ = .ok x)
    (hy : b.evalT σ = .ok y) :
    (Val.binop (p := .uint) .neB rfl rfl a b).evalT σ = .ok (decide (x ≠ y)) := by
  unfold Val.evalT
  rw [hx, hy]
  by_cases h : x = y
  · subst h; simp [BinOp.shortT, BinOp.evalT, BinOp.evalNum, ok_bind]; rfl
  · have : x.val ≠ y.val := fun e => h (Subtype.ext e)
    simp [BinOp.shortT, BinOp.evalT, BinOp.evalNum, ok_bind, h, this]; rfl
theorem and_eval {σ : State C Γ} {a b : Val C Γ .bool} {x y : Bool} (hx : a.evalT σ = .ok x)
    (hy : b.evalT σ = .ok y) :
    (Val.binop (p := .bool) .and rfl rfl a b).evalT σ = .ok (x && y) := by
  unfold Val.evalT; rw [hx, hy]; cases x <;> rfl

/-! ## `balanceOf` and `allowance` -/

variable (hb : C.rootType "balanceOf" = some MapTy)
  (ha : C.rootType "allowance" = some (.ref (.mapping .uint MapTy)))

/-- `balanceOf[a]`. -/
def balRef (a : Word) : SRef C (.prim .uint) := (MapSlot.mk "balanceOf" hb).cell a
/-- `allowance[o][p]`. -/
def alwRef (o p : Word) : SRef C (.prim .uint) :=
  ((SRef.ofRoot "allowance" ha).index .map o).index .map p

theorem balRef_labels (a : Word) : (balRef hb a).labels = [.root "balanceOf", .key ⟨.uint, a⟩] := by
  rw [SRef.labels_eq]; simp only [balRef, MapSlot.cell, Path.labels]
theorem alwRef_labels (a b : Word) : (alwRef ha a b).labels = [.root "allowance", .key ⟨.uint, a⟩, .key ⟨.uint, b⟩] := by
  rw [SRef.labels_eq]; rw [show (alwRef ha a b).path = .key a (.key b .nil) from rfl]; simp only [Path.labels]; rfl
theorem bal_resolve (σ : State C Γ) (e : Val C Γ .uint) (a : Word) (he : e.evalT σ = .ok a) :
   (Loc.index .map (.loc (.root "balanceOf" hb)) e).resolveT σ = .ok (balRef hb a) := by
  simp only [Loc.resolveT, SPath.resolveT, ok_bind, he]; rfl
theorem alw_resolve (σ : State C Γ) (e f : Val C Γ .uint) (a b : Word) (he : e.evalT σ = .ok a)
   (hf : f.evalT σ = .ok b) :
   (Loc.index .map (.loc (.index .map (.loc (.root "allowance" ha)) e)) f).resolveT σ = .ok (alwRef ha a b) := by
  simp only [Loc.resolveT, SPath.resolveT, ok_bind, he, hf]
  rw [show TRes.ofOpt (σ.storage.checkIndex (SRef.ofRoot "allowance" ha) .map a) = .ok () from rfl]
  simp only [ok_bind, pure, Except.pure]
  rw [CloseS.index_append, CloseS.checkIndex_map_total _ _ _ _ rfl]; rfl
theorem bal_bal {a b : Word} (h : a ≠ b) :
    Theory.diverges (balRef hb a).labels (balRef hb b).labels = true := by
  simp [balRef_labels, Theory.diverges, h]
theorem bal_alw (a o p : Word) :
    Theory.diverges (balRef hb a).labels (alwRef ha o p).labels = true := by
  simp [balRef_labels, alwRef_labels, Theory.diverges]
theorem alw_bal (a o p : Word) :
    Theory.diverges (alwRef ha o p).labels (balRef hb a).labels = true := by
  simp [balRef_labels, alwRef_labels, Theory.diverges]
theorem alw_alw {o p o' p' : Word} (h : ¬ (o' = o ∧ p' = p)) :
    Theory.diverges (alwRef ha o p).labels (alwRef ha o' p').labels = true := by
  simp only [alwRef_labels, Theory.diverges, if_true]
  split
  · rename_i e
    split
    · rename_i e'; cases e; cases e'; exact absurd ⟨rfl, rfl⟩ h
    · rfl
  · rfl
theorem decimals_div {r : SRef WETH9 (.prim .uint)} {n : Name} {l} (h : r.labels = .root n :: l) (hn : n ≠ "decimals") :
    Theory.diverges r.labels (SRef.ofRoot (C := WETH9) (T := .prim .uint) "decimals" rfl).labels = true := by
  rw [h, SRef.labels_eq]; simp [SRef.ofRoot, Theory.diverges, hn]

/-! ## Exact calls -/

/-- What the call of `body` leaves of its frame, as `FunContract` reads it. -/
abbrev leaves {rs ps Γf Γ' : Ctx} (ret : CallRet Γ rs Γ') (body : Prog C (rs ++ ps) Γf)
    (σ : State C ps) : TRes (State C (rs ++ ps)) :=
  (Prog.run (ret.enterT σ).st body).map fun o => o.st.drop body.ext

/-- The run `r` returns exactly where `c` holds, in the state `τ t` of a storage `t` with `p t`;
elsewhere it reverts. -/
def Exact (r : TRes (State C Γ)) (c : Prop) (τ : Storage C → State C Γ) (p : Storage C → Prop) : Prop :=
  (c → ∃ t, r = .ok (τ t) ∧ p t) ∧ (¬ c → r = .error .revert)

section Exact
variable {r : TRes (State C Γ)} {c d : Prop} {τ : Storage C → State C Γ} {p q : Storage C → Prop}

/-- The return condition alone. -/
theorem Exact.returns_iff (h : Exact r c τ p) : (∃ ρ, r = .ok ρ) ↔ c :=
  ⟨fun ⟨_, e⟩ => Classical.byContradiction fun n => (nomatch e.symm.trans (h.2 n)),
    fun k => let ⟨_, e, _⟩ := h.1 k; ⟨_, e⟩⟩
theorem Exact.imp (h : Exact r c τ p) (hc : c ↔ d) (hp : c → ∀ t, p t → q t) : Exact r d τ q :=
  ⟨fun k => let ⟨t, e, m⟩ := h.1 (hc.2 k); ⟨t, e, hp (hc.2 k) t m⟩, fun k => h.2 fun x => k (hc.1 x)⟩
theorem Ends.exact {t} (h : Ends r c (τ t)) (hp : c → p t) : Exact r c τ p :=
  ⟨fun k => ⟨t, h.1 k, hp k⟩, h.2⟩
end Exact

theorem ends_leaves {rs ps Γf Γ' : Ctx} {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {σ : State C ps} {c : Prop} {τ : State C Γf} (h : Ends (res body (ret.enterT σ).st) c τ) :
    Ends (leaves ret body σ) c (τ.drop body.ext) :=
  (show leaves ret body σ = (res body _).map (·.drop body.ext) by
    unfold leaves res; cases Prog.run (ret.enterT σ).st body <;> rfl) ▸ h.map _

/-! ## `transferFrom` -/

def transferFromCall : Fml WETH9 [] := dl!{ [ bool ok = transferFrom(src, dst, wad); ] true }

/-- `balanceOf[a]` and `allowance[o][p]` in a storage of the port. -/
abbrev bal (s : Storage WETH9) (a : Word) : Int := readWord s (balRef rfl a)
abbrev alw (s : Storage WETH9) (o p : Word) : Int := readWord s (alwRef rfl o p)

/-- `t` is `s` after `transferFrom(src, dst, wad)` by `caller`, in full. -/
structure Moved (s t : Storage WETH9) (caller src dst wad : Word) : Prop where
  balances : ∀ a, bal t a =
    if src = dst then bal s a
    else if a = src then bal s src - wad.val
    else if a = dst then bal s dst + wad.val else bal s a
  allowances : ∀ o p, alw t o p =
    if o = src ∧ p = caller ∧ src ≠ caller ∧ alw s src caller ≠ maxU then alw s src caller - wad.val
    else alw s o p
  decimals : t.find (.ofRoot "decimals" rfl) = s.find (.ofRoot "decimals" (T := .prim .uint) rfl)

/-- The caller may spend: it is the source, or its allowance is unlimited or covers `wad`. -/
def Covers (s : Storage WETH9) (caller src wad : Word) : Prop :=
  src = caller ∨ alw s src caller = maxU ∨ wad.val ≤ alw s src caller
/-- The source holds `wad`, and the destination's credit fits unless it is the source. -/
def CanMove (s : Storage WETH9) (src dst wad : Word) : Prop :=
  wad.val ≤ bal s src ∧ (src = dst ∨ bal s dst + wad.val ≤ maxU)

/-- `transferFrom`'s parameters. -/
abbrev P3 : Ctx := [.val .uint, .val .uint, .val .uint]
/-- `transferFrom`'s frame: `src`, `dst`, `wad` over `σ`. -/
abbrev frame (σ : State WETH9 []) (src dst wad : Word) : State WETH9 P3 :=
  ((σ.push (t := .val .uint) src).push (t := .val .uint) dst).push (t := .val .uint) wad
/-- What a returning call leaves: the storage `t` and `true`; the ledger, the funds, the
transaction and the memory are `σ`'s. -/
abbrev done {ps : Ctx} (σ : State WETH9 ps) (t : Storage WETH9) : State WETH9 (.val .bool :: ps) :=
  (σ.withStorage t).push (t := .val .bool) true

/-- The storage `transferFrom` leaves, write by write. -/
def moved (s : Storage WETH9) (caller src dst wad : Word) : Storage WETH9 :=
  let s₁ := if src ≠ caller ∧ alw s src caller ≠ maxU
    then wr s (alwRef rfl src caller) (alw s src caller - wad.val) else s
  let s₂ := wr s₁ (balRef rfl src) (bal s₁ src - wad.val)
  wr s₂ (balRef rfl dst) (bal s₂ dst + wad.val)

/-- `transferFrom`'s body from its entry, the conditions in the order it tests them. -/
theorem transferFrom_run (σ : State WETH9 []) (src dst wad : Word) :
    Ends (res (call_part% 2 transferFromCall) ((frame σ src dst wad).push (t := .val .bool) false))
      (Covers σ.storage σ.tx.msgSender src wad ∧ CanMove σ.storage src dst wad)
      (done (frame σ src dst wad) (moved σ.storage σ.tx.msgSender src dst wad)) ∧
    (Covers σ.storage σ.tx.msgSender src wad ∧ CanMove σ.storage src dst wad →
      Moved σ.storage (moved σ.storage σ.tx.msgSender src dst wad) σ.tx.msgSender src dst wad) := by
  let c := σ.tx.msgSender
  let σ0 := (frame σ src dst wad).push (t := .val .bool) false
  have hw := word_fits wad
  have hs := read_fits σ.storage (balRef rfl src)
  have hd := read_fits σ.storage (balRef rfl dst)
  have ha := read_fits σ.storage (alwRef rfl src c)
  let L := src ≠ c ∧ alw σ.storage src c ≠ maxU
  let s₁ := if L then wr σ.storage (alwRef rfl src c) (alw σ.storage src c - wad.val) else σ.storage
  let s₂ := wr s₁ (balRef rfl src) (bal s₁ src - wad.val)
  have w1 : L → Fits (alw σ.storage src c - wad.val) →
      Wrote σ.storage s₁ (alwRef rfl src c) (alw σ.storage src c - wad.val) := fun l k => by
    unfold s₁; rw [if_pos l]; exact wrote _ rfl k
  have b1 (k : L → Fits (alw σ.storage src c - wad.val)) (a) : bal s₁ a = bal σ.storage a := by
    by_cases l : L
    · exact (w1 l (k l)).read (alw_bal _ _ _ _ _)
    · unfold s₁; rw [if_neg l]
  have w2 : Fits (bal s₁ src - wad.val) → Wrote s₁ s₂ (balRef rfl src) (bal s₁ src - wad.val) := wrote _ rfl
  have w3 : Fits (bal s₂ dst + wad.val) → Wrote s₂ (moved σ.storage c src dst wad) (balRef rfl dst)
    (bal s₂ dst + wad.val) := wrote _ rfl
  have b2 (k : Fits (bal s₁ src - wad.val)) (a) :
      bal s₂ a = if a = src then bal s₁ src - wad.val else bal s₁ a := by
    split
    · rename_i e; subst e; exact (w2 k).same
    · rename_i e; exact (w2 k).read (bal_bal _ (Ne.symm e))
  have cond : (wad.val ≤ bal σ.storage src ∧ (L → wad.val ≤ alw σ.storage src c ∧
      Fits (alw σ.storage src c - wad.val) ∧ True) ∧ Fits (bal s₁ src - wad.val) ∧
      Fits (bal s₂ dst + wad.val) ∧ True ∧ True) ↔
      Covers σ.storage c src wad ∧ CanMove σ.storage src dst wad := by
    unfold Covers CanMove
    constructor
    · rintro ⟨h1, h2, h3, h4, -⟩
      rw [b2 h3, b1 fun l => (h2 l).2.1, b1 fun l => (h2 l).2.1] at h4
      refine ⟨?_, h1, ?_⟩
      · by_cases l : L
        · exact .inr (.inr (h2 l).1)
        · by_cases e : src = c
          · exact .inl e
          · exact .inr (.inl (Decidable.byContradiction fun h => l ⟨e, h⟩))
      · by_cases e : src = dst
        · exact .inl e
        · rw [if_neg (Ne.symm e)] at h4; exact .inr h4.2
    · rintro ⟨h1, h2, h3⟩
      have k : L → Fits (alw σ.storage src c - wad.val) := fun l => by
        have := (h1.resolve_left l.1).resolve_left l.2; unfold alw at *; omega
      have f2 : Fits (bal s₁ src - wad.val) := by rw [b1 k]; unfold bal at *; omega
      refine ⟨h2, fun l => ⟨(h1.resolve_left l.1).resolve_left l.2, k l, trivial⟩, f2, ?_, trivial, trivial⟩
      rw [b2 f2, b1 k, b1 k]
      split
      · rename_i e; subst e; unfold bal at *; omega
      · rename_i e; have := h3.resolve_left (Ne.symm e); unfold bal at *; omega
  refine ⟨Ends.iff ?_ cond, fun h => ?_⟩
  · have ew : (Val.simple (.local (.there .here))).evalT σ0 = .ok wad := rfl
    have ea := read_eval (alw_resolve rfl σ0 (.simple (.local (.there (.there (.there .here)))))
      (.simple (.env .msgSender rfl)) src c rfl rfl) rfl
    have g1 := ge_eval (read_eval (bal_resolve rfl σ0
      (.simple (.local (.there (.there (.there .here))))) src rfl) rfl) ew
    have g3 := ge_eval ea ew
    have g2 := and_eval (ne_eval (show (Val.simple (.local (.there (.there (.there .here))))).evalT σ0 = .ok src from rfl)
      (show (Val.simple (.env .msgSender rfl)).evalT σ0 = .ok c from rfl))
      (ne_eval ea (show (Val.simple (.lit 115792089237316195423570985008687907853269984665640564039457584007913129639935 rfl)).evalT σ0 = .ok maxW from rfl))
    rw [rd_val] at g1 g3
    have hm : rd σ0.storage (alwRef rfl src c) = maxW ↔ alw σ.storage src c = maxU :=
      ⟨fun e => (rd_val _ _).symm.trans (congrArg Subtype.val e), fun e => Subtype.ext ((rd_val _ _).trans e)⟩
    rw [show (decide (src ≠ c) && decide (rd σ0.storage (alwRef rfl src c) ≠ maxW)) = decide L by
      unfold L; simp only [ne_eq, hm, Bool.decide_and]] at g2
    refine .cons (ends_require g1) fun _ => .cons (ends_if (ρ := σ0.withStorage s₁) g2
      (fun _ => .cons (ends_require g3) fun _ => .cons (ends_op (alw_resolve rfl σ0 _ _ src c rfl rfl) rfl rfl)
        fun _ => .ok rfl) (fun l => ?_) fun l => ?_) fun _ =>
      .cons (ends_op (bal_resolve rfl _ _ src rfl) rfl rfl) fun _ =>
      .cons (ends_op (bal_resolve rfl _ _ dst rfl) rfl rfl) fun _ => .cons (.ok rfl) fun _ => .ok rfl
    · unfold s₁; rw [if_pos l]; rfl
    · unfold s₁; rw [if_neg l]; rfl
  · obtain ⟨_, h2, h3, h4, -⟩ := cond.2 h
    have k := fun l => (h2 l).2.1
    refine ⟨fun a => ?_, fun o p => ?_, ?_⟩
    · have b3 : bal (moved σ.storage c src dst wad) a = if a = dst then bal s₂ dst + wad.val else bal s₂ a := by
        split
        · rename_i e; subst e; exact (w3 h4).same
        · rename_i e; exact (w3 h4).read (bal_bal _ (Ne.symm e))
      rw [b3, b2 h3, b2 h3, b1 k, b1 k, b1 k]
      by_cases e1 : src = dst
      · subst e1; by_cases e2 : a = src
        · subst e2; simp only [if_true]; omega
        · simp only [if_true, if_neg e2]
      · by_cases e2 : a = dst
        · subst e2; simp only [if_true, if_neg e1, if_neg (Ne.symm e1)]
        · simp only [if_neg e1, if_neg e2]
    · refine ((w3 h4).read (bal_alw _ _ _ _ _)).trans (((w2 h3).read (bal_alw _ _ _ _ _)).trans ?_)
      split
      · rename_i e; rw [e.1, e.2.1]; exact (w1 e.2.2 (k e.2.2)).same
      · rename_i e
        by_cases l : L
        · exact (w1 l (k l)).read (alw_alw _ fun h => e ⟨h.1, h.2, l⟩)
        · unfold s₁; rw [if_neg l]
    · refine ((w3 h4).frame _ (decimals_div (balRef_labels _ _) (by decide))).trans
        (((w2 h3).frame _ (decimals_div (balRef_labels _ _) (by decide))).trans ?_)
      by_cases l : L
      · exact (w1 l (k l)).frame _ (decimals_div (alwRef_labels _ _ _) (by decide))
      · unfold s₁; rw [if_neg l]

/-- `transferFrom(src, dst, wad)`'s call, entered in `σ`. -/
abbrev tfRun (σ : State WETH9 []) (src dst wad : Word) :=
  leaves (call_part% 1 transferFromCall) (call_part% 2 transferFromCall) (frame σ src dst wad)

section Cases
variable (σ : State WETH9 []) (src dst wad : Word)

/-- **`transferFrom`, exactly**: it returns `true` where the caller may spend and the balances
allow it, leaving `Moved`; it reverts elsewhere. -/
theorem transferFrom_exact : Exact (tfRun σ src dst wad)
    (Covers σ.storage σ.tx.msgSender src wad ∧ CanMove σ.storage src dst wad)
    (done (frame σ src dst wad)) (Moved σ.storage · σ.tx.msgSender src dst wad) :=
  (ends_leaves (ret := call_part% 1 transferFromCall) (transferFrom_run σ src dst wad).1).exact (transferFrom_run σ src dst wad).2

/-- The caller is the source: no allowance is read or written. -/
theorem transferFrom_own (h : src = σ.tx.msgSender) : Exact (tfRun σ src dst wad)
    (CanMove σ.storage src dst wad) (done (frame σ src dst wad)) fun t =>
      Moved σ.storage t σ.tx.msgSender src dst wad ∧ ∀ o p, alw t o p = alw σ.storage o p :=
  (transferFrom_exact σ src dst wad).imp ⟨And.right, fun k => ⟨.inl h, k⟩⟩ fun _ t m =>
    ⟨m, fun o p => by rw [m.allowances, if_neg fun k => k.2.2.1 h]⟩

/-- An unlimited allowance: it is not a condition, and is kept. -/
theorem transferFrom_unlimited (h : alw σ.storage src σ.tx.msgSender = maxU) :
    Exact (tfRun σ src dst wad)
    (CanMove σ.storage src dst wad) (done (frame σ src dst wad)) fun t =>
      Moved σ.storage t σ.tx.msgSender src dst wad ∧ ∀ o p, alw t o p = alw σ.storage o p :=
  (transferFrom_exact σ src dst wad).imp ⟨And.right, fun k => ⟨.inr (.inl h), k⟩⟩ fun _ t m =>
    ⟨m, fun o p => by rw [m.allowances, if_neg fun k => k.2.2.2 h]⟩

/-- A limited allowance of another account: it must cover `wad` and pays for it, alone. -/
theorem transferFrom_limited (h : src ≠ σ.tx.msgSender)
    (hl : alw σ.storage src σ.tx.msgSender ≠ maxU) : Exact (tfRun σ src dst wad)
    (wad.val ≤ alw σ.storage src σ.tx.msgSender ∧ CanMove σ.storage src dst wad)
    (done (frame σ src dst wad)) fun t => Moved σ.storage t σ.tx.msgSender src dst wad ∧
      alw t src σ.tx.msgSender = alw σ.storage src σ.tx.msgSender - wad.val ∧
      ∀ o p, ¬ (o = src ∧ p = σ.tx.msgSender) → alw t o p = alw σ.storage o p :=
  (transferFrom_exact σ src dst wad).imp
    ⟨fun k => ⟨(k.1.resolve_left h).resolve_left hl, k.2⟩, fun k => ⟨.inr (.inr k.1), k.2⟩⟩
    fun _ t m => ⟨m, by rw [m.allowances, if_pos ⟨rfl, rfl, h, hl⟩],
      fun o p k => by rw [m.allowances, if_neg fun e => k ⟨e.1, e.2.1⟩]⟩

/-- The source is the destination: the credit always fits, and no balance changes. -/
theorem transferFrom_self (h : src = dst) : Exact (tfRun σ src dst wad)
    (Covers σ.storage σ.tx.msgSender src wad ∧ wad.val ≤ bal σ.storage src)
    (done (frame σ src dst wad)) fun t => Moved σ.storage t σ.tx.msgSender src dst wad ∧
      ∀ a, bal t a = bal σ.storage a :=
  (transferFrom_exact σ src dst wad).imp
    ⟨fun k => ⟨k.1, k.2.1⟩, fun k => ⟨k.1, k.2, .inl h⟩⟩
    fun _ t m => ⟨m, fun a => by rw [m.balances, if_pos h]⟩

/-- **Control**: whatever a transfer by another account leaves, an unlimited allowance it was
given is still unlimited. -/
theorem unlimited_kept (_ : src ≠ σ.tx.msgSender)
    (hl : alw σ.storage src σ.tx.msgSender = maxU) {τ}
    (hr : tfRun σ src dst wad = .ok τ) : alw τ.storage src σ.tx.msgSender = maxU := by
  have h := transferFrom_unlimited σ src dst wad hl
  obtain ⟨t, e, _, k⟩ := h.1 (h.returns_iff.1 ⟨τ, hr⟩)
  cases e.symm.trans hr
  exact (k _ _).trans hl
end Cases

/-- `1` holds `5` and lets `2` spend `n`; `2` calls. -/
def spender (n : Word) : State WETH9 [] :=
  { State.ofStorage (C := WETH9) (.cons (.prim (uintOfNat 18))
      (.cons (.map (.cons (uintOfNat 1) (.prim (uintOfNat 5)) .nil) (.prim (uintOfNat 0)))
      (.cons (.map (.cons (uintOfNat 1) (.map (.cons (uintOfNat 2) (.prim n) .nil)
        (.prim (uintOfNat 0))) .nil) (.map .nil (.prim (uintOfNat 0)))) .nil))) with
    tx := { msgSender := uintOfNat 2, selfAddress := uintOfNat 9 } }

/-- What `transferFrom(1, 3, 4); uint n = allowance[1][2];` reads. -/
def allowanceLeft (n : Word) : Option Int :=
  (Prog.run (spender n) (sol{ bool ok = transferFrom(1, 3, 4); uint a = allowance[1][2]; })).toOption.map
    fun o => o.st.env.1.1

/-- The control is not vacuous: an unlimited allowance returns unreduced, `7` is reduced to
`3`, and `3` does not cover the `4` moved. -/
example : allowanceLeft maxW = some maxU ∧ allowanceLeft (uintOfNat 7) = some 3 ∧
    allowanceLeft (uintOfNat 3) = none := by decide +kernel

/-! ## `transfer` -/

def transferCall : Fml WETH9 [] := dl!{ [ bool ok = transfer(dst, wad); ] true }

/-- `transfer`'s frame: `dst`, `wad` over `σ`. -/
abbrev frame2 (σ : State WETH9 []) (dst wad : Word) : State WETH9 [.val .uint, .val .uint] :=
  (σ.push (t := .val .uint) dst).push (t := .val .uint) wad

/-- `transfer(dst, wad)`'s call, entered in `σ`. -/
abbrev trRun (σ : State WETH9 []) (dst wad : Word) :=
  leaves (call_part% 1 transferCall) (call_part% 2 transferCall) (frame2 σ dst wad)

/-- **`transfer`, exactly**, from `transferFrom`'s run at `src = msg.sender`: no allowance is a
condition, and none changes. -/
theorem transfer_exact (σ : State WETH9 []) (dst wad : Word) : Exact (trRun σ dst wad)
    (CanMove σ.storage σ.tx.msgSender dst wad) (done (frame2 σ dst wad)) fun t =>
      Moved σ.storage t σ.tx.msgSender σ.tx.msgSender dst wad ∧
        ∀ o p, alw t o p = alw σ.storage o p := by
  have key := transferFrom_run σ σ.tx.msgSender dst wad
  have run : Ends (res (call_part% 2 transferCall) ((frame2 σ dst wad).push (t := .val .bool) false)) _
      ((done (frame2 σ dst wad) (moved σ.storage σ.tx.msgSender σ.tx.msgSender dst wad)).push (t := .val .uint) σ.tx.msgSender) :=
    .cons (.ok (τ := ((frame2 σ dst wad).push (t := .val .bool) false).push (t := .val .uint) σ.tx.msgSender) rfl)
      fun _ => .cons (ends_call (ps := P3) (a := (wad, dst, σ.tx.msgSender, ())) rfl key.1 fun _ => rfl) fun _ => .ok rfl
  exact ((ends_leaves (ret := call_part% 1 transferCall) run).iff ⟨fun h => h.2.1.2, fun h => ⟨trivial, ⟨.inl rfl, h⟩, trivial⟩⟩).exact
    fun h => ⟨key.2 ⟨.inl rfl, h⟩, fun o p => by
      rw [(key.2 ⟨.inl rfl, h⟩).allowances, if_neg fun k => k.2.2.1 rfl]⟩

/-- A transfer to the caller itself returns where the caller holds `wad`; no balance changes. -/
theorem transfer_self (σ : State WETH9 []) (wad : Word) : Exact (trRun σ σ.tx.msgSender wad)
    (wad.val ≤ bal σ.storage σ.tx.msgSender) (done (frame2 σ σ.tx.msgSender wad)) fun t =>
      ∀ a, bal t a = bal σ.storage a :=
  (transfer_exact σ σ.tx.msgSender wad).imp ⟨And.left, fun k => ⟨k, .inl rfl⟩⟩
    fun _ t m a => by rw [m.1.balances, if_pos rfl]

/-! ## `withdraw` -/

/-- `require(balanceOf[msg.sender] >= wad); balanceOf[msg.sender] -= wad;
msg.sender.transfer(wad);`. -/
def withdrawBody (C : Contract) (hb : C.rootType "balanceOf" = some MapTy) : Prog C [.val .uint] [.val .uint] :=
  .cons (.require (.binop (p := .uint) .ge rfl rfl
      (.read (.index .map (.loc (.root "balanceOf" hb)) (.simple (.env .msgSender rfl)))) (.simple (.local .here))))
    (.cons (.opAssign .sub rfl rfl (.index .map (.loc (.root "balanceOf" hb)) (.env .msgSender rfl))
        (.simple (.local .here)))
      (.cons (.transfer (.simple (.env .msgSender rfl)) (.simple (.local .here))) .nil))

/-- The port without its function `transfer`, whose name shadows `address.transfer`. -/
def Port : Contract := { WETH9 with funs := WETH9.funs.filter (·.1 != "transfer") }
def withdrawCall : Fml Port [] := dl[Port]{ [ withdraw(wad); ] true }
/-- `Port` keeps the port's `withdraw`, and the front end reads it as `withdrawBody`. -/
theorem withdraw_kept : Semantics.lookupBy "withdraw" Port.funs =
    Semantics.lookupBy "withdraw" WETH9.funs := rfl
theorem withdraw_body : (call_part% 2 withdrawCall) = withdrawBody Port rfl := rfl

/-- The payment is funded, and `to` does not refuse it (`State.canPay`). -/
def Funded (σ : State C Γ) (to amt : Word) : Prop :=
  amt.val ≤ σ.selfBalance.val ∧
    ∀ r, Semantics.lookupBy (sendKey to amt) σ.tx.ext = some r → ∃ xs, r = .ok xs

theorem canPay_iff (σ : State C Γ) (to amt : Word) : σ.canPay to amt = true ↔ Funded σ to amt := by
  unfold State.canPay Funded
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => ?_
  split
  · rename_i h; exact ⟨fun _ r h' => (nomatch h.symm.trans h'), fun _ => rfl⟩
  · rename_i xs h; exact ⟨fun _ r h' => ⟨xs, (Option.some.inj (h.symm.trans h')).symm⟩, fun _ => rfl⟩
  · rename_i r hn h
    exact ⟨fun h => (nomatch h), fun k => by obtain ⟨xs, e⟩ := k _ h; exact absurd e (hn xs)⟩

/-- **`withdraw`, exactly**: it returns where the caller holds `wad` and the contract can pay it,
leaving the caller's balance less `wad`, every reference beside it as it was, and the payment
booked (`State.pay`); it reverts elsewhere. -/
theorem withdraw_exact (σ : State C []) (wad : Word) :
    Exact (leaves (.none : CallRet Γ [] Γ) (withdrawBody C hb) (σ.push (t := .val .uint) wad))
      (wad.val ≤ readWord σ.storage (balRef hb σ.tx.msgSender) ∧ Funded σ σ.tx.msgSender wad)
      (fun t => ((σ.push (t := .val .uint) wad).withStorage t).pay σ.tx.msgSender wad.val)
      (Wrote σ.storage · (balRef hb σ.tx.msgSender)
        (readWord σ.storage (balRef hb σ.tx.msgSender) - wad.val)) := by
  let σ0 := σ.push (t := .val .uint) wad
  have hw := word_fits wad
  have hr := read_fits σ.storage (balRef hb σ.tx.msgSender)
  have g := ge_eval (read_eval (bal_resolve hb σ0 (.simple (.env .msgSender rfl)) σ.tx.msgSender rfl) rfl)
    (show (Val.simple (.local .here)).evalT σ0 = .ok wad from rfl)
  rw [rd_val] at g
  have pay (t : Storage C) : Ends (sres (.transfer (.simple (.env .msgSender rfl)) (.simple (.local .here)))
      (σ0.withStorage t)) (Funded σ σ.tx.msgSender wad) ((σ0.withStorage t).pay σ.tx.msgSender wad.val) := by
    show Ends (Except.map _ (if σ.canPay σ.tx.msgSender wad then 
      .ok (⟨(σ0.withStorage t).pay σ.tx.msgSender wad.val, List.prefix_refl _⟩ : Out C σ0.H [.val .uint])
      else .error .revert)) _ _
    exact ⟨fun h => by rw [if_pos ((canPay_iff σ _ wad).2 h)]; rfl,
      fun h => by rw [if_neg fun h' => h ((canPay_iff σ _ wad).1 h')]; rfl⟩
  have run : Ends (res (withdrawBody C hb) σ0) _ _ := .cons (ends_require g) fun _ =>
    .cons (ends_op (n := readWord σ.storage (balRef hb σ.tx.msgSender) - wad.val) (bal_resolve hb σ0 _ _ rfl) rfl rfl) fun _ => .cons (pay _) fun _ => .ok rfl
  have fit := fun h : wad.val ≤ readWord σ.storage (balRef hb σ.tx.msgSender) =>
    show Fits (readWord σ.storage (balRef hb σ.tx.msgSender) - wad.val) from ⟨by omega, by omega⟩
  exact Ends.exact (Ends.iff (ends_leaves (ret := (.none : CallRet Γ [] Γ)) run)
    ⟨fun h => ⟨h.1, h.2.2.1⟩, fun h => ⟨h.1, fit h.1, h.2, trivial⟩⟩) fun h => wrote _ rfl (fit h.1)

/-- The frame in the port's names: other balances, all allowances and `decimals` are kept. -/
theorem withdraw_frame {s t : Storage WETH9} {c : Word} {n : Int} (h : Wrote s t (balRef rfl c) n) :
    bal t c = n ∧ (∀ a, a ≠ c → bal t a = bal s a) ∧ (∀ o p, alw t o p = alw s o p) ∧
      t.find (.ofRoot "decimals" rfl) = s.find (.ofRoot "decimals" (T := .prim .uint) rfl) :=
  ⟨h.same, fun _ e => h.read (bal_bal _ (Ne.symm e)), fun _ _ => h.read (bal_alw _ _ _ _ _),
    h.frame _ (decimals_div (balRef_labels _ _) (by decide))⟩

/-- Paid to another account: the funds and that account's ledger entry fall by `wad`. -/
theorem pay_other {σ : State C Γ} {to amt : Word} (h : to ≠ σ.tx.selfAddress) (hf : Funded σ to amt) :
    (σ.pay to amt.val).selfBalance.val = σ.selfBalance.val - amt.val ∧
      ∀ a, (Semantics.lookupBy a (σ.pay to amt.val).net).getD 0 =
        (Semantics.lookupBy a σ.net).getD 0 - if a = to then amt.val else 0 := by
  have h' : ¬ to.val = σ.tx.selfAddress.val := fun e => h (Subtype.ext e)
  have hw := word_fits amt
  have hs := word_fits σ.selfBalance
  have hf := hf.1
  unfold State.pay
  simp only [if_neg h']
  refine ⟨?_, fun a => ?_⟩
  · unfold Fits maxU at hs hw
    rw [uintOfNat_val (by omega)]; omega
  · rw [Decide.lookupBy_setBy_getD]
    split
    · rename_i e; rw [e]
    · omega

/-- Paid to the contract itself: neither the funds nor the ledger change. -/
theorem pay_self {σ : State C Γ} {amt : Word} :
    (σ.pay σ.tx.selfAddress amt.val).selfBalance = σ.selfBalance ∧
      (σ.pay σ.tx.selfAddress amt.val).net = σ.net := by
  unfold State.pay; simp only [if_true, and_self]

/-! ## The targets recorded as unknown -/

theorem alw_eval {τ : State C Γ} {s : Tm C Γ .st} {a b : Tm C Γ (.val .uint)} {st : Storage C} {x y : Word}
    (hs : s.eval τ = some st) (h1 : a.eval τ = some x) (h2 : b.eval τ = some y) :
    (Tm.app2 .find s (.app2 (.at .map) (.app2 (.at .map) (.app0 (.root "allowance" ha)) a) b)).eval τ =
      (st.find (alwRef ha x y)).bind fun v => some v.view := by
  have at2 : τ.storage.atT .map ((SRef.ofRoot "allowance" ha).index .map x) y = some (alwRef ha x y) := by
    unfold Storage.atT
    rw [CloseS.index_append, CloseS.checkIndex_map_total _ _ _ _ rfl]; rfl
  show ((s.eval τ).bind fun st => (((a.eval τ).bind fun x => τ.storage.atT .map (SRef.ofRoot "allowance" ha) x).bind
    fun r => (b.eval τ).bind fun y => τ.storage.atT .map r y).bind fun r =>
      (st.find r).bind fun v => some v.view) = _
  rw [hs, h1, h2]
  show ((τ.storage.atT .map ((SRef.ofRoot "allowance" ha).index .map x) y).bind fun r =>
      (st.find r).bind fun v => some v.view) = _
  rw [at2]; rfl

/-- **`transferFrom`'s obligation is valid**: solkey's four clauses, as the port states them. -/
theorem transferFrom_valid : ⊨ᶠ transferFrom_obligation := by
  intro σ src dst wad _
  refine Upd.afterT_introX (fun h => nomatch h) fun g σ' hl => ?_
  obtain rfl : σ' = (frame σ src dst wad).push (t := .old) σ.storage := hl.eq
    (g' := State.globG _) ⟨rfl, rfl, fun i => by
      cases i with
      | here => rfl
      | there j => rfl⟩
  let c := σ.tx.msgSender
  let t := moved σ.storage c src dst wad
  have key := transferFrom_run σ src dst wad
  let τ := (((frame σ src dst wad).push (t := .old) σ.storage).withStorage t)
  refine box_of_ends (c := True ∧ _ ∧ True ∧ True) (τ := (τ.push (t := .val .bool) true).push (t := .val .bool) true)
    (.cons (.ok (τ := ((frame σ src dst wad).push (t := .old) σ.storage).push (t := .val .bool) false) rfl)
      fun _ => .cons (τ := (τ.push (t := .val .bool) false).push (t := .val .bool) true) ?_
        fun _ => .cons (.ok rfl) fun _ => .ok rfl) fun hk => ?_
  · exact ends_call (ps := P3) (a := (wad, dst, src, ())) rfl key.1 fun _ => rfl
  have m := key.2 hk.2.1
  have hms := m.balances src
  have hmd := m.balances dst
  have hma := m.allowances src c
  have fb (s : Storage WETH9) (r : SRef WETH9 (.prim .uint)) (h : r.path.total = true) {β : Type}
      (g : SVal (.prim .uint) → Option β) : (s.find r).bind g = g (.prim (rd s r)) := by
    rw [find_rd s r h]; rfl
  refine ⟨rfl, fun hne => ⟨?_, ?_⟩, fun he => ?_, fun hl => ?_⟩
  · have hne : src ≠ dst := fun e => hne (congrArg some e)
    rw [if_neg hne, if_pos rfl] at hms
    refine (holds_eq_of_eval (x := rd t (balRef rfl src)) (fb _ _ rfl _)
      ((congrArg (Option.bind · _) (fb σ.storage (balRef rfl src) rfl _)).trans (Decide.uint_ofInt?_of_val ?_))).2 rfl
    rw [rd_val]; exact hms.trans (congrArg (· - wad.val) (rd_val _ _).symm)
  · have hne : src ≠ dst := fun e => hne (congrArg some e)
    rw [if_neg hne, if_neg (Ne.symm hne), if_pos rfl] at hmd
    refine (holds_eq_of_eval (x := rd t (balRef rfl dst)) (fb _ _ rfl _)
      ((congrArg (Option.bind · _) (fb σ.storage (balRef rfl dst) rfl _)).trans (Decide.uint_ofInt?_of_val ?_))).2 rfl
    rw [rd_val]; exact hmd.trans (congrArg (· + wad.val) (rd_val _ _).symm)
  · rw [if_pos (Option.some.inj he)] at hms
    exact (holds_eq_of_eval (x := rd t (balRef rfl src)) (y := rd σ.storage (balRef rfl src))
      (fb _ _ rfl _) (fb _ _ rfl _)).2 (Subtype.ext ((rd_val _ _).trans (hms.trans (rd_val _ _).symm)))
  · have h1 : src ≠ c := fun e => hl.1 (congrArg some e)
    have ey := (alw_eval (C := WETH9) (τ := (τ.push (t := .val .bool) true).push (t := .val .bool) true)
      (s := .pvS (.there (.there .here))) (a := .pvV (.there (.there (.there (.there (.there .here))))))
      (b := .app0 (.env .msgSender)) (x := src) (y := c) (ha := rfl) rfl rfl rfl).trans (fb _ _ rfl _)
    have h2 : alw σ.storage src c ≠ maxU := fun e => hl.2 ((holds_eq_of_eval (y := maxW) ey rfl).2
      (Subtype.ext ((rd_val _ _).trans e)))
    rw [if_pos ⟨rfl, rfl, h1, h2⟩] at hma
    refine (holds_eq_of_eval (x := rd t (alwRef rfl src c)) ((alw_eval _ rfl rfl rfl).trans (fb _ _ rfl _))
      ((congrArg (Option.bind · _) ey).trans (Decide.uint_ofInt?_of_val ?_))).2 rfl
    rw [rd_val]; exact hma.trans (congrArg (· - wad.val) (rd_val _ _).symm)

/-- The contract `2` holds one wrapped wei and its backing, and withdraws it from itself. -/
def selfWithdraw : State Port [] :=
  { State.ofStorage (C := Port) (.cons (.prim (uintOfNat 18))
      (.cons (.map (.cons (uintOfNat 2) (.prim (uintOfNat 1)) .nil) (.prim (uintOfNat 0)))
      (.cons (.map .nil (.map .nil (.prim (uintOfNat 0)))) .nil))) with
    selfBalance := uintOfNat 1, tx := { msgSender := uintOfNat 2, selfAddress := uintOfNat 2 } }

/-- **`withdraw`'s obligation is not valid**: `ensures net(msg.sender) == \old(net(msg.sender)) - wad`
fails where `msg.sender` is the contract (`pay_self`). -/
theorem withdraw_refuted : ¬ (⊨ᶠ spec[Port]{ withdraw }) := by
  refine Fml.not_valid_of_peel [(Var.ofName "wad", .uint (uintOfNat 1))] selfWithdraw
    (Fml.not_holds_imp_of_eval3 (Tools.poolDom []) ?_ (by decide +kernel))
  repeat
    first
    | sol_decl_facts
    | exact Fml.eval3_tt (dom := Tools.poolDom []) (by decide +kernel)
    | apply Fml.holds_and_intro

/-! ## Axioms -/

/-- info: 'Solidity.Examples.TotalSpecs.WETH9.approve_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms approve_total
/-- info: 'Solidity.Examples.TotalSpecs.WETH9.transferFrom_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transferFrom_exact
/-- info: 'Solidity.Examples.TotalSpecs.WETH9.transferFrom_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transferFrom_own
/-- info: 'Solidity.Examples.TotalSpecs.WETH9.transferFrom_unlimited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transferFrom_unlimited
/-- info: 'Solidity.Examples.TotalSpecs.WETH9.transferFrom_limited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transferFrom_limited
/-- info: 'Solidity.Examples.TotalSpecs.WETH9.transferFrom_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transferFrom_self
/-- info: 'Solidity.Examples.TotalSpecs.WETH9.unlimited_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unlimited_kept
/-- info: 'Solidity.Examples.TotalSpecs.WETH9.transfer_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transfer_exact
/-- info: 'Solidity.Examples.TotalSpecs.WETH9.transfer_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transfer_self
/-- info: 'Solidity.Examples.TotalSpecs.WETH9.withdraw_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms withdraw_exact
/-- info: 'Solidity.Examples.TotalSpecs.WETH9.withdraw_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms withdraw_frame
/-- info: 'Solidity.Examples.TotalSpecs.WETH9.pay_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pay_other
/-- info: 'Solidity.Examples.TotalSpecs.WETH9.transferFrom_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transferFrom_valid
/-- info: 'Solidity.Examples.TotalSpecs.WETH9.withdraw_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms withdraw_refuted

end Solidity.Examples.TotalSpecs.WETH9
