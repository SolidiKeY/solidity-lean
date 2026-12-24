import Solidity.Examples.TotalSpecs.Support
import Solidity.Examples.Benchmark.SolkeyMisc.WETH9
import Solidity.Calculus.Sum.Update
import Solidity.Tools.Counterexample

/-!
# WETH9: `approve`, `transferFrom`, `transfer` and `withdraw`, totally

What each call of the port `Benchmark/SolkeyMisc/WETH9.lean` returns on, and what it leaves.
`approve` has a `TotalSpec` (`approve_total`). The other bodies branch, call or pay, so they are
not `Prog.revOnly` and are specified at run level (`Exact`): the call returns exactly where a
condition holds, in the state given, and reverts elsewhere.

* `transferFrom_exact`, its cases `transferFrom_own` (the caller is the source),
  `transferFrom_unlimited`, `transferFrom_limited`, `transferFrom_self` (the source is the
  destination), and the control `unlimited_kept`;
* `transfer_exact`, from `transferFrom`'s run (`transferFrom_run`);
* `withdraw_exact`, with the model's funding test `Funded`; `withdraw_port` in the port's names;
  `pay_other` and `pay_self` for the ether it books.

The port's own `transfer(dst, wad)` shadows `address.transfer` in the front end, which refuses the
port's `withdraw`. `withdraw_exact` is about the typed body `withdrawBody C` of any contract with
that `balanceOf`; the front end reads `withdraw` as that body in `Port`, the port without its
function `transfer` (`withdraw_body`).

The two targets the port records as unknown: `transferFrom`'s is valid (`transferFrom_valid`);
`withdraw`'s, stated in `Port`, is not (`withdraw_refuted`): a contract that withdraws from itself
books no net debit.
-/

namespace Solidity.Examples.TotalSpecs.WETH9

open MappingSum Support Solidity.Examples.Benchmark.SolkeyMisc.WETH9
open scoped Scoped
attribute [local semireducible] Path.append Path.index
local instance : InContract := ⟨WETH9⟩

/-- A `uint` or a `bool` local on top of a frame; the locals of a frame from the top; the caller. -/
local infixl:65 " ▹ " => State.push (t := LTy.val PrimTy.uint)
local infixl:65 " ▹ᵇ " => State.push (t := LTy.val PrimTy.bool)
local notation "x₀" => Simple.local Idx.here
local notation "x₁" => Simple.local (Idx.there Idx.here)
local notation "x₂" => Simple.local (Idx.there (Idx.there Idx.here))
local notation "x₃" => Simple.local (Idx.there (Idx.there (Idx.there Idx.here)))
local notation "me" => Simple.env EnvKey.msgSender rfl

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
/-- The state `P` leaves from `σ`; `sres`, the state a statement leaves. -/
def res (P : Prog C Γ Δ) (σ : State C Γ) : TRes (State C Δ) := (Prog.run σ P).map Out.st
def sres (s : Stmt C Γ Δ) (σ : State C Γ) : TRes (State C Δ) := (Stmt.run σ s).map Out.st

section Ends
variable {α β : Type} {r : TRes α} {c d p : Prop} {t : α}
theorem Ends.iff (h : Ends r c t) (e : c ↔ d) : Ends r d t :=
  ⟨fun k => h.1 (e.2 k), fun k => h.2 fun x => k (e.1 x)⟩
theorem Ends.ok (h : r = .ok t) : Ends r True t := ⟨fun _ => h, fun k => absurd trivial k⟩
theorem Ends.map (h : Ends r c t) (g : α → β) : Ends (r.map g) c (g t) :=
  ⟨fun k => by rw [h.1 k]; rfl, fun k => by rw [h.2 k]; rfl⟩

variable {b : Val C Γ .bool} {σ ρ : State C Γ} {τ : State C Δ} {υ : State C Ξ}
theorem Ends.cons {s : Stmt C Γ Δ} {P : Prog C Δ Ξ} (h : Ends (sres s σ) c τ)
    (hP : c → Ends (res P τ) d υ) : Ends (res (.cons s P) σ) (c ∧ d) υ := by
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
theorem ends_require [Decidable p] (h : b.evalT σ = .ok (decide p)) :
    Ends (sres (.require b) σ) p σ := by
  show Ends ((TRun.require b σ).map _) _ _
  unfold TRun.require; rw [h]
  exact ⟨fun k => by rw [decide_eq_true k]; rfl, fun k => by rw [decide_eq_false k]; rfl⟩
theorem ends_if {P : Prog C Γ Δ} [Decidable p] (h : b.evalT σ = .ok (decide p))
    (hP : p → Ends (res P σ) d τ) (h1 : p → τ.drop P.ext = ρ) (h2 : ¬ p → σ = ρ) :
    Ends (sres (.ite b P .nil) σ) (p → d) ρ := by
  show Ends ((TRun.ite b P.ext P.runR _ _ σ).map _) _ _
  unfold TRun.ite; rw [h]
  by_cases k : p
  · have e := ((hP k).map (·.drop P.ext)).iff (d := p → d) ⟨fun x _ => x, fun x => x k⟩
    rw [h1 k] at e; unfold res Prog.run at e
    simp only [ok_bind, decide_eq_true k, boolT, if_true]
    cases hr : P.runR σ <;> (rw [hr] at e; exact e)
  · rw [decide_eq_false k, ← h2 k]
    exact ⟨fun _ => rfl, fun x => absurd (fun y => absurd y k) x⟩
theorem ends_call {ps rs Γf : Ctx} {f : Name} {args : Args C Γ ps} {ret : CallRet Γ rs Δ}
    {body : Prog C (rs ++ ps) Γf} {a : TEnv C σ.H ps} {τf} (ha : args.evalT σ = .ok a)
    (hr : Ends (res body (ret.enterT (σ.withEnv a)).st) c τf)
    (hτ : ∀ e, τf.withEnv (ret.leaveT (TEnv.wk ((ret.enterT (σ.withEnv a)).ext.trans e) Γ σ.env)
      (TEnv.take rs (TEnv.drop body.ext τf.env))) = τ) : Ends (sres (.call f args ret body) σ) c τ := by
  show Ends ((TRun.call args ret body.ext body.runR σ).map _) _ _
  unfold TRun.call; rw [ha, ok_bind]
  unfold res Prog.run at hr; dsimp only
  cases h : body.runR (ret.enterT (σ.withEnv a)).st with
  | error e => rw [h] at hr; exact ⟨fun k => (nomatch hr.1 k), fun k => by cases hr.2 k; rfl⟩
  | ok o =>
    rw [h] at hr; refine ⟨fun k => ?_, fun k => (nomatch hr.2 k)⟩
    cases hr.1 k; exact congrArg _ (hτ o.ext)
theorem box_of_ends {P : Prog C Γ Δ} {φ : Fml C Δ} (h : Ends (res P σ) c τ) (hφ : c → holds τ φ) :
    holds σ (.modal .box P .nil φ) := by
  show Modality.afterRunTR _ _ (Prog.runFrames σ P .nil)
  unfold Prog.runFrames; unfold res at h
  by_cases k : c <;> cases hr : Prog.run σ P <;> rw [hr] at h
  · exact nomatch h.1 k
  · cases h.1 k; exact ⟨hφ k, nofun⟩
  · cases h.2 k; exact ⟨trivial, nofun⟩
  · exact nomatch h.2 k
end Ends

/-! ## Words in storage -/

/-- `type(uint256).max`. -/
abbrev maxU : Int := 115792089237316195423570985008687907853269984665640564039457584007913129639935
/-- `maxU` as a word: the unlimited allowance. -/
abbrev maxW : Word := PrimTy.ofLit .uint maxU rfl
/-- `n` is a `uint256`. -/
abbrev Fits (n : Int) : Prop := 0 ≤ n ∧ n ≤ maxU
/-- A reference to a stored `uint`. -/
abbrev Cell (C : Contract) := SRef C (.prim .uint)

theorem fits_iff {n : Int} : Fits n ↔ 0 ≤ n ∧ n < Semantics.uintBound := by
  unfold Fits maxU Semantics.uintBound; omega
theorem word_fits (w : Word) : Fits w.val := fits_iff.2 (word_bounds w)
theorem read_fits (s : Storage C) (r) : Fits (readWord s r) := fits_iff.2 (bounds s r)

/-- The word `r` holds in `s`. -/
def rd (s : Storage C) (r : Cell C) : Word := CloseS.uintOf (readWord s r)
/-- `s` with `n` written at `r`. -/
def wr (s : Storage C) (r : Cell C) (n : Int) : Storage C := (s.save r (.prim (CloseS.uintOf n))).getD s
/-- `t` is `s` with the word at `r` set to `n`, every reference apart from `r` kept. -/
structure Wrote (s t : Storage C) (r : Cell C) (n : Int) : Prop where
  same : readWord t r = n
  frame : ∀ {T : Ty} (q : SRef C T), Theory.diverges r.labels q.labels = true → t.find q = s.find q

section Words
variable {s t : Storage C} {r q : Cell C} {n : Int} {σ : State C Γ}
theorem rd_val : (rd s r).val = readWord s r := CloseS.uintOf_val (bounds s r)
theorem find_rd (h : r.path.total = true) : s.find r = some (.prim (rd s r)) := by
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (Storage.find_ne_none_total s r h)
  cases a with
  | prim v => rw [ha, show rd s r = v from Subtype.ext (rd_val.trans (by unfold readWord; rw [ha]))]
theorem wr_save (h : r.path.total = true) : s.save r (.prim (CloseS.uintOf n)) = some (wr s r n) := by
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 (Storage.save_ne_none_total s r h (.prim (CloseS.uintOf n)))
  unfold wr; rw [ht]; rfl
theorem wrote (h : r.path.total = true) (hn : Fits n) : Wrote s (wr s r n) r n :=
  ⟨(read_save (wr_save h)).trans (CloseS.uintOf_val (fits_iff.1 hn)),
    fun _ hq => Storage.find_save_frame hq (wr_save h)⟩
theorem Wrote.read (h : Wrote s t r n) (hd : Theory.diverges r.labels q.labels = true) :
    readWord t q = readWord s q := by unfold readWord; rw [h.frame q hd]

theorem ends_op {op : BinOp} {R : RefTy} {it : IndexTy R .uint (.prim .uint)} {b : SPath C Γ (.ref R)}
    {i e : Simple C Γ .uint} {ho : op.hasCompoundAssign = true} {hp : PrimTy.uint.isNumeric = true}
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
  rw [find_rd h]; simp only [TRes.ofOpt, ok_bind, hc]
  exact ⟨fun k => by rw [if_pos (fits_iff.1 k)]; simp only [ok_bind, wr_save h]; rfl,
    fun k => by rw [if_neg fun x => k (fits_iff.2 x)]; rfl⟩

/-! ## Values -/

theorem read_eval {l : Loc C Γ (.prim .uint)} (hl : l.resolveT σ = .ok r) (h : r.path.total = true) :
    (Val.read l).evalT σ = .ok (rd σ.storage r) := by
  unfold Val.evalT; rw [hl]; simp only [ok_bind, find_rd h, TRes.ofOpt]; rfl
variable {a b : Val C Γ .uint} {x y : Word} (hx : a.evalT σ = .ok x) (hy : b.evalT σ = .ok y)
include hx hy
theorem ge_eval : (Val.binop (p := .uint) .ge rfl rfl a b).evalT σ = .ok (decide (y.val ≤ x.val)) := by
  unfold Val.evalT; rw [hx, hy]; rfl
theorem ne_eval : (Val.binop (p := .uint) .neB rfl rfl a b).evalT σ = .ok (decide (x ≠ y)) := by
  unfold Val.evalT; rw [hx, hy]
  show Except.ok (!decide (x.val = y.val)) = _
  rw [show decide (x.val = y.val) = decide (x = y) from decide_eq_decide.2 Subtype.ext_iff.symm, decide_not]
omit hx hy
theorem and_eval {a b : Val C Γ .bool} {x y : Bool} (hx : a.evalT σ = .ok x) (hy : b.evalT σ = .ok y) :
    (Val.binop (p := .bool) .and rfl rfl a b).evalT σ = .ok (x && y) := by
  unfold Val.evalT; rw [hx, hy]; cases x <;> rfl
end Words

/-! ## `balanceOf` and `allowance` -/

section Refs
variable (hb : C.rootType "balanceOf" = some MapTy)
  (ha : C.rootType "allowance" = some (.ref (.mapping .uint MapTy))) {σ : State C Γ} {a b : Word}
/-- `balanceOf[a]`. -/
def balRef (a : Word) : Cell C := (MapSlot.mk "balanceOf" hb).cell a
/-- `allowance[o][p]`. -/
def alwRef (o p : Word) : Cell C := ((SRef.ofRoot "allowance" ha).index .map o).index .map p

theorem balRef_labels (a : Word) : (balRef hb a).labels = [.root "balanceOf", .key ⟨.uint, a⟩] := by
  rw [SRef.labels_eq]; simp only [balRef, MapSlot.cell, Path.labels]
theorem alwRef_labels (o p : Word) :
    (alwRef ha o p).labels = [.root "allowance", .key ⟨.uint, o⟩, .key ⟨.uint, p⟩] := by
  rw [SRef.labels_eq, show (alwRef ha o p).path = .key o (.key p .nil) from rfl]
  simp only [Path.labels]; rfl
theorem bal_resolve {e : Val C Γ .uint} (he : e.evalT σ = .ok a) :
    (Loc.index .map (.loc (.root "balanceOf" hb)) e).resolveT σ = .ok (balRef hb a) := by
  simp only [Loc.resolveT, SPath.resolveT, ok_bind, he]; rfl
theorem alw_at (s : Storage C) :
    s.atT .map ((SRef.ofRoot "allowance" ha).index .map a) b = some (alwRef ha a b) := by
  unfold Storage.atT; rw [CloseS.index_append, CloseS.checkIndex_map_total _ _ _ _ rfl]; rfl
theorem alw_resolve {e f : Val C Γ .uint} (he : e.evalT σ = .ok a) (hf : f.evalT σ = .ok b) :
    (Loc.index .map (.loc (.index .map (.loc (.root "allowance" ha)) e)) f).resolveT σ =
      .ok (alwRef ha a b) := by
  simp only [Loc.resolveT, SPath.resolveT, ok_bind, he, hf]
  rw [show TRes.ofOpt (σ.storage.checkIndex (SRef.ofRoot "allowance" ha) .map a) = .ok () from rfl]
  simp only [ok_bind, pure, Except.pure]
  rw [CloseS.index_append, CloseS.checkIndex_map_total _ _ _ _ rfl]; rfl
end Refs

/-- `balanceOf[a]`, `allowance[o][p]` and `decimals` in a storage of the port. -/
abbrev bal (s : Storage WETH9) (a : Word) : Int := readWord s (balRef rfl a)
abbrev alw (s : Storage WETH9) (o p : Word) : Int := readWord s (alwRef rfl o p)
abbrev dec (s : Storage WETH9) := s.find (.ofRoot "decimals" (T := .prim .uint) rfl)

/-- A written balance in the port: the other balances, the allowances and `decimals` are kept. -/
theorem Wrote.atBal {s t : Storage WETH9} {c : Word} {n : Int} (h : Wrote s t (balRef rfl c) n) :
    (∀ a, bal t a = if a = c then n else bal s a) ∧ (∀ o p, alw t o p = alw s o p) ∧ dec t = dec s := by
  refine ⟨fun a => ?_, fun o p => h.read ?_, h.frame _ ?_⟩
  · split
    · rename_i e; subst e; exact h.same
    · rename_i e; refine h.read ?_; simp [balRef_labels, Theory.diverges, Ne.symm e]
  · simp [balRef_labels, alwRef_labels, Theory.diverges]
  · rw [balRef_labels, SRef.labels_eq]; simp [SRef.ofRoot, Theory.diverges]
/-- A written allowance: the other allowances, the balances and `decimals` are kept. -/
theorem Wrote.atAlw {s t : Storage WETH9} {c d : Word} {n : Int} (h : Wrote s t (alwRef rfl c d) n) :
    (∀ o p, alw t o p = if o = c ∧ p = d then n else alw s o p) ∧ (∀ a, bal t a = bal s a) ∧
      dec t = dec s := by
  refine ⟨fun o p => ?_, fun a => h.read ?_, h.frame _ ?_⟩
  · split
    · rename_i e; rw [e.1, e.2]; exact h.same
    · rename_i e; refine h.read ?_; simp only [alwRef_labels, Theory.diverges, if_true]
      split
      · rename_i e1; split
        · rename_i e2; cases e1; cases e2; exact absurd ⟨rfl, rfl⟩ e
        · rfl
      · rfl
  · simp [balRef_labels, alwRef_labels, Theory.diverges]
  · rw [alwRef_labels, SRef.labels_eq]; simp [SRef.ofRoot, Theory.diverges]

/-! ## Exact calls -/

/-- What the call of `body` leaves of its frame, as `FunContract` reads it. -/
abbrev leaves {rs ps Γf : Ctx} (ret : CallRet Γ rs Δ) (body : Prog C (rs ++ ps) Γf)
    (σ : State C ps) : TRes (State C (rs ++ ps)) :=
  (Prog.run (ret.enterT σ).st body).map fun o => o.st.drop body.ext
theorem ends_leaves {rs ps Γf : Ctx} {ret : CallRet Γ rs Δ} {body : Prog C (rs ++ ps) Γf}
    {σ : State C ps} {c : Prop} {τ : State C Γf} (h : Ends (res body (ret.enterT σ).st) c τ) :
    Ends (leaves ret body σ) c (τ.drop body.ext) :=
  (show leaves ret body σ = (res body _).map (·.drop body.ext) by
    unfold leaves res; cases Prog.run (ret.enterT σ).st body <;> rfl) ▸ h.map _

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
theorem Exact.imp (h : Exact r c τ p) (hc : c ↔ d) (hp : ∀ t, p t → q t) : Exact r d τ q :=
  ⟨fun k => let ⟨t, e, m⟩ := h.1 (hc.2 k); ⟨t, e, hp t m⟩, fun k => h.2 fun x => k (hc.1 x)⟩
theorem Ends.exact {t} (h : Ends r c (τ t)) (hp : c → p t) : Exact r c τ p :=
  ⟨fun k => ⟨t, h.1 k, hp k⟩, h.2⟩
end Exact

/-! ## `transferFrom` -/

def transferFromCall : Fml WETH9 [] := dl!{ [ bool ok = transferFrom(src, dst, wad); ] true }

/-- `t` is `s` after `transferFrom(src, dst, wad)` by `caller`, in full. -/
structure Moved (s t : Storage WETH9) (caller src dst wad : Word) : Prop where
  balances : ∀ a, bal t a = if src = dst then bal s a else if a = src then bal s src - wad.val
    else if a = dst then bal s dst + wad.val else bal s a
  allowances : ∀ o p, alw t o p = if o = src ∧ p = caller ∧ src ≠ caller ∧ alw s src caller ≠ maxU
    then alw s src caller - wad.val else alw s o p
  decimals : dec t = dec s
/-- The caller may spend: it is the source, or its allowance is unlimited or covers `wad`. -/
def Covers (s : Storage WETH9) (caller src wad : Word) : Prop :=
  src = caller ∨ alw s src caller = maxU ∨ wad.val ≤ alw s src caller
/-- The source holds `wad`, and the destination's credit fits unless it is the source. -/
def CanMove (s : Storage WETH9) (src dst wad : Word) : Prop :=
  wad.val ≤ bal s src ∧ (src = dst ∨ bal s dst + wad.val ≤ maxU)

/-- `transferFrom`'s parameters, and its frame: `src`, `dst`, `wad` over `σ`. -/
abbrev P3 : Ctx := [.val .uint, .val .uint, .val .uint]
abbrev frame (σ : State WETH9 []) (src dst wad : Word) : State WETH9 P3 := σ ▹ src ▹ dst ▹ wad
/-- What a returning call leaves: the storage `t` and `true`; the ledger, the funds, the
transaction and the memory are `σ`'s. -/
abbrev done {ps : Ctx} (σ : State WETH9 ps) (t : Storage WETH9) : State WETH9 (.val .bool :: ps) :=
  σ.withStorage t ▹ᵇ true
/-- The storage `transferFrom` leaves, write by write. -/
def moved (s : Storage WETH9) (caller src dst wad : Word) : Storage WETH9 :=
  let s₁ := if src ≠ caller ∧ alw s src caller ≠ maxU
    then wr s (alwRef rfl src caller) (alw s src caller - wad.val) else s
  let s₂ := wr s₁ (balRef rfl src) (bal s₁ src - wad.val)
  wr s₂ (balRef rfl dst) (bal s₂ dst + wad.val)

/-- `transferFrom`'s body from its entry, and the storage it leaves. -/
theorem transferFrom_run (σ : State WETH9 []) (src dst wad : Word) :
    Ends (res (call_part% 2 transferFromCall) (frame σ src dst wad ▹ᵇ false))
      (Covers σ.storage σ.tx.msgSender src wad ∧ CanMove σ.storage src dst wad)
      (done (frame σ src dst wad) (moved σ.storage σ.tx.msgSender src dst wad)) ∧
    (Covers σ.storage σ.tx.msgSender src wad ∧ CanMove σ.storage src dst wad →
      Moved σ.storage (moved σ.storage σ.tx.msgSender src dst wad) σ.tx.msgSender src dst wad) := by
  let c := σ.tx.msgSender
  let σ0 := frame σ src dst wad ▹ᵇ false
  have hw := word_fits wad
  have hs : Fits (bal σ.storage src) := read_fits _ _
  have ha : Fits (alw σ.storage src c) := read_fits _ _
  have hd : Fits (bal σ.storage dst) := read_fits _ _
  let L := src ≠ c ∧ alw σ.storage src c ≠ maxU
  let s₁ := if L then wr σ.storage (alwRef rfl src c) (alw σ.storage src c - wad.val) else σ.storage
  let s₂ := wr s₁ (balRef rfl src) (bal s₁ src - wad.val)
  have w1 (k : L → Fits (alw σ.storage src c - wad.val)) :
      (∀ o p, alw s₁ o p = if o = src ∧ p = c ∧ L then alw σ.storage src c - wad.val
        else alw σ.storage o p) ∧ (∀ a, bal s₁ a = bal σ.storage a) ∧ dec s₁ = dec σ.storage := by
    unfold s₁; by_cases l : L
    · rw [if_pos l]; have h := (wrote (s := σ.storage) (r := alwRef rfl src c) rfl (k l)).atAlw
      exact ⟨fun o p => by simp only [h.1, l, and_true], h.2⟩
    · rw [if_neg l]; exact ⟨fun o p => by rw [if_neg fun e => l e.2.2], fun _ => rfl, rfl⟩
  have w2 (k : Fits (bal s₁ src - wad.val)) := (wrote (s := s₁) (r := balRef rfl src) rfl k).atBal
  have w3 (k : Fits (bal s₂ dst + wad.val)) := (wrote (s := s₂) (r := balRef rfl dst) rfl k).atBal
  have cond : (wad.val ≤ bal σ.storage src ∧ (L → wad.val ≤ alw σ.storage src c ∧
      Fits (alw σ.storage src c - wad.val) ∧ True) ∧ Fits (bal s₁ src - wad.val) ∧
      Fits (bal s₂ dst + wad.val) ∧ True ∧ True) ↔
      Covers σ.storage c src wad ∧ CanMove σ.storage src dst wad := by
    constructor
    · rintro ⟨h1, h2, h3, h4, -⟩
      have b1 := (w1 fun l => (h2 l).2.1).2.1
      rw [(w2 h3).1, b1, b1] at h4
      refine ⟨Classical.byContradiction fun h => ?_, h1, Classical.byContradiction fun h => ?_⟩
      · have h := not_or.1 h; have h' := not_or.1 h.2; exact h'.2 (h2 ⟨h.1, h'.1⟩).1
      · have h := not_or.1 h; rw [if_neg (Ne.symm h.1)] at h4; exact h.2 h4.2
    · rintro ⟨h1, h2, h3⟩
      have h1 := fun l : L => (h1.resolve_left l.1).resolve_left l.2
      have k : L → Fits (alw σ.storage src c - wad.val) := fun l => by have := h1 l; omega
      have b1 := (w1 k).2.1
      have f2 : Fits (bal s₁ src - wad.val) := by rw [b1]; omega
      refine ⟨h2, fun l => ⟨h1 l, k l, trivial⟩, f2, ?_, trivial, trivial⟩
      rw [(w2 f2).1, b1, b1]; split
      · omega
      · rename_i e; have := h3.resolve_left (Ne.symm e); omega
  refine ⟨Ends.iff ?_ cond, fun h => ?_⟩
  · have ew : (Val.simple x₁).evalT σ0 = .ok wad := rfl
    have es : (Val.simple x₃).evalT σ0 = .ok src := rfl
    have em : (Val.simple me).evalT σ0 = .ok c := rfl
    have ea := read_eval (alw_resolve rfl es em) rfl
    have g1 := ge_eval (read_eval (bal_resolve rfl es) rfl) ew
    have g3 := ge_eval ea ew
    have g2 := and_eval (ne_eval es em) (ne_eval ea (show (Val.simple (.lit maxU rfl)).evalT σ0 = .ok maxW from rfl))
    rw [rd_val] at g1 g3
    have hm : rd σ0.storage (alwRef rfl src c) = maxW ↔ alw σ.storage src c = maxU :=
      ⟨fun e => rd_val.symm.trans (congrArg Subtype.val e), fun e => Subtype.ext (rd_val.trans e)⟩
    rw [show (decide (src ≠ c) && decide (rd σ0.storage (alwRef rfl src c) ≠ maxW)) = decide L by
      unfold L; simp only [ne_eq, hm, Bool.decide_and]] at g2
    refine .cons (ends_require g1) fun _ => .cons (ends_if (ρ := σ0.withStorage s₁) g2
      (fun _ => .cons (ends_require g3) fun _ => .cons (ends_op (alw_resolve rfl es em) rfl rfl)
        fun _ => .ok rfl) (fun l => ?_) fun l => ?_) fun _ =>
      .cons (ends_op (bal_resolve rfl rfl) rfl rfl) fun _ =>
      .cons (ends_op (bal_resolve rfl rfl) rfl rfl) fun _ => .cons (.ok rfl) fun _ => .ok rfl
    · unfold s₁; rw [if_pos l]; rfl
    · unfold s₁; rw [if_neg l]; rfl
  · obtain ⟨_, h2, h3, h4, -⟩ := cond.2 h
    have v1 := w1 fun l => (h2 l).2.1
    have v2 := w2 h3
    have v3 := w3 h4
    refine ⟨fun a => ?_, fun o p => (v3.2.1 o p).trans ((v2.2.1 o p).trans (v1.1 o p)),
      v3.2.2.trans (v2.2.2.trans v1.2.2)⟩
    refine (v3.1 a).trans ?_
    rw [v2.1, v2.1, v1.2.1, v1.2.1, v1.2.1]
    by_cases e1 : src = dst
    · subst e1; by_cases e2 : a = src
      · subst e2; simp only [if_true]; omega
      · simp only [if_true, if_neg e2]
    · by_cases e2 : a = dst
      · subst e2; simp only [if_true, if_neg e1, if_neg (Ne.symm e1)]
      · simp only [if_neg e1, if_neg e2]

section Cases
variable (σ : State WETH9 []) (src dst wad : Word)
/-- `transferFrom(src, dst, wad)`'s call, entered in `σ`. -/
abbrev tfRun := leaves (call_part% 1 transferFromCall) (call_part% 2 transferFromCall) (frame σ src dst wad)

/-- **`transferFrom`, exactly**: it returns `true` where the caller may spend and the balances
allow it, leaving `Moved`; it reverts elsewhere. -/
theorem transferFrom_exact : Exact (tfRun σ src dst wad)
    (Covers σ.storage σ.tx.msgSender src wad ∧ CanMove σ.storage src dst wad)
    (done (frame σ src dst wad)) (Moved σ.storage · σ.tx.msgSender src dst wad) :=
  Ends.exact (ends_leaves (ret := call_part% 1 transferFromCall) (transferFrom_run σ src dst wad).1)
    (transferFrom_run σ src dst wad).2

/-- The caller is the source: no allowance is a condition, and none changes. -/
theorem transferFrom_own (h : src = σ.tx.msgSender) : Exact (tfRun σ src dst wad)
    (CanMove σ.storage src dst wad) (done (frame σ src dst wad)) fun t =>
      Moved σ.storage t σ.tx.msgSender src dst wad ∧ ∀ o p, alw t o p = alw σ.storage o p :=
  (transferFrom_exact σ src dst wad).imp ⟨And.right, fun k => ⟨.inl h, k⟩⟩ fun t m =>
    ⟨m, fun o p => by rw [m.allowances, if_neg fun k => k.2.2.1 h]⟩

/-- An unlimited allowance: it does not bound `wad`, and is kept. -/
theorem transferFrom_unlimited (h : alw σ.storage src σ.tx.msgSender = maxU) :
    Exact (tfRun σ src dst wad) (CanMove σ.storage src dst wad) (done (frame σ src dst wad)) fun t =>
      Moved σ.storage t σ.tx.msgSender src dst wad ∧ ∀ o p, alw t o p = alw σ.storage o p :=
  (transferFrom_exact σ src dst wad).imp ⟨And.right, fun k => ⟨.inr (.inl h), k⟩⟩ fun t m =>
    ⟨m, fun o p => by rw [m.allowances, if_neg fun k => k.2.2.2 h]⟩

/-- A limited allowance from another account: it must cover `wad` and falls by it, alone. -/
theorem transferFrom_limited (h : src ≠ σ.tx.msgSender)
    (hl : alw σ.storage src σ.tx.msgSender ≠ maxU) : Exact (tfRun σ src dst wad)
    (wad.val ≤ alw σ.storage src σ.tx.msgSender ∧ CanMove σ.storage src dst wad)
    (done (frame σ src dst wad)) fun t => Moved σ.storage t σ.tx.msgSender src dst wad ∧
      alw t src σ.tx.msgSender = alw σ.storage src σ.tx.msgSender - wad.val ∧
      ∀ o p, ¬ (o = src ∧ p = σ.tx.msgSender) → alw t o p = alw σ.storage o p :=
  (transferFrom_exact σ src dst wad).imp
    ⟨fun k => ⟨(k.1.resolve_left h).resolve_left hl, k.2⟩, fun k => ⟨.inr (.inr k.1), k.2⟩⟩
    fun t m => ⟨m, by rw [m.allowances, if_pos ⟨rfl, rfl, h, hl⟩],
      fun o p k => by rw [m.allowances, if_neg fun e => k ⟨e.1, e.2.1⟩]⟩

/-- The source is the destination: the credit always fits, and no balance changes. -/
theorem transferFrom_self (h : src = dst) : Exact (tfRun σ src dst wad)
    (Covers σ.storage σ.tx.msgSender src wad ∧ wad.val ≤ bal σ.storage src)
    (done (frame σ src dst wad)) fun t => Moved σ.storage t σ.tx.msgSender src dst wad ∧
      ∀ a, bal t a = bal σ.storage a :=
  (transferFrom_exact σ src dst wad).imp ⟨fun k => ⟨k.1, k.2.1⟩, fun k => ⟨k.1, k.2, .inl h⟩⟩
    fun t m => ⟨m, fun a => by rw [m.balances, if_pos h]⟩

/-- **Control**: an unlimited allowance is still unlimited after any returning transfer by its
spender from another account. -/
theorem unlimited_kept (_ : src ≠ σ.tx.msgSender) (hl : alw σ.storage src σ.tx.msgSender = maxU) {τ}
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
/-- `allowance[1][2]` after `transferFrom(1, 3, 4)`, if it returns. -/
def allowanceLeft (n : Word) : Option Int :=
  (Prog.run (spender n) (sol{ bool ok = transferFrom(1, 3, 4); uint a = allowance[1][2]; })).toOption.map
    fun o => o.st.env.1.1
/-- The control is not vacuous: an unlimited allowance returns unreduced, `7` falls to `3`, and
`3` does not cover the `4` moved. -/
example : allowanceLeft maxW = some maxU ∧ allowanceLeft (uintOfNat 7) = some 3 ∧
    allowanceLeft (uintOfNat 3) = none := by decide +kernel

/-! ## `transfer` -/

def transferCall : Fml WETH9 [] := dl!{ [ bool ok = transfer(dst, wad); ] true }
/-- `transfer(dst, wad)`'s frame and its call, entered in `σ`. -/
abbrev frame2 (σ : State WETH9 []) (dst wad : Word) : State WETH9 [.val .uint, .val .uint] := σ ▹ dst ▹ wad
abbrev trRun (σ : State WETH9 []) (dst wad : Word) :=
  leaves (call_part% 1 transferCall) (call_part% 2 transferCall) (frame2 σ dst wad)

/-- **`transfer`, exactly**, from `transferFrom`'s run at `src = msg.sender`: no allowance is a
condition, and none changes. -/
theorem transfer_exact (σ : State WETH9 []) (dst wad : Word) : Exact (trRun σ dst wad)
    (CanMove σ.storage σ.tx.msgSender dst wad) (done (frame2 σ dst wad)) fun t =>
      Moved σ.storage t σ.tx.msgSender σ.tx.msgSender dst wad ∧ ∀ o p, alw t o p = alw σ.storage o p := by
  have key := transferFrom_run σ σ.tx.msgSender dst wad
  have run : Ends (res (call_part% 2 transferCall) (frame2 σ dst wad ▹ᵇ false)) _
      (done (frame2 σ dst wad) (moved σ.storage σ.tx.msgSender σ.tx.msgSender dst wad) ▹ σ.tx.msgSender) :=
    .cons (.ok (t := frame2 σ dst wad ▹ᵇ false ▹ σ.tx.msgSender) rfl) fun _ =>
      .cons (ends_call (ps := P3) (a := (wad, dst, σ.tx.msgSender, ())) rfl key.1 fun _ => rfl) fun _ => .ok rfl
  exact Ends.exact (Ends.iff (ends_leaves (ret := call_part% 1 transferCall) run)
    ⟨fun h => h.2.1.2, fun h => ⟨trivial, ⟨.inl rfl, h⟩, trivial⟩⟩) fun h => ⟨key.2 ⟨.inl rfl, h⟩, fun o p =>
      ((key.2 ⟨.inl rfl, h⟩).allowances o p).trans (if_neg fun k => k.2.2.1 rfl)⟩

/-! ## `withdraw` -/

/-- `require(balanceOf[msg.sender] >= wad); balanceOf[msg.sender] -= wad;
msg.sender.transfer(wad);`. -/
def withdrawBody (C : Contract) (hb : C.rootType "balanceOf" = some MapTy) : Prog C [.val .uint] [.val .uint] :=
  .cons (.require (.binop (p := .uint) .ge rfl rfl
      (.read (.index .map (.loc (.root "balanceOf" hb)) (.simple me))) (.simple x₀)))
    (.cons (.opAssign .sub rfl rfl (.index .map (.loc (.root "balanceOf" hb)) me) (.simple x₀))
      (.cons (.transfer (.simple me) (.simple x₀)) .nil))

/-- The port without its function `transfer`, whose name shadows `address.transfer`. -/
def Port : Contract := { WETH9 with funs := WETH9.funs.filter (·.1 != "transfer") }
def withdrawCall : Fml Port [] := dl[Port]{ [ withdraw(wad); ] true }
/-- `Port` keeps the port's `withdraw`, and the front end reads it as `withdrawBody`. -/
theorem withdraw_body : Semantics.lookupBy "withdraw" Port.funs = Semantics.lookupBy "withdraw" WETH9.funs ∧
    (call_part% 2 withdrawCall) = withdrawBody Port rfl := ⟨rfl, rfl⟩

/-- The contract holds `amt`, and `to` is not recorded as refusing it (`State.canPay`). -/
def Funded (σ : State C Γ) (to amt : Word) : Prop := amt.val ≤ σ.selfBalance.val ∧
  ∀ r, Semantics.lookupBy (sendKey to amt) σ.tx.ext = some r → ∃ xs, r = .ok xs
theorem canPay_iff (σ : State C Γ) (to amt : Word) : σ.canPay to amt = true ↔ Funded σ to amt := by
  unfold State.canPay Funded
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => ?_
  cases h : Semantics.lookupBy (sendKey to amt) σ.tx.ext with
  | none => exact ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | some r => cases r with
    | ok xs => exact ⟨fun _ _ h => ⟨xs, (Option.some.inj h).symm⟩, fun _ => rfl⟩
    | _ => exact ⟨fun h => (nomatch h), fun k => nomatch (k _ rfl)⟩

/-- **`withdraw`, exactly**: it returns where the caller holds `wad` and the contract can pay it,
leaving the caller's balance less `wad`, every reference beside it as it was, and the payment
booked (`State.pay`); it reverts elsewhere. -/
theorem withdraw_exact (hb : C.rootType "balanceOf" = some MapTy) (σ : State C []) (wad : Word) :
    Exact (leaves (.none : CallRet Γ [] Γ) (withdrawBody C hb) (σ ▹ wad))
      (wad.val ≤ readWord σ.storage (balRef hb σ.tx.msgSender) ∧ Funded σ σ.tx.msgSender wad)
      (fun t => ((σ ▹ wad).withStorage t).pay σ.tx.msgSender wad.val)
      (Wrote σ.storage · (balRef hb σ.tx.msgSender)
        (readWord σ.storage (balRef hb σ.tx.msgSender) - wad.val)) := by
  have hw := word_fits wad
  have hr := read_fits σ.storage (balRef hb σ.tx.msgSender)
  have g := ge_eval (read_eval (bal_resolve hb (σ := σ ▹ wad) (e := .simple me) rfl) rfl)
    (show (Val.simple x₀).evalT (σ ▹ wad) = .ok wad from rfl)
  rw [rd_val] at g
  have pay (t : Storage C) : Ends (sres (.transfer (.simple me) (.simple x₀)) ((σ ▹ wad).withStorage t))
      (Funded σ σ.tx.msgSender wad) (((σ ▹ wad).withStorage t).pay σ.tx.msgSender wad.val) := by
    show Ends (Except.map _ (if σ.canPay σ.tx.msgSender wad then
      .ok (⟨((σ ▹ wad).withStorage t).pay σ.tx.msgSender wad.val, List.prefix_refl _⟩ :
        Out C (σ ▹ wad).H [.val .uint]) else .error .revert)) _ _
    rw [← canPay_iff]; exact ⟨fun h => by rw [if_pos h]; rfl, fun h => by rw [if_neg h]; rfl⟩
  have run : Ends (res (withdrawBody C hb) (σ ▹ wad)) _ _ := .cons (ends_require g) fun _ =>
    .cons (ends_op (n := readWord σ.storage (balRef hb σ.tx.msgSender) - wad.val) (bal_resolve hb rfl) rfl rfl)
      fun _ => .cons (pay _) fun _ => .ok rfl
  have fit := fun h : wad.val ≤ readWord σ.storage (balRef hb σ.tx.msgSender) =>
    show Fits (readWord σ.storage (balRef hb σ.tx.msgSender) - wad.val) from ⟨by omega, by omega⟩
  exact Ends.exact (Ends.iff (ends_leaves (ret := (.none : CallRet Γ [] Γ)) run)
    ⟨fun h => ⟨h.1, h.2.2.1⟩, fun h => ⟨h.1, fit h.1, h.2, trivial⟩⟩) fun h => wrote rfl (fit h.1)

/-- `withdraw_exact` in the port's names: other balances, all allowances and `decimals` are kept. -/
theorem withdraw_port (σ : State WETH9 []) (wad : Word) :
    Exact (leaves (.none : CallRet Γ [] Γ) (withdrawBody WETH9 rfl) (σ ▹ wad))
      (wad.val ≤ bal σ.storage σ.tx.msgSender ∧ Funded σ σ.tx.msgSender wad)
      (fun t => ((σ ▹ wad).withStorage t).pay σ.tx.msgSender wad.val) fun t =>
      (∀ a, bal t a = if a = σ.tx.msgSender then bal σ.storage σ.tx.msgSender - wad.val else bal σ.storage a) ∧
        (∀ o p, alw t o p = alw σ.storage o p) ∧ dec t = dec σ.storage :=
  (withdraw_exact rfl σ wad).imp .rfl fun _ => Wrote.atBal

/-- Paid to another account: the funds and that account's ledger entry fall by `amt`, alone. -/
theorem pay_other {σ : State C Γ} {to amt : Word} (h : to ≠ σ.tx.selfAddress) (hf : Funded σ to amt) :
    (σ.pay to amt.val).selfBalance.val = σ.selfBalance.val - amt.val ∧
      ∀ a, (Semantics.lookupBy a (σ.pay to amt.val).net).getD 0 =
        (Semantics.lookupBy a σ.net).getD 0 - if a = to then amt.val else 0 := by
  have hw := word_fits amt
  have hs := word_fits σ.selfBalance
  have hf := hf.1
  unfold State.pay; simp only [if_neg fun e => h (Subtype.ext e)]
  refine ⟨?_, fun a => ?_⟩
  · unfold Fits maxU at hs hw; rw [uintOfNat_val (by omega)]; omega
  · rw [Decide.lookupBy_setBy_getD]; split
    · rename_i e; rw [e]
    · omega
/-- Paid to the contract itself: neither the funds nor the ledger change. -/
theorem pay_self {σ : State C Γ} {amt : Word} :
    (σ.pay σ.tx.selfAddress amt.val).selfBalance = σ.selfBalance ∧
      (σ.pay σ.tx.selfAddress amt.val).net = σ.net := by
  unfold State.pay; simp only [if_true, and_self]

/-! ## The targets recorded as unknown -/

theorem alw_eval (ha : C.rootType "allowance" = some (.ref (.mapping .uint MapTy))) {τ : State C Γ}
    {s : Tm C Γ .st} {a b : Tm C Γ (.val .uint)} {st : Storage C} {x y : Word} (hs : s.eval τ = some st)
    (h1 : a.eval τ = some x) (h2 : b.eval τ = some y) :
    (Tm.app2 .find s (.app2 (.at .map) (.app2 (.at .map) (.app0 (.root "allowance" ha)) a) b)).eval τ =
      some (rd st (alwRef ha x y)) := by
  show ((s.eval τ).bind fun st => (((a.eval τ).bind fun x => τ.storage.atT .map (SRef.ofRoot "allowance" ha) x).bind
    fun r => (b.eval τ).bind fun y => τ.storage.atT .map r y).bind fun r =>
      (st.find r).bind fun v => some v.view) = _
  rw [hs, h1, h2]
  show ((τ.storage.atT .map ((SRef.ofRoot "allowance" ha).index .map x) y).bind fun r =>
      (st.find r).bind fun v => some v.view) = _
  rw [alw_at]; show (st.find (alwRef ha x y)).bind _ = _
  rw [find_rd rfl]; rfl

/-- **`transferFrom`'s obligation is valid**: solkey's four clauses, as the port states them. -/
theorem transferFrom_valid : ⊨ᶠ transferFrom_obligation := by
  intro σ src dst wad _
  refine Upd.afterT_introX (fun h => nomatch h) fun g σ' hl => ?_
  obtain rfl : σ' = (frame σ src dst wad).push (t := .old) σ.storage :=
    hl.eq (g' := State.globG _) ⟨rfl, rfl, fun i => by cases i <;> rfl⟩
  let c := σ.tx.msgSender
  let t := moved σ.storage c src dst wad
  have key := transferFrom_run σ src dst wad
  let τ := ((frame σ src dst wad).push (t := .old) σ.storage).withStorage t
  refine box_of_ends (c := True ∧ (Covers σ.storage c src wad ∧ CanMove σ.storage src dst wad) ∧ True ∧ True)
    (τ := τ ▹ᵇ true ▹ᵇ true) ?_ fun hk => ?_
  · exact .cons (.ok (t := (frame σ src dst wad).push (t := .old) σ.storage ▹ᵇ false) rfl) fun _ =>
      .cons (ends_call (f := "transferFrom") (ps := P3) (a := (wad, dst, src, ()))
        (τ := τ ▹ᵇ false ▹ᵇ true) rfl key.1 fun _ => rfl) fun _ => .cons (.ok rfl) fun _ => .ok rfl
  have m := key.2 hk.2.1
  have hms := m.balances src
  have hmd := m.balances dst
  have hma := m.allowances src c
  have fb (s : Storage WETH9) (a : Word) {β : Type} (g : SVal (.prim .uint) → Option β) :
      (s.find (balRef rfl a)).bind g = g (.prim (rd s (balRef rfl a))) := by rw [find_rd rfl]; rfl
  refine ⟨rfl, fun hne => ⟨?_, ?_⟩, fun he => ?_, fun hl => ?_⟩
  · have hne : src ≠ dst := fun e => hne (congrArg some e)
    rw [if_neg hne, if_pos rfl] at hms
    refine (holds_eq_of_eval (x := rd t (balRef rfl src)) (y := rd t (balRef rfl src)) (by exact fb _ _ _) ?_).2 rfl
    refine (congrArg (Option.bind · _) (fb σ.storage src _)).trans ?_
    refine Decide.uint_ofInt?_of_val (rd_val.trans ?_); exact hms.trans (congrArg (· - wad.val) rd_val.symm)
  · have hne : src ≠ dst := fun e => hne (congrArg some e)
    rw [if_neg hne, if_neg (Ne.symm hne), if_pos rfl] at hmd
    refine (holds_eq_of_eval (x := rd t (balRef rfl dst)) (y := rd t (balRef rfl dst)) (by exact fb _ _ _) ?_).2 rfl
    refine (congrArg (Option.bind · _) (fb σ.storage dst _)).trans ?_
    refine Decide.uint_ofInt?_of_val (rd_val.trans ?_); exact hmd.trans (congrArg (· + wad.val) rd_val.symm)
  · have he : src = dst := Option.some.inj he
    rw [if_pos he] at hms
    exact (holds_eq_of_eval (x := rd t (balRef rfl src)) (y := rd σ.storage (balRef rfl src))
      (by exact fb _ _ _) (by exact fb _ _ _)).2 (Subtype.ext (rd_val.trans (hms.trans rd_val.symm)))
  · have ey := alw_eval (C := WETH9) (τ := τ ▹ᵇ true ▹ᵇ true) (s := .pvS (.there (.there .here)))
      (a := .pvV (.there (.there (.there (.there (.there .here)))))) (b := .app0 (.env .msgSender))
      (x := src) (y := c) rfl rfl rfl rfl
    have h2 : alw σ.storage src c ≠ maxU := fun e =>
      hl.2 ((holds_eq_of_eval (y := maxW) ey rfl).2 (Subtype.ext (rd_val.trans e)))
    rw [if_pos ⟨rfl, rfl, fun e => hl.1 (congrArg some e), h2⟩] at hma
    refine (holds_eq_of_eval (x := rd t (alwRef rfl src c)) (y := rd t (alwRef rfl src c)) (alw_eval _ rfl rfl rfl) ?_).2 rfl
    refine (congrArg (Option.bind · _) ey).trans ?_
    refine Decide.uint_ofInt?_of_val (rd_val.trans ?_); exact hma.trans (congrArg (· - wad.val) rd_val.symm)

/-- The contract `2` holds one wrapped wei and its backing, and withdraws it from itself. -/
def selfWithdraw : State Port [] :=
  { State.ofStorage (C := Port) (.cons (.prim (uintOfNat 18))
      (.cons (.map (.cons (uintOfNat 2) (.prim (uintOfNat 1)) .nil) (.prim (uintOfNat 0)))
      (.cons (.map .nil (.map .nil (.prim (uintOfNat 0)))) .nil))) with
    selfBalance := uintOfNat 1, tx := { msgSender := uintOfNat 2, selfAddress := uintOfNat 2 } }

/-- **`withdraw`'s obligation is not valid**: `ensures net(msg.sender) == \old(net(msg.sender)) - wad`
fails where `msg.sender` is the contract (`selfWithdraw`, `pay_self`). -/
theorem withdraw_refuted : ¬ (⊨ᶠ spec[Port]{ withdraw }) := by
  refine Fml.not_valid_of_peel [(Var.ofName "wad", .uint (uintOfNat 1))] selfWithdraw
    (Fml.not_holds_imp_of_eval3 (Tools.poolDom []) ?_ (by decide +kernel))
  repeat first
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
/-- info: 'Solidity.Examples.TotalSpecs.WETH9.withdraw_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms withdraw_exact
/-- info: 'Solidity.Examples.TotalSpecs.WETH9.withdraw_port' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms withdraw_port
/-- info: 'Solidity.Examples.TotalSpecs.WETH9.transferFrom_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transferFrom_valid
/-- info: 'Solidity.Examples.TotalSpecs.WETH9.withdraw_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms withdraw_refuted

end Solidity.Examples.TotalSpecs.WETH9
