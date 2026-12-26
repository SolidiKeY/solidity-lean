import Solidity.Examples.Benchmark.TokenExtensions.CappedSupply
import Solidity.Examples.SumInvariants.Withdrawal
import Solidity.Examples.TotalSpecs.Support

/-! # Total specifications of the capped-supply update

`_update` and `_mint` of the port `Benchmark.TokenExtensions.CappedSupply` (`ERC20Capped`): each
returns with `ensures` and the frame exactly when `requires` holds, and reverts otherwise.

* `update_total`, `mint_total`: the two specifications. Overflow is bounded by `M - value`, with `M`
  the largest word, so no bound can itself overflow.
* `update_obligation_valid`, `mint_obligation_valid`: the port's two obligations, as validity (`⊨ᶠ`)
  and not as derivability (`⊢`).
* `mint_uncapped_not_total`: without the cap in `requires`, `_mint` has no total specification.

They are proved from the exact runs (`Ends`): `TotalSpec.ofValid'` accepts no `if`, declaration or call. -/

namespace Solidity.Examples.TotalSpecs.CappedSupply
open MappingSum Solidity.Examples.Benchmark.TokenExtensions.CappedSupply
open SumInvariants.Withdrawal (word find_word eval_read Ends)
open SumInvariants.Burnable (root_frame)
open scoped Scoped
local instance : InContract := ⟨ERC20Capped⟩
attribute [local semireducible] Path.append Path.index
local notation "v₀" => Idx.here
local notation "v₁" => Idx.there v₀
local notation "v₂" => Idx.there v₁
local notation "v₃" => Idx.there v₂
local notation "v₄" => Idx.there v₃
local notation "v₅" => Idx.there v₄

/-! ## Statements that commit exactly under a condition -/
section General
variable {C : Contract} {Γ Δ Ξ Θ : Ctx} {σ : State C Γ} {b c : Prop}
/-- A sequence: the rest runs from what the first statement leaves. -/
theorem ends_seq {s : TStep C Γ Ξ} {P : TStep C Ξ Δ} {R : State C Ξ → Prop} {Q : State C Δ → Prop}
    (hs : Ends σ s c R) (hc : b → c) (h : ∀ τ, c → R τ → Ends τ P b Q) : Ends σ (TRun.seq s P) b Q := by
  cases hr : s σ with
  | ok o => exact .seq hr (h _ (hs.ok hr).1 (hs.ok hr).2)
  | error e => unfold Ends at hs; rw [hr] at hs; exact .stop (hs.2 ▸ hr) fun hb => hs.1 (hc hb)
theorem ends_mono {s : TStep C Γ Δ} {Q R : State C Δ → Prop} (h : Ends σ s c R) (hb : b ↔ c)
    (hq : ∀ τ, c → R τ → Q τ) : Ends σ s b Q := by
  unfold Ends at *; split at h <;> simp_all
/-- The last statement. -/
theorem ends_last {s : TStep C Γ Δ} {Q : State C Δ → Prop} (h : Ends σ s b Q) :
    Ends σ (TRun.seq s TRun.nil) b Q := ends_seq h id fun _ => .nil
/-- `if (c) … else …`, its condition known. -/
theorem ends_ite {e : Val C Γ .bool} {h₁ : Ext Γ Ξ} {h₂ : Ext Γ Θ} {s : TStep C Γ Ξ} {t : TStep C Γ Θ}
    {Q : State C Γ → Prop} [Decidable c] (he : e.evalT σ = .ok (decide c : Bool))
    (hs : c → Ends σ s b fun τ => Q (τ.drop h₁)) (ht : ¬ c → Ends σ t b fun τ => Q (τ.drop h₂)) :
    Ends σ (TRun.ite e h₁ s h₂ t) b Q := by
  unfold Ends TRun.ite at *; rw [he, ok_bind]
  by_cases hc : c
  · have := hs hc; revert this; rw [decide_eq_true hc]; cases s σ <;> exact id
  · have := ht hc; revert this; rw [decide_eq_false hc]; cases t σ <;> exact id
/-- `if (c) { revert(); }`. -/
theorem ends_guard {e : Val C Γ .bool} {Q : State C Γ → Prop} [Decidable c] {h₁ h₂ : Ext Γ Γ}
    (he : e.evalT σ = .ok (decide c : Bool)) (hb : b ↔ ¬ c) (hq : ¬ c → Q (σ.drop h₂)) :
    Ends σ (TRun.ite e h₁ (TRun.seq (fun _ => .error .revert) TRun.nil) h₂ TRun.nil) b Q :=
  ends_ite he (fun h => .stop rfl fun h' => hb.1 h' h) fun h => .nil (hb.2 h) (hq h)
/-- `x = e;` at a readable location, `e` read without a revert. -/
theorem ends_assign {l : Loc C Γ (.prim .uint)} {e : Val C Γ .uint} {v : Word} (p : SRef C (.prim .uint))
    (he : e.evalT σ = .ok v) (hl : l.resolveT σ = .ok p := by rfl) (hp : p.path.total = true := by rfl) :
    Ends σ (TRun.assign l (.val e)) True
      fun τ => ∃ t, σ.storage.save p (.prim v) = some t ∧ τ = σ.withStorage t := by
  obtain ⟨t, ht⟩ := Storage.save_of_find (find_word σ.storage hp) (.prim v)
  have : TRun.assign l (.val e) σ = .ok ⟨σ.withStorage t, List.prefix_refl _⟩ := by
    show ((e.evalT σ >>= _) >>= _) = _; rw [he, ok_bind]
    show (l.resolveT σ >>= fun r => TRes.ofOpt (σ.storage.save r (.prim v)) >>= _) = _; rw [hl, ok_bind, ht]; rfl
  unfold Ends; rw [this]; exact ⟨trivial, t, ht, rfl⟩
/-- `x += a;` at a state variable, checked. -/
theorem ends_add {n : Name} {h : C.rootType n = some (.prim .uint)} {a : Simple C Γ .uint} :
    Ends σ (TRun.opAssign .add (.root n h) (.simple a))
      (readWord σ.storage (.ofRoot n h) + (a.evalT σ).val < Semantics.uintBound)
      fun τ => ∃ v t, v.val = readWord σ.storage (.ofRoot n h) + (a.evalT σ).val ∧
        σ.storage.save (.ofRoot n h) (.prim v) = some t ∧ τ = σ.withStorage t := by
  have hf := find_word σ.storage (p := .ofRoot n h) rfl
  have run : TRun.opAssign .add (.root n h) (.simple a) σ =
      (TRes.ofOpt (PrimTy.uint.ofInt? (readWord σ.storage (.ofRoot n h) + (a.evalT σ).val)) >>= fun v =>
        TRes.ofOpt (σ.storage.save (.ofRoot n h) (.prim v)) >>= fun t =>
          pure ⟨σ.withStorage t, List.prefix_refl _⟩) := by
    show opStoreT σ .add (.ofRoot n h) (a.evalT σ) = _; unfold opStoreT; rw [hf]; rfl
  have := bounds σ.storage (.ofRoot n h); have := word_bounds (a.evalT σ); unfold Ends; rw [run, PrimTy.ofInt?]
  by_cases fits : readWord σ.storage (.ofRoot n h) + (a.evalT σ).val < Semantics.uintBound
  · have hv : PrimTy.uint.inRange (readWord σ.storage (.ofRoot n h) + (a.evalT σ).val) = true :=
      decide_eq_true ⟨by omega, fits⟩
    obtain ⟨t, ht⟩ := Storage.save_of_find hf (.prim ⟨_, hv⟩)
    rw [dif_pos hv, show ∀ v : Word, TRes.ofOpt (some v) = .ok v from fun _ => rfl, ok_bind, ht]
    exact ⟨fits, _, t, rfl, ht, rfl⟩
  · rw [dif_neg fun h' => fits (of_decide_eq_true h').2]; exact ⟨fits, rfl⟩
/-- The word of an integer, wrapped. -/
def wrap (x : Int) : Word := ⟨x % Semantics.uintBound, decide_eq_true
  ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩⟩
theorem eval_wrap {op : BinOp} {x y : Val C Γ .uint} {h₁ : op.accepts .uint = true} {h₂ : op.ret .uint = .uint}
    {u v : Word} (hx : x.evalT σ = .ok u) (hy : y.evalT σ = .ok v) (hop : op = .addW ∨ op = .subW) :
    (Val.binop op h₁ h₂ x y).evalT σ = .ok (wrap (if op = .addW then u.val + v.val else u.val - v.val)) := by
  have hw (n : Int) : PrimTy.uint.ofInt? (n % Semantics.uintBound) = some (wrap n) := dif_pos (wrap n).property
  rcases hop with rfl | rfl <;>
  · show (x.evalT σ >>= _) = _; rw [hx, ok_bind]; show (y.evalT σ >>= _) = _; rw [hy, ok_bind]
    exact congrArg TRes.ofOpt (hw _)
/-- `x = f();` for a getter `f`: the local takes the word at `p`. -/
theorem ends_getter {l : Loc C [.val .uint] (.prim .uint)} {i : Idx Γ (.val .uint)} {x : Var} {P : TStep C Γ Δ}
    {Q : State C Δ → Prop} (p : SRef C (.prim .uint)) (h : Ends (σ.setLocal i (word σ.storage p)) P b Q)
    (hl : ∀ τ : State C [.val .uint], l.resolveT τ = .ok p := by exact fun _ => rfl)
    (hp : p.path.total = true := by rfl) :
    Ends σ (TRun.seq (TRun.call .nil (.val .uint x (some i)) (Prog.cons (.assignLocal .here (.read l)) .nil).ext
      (TRun.seq (TRun.assignLocal .here (.read l)) TRun.nil)) P) b Q := by
  refine .seq (o := ⟨σ.setLocal i (word σ.storage p), List.prefix_refl _⟩) ?_ h
  have hr : TRun.seq (TRun.assignLocal .here (.read l)) TRun.nil
      ((CallRet.val .uint x (some i)).enterT (σ.withEnv (Δ := []) ())).st =
      .ok ⟨((σ.withEnv (Δ := []) ()).push (t := .val .uint) (PrimTy.dflt .uint)).setLocal .here
        (word σ.storage p), List.prefix_refl _⟩ := by
    unfold TRun.seq TRun.assignLocal; rw [eval_read (hl _) hp]; rfl
  show (TRun.seq _ TRun.nil _ >>= _) = _; rw [hr, ok_bind]; dsimp only; rw [TEnv.wk_self]; rfl
/-- `f(x̄);` of a body that changes the storage alone. -/
theorem ends_call {ps Γf : Ctx} {args : Args C Γ ps} {a : TEnv C σ.H ps} {ext : Ext ps Γf}
    {body : TStep C ps Γf} {R : Storage C → Prop} (ha : args.evalT σ = .ok a)
    (h : Ends (σ.withEnv a) body b fun τ => ∃ t, R t ∧ τ.drop ext = (σ.withEnv a).withStorage t) :
    Ends σ (TRun.call (rs := []) args .none ext body) b fun τ => ∃ t, R t ∧ τ = σ.withStorage t := by
  unfold Ends TRun.call at *; rw [ha, ok_bind]
  revert h; dsimp only [CallRet.enterT]; cases body (σ.withEnv a) with
  | error e => exact id
  | ok o =>
    obtain ⟨u, x⟩ := o; rintro ⟨hb, t, hr, e⟩; refine ⟨hb, t, hr, ?_⟩
    cases u; cases σ; injection e with h₁ h₂ h₃ h₄ h₅ h₆ h₇
    cases h₁; cases h₂; cases h₃; cases h₅; cases h₆; cases h₇
    exact congrArg (State.mk _ _ _ · _ _ _) (TEnv.wk_self _ _ _)
/-- A total specification from the exact runs of its body. -/
theorem total_of_ends {ps Γf : Ctx} {body : Prog C ps Γf} {req : Fml C ps} {ens frame : Fml C (Olds ++ ps)}
    (h : ∀ σ : State C ps, Ends σ (fun σ => Prog.run σ body) (holds σ req)
      fun τ => holds ((τ.drop body.ext).withOlds [] σ.net σ.storage) (.and ens frame)) :
    TotalSpec (rs := []) (CallRet.none (Γ := Γ)) body req ens frame where
  normal σ hq := by
    obtain ⟨o, ho⟩ := (h σ).iff.2 hq
    show Modality.diamond.afterRunTR _ ((Prog.run σ body).map _); rw [ho]; exact ⟨((h σ).ok ho).2, nofun⟩
  revert σ hq := ⟨_, (h σ).reverts hq, .inl rfl⟩
/-- An obligation calls a void function with an empty list of targets (`CallRet.rets .nil`). -/
theorem total_rets {ps Γf : Ctx} {body : Prog C ps Γf} {req : Fml C ps} {ens frame : Fml C (Olds ++ ps)}
    (h : TotalSpec (rs := []) (CallRet.none (Γ := Γ)) body req ens frame) :
    TotalSpec (CallRet.rets (Γ := Δ) .nil) body req ens frame := ⟨h.normal, h.revert⟩
end General

/-! ## The runs of `_update` and `_mint` -/
/-- `_totalSupply`. -/ abbrev supRef : SRef ERC20Capped (.prim .uint) := .ofRoot "_totalSupply" rfl
/-- `_cap`. -/ abbrev capRef : SRef ERC20Capped (.prim .uint) := .ofRoot "_cap" rfl
/-- `_balances`. -/ abbrev balMap : MapSlot ERC20Capped := ⟨"_balances", rfl⟩
/-- `_totalSupply` in `s`. -/ abbrev sup (s : Storage ERC20Capped) : Int := readWord s supRef
/-- `_cap` in `s`. -/ abbrev cap (s : Storage ERC20Capped) : Int := readWord s capRef
/-- `_balances[k]` in `s`. -/ abbrev bal (s : Storage ERC20Capped) (k : Word) : Int := readWord s (balMap.cell k)
theorem sup_word (s : Storage ERC20Capped) : 0 ≤ sup s ∧ sup s < Semantics.uintBound := bounds _ _
theorem bal_word (s : Storage ERC20Capped) (k : Word) : 0 ≤ bal s k ∧ bal s k < Semantics.uintBound := bounds _ _
variable {s t m : Storage ERC20Capped} {f r a k v : Word}
theorem save_supply (h : s.save supRef (.prim v) = some t) :
    cap t = cap s ∧ sup t = v.val ∧ ∀ j, bal t j = bal s j :=
  ⟨root_frame (by exact (by decide : "_totalSupply" ≠ "_cap")) h, read_save h,
    fun _ => root_frame (by exact (by decide : "_totalSupply" ≠ "_balances")) h⟩
theorem save_balance (h : s.save (balMap.cell k) (.prim v) = some t) :
    cap t = cap s ∧ sup t = sup s ∧ bal t k = v.val ∧ ∀ j, j ≠ k → bal t j = bal s j :=
  ⟨root_frame (by exact (by decide : "_balances" ≠ "_cap")) h,
    root_frame (by exact (by decide : "_balances" ≠ "_totalSupply")) h, read_save h,
    (Moved.entry (p := supRef) (d := v.val - bal s k) rfl (by decide)
      (by show v.val = bal s k + _; omega) h).others⟩
/-- What the first `if` of `_update` leaves: the mint's supply, or the sender's debit. -/
structure Taken (f a : Word) (s m : Storage ERC20Capped) : Prop where
  cap : cap m = cap s
  mint : f.val = 0 → sup m = sup s + a.val ∧ ∀ j, bal m j = bal s j
  move : f.val ≠ 0 → sup m = sup s ∧ bal m f = bal s f - a.val ∧ ∀ j, j ≠ f → bal m j = bal s j
/-- What the second `if` leaves: the supply taken off, or the receiver's credit, both unchecked. -/
structure Given (r a : Word) (m t : Storage ERC20Capped) : Prop where
  cap : cap t = cap m
  burn : r.val = 0 → sup t = (sup m - a.val) % Semantics.uintBound ∧ ∀ j, bal t j = bal m j
  move : r.val ≠ 0 → sup t = sup m ∧ bal t r = (bal m r + a.val) % Semantics.uintBound ∧
    ∀ j, j ≠ r → bal t j = bal m j
/-- What a successful `_update` does to the storage. -/
def Updated (f r a : Word) (s t : Storage ERC20Capped) : Prop := ∃ m, Taken f a s m ∧ Given r a m t
theorem Updated.cap (h : Updated f r a s t) : cap t = cap s := by
  obtain ⟨_, h₁, h₂⟩ := h; exact h₂.cap.trans h₁.cap
/-- Every balance but the sender's and the receiver's is kept; the zero address is neither. -/
theorem Updated.others (h : Updated f r a s t) (hf : f.val ≠ 0 → k ≠ f) (hr : r.val ≠ 0 → k ≠ r) :
    bal t k = bal s k := by
  obtain ⟨m, h₁, h₂⟩ := h
  exact (Decidable.byCases (fun e => (h₂.burn e).2 k) fun e => (h₂.move e).2.2 k (hr e)).trans
    (Decidable.byCases (fun e => (h₁.mint e).2 k) fun e => (h₁.move e).2.2 k (hf e))
/-- When `_update` succeeds. -/
def Fits (f r a : Word) (s : Storage ERC20Capped) : Prop :=
  (f.val = 0 → sup s + a.val < Semantics.uintBound ∧
    if r.val = 0 then sup s ≤ cap s else sup s + a.val ≤ cap s) ∧ (f.val ≠ 0 → a.val ≤ bal s f)
/-- On the mint path the final supply is at most the cap. -/
theorem Updated.below (h : Updated f r a s t) (hc : Fits f r a s) (hf : f.val = 0) : sup t ≤ CappedSupply.cap t := by
  rw [h.cap]; obtain ⟨m, h₁, h₂⟩ := h
  have hs := sup_word s; have e := (h₁.mint hf).1; have hc := (hc.1 hf).2; by_cases hr : r.val = 0
  · rw [if_pos hr] at hc; rwa [(h₂.burn hr).1, e, Int.add_sub_cancel, Int.emod_eq_of_lt hs.1 hs.2]
  · rw [if_neg hr] at hc; rwa [(h₂.move hr).1, e]
def updateCall : Fml ERC20Capped [] := dl!{ [ _update(src, to, value); ] true }
def mintCall : Fml ERC20Capped [] := dl!{ [ _mint(account, value); ] true }
/-- `_update` commits exactly when `Fits`, and leaves an `Updated` storage; otherwise it reverts. -/
theorem update_ends (σ : State ERC20Capped [.val .uint, .val .uint, .val .uint]) :
    let a : Word := TEnv.get v₀ σ.env; let r : Word := TEnv.get v₁ σ.env; let f : Word := TEnv.get v₂ σ.env
    Ends σ (fun σ => Prog.run σ (call_part% 2 updateCall)) (Fits f r a σ.storage)
      fun τ => ∃ t, Updated f r a σ.storage t ∧ τ = σ.withStorage t := by
  intro a r f; apply Ends.of_steps; simp only [Prog.runC, Stmt.runC]
  refine ends_seq (R := fun τ => ∃ m, Taken f a σ.storage m ∧ τ = σ.withStorage m)
    (c := (f.val = 0 → sup σ.storage + a.val < Semantics.uintBound) ∧ (f.val ≠ 0 → a.val ≤ bal σ.storage f))
    ?_ (fun h => ⟨fun e => (h.1 e).1, h.2⟩) ?_
  · refine ends_ite (c := f.val = 0) rfl (fun hf => ends_last ?_) fun hf => ?_
    · refine ends_mono (ends_add (a := .local .here))
        ⟨fun h => h.1 hf, fun h => ⟨fun _ => h, fun h => (h hf).elim⟩⟩ ?_
      rintro _ - ⟨v, m, hv, hm, rfl⟩; obtain ⟨h₁, h₂, h₃⟩ := save_supply hm
      exact ⟨m, ⟨h₁, fun _ => ⟨h₂.trans hv, h₃⟩, fun h => (h hf).elim⟩, rfl⟩
    · refine .declRead (balMap.cell f) (ends_seq (c := ¬ bal σ.storage f < a.val)
        (R := fun τ => τ = σ.push (t := .val .uint) (word σ.storage (balMap.cell f)) ∧ a.val ≤ bal σ.storage f)
        (ends_guard (c := bal σ.storage f < a.val) rfl Iff.rfl fun h => ⟨rfl, Int.not_lt.1 h⟩)
        (fun h => Int.not_lt.2 (h.2 hf)) ?_)
      rintro _ - ⟨rfl, le⟩
      refine ends_last (ends_mono (ends_assign (balMap.cell f) (eval_wrap rfl rfl (.inr rfl)))
        (iff_true_intro ⟨fun h => (hf h).elim, fun _ => le⟩) ?_)
      rintro _ - ⟨m, hm, rfl⟩; obtain ⟨h₁, h₂, h₃, h₄⟩ := save_balance hm
      exact ⟨m, ⟨h₁, fun h => (hf h).elim, fun _ => ⟨h₂, h₃.trans (Int.emod_eq_of_lt (Int.sub_nonneg.2 le)
        (Int.lt_of_le_of_lt (Int.sub_le_self _ (word_bounds a).1) (bounds σ.storage (balMap.cell f)).2)), h₄⟩⟩, rfl⟩
  · rintro _ hc ⟨m, hm, rfl⟩
    refine ends_seq (c := True) (R := fun τ => ∃ t, Given r a m t ∧ τ = σ.withStorage t) ?_ (fun _ => trivial) ?_
    · refine ends_ite (c := r.val = 0) rfl (fun hr => ends_last ?_) fun hr => ends_last ?_
      · refine ends_mono (ends_assign supRef (eval_wrap (eval_read (p := supRef) rfl rfl) rfl (.inr rfl))) .rfl ?_
        rintro _ - ⟨t, ht, rfl⟩; obtain ⟨h₁, h₂, h₃⟩ := save_supply ht
        exact ⟨t, ⟨h₁, fun _ => ⟨h₂, h₃⟩, fun h => (h hr).elim⟩, rfl⟩
      · refine ends_mono (ends_assign (balMap.cell r)
          (eval_wrap (eval_read (p := balMap.cell r) rfl rfl) rfl (.inl rfl))) .rfl ?_
        rintro _ - ⟨t, ht, rfl⟩; obtain ⟨h₁, h₂, h₃⟩ := save_balance ht
        exact ⟨t, ⟨h₁, fun h => (hr h).elim, fun _ => ⟨h₂, h₃⟩⟩, rfl⟩
    · rintro _ - ⟨t, ht, rfl⟩
      have post : ∃ t', Updated f r a σ.storage t' ∧ σ.withStorage t = σ.withStorage t' := ⟨t, ⟨m, hm, ht⟩, rfl⟩
      have := bounds σ.storage supRef
      refine ends_last (ends_ite (c := f.val = 0) rfl (fun hf => ?_) fun hf => ?_)
      · refine .seq (o := ⟨_, List.prefix_refl _⟩) rfl (ends_getter capRef (.declRead supRef (ends_last
          (ends_guard (c := cap t < sup t) rfl ?_ fun _ => post))))
        rw [ht.cap, hm.cap, Fits]; obtain ⟨e, -⟩ := hm.mint hf
        by_cases hr : r.val = 0
        · rw [(ht.burn hr).1, e, Int.add_sub_cancel, Int.emod_eq_of_lt this.1 this.2]; simp_all
        · rw [(ht.move hr).1, e]; simp_all
      · exact .nil ⟨fun h => (hf h).elim, hc.2⟩ post
/-- `_mint` runs `_update` from the zero address, after its own guard. -/
theorem mint_ends (σ : State ERC20Capped [.val .uint, .val .uint]) :
    let a : Word := TEnv.get v₀ σ.env; let r : Word := TEnv.get v₁ σ.env; let z : Word := ⟨0, rfl⟩
    Ends σ (fun σ => Prog.run σ (call_part% 2 mintCall)) (r.val ≠ 0 ∧ Fits z r a σ.storage)
      fun τ => ∃ t, Updated z r a σ.storage t ∧ τ = σ.withStorage t := by
  intro a r z; apply Ends.of_steps; simp only [Prog.runC, Stmt.runC]
  refine ends_seq (c := ¬ r.val = 0) (R := fun τ => τ = σ)
    (ends_guard (c := r.val = 0) rfl Iff.rfl fun _ => rfl) And.left ?_
  rintro τ hr e; rw [e]; have h := update_ends (σ.withEnv (a, r, z, ()))
  refine ends_last (ends_call (R := Updated z r a σ.storage) rfl
    (ends_mono (c := Fits z r a σ.storage) ?_ (and_iff_right hr) fun _ _ => id))
  unfold Ends Prog.run at *; rw [Prog.runR_eq] at h; exact h

/-! ## Clauses, read as integers -/
theorem and_dep {p p' q q' : Prop} (h : p ↔ p') (hq : p' → (q ↔ q')) : p ∧ q ↔ p' ∧ q' :=
  ⟨fun ⟨a, b⟩ => ⟨h.1 a, (hq (h.1 a)).1 b⟩, fun ⟨a, b⟩ => ⟨h.2 a, (hq a).2 b⟩⟩
/-- The term `t` returns the word `n`. -/
def Is {Γ : Ctx} (σ : State ERC20Capped Γ) (t : Tm ERC20Capped Γ (.val .uint)) (n : Int) : Prop :=
  ∃ w : Word, t.eval σ = some w ∧ w.val = n
section Clauses
variable {Γ : Ctx} {σ : State ERC20Capped Γ} {x y : Tm ERC20Capped Γ (.val .uint)} {i j : Int}
theorem Is.eq (hx : Is σ x i) (hy : Is σ y j) : holds σ (.eq x y) ↔ i = j := by
  obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨v, hv, rfl⟩ := hy; exact (holds_eq_of_eval hu hv).trans Subtype.ext_iff
theorem Is.le {h : BinOp.le.accepts .uint = true} (hx : Is σ x i) (hy : Is σ y j) :
    holds σ (.eq (.app2 (.binop .le h) x y) (.app0 (.lit (p := .bool) true))) ↔ i ≤ j := by
  obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨v, hv, rfl⟩ := hy
  refine (holds_eq_of_eval (p := .bool) (x := decide (u.val ≤ v.val)) ?_ rfl).trans decide_eq_true_iff
  rw [Tm.eval_binop, hu, hv]; rfl
theorem Is.gt {h : BinOp.gt.accepts .uint = true} (hx : Is σ x i) (hy : Is σ y j) :
    holds σ (.eq (.app2 (.binop .gt h) x y) (.app0 (.lit (p := .bool) true))) ↔ j < i := by
  obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨v, hv, rfl⟩ := hy
  refine (holds_eq_of_eval (p := .bool) (x := decide (v.val < u.val)) ?_ rfl).trans decide_eq_true_iff
  rw [Tm.eval_binop, hu, hv]; rfl
theorem Is.add {h : BinOp.add.accepts .uint = true} (hx : Is σ x i) (hy : Is σ y j)
    (hj : i ≤ 115792089237316195423570985008687907853269984665640564039457584007913129639935 - j) :
    Is σ (.app2 (.binop .add h) x y) (i + j) := by
  obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨v, hv, rfl⟩ := hy; have := word_bounds u; have := word_bounds v
  refine ⟨⟨u.val + v.val, decide_eq_true ⟨by omega, by change _ < Semantics.uintBound; unfold Semantics.uintBound; omega⟩⟩, ?_, rfl⟩
  rw [Tm.eval_binop, hu, hv]; exact dif_pos _
theorem Is.sub {h : BinOp.sub.accepts .uint = true} (hx : Is σ x i) (hy : Is σ y j) (hj : j ≤ i) :
    Is σ (.app2 (.binop .sub h) x y) (i - j) := by
  obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨v, hv, rfl⟩ := hy; have := word_bounds u; have := word_bounds v
  unfold Semantics.uintBound at *; refine ⟨⟨u.val - v.val, decide_eq_true ⟨by omega, by omega⟩⟩, ?_, rfl⟩
  rw [Tm.eval_binop, hu, hv]; exact dif_pos _
theorem Is.find {q : Tm ERC20Capped Γ .st} {l : Tm ERC20Capped Γ (.path (.prim .uint))}
    (p : SRef ERC20Capped (.prim .uint)) (hq : q.eval σ = some s) (hl : l.eval σ = some p)
    (hp : p.path.total = true) : Is σ (.app2 .find q l) (readWord s p) := by
  refine ⟨word s p, ?_, rfl⟩
  rw [Tm.eval_find, hq, Option.bind_some, hl, Option.bind_some, find_word _ hp]; rfl
variable (σ) (s : Storage ERC20Capped) (q : Tm ERC20Capped Γ .st)
theorem Is.var (i : Idx Γ (.val .uint)) : Is σ (.pvV i) (TEnv.get i σ.env : Word).val := ⟨_, rfl, rfl⟩
theorem Is.sup (hq : q.eval σ = some s := by rfl) :
    Is σ (.app2 .find q (.app0 (.root "_totalSupply" rfl))) (sup s) := .find supRef hq rfl rfl
theorem Is.cap (hq : q.eval σ = some s := by rfl) :
    Is σ (.app2 .find q (.app0 (.root "_cap" rfl))) (cap s) := .find capRef hq rfl rfl
theorem Is.bal (i : Idx Γ (.val .uint)) (hq : q.eval σ = some s := by rfl) : Is σ (.app2 .find q
    (.app2 (.at .map) (.app0 (.root "_balances" rfl)) (.pvV i))) (bal s (TEnv.get i σ.env)) := .find (balMap.cell _) hq rfl rfl
theorem Is.zero : Is σ (.app0 (.lit (p := .uint) (PrimTy.uint.ofLit 0 rfl))) 0 := ⟨_, rfl, rfl⟩
theorem Is.one : Is σ (.app0 (.lit (p := .uint) (PrimTy.uint.ofLit 1 rfl))) 1 := ⟨_, rfl, rfl⟩
theorem Is.max : Is σ (.app0 (.lit (p := .uint) (PrimTy.uint.ofLit
    115792089237316195423570985008687907853269984665640564039457584007913129639935 rfl)))
    115792089237316195423570985008687907853269984665640564039457584007913129639935 := ⟨_, rfl, rfl⟩
end Clauses
/-- When `_update` succeeds, as a clause. -/
def updateReq : Fml ERC20Capped [.val .uint, .val .uint, .val .uint] :=
  cdlIn![uint se1, uint se2, uint se3]{
    (se1 == 0 ∧ se2 != 0 → _totalSupply <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se3 ∧ _totalSupply + se3 <= _cap) ∧
    (se1 == 0 ∧ se2 == 0 → _totalSupply <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se3 ∧ _totalSupply <= _cap) ∧
    (se1 != 0 → se3 <= _balances[se1]) }
theorem updateReq_iff (σ : State ERC20Capped [.val .uint, .val .uint, .val .uint]) : holds σ updateReq ↔
    Fits (TEnv.get v₂ σ.env) (TEnv.get v₁ σ.env) (TEnv.get v₀ σ.env) σ.storage := by
  have f0 := (Is.var σ v₂).eq (.zero σ); have r0 := (Is.var σ v₁).eq (.zero σ); have a := Is.var σ v₀
  have S := Is.sup σ σ.storage (.app0 .storage); have K := Is.cap σ σ.storage (.app0 .storage)
  have ha := word_bounds (TEnv.get v₀ σ.env); have hS := sup_word σ.storage; unfold Semantics.uintBound at *
  have hM := S.le (h := rfl) ((Is.max σ).sub (h := rfl) a (by omega))
  refine (and_congr (imp_congr (and_congr f0 (not_congr r0)) (and_dep hM fun h => (S.add a h).le K))
    (and_congr (imp_congr (and_congr f0 r0) (and_congr hM (S.le K)))
      (imp_congr (not_congr f0) (a.le (.bal σ σ.storage (.app0 .storage) v₂))))).trans ?_
  unfold Fits Semantics.uintBound
  generalize (TEnv.get v₀ σ.env : Word) = a at *; generalize (TEnv.get v₁ σ.env : Word) = r at *
  by_cases hr : r.val = 0 <;> by_cases hf : (TEnv.get v₂ σ.env : Word).val = 0 <;>
    simp only [hr, hf, if_true, if_false, ne_eq, not_true_eq_false, not_false_eq_true, and_true,
      and_false, true_and, false_implies, true_implies] <;> omega
/-- The supply and the two balances after `_update`. -/
def updateEns : Fml ERC20Capped (Olds ++ [.val .uint, .val .uint, .val .uint]) :=
  cdlIn![uint se1, uint se2, uint se3, old, oldNet]{
    (se1 == 0 ∧ se2 != 0 → find(storage, _totalSupply) = find(old, _totalSupply) + se3) ∧
    (se1 == 0 ∧ se2 == 0 → find(storage, _totalSupply) = find(old, _totalSupply)) ∧
    (se1 == 0 → find(storage, _totalSupply) <= find(storage, _cap)) ∧
    (se1 != 0 ∧ se2 != 0 → find(storage, _totalSupply) = find(old, _totalSupply)) ∧
    (se1 != 0 ∧ se2 == 0 ∧ se3 <= find(old, _totalSupply) → find(storage, _totalSupply) = find(old, _totalSupply) - se3) ∧
    (se1 != 0 ∧ se2 == 0 ∧ se3 > find(old, _totalSupply) →
      find(storage, _totalSupply) = 115792089237316195423570985008687907853269984665640564039457584007913129639935 - (se3 - find(old, _totalSupply)) + 1) ∧
    (se1 != 0 ∧ se1 != se2 → find(storage, _balances[se1]) = find(old, _balances[se1]) - se3) ∧
    (se1 != 0 ∧ se1 == se2 → find(storage, _balances[se1]) = find(old, _balances[se1])) ∧
    (se2 != 0 ∧ se1 != se2 ∧ find(old, _balances[se2]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se3 →
      find(storage, _balances[se2]) = find(old, _balances[se2]) + se3) ∧
    (se2 != 0 ∧ se1 != se2 ∧ find(old, _balances[se2]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se3 →
      find(storage, _balances[se2]) = find(old, _balances[se2]) - (115792089237316195423570985008687907853269984665640564039457584007913129639935 - se3) - 1) }
/-- `_cap` and every balance but a nonzero sender's or receiver's are kept. -/
def updateFrame : Fml ERC20Capped (Olds ++ [.val .uint, .val .uint, .val .uint]) :=
  cdlIn![uint se1, uint se2, uint se3, old, oldNet]{
    find(storage, _cap) = find(old, _cap) ∧
    (∀ uint k; ((se1 == 0 ∨ k != se1) ∧ (se2 == 0 ∨ k != se2) → find(storage, _balances[k]) = find(old, _balances[k]))) }
/-- `ρ` is the state after a successful `_update`, with `old` the storage it started from. -/
def After (ρ : State ERC20Capped (Olds ++ [.val .uint, .val .uint, .val .uint])) : Prop :=
  Updated (TEnv.get v₄ ρ.env) (TEnv.get v₃ ρ.env) (TEnv.get v₂ ρ.env) (TEnv.get v₁ ρ.env) ρ.storage
theorem After.ens {ρ} (h : After ρ)
    (hk : (TEnv.get v₄ ρ.env : Word).val = 0 → sup ρ.storage ≤ cap ρ.storage) : holds ρ updateEns := by
  have F := Is.var ρ v₄; have R := Is.var ρ v₃; have A := Is.var ρ v₂
  have S := Is.sup ρ ρ.storage (.app0 .storage); have O := Is.sup ρ (TEnv.get v₁ ρ.env) (.pvS v₁)
  have BF := Is.bal ρ ρ.storage (.app0 .storage) v₄; have BR := Is.bal ρ ρ.storage (.app0 .storage) v₃
  have DF := Is.bal ρ (TEnv.get v₁ ρ.env) (.pvS v₁) v₄; have DR := Is.bal ρ (TEnv.get v₁ ρ.env) (.pvS v₁) v₃
  have cp := (S.le (h := rfl) (.cap ρ ρ.storage (.app0 .storage))).2
  have f0 := F.eq (.zero ρ); have r0 := R.eq (.zero ρ); have fr := F.eq R
  obtain ⟨m, ⟨-, h₁, h₂⟩, -, h₃, h₄⟩ := h
  generalize (TEnv.get v₄ ρ.env : Word) = f at *; generalize (TEnv.get v₃ ρ.env : Word) = r at *
  generalize (TEnv.get v₂ ρ.env : Word) = a at *; generalize ρ.storage = t at *
  generalize (TEnv.get v₁ ρ.env : Storage ERC20Capped) = s at *
  have := word_bounds a; have := sup_word s; have := sup_word m
  have := bal_word s f; have := bal_word s r; have := bal_word m f
  have e₀ (e : f.val = r.val) : bal s f = bal s r ∧ bal m f = bal m r ∧ bal t f = bal t r := by
    rw [Subtype.ext e]; exact ⟨rfl, rfl, rfl⟩
  have e₃ (h : f.val ≠ 0) : bal t f = if f.val = r.val then bal t r else bal m f := by
    split
    · exact (e₀ ‹_›).2.2
    · exact Decidable.byCases (fun e => (h₃ e).2 f) fun e => (h₄ e).2.2 f fun e' => ‹¬ _› (congrArg _ e')
  have e₅ (h : f.val ≠ r.val) : bal m r = bal s r :=
    Decidable.byCases (fun e => (h₁ e).2 r) fun e => (h₂ e).2.2 r fun e' => h (congrArg _ e').symm
  unfold Semantics.uintBound at *; have X := (Is.max ρ).sub (h := rfl) A (by omega)
  refine ⟨fun h => ?_, fun h => ?_, fun h => cp (hk (f0.1 h)), fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · replace h := (and_congr f0 (not_congr r0)).1 h; have := (h₁ h.1).1; have := (h₄ h.2).1
    exact (S.eq (O.add A (by omega))).2 (by omega)
  · replace h := (and_congr f0 r0).1 h; have := (h₁ h.1).1; have := (h₃ h.2).1; exact (S.eq O).2 (by omega)
  · replace h := (and_congr (not_congr f0) (not_congr r0)).1 h; exact (S.eq O).2 ((h₄ h.2).1.trans (h₂ h.1).1)
  · replace h := (and_congr (not_congr f0) (and_congr r0 (A.le O))).1 h
    have := (h₂ h.1).1; have := (h₃ h.2.1).1; exact (S.eq (O.sub A h.2.2)).2 (by omega)
  · replace h := (and_congr (not_congr f0) (and_congr r0 (A.gt O))).1 h
    have := (h₂ h.1).1; have := (h₃ h.2.1).1
    exact (S.eq (((Is.max ρ).sub (A.sub O (by omega)) (by omega)).add (.one ρ) (by omega))).2 (by omega)
  · replace h := (and_congr (not_congr f0) (not_congr fr)).1 h
    have := (h₂ h.1).2.1; have := e₃ h.1; rw [if_neg h.2] at this; exact (BF.eq (DF.sub A (by omega))).2 (by omega)
  · replace h := (and_congr (not_congr f0) fr).1 h
    have := (h₂ h.1).2.1; have := e₀ h.2; have := (h₄ (h.2 ▸ h.1)).2.1; exact (BF.eq DF).2 (by omega)
  · replace h := (and_congr (not_congr r0) (and_congr (not_congr fr) (DR.le X))).1 h
    have := (h₄ h.1).2.1; have := e₅ h.2.1; exact (BR.eq (DR.add A (by omega))).2 (by omega)
  · replace h := (and_congr (not_congr r0) (and_congr (not_congr fr) (DR.gt X))).1 h
    have := (h₄ h.1).2.1; have := e₅ h.2.1
    exact (BR.eq ((DR.sub X (by omega)).sub (.one ρ) (by omega))).2 (by omega)
theorem After.frame {ρ} (h : After ρ) : holds ρ updateFrame := by
  refine ⟨((Is.cap ρ _ (.app0 .storage)).eq (.cap ρ _ (.pvS v₁))).2 h.cap, fun v ⟨kf, kr⟩ => ?_⟩
  let τ := ρ.push (t := .val .uint) v
  have F := Is.var τ v₅; have R := Is.var τ v₄; have N := Is.var τ v₀
  exact ((Is.bal τ _ (.app0 .storage) v₀).eq (.bal τ _ (.pvS v₂) v₀)).2 (h.others
    (fun e e' => kf ⟨fun z => e ((F.eq (.zero τ)).1 z), fun n => n ((N.eq F).2 (congrArg _ e'))⟩)
    (fun e e' => kr ⟨fun z => e ((R.eq (.zero τ)).1 z), fun n => n ((N.eq R).2 (congrArg _ e'))⟩))

/-! ## The specifications -/
/-- **`_update(from, to, value)` is totally specified**: from the zero address it succeeds exactly when
the checked supply addition fits and the final supply is at most `_cap`; otherwise exactly when the
sender's balance covers `value`. The credit and the decrease of the supply wrap. -/
theorem update_total : TotalSpec (call_part% 1 updateCall) (call_part% 2 updateCall) updateReq updateEns updateFrame := by
  refine total_of_ends fun σ => ends_mono (update_ends σ) (updateReq_iff σ) ?_
  rintro _ hc ⟨t, h, rfl⟩; exact ⟨After.ens (ρ := (σ.withStorage t).withOlds [] σ.net σ.storage) h (h.below hc),
    After.frame (ρ := (σ.withStorage t).withOlds [] σ.net σ.storage) h⟩
/-- When `_mint` succeeds, as a clause. -/
def mintReq : Fml ERC20Capped [.val .uint, .val .uint] :=
  cdlIn![uint se1, uint se2]{
    se1 != 0 ∧ _totalSupply <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 ∧ _totalSupply + se2 <= _cap }
/-- The supply, at most the cap, and the receiver's credit after `_mint`. -/
def mintEns : Fml ERC20Capped (Olds ++ [.val .uint, .val .uint]) :=
  cdlIn![uint se1, uint se2, old, oldNet]{
    se1 != 0 ∧ find(storage, _totalSupply) = find(old, _totalSupply) + se2 ∧
    find(storage, _totalSupply) <= find(storage, _cap) ∧
    (find(old, _balances[se1]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 →
      find(storage, _balances[se1]) = find(old, _balances[se1]) + se2) ∧
    (find(old, _balances[se1]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 →
      find(storage, _balances[se1]) = find(old, _balances[se1]) - (115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2) - 1) }
/-- `_cap` and every balance but the receiver's are kept. -/
def mintFrame : Fml ERC20Capped (Olds ++ [.val .uint, .val .uint]) :=
  cdlIn![uint se1, uint se2, old, oldNet]{
    find(storage, _cap) = find(old, _cap) ∧
    (∀ uint k; (k != se1 → find(storage, _balances[k]) = find(old, _balances[k]))) }
/-- **`_mint(account, value)` is totally specified**: it succeeds exactly when the account is not zero
and the new supply fits in a word and under `_cap`. Its clauses are those of `_update` from zero. -/
theorem mint_total : TotalSpec (call_part% 1 mintCall) (call_part% 2 mintCall) mintReq mintEns mintFrame := by
  refine total_of_ends fun σ => ends_mono (mint_ends σ) ?_ ?_
  · refine Iff.trans ?_ (and_congr (not_congr ((Is.var _ v₁).eq (.zero σ)))
      (updateReq_iff (σ.withEnv (TEnv.get v₀ σ.env, TEnv.get v₁ σ.env, (⟨0, rfl⟩ : Word), ()))))
    exact ⟨fun ⟨h, k⟩ => ⟨h, fun _ => k, fun e => (h e.2).elim, fun e => (e rfl).elim⟩,
      fun ⟨h, k⟩ => ⟨h, k.1 ⟨rfl, h⟩⟩⟩
  · rintro _ ⟨hr, hc⟩ ⟨t, h, rfl⟩
    let ρ : State ERC20Capped (Olds ++ [.val .uint, .val .uint, .val .uint]) := (σ.withStorage t).withEnv
      (σ.net, σ.storage, TEnv.get v₀ σ.env, TEnv.get v₁ σ.env, (⟨0, rfl⟩ : Word), ())
    have hz := mt ((Is.var ρ v₃).eq (.zero ρ)).1 hr
    have hs := mt ((Is.var ρ v₄).eq (.var ρ v₃)).1 fun e => hr e.symm
    have ⟨e₁, _, e₂, _, _, _, _, _, e₃, e₄⟩ := After.ens (ρ := ρ) h (h.below hc)
    have ⟨k₁, k₂⟩ := After.frame (ρ := ρ) h
    exact ⟨⟨hz, e₁ ⟨rfl, hz⟩, e₂ rfl, fun e => e₃ ⟨hz, hs, e⟩, fun e => e₄ ⟨hz, hs, e⟩⟩, k₁,
      fun v e => k₂ v ⟨fun h => h.1 rfl, fun h => h.2 e⟩⟩

/-! ## The port's obligations -/
/-- `_update` with only the supply clauses that the port's obligation needs, called with no targets. -/
theorem update_total_supply : TotalSpec (CallRet.rets (Γ := [.old, .val .uint, .val .uint, .val .uint]) .nil)
    (call_part% 2 updateCall) updateReq
    cdlIn![uint se1, uint se2, uint se3, old, oldNet]{
      (se1 == 0 → find(storage, _totalSupply) <= find(storage, _cap)) ∧
      (se1 == 0 ∧ se2 != 0 → find(storage, _totalSupply) = find(old, _totalSupply) + se3) } .tt := by
  refine total_rets (Γ := []) (total_of_ends fun σ => ends_mono (update_ends σ) (updateReq_iff σ) ?_)
  rintro _ hc ⟨t, h, rfl⟩
  have e := After.ens (ρ := (σ.withStorage t).withOlds [] σ.net σ.storage) h (h.below hc)
  exact ⟨⟨e.2.2.1, e.1⟩, trivial⟩
/-- **The port's `_update` obligation.** -/
theorem update_obligation_valid : ⊨ᶠ update_obligation := by
  unfold update_obligation; total_contract .nonpayable update_total_supply <;> (sol_symex; sol_close)
/-- **The port's `_mint` obligation.** -/
theorem mint_obligation_valid : ⊨ᶠ mint_obligation := by
  unfold mint_obligation; total_contract .nonpayable (total_rets mint_total)
  · sol_symex; sol_close
  · unfold mintEns mintFrame; sol_symex
    -- `sol_close` runs out of heartbeats here; evaluated, the goal is the clauses assumed.
    sol_close_unwrap_th; intro σ; sol_close_eval; sol_close_landed
    intros; and_intros <;> assumption

/-! ## Control -/
/-- `mintReq` without the cap. -/
def uncappedReq : Fml ERC20Capped [.val .uint, .val .uint] :=
  cdlIn![uint se1, uint se2]{
    se1 != 0 ∧ _totalSupply <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 }
/-- `_mint(1, 1)` with `_cap == _totalSupply == 5`. -/
theorem atCap : ∃ σ : State ERC20Capped [.val .uint, .val .uint],
    cap σ.storage = 5 ∧ sup σ.storage = 5 ∧ σ.env = ((⟨1, rfl⟩ : Word), (⟨1, rfl⟩ : Word), ()) := by
  let σ := State.init ERC20Capped
  obtain ⟨s, hs⟩ := Storage.save_of_find (find_word σ.storage (p := capRef) rfl) (.prim ⟨5, rfl⟩)
  obtain ⟨t, ht⟩ := Storage.save_of_find (find_word s (p := supRef) rfl) (.prim ⟨5, rfl⟩)
  exact ⟨(σ.withStorage t).withEnv (Δ := [.val .uint, .val .uint]) (⟨1, rfl⟩, ⟨1, rfl⟩, ()),
    (save_supply ht).1.trans (read_save hs), (save_supply ht).2.1, rfl⟩
/-- Without the cap in `requires` there is no total specification of `_mint`, whatever it ensures:
at the cap the clause holds and the call reverts. -/
theorem mint_uncapped_not_total (ens frame : Fml ERC20Capped (Olds ++ [.val .uint, .val .uint])) :
    ¬ TotalSpec (call_part% 1 mintCall) (call_part% 2 mintCall) uncappedReq ens frame := by
  obtain ⟨σ, hk, hs, he⟩ := atCap; have R := Is.var σ v₁; have A := Is.var σ v₀
  have hr : (TEnv.get v₁ σ.env : Word).val = 1 := by rw [he]; rfl
  have ha : (TEnv.get v₀ σ.env : Word).val = 1 := by rw [he]; rfl
  refine TotalSpec.not_of_reverts σ ⟨mt (R.eq (.zero σ)).1 (by omega), ((Is.sup σ σ.storage (.app0 .storage)).le
    ((Is.max σ).sub A (by omega))).2 (by omega)⟩ ⟨_, (mint_ends σ).reverts ?_, .inl rfl⟩
  rintro ⟨h, h', -⟩; have := (h' rfl).2; rw [if_neg h] at this; omega

-- The specifications, the obligations and the control rest on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [``update_total, ``mint_total, ``update_obligation_valid, ``mint_obligation_valid,
      ``mint_uncapped_not_total] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.CappedSupply
