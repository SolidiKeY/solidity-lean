import Solidity.Calculus.TailMode
import Solidity.Examples.SolkeyOpen.SolcLoops
import Solidity.Examples.TotalSpecs.Support
import Solidity.Theory.Bridge.Denote

/-!
# Nested push loops, by one loop lemma

`pushLoop_run`: a loop that pushes once per turn onto the array at a fixed storage path returns
with exactly one element more per turn, where a `uint` counts them, and keeps every location outside
that array, by induction on the number of turns.  It gives the pushes of two `SolcLoops` functions without unrolling them:

* `pushNoArgs2dLoop`, whose `43` pushes go through a storage pointer to `array2d[0]`
  (`pointerPushes_run`).  Its obligation is **not valid** in every storage
  (`pushNoArgs2dLoop_not_valid`) and valid from clean array tails (`pushNoArgs2dLoop_valid_clean`);
* `multiArrayFillByPushLoops`, with one loop at each of three nesting levels.  Its obligation is
  valid in every storage (`multiArrayFillByPushLoops_valid`).

An empty `push()` of a reference type exposes the slot past the live end as it is (as solc does),
so the lemmas carry the length `k` which that slot already has.  With `k` old elements in the slot
`array2d[0]` the pointer's array ends at `k + 43`, and `assert(ll == 43)` fails unless `k = 0`;
where no `uint` counts `k + 43` elements the loop runs out of gas.  `pointerBody_returns_iff` is the
exact condition for a return.  `multiArrayFillByPushLoops` returns under its `require` alone
(`fillBody_returns`): its guards read the lengths, which end at least at `4` and `5`, and at exactly
`3`, `4` and `5` from clean tails (`fillLoops_clean`).

The validity is semantic: these are statements about the typed run.  The strategy still derives
neither box (`Examples/SolkeyOpen/SolcLoops.lean`).

The control `oneFewerBody_reverts` drops one push: from clean tails `pointer[index]` is then
out of bounds.
-/

namespace Solidity.Examples.TotalSpecs.OpenPushLoops

open Solidity.Examples.SolkeyOpen.SolcLoops

variable {C : Contract} {Γ Γ₁ : Ctx} {E : Ty}

/-! ## The storage a push leaves -/

/-- The dynamic array at `r` is there and has `n` live elements. -/
def LenIs (s : Storage C) (r : SRef C (.ref (.array E))) (n : Nat) : Prop :=
  s.obs.has (.ref r) = true ∧ s.obs.len (.ref r) = n

/-- `s'` differs from `s` only at the array `r`: every location not below `r` (its own
ancestors among them) has the same word, the same length and is there or not as before.
Where the elements are references, every length below an element, along no mapping key, is
kept too: a push exposes the slot past the live end as it is. -/
structure OnlyArray (r : SRef C (.ref (.array E))) (s s' : Storage C) : Prop where
  word : ∀ {P : PrimTy} (q : SLoc C (.prim P)), ObsLoc.strip? (.ref r) q = none →
    s'.obs.word q = s.obs.word q
  len : ∀ {F : Ty} (q : SLoc C (.ref (.array F))), ObsLoc.strip? (.ref r) q = none →
    s'.obs.len q = s.obs.len q
  has : ∀ {U : Ty} (q : SLoc C U), ObsLoc.strip? (.ref r) q = none → s'.obs.has q = s.obs.has q
  slot : E.isPrimitive = false → ∀ {F : Ty} (i : PrimTy.uint.Denote) (p : Path E (.ref (.array F))),
    p.KeyFree → s'.obs.len (.ref (r.append (.at i p))) = s.obs.len (.ref (r.append (.at i p)))

theorem OnlyArray.refl (r : SRef C (.ref (.array E))) (s : Storage C) : OnlyArray r s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem OnlyArray.trans {r : SRef C (.ref (.array E))} {s₁ s₂ s₃ : Storage C}
    (h : OnlyArray r s₁ s₂) (h' : OnlyArray r s₂ s₃) : OnlyArray r s₁ s₃ :=
  ⟨fun q hq => (h'.word q hq).trans (h.word q hq), fun q hq => (h'.len q hq).trans (h.len q hq),
    fun q hq => (h'.has q hq).trans (h.has q hq),
    fun hE _ i p hp => (h'.slot hE i p hp).trans (h.slot hE i p hp)⟩

theorem OnlyArray.lenIs {F : Ty} {r : SRef C (.ref (.array E))} {s s' : Storage C}
    (h : OnlyArray r s s') {q : SRef C (.ref (.array F))} {n : Nat} (hq : LenIs s q n)
    (ho : ObsLoc.strip? (SLoc.ref r) (SLoc.ref q) = none) : LenIs s' q n :=
  ⟨(h.has _ ho).trans hq.1, (h.len _ ho).trans hq.2⟩

theorem has_iff {U : Ty} {s : Storage C} {r : SRef C U} :
    s.obs.has (.ref r) = true ↔ ∃ v, s.find r = some v := by
  rw [Decide.has_obs, Option.isSome_iff_exists]

theorem lenIs_iff {s : Storage C} {r : SRef C (.ref (.array E))} {n : Nat} :
    LenIs s r n ↔ ∃ (e : SVec E n) (sh : SList E) (h : n < 2 ^ 256),
      s.find r = some (.array e sh h) := by
  constructor
  · rintro ⟨h, hn⟩
    obtain ⟨v, hv⟩ := has_iff.1 h
    rw [Storage.obs_len_ref_some hv] at hn
    cases v with
    | array e sh h => cases hn; exact ⟨e, sh, h, hv⟩
  · rintro ⟨e, sh, h, hv⟩
    exact ⟨has_iff.2 ⟨_, hv⟩, Storage.obs_len_ref_some hv⟩

theorem LenIs.lt {s : Storage C} {r : SRef C (.ref (.array E))} {n : Nat} (h : LenIs s r n) :
    n < 2 ^ 256 :=
  let ⟨_, _, h, _⟩ := lenIs_iff.1 h; h

theorem LenIs.len {s : Storage C} {r : SRef C (.ref (.array E))} {n : Nat} (h : LenIs s r n) :
    s.len r = some (lenU n h.lt) := by
  obtain ⟨e, sh, _, hv⟩ := lenIs_iff.1 h
  simp only [Storage.len, hv, Option.bind_eq_bind, Option.bind_some, SVal.view_array]

/-- `r[i]` is in bounds, and there. -/
theorem LenIs.index {s : Storage C} {r : SRef C (.ref (.array E))} {n : Nat} (h : LenIs s r n)
    {i : PrimTy.uint.Denote} (hi : i.1.toNat < n) :
    s.checkIndex r (.arr .dyn) i = some () ∧
      s.obs.has (.ref (r.index (.arr .dyn) i)) = true := by
  obtain ⟨e, sh, hn, hv⟩ := lenIs_iff.1 h
  refine ⟨?_, ?_⟩
  · simp only [Storage.checkIndex, hv, Option.bind_eq_bind, Option.bind_some]
    exact if_pos hi
  · rw [Storage.find, SVal.find_eq_findM] at hv
    rw [show r.index (.arr .dyn) i = r.append (.at i .nil) from
      congrArg r.append (Path.index_dyn i), Storage.obs_has_ref, SVal.obs_has]
    show Option.isSome ((s.get r.hroot).findM (r.path.append (.at i .nil))) = true
    rw [SVal.findM_append, hv, Option.bind_some, SVal.findM_at_nil,
      List.getElem?_append_left (by rw [SVec.length_toList]; exact hi),
      List.getElem?_eq_getElem (by rw [SVec.length_toList]; exact hi)]
    rfl

theorem LenIs.index_none {s : Storage C} {r : SRef C (.ref (.array E))} {n : Nat}
    (h : LenIs s r n) {i : PrimTy.uint.Denote} (hi : n ≤ i.1.toNat) :
    s.checkIndex r (.arr .dyn) i = none := by
  obtain ⟨e, sh, hn, hv⟩ := lenIs_iff.1 h
  simp only [Storage.checkIndex, hv, Option.bind_eq_bind, Option.bind_some]
  exact if_neg (Nat.not_lt.2 hi)

theorem extendA_len (a : TVal (.ref (.array E))) : (TVal.extendA a).len .nil = a.len .nil + 1 := by
  unfold TVal.extendA; split <;> rfl

/-- An empty push of an element of reference type changes no length below an element. -/
theorem extendA_slot (hE : E.isPrimitive = false) {F : Ty} (a : TVal (.ref (.array E)))
    (i : PrimTy.uint.Denote) (p : Path E (.ref (.array F))) (hp : p.KeyFree)
    (ha : a.has (.at i .nil) = false → a.len (.at i p) = 0) :
    (TVal.extendA a).len (.at i p) = a.len (.at i p) := by
  unfold TVal.extendA
  split
  · rename_i h
    have h : a.has (.at (uintOfNat (a.len .nil)) .nil) = false := by
      simpa only [hE, Bool.false_or, Bool.not_eq_true'] using h
    show (a.save (.at (uintOfNat (a.len .nil)) .nil) _).len (.at i p) = _
    simp only [Obs.save, ObsLoc.strip?_path, Path.strip?]
    by_cases hi : uintOfNat (a.len .nil) = i
    · subst hi
      simp only [if_true]
      rw [ha h, SVal.obs_len]
      cases hw : (SVal.dflt E).findM p with
      | none => rfl
      | some w =>
        have hd := SVal.ordinaryDefault_findM _ p (SVal.dflt_ordinaryDefault E) hp w hw
        cases w with
        | array e sh hn => exact ((SVal.ordinaryDefault_array e sh hn).1 hd).1
    · simp only [hi, if_false]
  · rfl

/-- `r.push()` on `n` live elements: one more, where a `uint` counts them. -/
theorem LenIs.push {s : Storage C} {r : SRef C (.ref (.array E))} {n : Nat} (h : LenIs s r n) :
    (n + 1 < 2 ^ 256 → s.full r = false ∧
      ∃ s', s.push r some = some s' ∧ LenIs s' r (n + 1) ∧ OnlyArray r s s') ∧
    (2 ^ 256 ≤ n + 1 → s.full r = true) := by
  obtain ⟨e, sh, hn, hv⟩ := lenIs_iff.1 h
  constructor
  · intro hlt
    have hf : s.full r = false := by
      simp only [Storage.full, hv, SVal.view_array, hlt, decide_true, Bool.not_true]
    have ⟨s', hs⟩ : ∃ s', s.push r some = some s' := Option.isSome_iff_exists.1 (by
      rw [Decide.Storage.push_isSome _ _ _ fun _ => rfl, h.1, h.2, decide_eq_true hlt]; rfl)
    have ho := Storage.obs_push_slot hs
    have hr : ObsLoc.strip? (SLoc.ref r) (SLoc.ref r) = some Path.nil := by
      have := ObsLoc.strip?_app (SLoc.ref r) .nil
      rwa [ObsLoc.app_nil] at this
    refine ⟨hf, s', hs, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · obtain ⟨_, _, _, _, _, _, _, _, hs'⟩ := Storage.push_some hs
      exact has_iff.2 ⟨_, Storage.find_save_same hs'⟩
    · rw [ho]
      simp only [Obs.extend, Obs.save, hr]
      rw [extendA_len, Obs.find_len, ObsLoc.app_nil, h.2]
    · intro P q hq; rw [ho]; simp only [Obs.extend, Obs.save, hq]
    · intro P q hq; rw [ho]; simp only [Obs.extend, Obs.save, hq]
    · intro P q hq; rw [ho]; simp only [Obs.extend, Obs.save, hq]
    · intro hE F i p hp
      have hi : ObsLoc.strip? (SLoc.ref r) (SLoc.ref (r.append (.at i p))) = some (.at i p) :=
        ObsLoc.strip?_app (SLoc.ref r) (.at i p)
      rw [ho]
      simp only [Obs.extend, Obs.save, hi]
      refine extendA_slot hE _ i p hp fun hj => ?_
      rw [Storage.obs_find_some hv] at hj ⊢
      rw [SVal.obs_has, SVal.findM_at_nil] at hj
      rw [SVal.obs_len, SVal.findM_at',
        Option.isSome_eq_false_iff.1 hj |> Option.isNone_iff_eq_none.1]
      rfl
  · intro hle
    simp only [Storage.full, hv, SVal.view_array, Nat.not_lt.2 hle, decide_false, Bool.not_false]

/-! ## One lemma for every push loop -/

theorem runSt_push {b : SPath C Γ (.array E)} {r : SRef C (.ref (.array E))} {hd} {σ : State C Γ}
    (hb : b.resolveT σ = .ok r) :
    (σ.storage.full r = true → Stmt.runSt σ (.push b none hd) = .error .exhausted) ∧
    ∀ s, σ.storage.full r = false → σ.storage.push r some = some s →
      Stmt.runSt σ (.push b none hd) = .ok (σ.withStorage s) := by
  constructor
  · intro hf
    show (TRun.push b none σ).map _ = _
    simp only [TRun.push, hb, ok_bind, pure, Except.pure, hf, if_true]; rfl
  · intro s hf hs
    show (TRun.push b none σ).map _ = _
    simp only [TRun.push, hb, ok_bind, pure, Except.pure, hf, Bool.false_eq_true, if_false,
      Option.getD_none, show (fun slot : SVal E => some slot) = some from rfl, hs, TRes.ofOpt]
    rfl

/-- **A loop that pushes once per turn**, by induction on the number `t` of turns left.
`J t τ` is what holds with `t` turns to go: it decides the guard, and a turn from `J (t + 1)`
pushes onto the array at `r` (or exhausts where that array is full) and leaves `J t`.  From `n`
live elements the loop returns with exactly `n + t`, every location outside the array kept,
where a `uint` counts them; it exhausts where none does. -/
theorem pushLoop_run (a : LoopAnn C Γ) (c : Val C Γ .bool) (body : Prog C Γ Γ₁)
    (r : SRef C (.ref (.array E))) (J : Nat → State C Γ → Prop)
    (guard : ∀ t τ, J t τ → c.evalT τ = .ok (decide (0 < t)))
    (turn : ∀ t τ, J (t + 1) τ →
      (τ.storage.full r = true → Prog.runSt τ body = .error .exhausted) ∧
      ∀ s, τ.storage.full r = false → τ.storage.push r some = some s →
        ∃ τ', Prog.runSt τ body = .ok τ' ∧ τ'.storage = s ∧ J t (τ'.drop body.ext)) :
    ∀ (t : Nat) (σ : State C Γ) (n : Nat), J t σ → LenIs σ.storage r n →
      (n + t < 2 ^ 256 → ∃ τ, Stmt.runSt σ (.loop a c body) = .ok τ ∧ J 0 τ ∧
        LenIs τ.storage r (n + t) ∧ OnlyArray r σ.storage τ.storage) ∧
      (2 ^ 256 ≤ n + t → Stmt.runSt σ (.loop a c body) = .error .exhausted)
  | 0, σ, n, hJ, hn => by
    refine ⟨fun _ => ⟨σ, ?_, hJ, hn, .refl r _⟩, fun h => absurd hn.lt (Nat.not_lt.2 h)⟩
    rw [Stmt.runSt_loop_unfold, guard 0 σ hJ]; rfl
  | t + 1, σ, n, hJ, hn => by
    have hu : Stmt.runSt σ (.loop a c body) = ((Prog.runSt σ body).map (State.drop body.ext)).bind
        fun τ => Stmt.runSt τ (.loop a c body) := by
      rw [Stmt.runSt_loop_unfold, guard _ σ hJ, decide_eq_true (Nat.succ_pos t)]; rfl
    rw [hu]
    by_cases hc : n + 1 < 2 ^ 256
    · obtain ⟨hf, s, hs, hs', ho⟩ := hn.push.1 hc
      obtain ⟨τ, hτ, rfl, hJ'⟩ := (turn t σ hJ).2 s hf hs
      rw [hτ]
      have ih := pushLoop_run a c body r J guard turn t (τ.drop body.ext) (n + 1) hJ' hs'
      rw [show n + (t + 1) = n + 1 + t by omega]
      refine ⟨fun h => ?_, ih.2⟩
      obtain ⟨υ, h₁, h₂, h₃, h₄⟩ := ih.1 h
      exact ⟨υ, h₁, h₂, h₃, ho.trans h₄⟩
    · refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
      rw [(turn t σ hJ).1 (hn.push.2 (Nat.not_lt.1 hc))]; rfl

/-! ## A loop on a counter -/

theorem evalT_len {b : SPath C Γ (.array E)} {r : SRef C (.ref (.array E))} {σ : State C Γ}
    {n : Nat} (hb : b.resolveT σ = .ok r) (hn : LenIs σ.storage r n) :
    (Val.len b rfl).evalT σ = .ok (lenU n hn.lt) := by
  simp only [Val.evalT, hb, ok_bind, hn.len, TRes.ofOpt]; rfl

/-- `b.length == 0` -/
theorem evalT_empty {b : SPath C Γ (.array E)} {r : SRef C (.ref (.array E))} {σ : State C Γ}
    {n : Nat} (hb : b.resolveT σ = .ok r) (hn : LenIs σ.storage r n) :
    (Val.binop .eqB rfl rfl (.len b rfl) (.simple (.lit 0 rfl))).evalT σ =
      .ok (decide (n = 0)) := by
  show ((Val.len b rfl).evalT σ >>= fun x => _) = _
  rw [evalT_len hb hn]
  show Except.ok (decide ((n : Int) = 0)) = _
  congr 1; apply decide_eq_decide.2; omega

theorem set_get {H : HTy} {t : LTy} : {Γ : Ctx} → (i : Idx Γ t) → (e : TEnv C H Γ) →
    TEnv.set i (TEnv.get i e) e = e
  | _, .here, _ => rfl
  | _, .there i, e => congrArg (e.1, ·) (set_get i e.2)

/-- **A guard on a counter**: `for (; c; ++i) { b.push(); }` where `c` says `i < n`, from `k` live
elements and `i = 0`, returns with `k + n` live elements and `i = n`; where a `uint` counts no
`k + n` elements it exhausts. -/
theorem forCounter_run {a : LoopAnn C Γ} {c : Val C Γ .bool} {b : SPath C Γ (.array E)}
    {i : Idx Γ (.val .uint)} {hd hi} {n : Nat} {hn : n < 2 ^ 256}
    {r : SRef C (.ref (.array E))} {σ : State C Γ} {k : Nat} (hk : LenIs σ.storage r k)
    (h0 : TEnv.get i σ.env = PrimTy.dflt .uint)
    (hc : ∀ s (v : PrimTy.uint.Denote),
      c.evalT ((σ.withStorage s).setLocal i v) = .ok (decide (v.1.toNat < n)))
    (hb : ∀ s v, OnlyArray r σ.storage s → b.resolveT ((σ.withStorage s).setLocal i v) = .ok r) :
    (k + n < 2 ^ 256 → ∃ s, Stmt.runSt σ (.loop a c (.cons (.push b none hd)
        (.cons (.incDec .preInc hi (.local i)) .nil))) =
          .ok ((σ.withStorage s).setLocal i (lenU n hn)) ∧
        LenIs s r (k + n) ∧ OnlyArray r σ.storage s) ∧
    (2 ^ 256 ≤ k + n → Stmt.runSt σ (.loop a c (.cons (.push b none hd)
        (.cons (.incDec .preInc hi (.local i)) .nil))) = .error .exhausted) := by
  have hnn := fun v : PrimTy.uint.Denote => PrimTy.uint_nonneg v
  have H := pushLoop_run a c
    (.cons (.push b none hd) (.cons (.incDec .preInc hi (.local i)) .nil)) r
    (fun t τ => ∃ s v, τ = (σ.withStorage s).setLocal i v ∧ OnlyArray r σ.storage s ∧
      LenIs s r (k + v.1.toNat) ∧ v.1.toNat + t = n)
    (by
      rintro t _ ⟨s, v, rfl, ho, hj, hj₁⟩
      rw [hc]
      congr 1; apply decide_eq_decide.2; omega)
    (by
      rintro t _ ⟨s, v, rfl, ho, hj, hj₁⟩
      have hp := runSt_push (hd := hd) (hb s v ho)
      have hv := hnn v
      have hw : (lenU (v.1.toNat + 1) (by omega)).1.toNat = v.1.toNat + 1 := by
        simp only [lenU, Int.toNat_natCast]
      refine ⟨fun hf => ?_, fun s' hf hs => ⟨(σ.withStorage s').setLocal i
        (lenU (v.1.toNat + 1) (by omega)), ?_, rfl, s', _, rfl, ?_, ?_, ?_⟩⟩
      · rw [Prog.runSt_cons, hp.1 hf]; rfl
      · rw [Prog.runSt_cons, hp.2 s' hf hs]
        show Prog.runSt ((σ.withStorage s').setLocal i v) _ = _
        have hb : bumpT .preInc .uint
            (PrimTy.key (TEnv.get i ((σ.withStorage s').setLocal i v).env)) =
              some (lenU (v.1.toNat + 1) (by omega)) := by
          rw [State.get_setLocal]
          have he : v.1 + 1 = ((v.1.toNat + 1 : Nat) : Int) := by omega
          show PrimTy.ofInt? .uint (v.1 + 1) = _
          have hl : v.1.toNat + 1 < 2 ^ 256 := by omega
          rw [he]
          simp only [PrimTy.ofInt?, lenU_inRange hl, dite_true, lenU]
        rw [Prog.runSt_cons, Stmt.runSt]
        show ((TRun.incDec .preInc (.local i) _).map _).bind _ = _
        simp only [TRun.incDec, OpLoc.bumpT, hb, TRes.ofOpt, ok_bind, pure, Except.pure]
        exact congrArg Except.ok (State.setLocal_setLocal (σ.withStorage s') i v _)
      all_goals
        have hc : k + v.1.toNat + 1 < 2 ^ 256 := Nat.not_le.1 fun h => by
          cases (hj.push.2 h).symm.trans hf
        obtain ⟨_, s₁, hs₁, hl, ho'⟩ := hj.push.1 hc
        cases hs.symm.trans hs₁
      · exact ho.trans ho'
      · rw [hw]; exact hl
      · rw [hw]; omega)
    n σ k ⟨σ.storage, PrimTy.dflt .uint, by
      rw [← h0]; exact congrArg (fun e => { σ with env := e }) (set_get i σ.env).symm,
      .refl r _, hk, Nat.zero_add n⟩ hk
  refine ⟨fun h => ?_, H.2⟩
  obtain ⟨τ, h₁, ⟨s, v, rfl, ho, hj, hj₁⟩, -, -⟩ := H.1 h
  have hv : v = lenU n hn := Subtype.ext (by have := hnn v; simp only [lenU]; omega)
  subst hv
  exact ⟨s, h₁, by simpa only [lenU, Int.toNat_natCast] using hj, ho⟩

/-! ## Statements around the loops -/

theorem save_of_has {U : Ty} {s : Storage C} {r : SRef C U} (h : s.obs.has (.ref r) = true)
    (v : SVal U) : ∃ s', s.save r v = some s' :=
  Option.isSome_iff_exists.1 (by rw [Decide.Storage.save_isSome, ← Decide.has_obs, h])

/-- A save elsewhere keeps an array's length. -/
theorem LenIs.save {U : Ty} {s s' : Storage C} {r : SRef C U} {v : SVal U}
    {q : SRef C (.ref (.array E))} {n : Nat} (h : LenIs s q n) (hs : s.save r v = some s')
    (ho : ObsLoc.strip? (SLoc.ref r) (SLoc.ref q) = none) : LenIs s' q n := by
  have e := Storage.obs_save hs
  exact ⟨by rw [e]; simp only [Obs.save, ho]; exact h.1,
    by rw [e]; simp only [Obs.save, ho]; exact h.2⟩

theorem evalT_lit {p : PrimTy} {n : Int} {h : p.inRange n = true} {σ : State C Γ} :
    (Val.simple (C := C) (.lit n h)).evalT σ = .ok (PrimTy.ofLit p n h) := rfl

theorem resolve_loc {T : Ty} {l : Loc C Γ T} {σ : State C Γ} {x : TRes (SRef C T)}
    (h : l.resolveT σ = x) : (SPath.loc l).resolveT σ = x := h

theorem resolve_index {b : SPath C Γ (.array E)} {i : Val C Γ .uint} {σ : State C Γ}
    {r : SRef C (.ref (.array E))} {n : Nat} {v : PrimTy.uint.Denote} (hb : b.resolveT σ = .ok r)
    (hi : i.evalT σ = .ok v) (hn : LenIs σ.storage r n) (hv : v.1.toNat < n)
    {q : SRef C E} (e : r.index (.arr .dyn) v = q := by rfl) :
    (Loc.index (.arr .dyn) b i).resolveT σ = .ok q := by
  subst e
  simp only [Loc.resolveT, hb, hi, ok_bind, (hn.index hv).1, TRes.ofOpt]; rfl

theorem resolve_field {S f : Name} {T : Ty} {b : SPath C Γ (.struct S)} {σ : State C Γ}
    {r : SRef C (.ref (.struct S))} {h : C.fieldType S f = some T} (hb : b.resolveT σ = .ok r)
    {q : SRef C T} (e : r.field h = q := by rfl) :
    (Loc.field b f h).resolveT σ = .ok q := by
  subst e
  simp only [Loc.resolveT, hb, ok_bind]; rfl

/-- `l = v;` at a word that is there stores `v`. -/
theorem runSt_assign {p : PrimTy} {l : Loc C Γ (.prim p)} {e : Val C Γ p} {σ : State C Γ}
    {r : SRef C (.prim p)} {v : p.Denote} (hl : l.resolveT σ = .ok r) (he : e.evalT σ = .ok v)
    (hr : σ.storage.obs.has (.ref r) = true) :
    ∃ s, σ.storage.save r (.prim v) = some s ∧
      Stmt.runSt σ (.assign l (.val e)) = .ok (σ.withStorage s) := by
  obtain ⟨s, hs⟩ := save_of_has hr (.prim v)
  refine ⟨s, hs, ?_⟩
  show (TRun.assign l (.val e) σ).map _ = _
  simp only [TRun.assign, Src.valueT, he, hl, ok_bind, pure, Except.pure, Storage.write,
    SVal.isPrim, Ty.isPrimitive, if_true, hs, TRes.ofOpt]
  rfl

theorem evalT_read {p : PrimTy} {l : Loc C Γ (.prim p)} {σ : State C Γ} {r : SRef C (.prim p)}
    {v : p.Denote} (hl : l.resolveT σ = .ok r) (hr : σ.storage.find r = some (.prim v)) :
    (Val.read l).evalT σ = .ok v := by
  simp only [Val.evalT, hl, ok_bind, hr, TRes.ofOpt]; rfl

/-- `T storage x = b.push();` on an empty array: `x` names its slot `0`. -/
theorem runSt_declPush {R : RefTy} {x : Var} {b : SPath C Γ (.array (.ref R))} {hd}
    {σ : State C Γ} {r : SRef C (.ref (.array (.ref R)))} (hb : b.resolveT σ = .ok r)
    (hn : LenIs σ.storage r 0) :
    ∃ s, LenIs s r 1 ∧ OnlyArray r σ.storage s ∧
      Stmt.runSt σ (.declStorage R x (some (.push b hd))) = .ok ((σ.withStorage s).push
        (t := .alias R) (some (r.index (.arr .dyn) (PrimTy.ofLit .uint 0 rfl)))) := by
  obtain ⟨hf, s, hs, hl, ho⟩ := hn.push.1 (by decide)
  refine ⟨s, hl, ho, ?_⟩
  obtain ⟨⟨s', v⟩, hp, rfl⟩ := Option.map_eq_some_iff.1 ((Storage.pushPlace_fst _ _).trans hs)
  obtain ⟨u, hu, hv⟩ := Storage.pushPlace_len hp
  have hv : v = PrimTy.ofLit .uint 0 rfl := Subtype.ext (by
    rw [hl.len] at hu
    cases hu
    simp only [lenU] at hv
    show v.1 = 0
    omega)
  subst hv
  show (TRun.declStorage R (some (.push b hd)) σ).map (·.st) = _
  simp only [TRun.declStorage, ARhs.evalT, hb, ok_bind, hf, Bool.false_eq_true, if_false, hp,
    TRes.ofOpt]
  rfl

theorem runSt_assert {c : Val C Γ .bool} {σ : State C Γ} {b : Bool} (h : c.evalT σ = .ok b)
    (P : Prog C Γ Γ₁) :
    Prog.runSt σ (.cons (.assert c) P) = if b then Prog.runSt σ P else .error .panic := by
  rw [Prog.runSt_cons]
  show ((TRun.assert c σ).map (·.st)).bind _ = _
  simp only [TRun.assert, h]
  cases b <;> rfl

/-! ## `pushNoArgs2dLoop` -/

section Pointer

unseal Path.append Path.index

/-- `uint[][] array2d;` -/
abbrev Array2d (C : Contract) : Prop :=
  C.rootType "array2d" = some (.ref (.array (.ref (.array (.prim .uint)))))

abbrev arrP (h : Array2d C) : SPath C Γ (.array (.ref (.array (.prim .uint)))) :=
  .loc (.root "array2d" h)
abbrev arrR (h : Array2d C) : SRef C (.ref (.array (.ref (.array (.prim .uint))))) :=
  .ofRoot "array2d" h
/-- `array2d[0]`, which `pointer` names. -/
abbrev slotR (h : Array2d C) : SRef C (.ref (.array (.prim .uint))) :=
  ⟨"array2d", h, .at (PrimTy.ofLit .uint 0 rfl) .nil⟩

/-- The state with `pointer` and `i` declared. -/
abbrev entered (h : Array2d C) (σ : State C Γ) (s : Storage C) (v : PrimTy.uint.Denote) :
    State C (.val .uint :: .alias (.array (.prim .uint)) :: Γ) :=
  ((σ.withStorage s).push (t := .alias _) (some (slotR h))).push (t := .val .uint) v

/-- `uint[] storage pointer = array2d.push(); for (uint i = 0; i < n; ++i) { pointer.push(); }`
on an empty `array2d`: `n` pushes through the pointer.  `k` is the length the slot `array2d[0]`
already has: a push of a reference type exposes the slot as it is. -/
theorem pointerPushes_run {h : Array2d C} {σ : State C Γ} {x y : Var} {hd hd' hi} {a}
    {c : Val C (.val .uint :: .alias (.array (.prim .uint)) :: Γ) .bool} {n : Nat}
    (hn : n < 2 ^ 256) (h0 : LenIs σ.storage (arrR h) 0)
    (hc : ∀ s v, c.evalT (entered h σ s v) = .ok (decide (v.1.toNat < n))) {k : Nat}
    (hk : σ.storage.obs.len (.ref (slotR h)) = k) :
    (k + n < 2 ^ 256 → ∃ s, LenIs s (arrR h) 1 ∧ LenIs s (slotR h) (k + n) ∧
      ∀ {Γ'} (P : Prog C _ Γ'), Prog.runSt σ (.cons (.declStorage _ x (some (.push (arrP h) hd)))
        (.cons (.declLocal .uint y (some (.simple (.lit 0 rfl))))
          (.cons (.loop a c (.cons (.push (.alias (.there .here)) none hd')
            (.cons (.incDec .preInc hi (.local .here)) .nil))) P))) =
        Prog.runSt (entered h σ s (lenU n hn)) P) ∧
    (2 ^ 256 ≤ k + n → ∀ {Γ'} (P : Prog C _ Γ'), Prog.runSt σ
      (.cons (.declStorage _ x (some (.push (arrP h) hd)))
        (.cons (.declLocal .uint y (some (.simple (.lit 0 rfl))))
          (.cons (.loop a c (.cons (.push (.alias (.there .here)) none hd')
            (.cons (.incDec .preInc hi (.local .here)) .nil))) P))) = .error .exhausted) := by
  obtain ⟨s, h₁, ho, hr⟩ := runSt_declPush (x := x) (hd := hd) (b := arrP h) (r := arrR h) rfl h0
  have hs : LenIs s (slotR h) k :=
    ⟨(h₁.index (i := PrimTy.ofLit .uint 0 rfl) (by decide)).2,
      (ho.slot rfl (PrimTy.ofLit .uint 0 rfl) .nil trivial).trans hk⟩
  have H := forCounter_run (a := a) (c := c) (b := .alias (.there .here)) (i := .here) (hd := hd')
    (hi := hi) (hn := hn) (σ := entered h σ s (PrimTy.dflt .uint)) hs rfl (fun s v => hc s v)
    (fun _ _ _ => rfl)
  have hd : ∀ {Γ'} (P : Prog C (.val .uint :: _) Γ'), Prog.runSt σ
      (.cons (.declStorage _ x (some (.push (arrP h) hd)))
        (.cons (.declLocal .uint y (some (.simple (.lit 0 rfl)))) P)) =
      Prog.runSt (entered h σ s (PrimTy.dflt .uint)) P := fun P => by
    rw [Prog.runSt_cons, hr]
    exact Prog.runSt_declLocal_cons _ _ _ _ _
  refine ⟨fun hlt => ?_, fun hle _ P => ?_⟩
  · obtain ⟨s', hl, hs', ho'⟩ := H.1 hlt
    refine ⟨s', ho'.lenIs h₁ rfl, hs', fun P => ?_⟩
    rw [hd, Prog.runSt_cons, hl]
    rfl
  · rw [hd, Prog.runSt_cons, H.2 hle]
    rfl

local instance : InContract := ⟨SolcLoops⟩
open scoped Scoped in
/-- The body of `pushNoArgs2dLoop`. -/
def pointerBody := call_part% 2 (dl!{ [ pushNoArgs2dLoop(index, value); ] true } : Fml SolcLoops [])

/-- The arguments of a call `f(i, v)`, as the body finds them. -/
abbrev argsEnv {H : HTy} (i v : PrimTy.uint.Denote) : TEnv C H [.val .uint, .val .uint] :=
  (v, i, ())

/-- The state the call `f(42, 64)` runs the body in. -/
abbrev called (σ : State C []) : State C [.val .uint, .val .uint] :=
  σ.withEnv (argsEnv (PrimTy.ofLit .uint 42 rfl) (PrimTy.ofLit .uint 64 rfl))

/-- **The body of `pushNoArgs2dLoop(42, 64)` on an empty `array2d`**, by the length `k` its slot `0`
has: it returns at `k = 0`, panics at `assert(ll == 43)` where `0 < k` and `k + 43` is a length,
and runs out of gas in the loop elsewhere. -/
theorem pointerBody_run {σ : State SolcLoops []} (h0 : LenIs σ.storage (arrR rfl) 0) {k : Nat}
    (hk : σ.storage.obs.len (.ref (slotR rfl)) = k) :
    (k + 43 < 2 ^ 256 → ∃ τ, Prog.runSt (called σ) pointerBody =
      if k = 0 then .ok τ else .error .panic) ∧
    (2 ^ 256 ≤ k + 43 → Prog.runSt (called σ) pointerBody = .error .exhausted) := by
  have H := pointerPushes_run (h := rfl) (x := .fresh "sp" 3) (y := .fresh "se" 4) (a := .auto)
    (hd := rfl) (hd' := rfl) (hi := rfl) (σ := called σ)
    (c := .binop .le rfl rfl (.simple (.local .here))
      (.simple (.local (.there (.there (.there .here))))))
    (n := 43) (by decide) h0 (fun s v => by
      have := PrimTy.uint_nonneg v
      show Except.ok (decide (v.1 ≤ 42)) = _
      exact congrArg _ (decide_eq_decide.2 (by omega))) hk
  have hreq : ∀ {Γ'} (P : Prog SolcLoops _ Γ'), Prog.runSt (called σ) (.cons (.require
        (.binop .and rfl rfl (.binop .eqB rfl rfl (.simple (.local (.there .here)))
          (.simple (.lit 42 rfl))) (.binop .eqB rfl rfl (.simple (.local .here))
          (.simple (.lit 64 rfl))))) (.cons (.require (.binop .eqB rfl rfl (.len (arrP rfl) rfl)
          (.simple (.lit 0 rfl)))) P)) = Prog.runSt (called σ) P := fun P =>
    (Prog.runSt_require_true rfl _).trans
      (Prog.runSt_require_true (evalT_empty (σ := called σ) (b := arrP rfl) rfl h0) _)
  refine ⟨fun hlt => ?_, fun hle => (hreq _).trans (H.2 hle _)⟩
  obtain ⟨s, h₁, hs, hl⟩ := H.1 hlt
  let σ₁ := entered rfl (called σ) s (lenU 43 (by decide))
  obtain ⟨s₁, hs₁, ha⟩ := runSt_assign (σ := σ₁)
    (l := .index (.arr .dyn) (.alias (.there .here))
      (.simple (.local (.there (.there (.there .here))))))
    (e := .simple (.local (.there (.there .here))))
    (resolve_index (v := PrimTy.ofLit .uint 42 rfl) (r := slotR rfl) rfl rfl hs
      (show 42 < k + 43 by omega)) rfl
    (hs.index (i := PrimTy.ofLit .uint 42 rfl) (show 42 < k + 43 by omega)).2
  have h₂ : LenIs s₁ (arrR rfl) 1 := h₁.save hs₁ rfl
  have h₃ : LenIs s₁ (slotR rfl) (k + 43) := hs.save hs₁ rfl
  have hr : ∀ {Γ} (τ : State SolcLoops Γ), τ.storage = s₁ → (SPath.loc (.index (.arr .dyn)
      (arrP rfl) (.simple (.lit 0 rfl)))).resolveT τ = .ok (slotR rfl) := fun τ h =>
    resolve_loc (resolve_index (b := arrP rfl) rfl evalT_lit (h ▸ h₂) (by decide))
  let σ₂ := (σ₁.withStorage s₁).push (t := .val .uint) (lenU 1 h₂.lt)
  let σ₃ := σ₂.push (t := .val .uint) (lenU (k + 43) h₃.lt)
  let σ₄ := σ₃.push (t := .val .uint) (PrimTy.ofLit .uint 64 rfl)
  refine ⟨σ₄, (hreq _).trans ((hl _).trans ?_)⟩
  rw [Prog.runSt_cons, ha]
  show Prog.runSt (σ₁.withStorage s₁) _ = _
  rw [Prog.runSt_declLocal_cons, evalT_len (b := arrP rfl) rfl h₂]
  show Prog.runSt σ₂ _ = _
  rw [Prog.runSt_declLocal_cons, evalT_len (hr σ₂ rfl) h₃]
  show Prog.runSt σ₃ _ = _
  rw [Prog.runSt_declLocal_cons, evalT_read (resolve_index
    (v := PrimTy.ofLit .uint 42 rfl) (hr σ₃ rfl) evalT_lit h₃
    (show 42 < k + 43 by omega)) (Storage.find_save_same hs₁)]
  show Prog.runSt σ₄ _ = _
  have h₄₃ : (Val.binop .eqB rfl rfl (.simple (.local (.there .here)))
      (.simple (.lit 43 rfl))).evalT σ₄ = .ok (decide (k = 0)) := by
    show Except.ok (decide (((k + 43 : Nat) : Int) = 43)) = _
    exact congrArg _ (decide_eq_decide.2 (by omega))
  rw [runSt_assert (b := true) rfl, if_pos rfl, runSt_assert h₄₃]
  by_cases h : k = 0
  · rw [if_pos (decide_eq_true h), if_pos h]
    exact (runSt_assert (b := true) rfl _).trans (if_pos rfl)
  · rw [if_neg (by simpa using h), if_neg h]

/-- Where a `require` fails the body reverts. -/
theorem pointerBody_reverts {σ : State SolcLoops []} {i v : PrimTy.uint.Denote}
    (h : ¬ (i.1 = 42 ∧ v.1 = 64 ∧ LenIs σ.storage (arrR rfl) 0)) :
    Prog.runSt (σ.withEnv (argsEnv i v)) pointerBody =
      .error .revert := by
  have hc : (Val.binop .and rfl rfl (.binop .eqB rfl rfl (.simple (.local (.there .here)))
      (.simple (.lit 42 rfl))) (.binop .eqB rfl rfl (.simple (.local .here))
      (.simple (.lit 64 rfl)))).evalT (σ.withEnv (argsEnv i v)) =
        .ok (decide (i.1 = 42 ∧ v.1 = 64)) := by
    rw [Bool.decide_and]
    show (Except.ok (decide (i.1 = 42)) >>= fun b => _) = _
    cases decide (i.1 = 42) <;> rfl
  by_cases h' : i.1 = 42 ∧ v.1 = 64
  · refine (Prog.runSt_require_true (hc.trans (congrArg _ (decide_eq_true h'))) _).trans
      (Prog.runSt_require_false ((evalT_empty (σ := σ.withEnv (argsEnv i v)) (b := arrP rfl)
        (r := arrR rfl) rfl ⟨Decide.has_root _ _ rfl, rfl⟩).trans
          (congrArg _ (decide_eq_false fun e => h ⟨h'.1, h'.2, Decide.has_root _ _ rfl, e⟩))) _)
  · exact Prog.runSt_require_false (hc.trans (congrArg _ (decide_eq_false h'))) _

/-- **When `pushNoArgs2dLoop(i, v)` returns**: exactly at the arguments and the empty `array2d` of
its `require`s, the slot `0` past the end of `array2d` holding no old length. -/
theorem pointerBody_returns_iff {σ : State SolcLoops []} {i v : PrimTy.uint.Denote} :
    (∃ τ, Prog.runSt (σ.withEnv (argsEnv i v))
      pointerBody = .ok τ) ↔ i.1 = 42 ∧ v.1 = 64 ∧ LenIs σ.storage (arrR rfl) 0 ∧
        σ.storage.obs.len (.ref (slotR rfl)) = 0 := by
  by_cases h : i.1 = 42 ∧ v.1 = 64 ∧ LenIs σ.storage (arrR rfl) 0
  · obtain ⟨hi, hv, h0⟩ := h
    cases Subtype.ext (a2 := PrimTy.ofLit .uint 42 rfl) hi
    cases Subtype.ext (a2 := PrimTy.ofLit .uint 64 rfl) hv
    obtain ⟨H, H'⟩ := pointerBody_run h0 rfl
    refine ⟨fun ⟨τ, hτ⟩ => ⟨rfl, rfl, h0, ?_⟩, fun h => ?_⟩
    · refine Classical.byContradiction fun hk => ?_
      by_cases hlt : σ.storage.obs.len (.ref (slotR rfl)) + 43 < 2 ^ 256
      · obtain ⟨_, hr⟩ := H hlt
        rw [if_neg hk] at hr
        exact nomatch hr.symm.trans hτ
      · exact nomatch (H' (Nat.le_of_not_lt hlt)).symm.trans hτ
    · have hk := h.2.2.2
      obtain ⟨τ, hr⟩ := H (by rw [hk]; decide)
      exact ⟨τ, hr.trans (if_pos hk)⟩
  · refine ⟨fun ⟨_, hτ⟩ => (nomatch (pointerBody_reverts h).symm.trans hτ), fun h' => ?_⟩
    exact absurd ⟨h'.1, h'.2.1, h'.2.2.1⟩ h

end Pointer

/-! ## The obligations -/

/-- A void function's box holds where its body, entered with the arguments, does not panic. -/
theorem holds_callBox {ps Γf : Ctx} {f : Name} {args : Args C Γ ps} {body : Prog C ps Γf}
    {σ : State C Γ} {a : TEnv C σ.H ps} (ha : args.evalT σ = .ok a) :
    holds σ (.modal .box (.cons (.call f args (.rets .nil) body) .nil) .nil .tt) ↔
      Prog.runSt (σ.withEnv a) body ≠ .error .panic := by
  rw [holds_modal_iff, Prog.runSt_cons]
  show Modality.afterRunTR _ _ (((((TRun.call args (.rets .nil) body.ext body.runR σ).map
    (·.st)).bind _).bind _)) ↔ _
  rw [TRun.call_eq, ha]
  show Modality.afterRunTR _ _ ((((TRun.callFrom (.rets .nil) body.ext body.runR σ
    ((CallRet.rets RetBinders.nil).enterT (σ.withEnv a))).map (·.st)).bind _).bind _) ↔
      (Prog.run _ body).map (·.st) ≠ _
  rw [TRun.callFrom_eq]
  show _ ↔ (body.runR (σ.withEnv a)).map (·.st) ≠ _
  show Modality.afterRunTR _ _ ((((((body.runR (σ.withEnv a)).map _).map _).bind _).bind _)) ↔ _
  cases body.runR (σ.withEnv a) with
  | ok o => exact iff_of_true ⟨trivial, nofun⟩ nofun
  | error e =>
    exact ⟨fun h he => h.2 (by cases he; rfl), fun h => ⟨trivial, fun he => h (by cases he; rfl)⟩⟩

unseal Path.append Path.index in
/-- **`pushNoArgs2dLoop_obligation` is valid from clean array tails.** -/
theorem pushNoArgs2dLoop_valid_clean : ValidTail .clean pushNoArgs2dLoop_obligation := by
  intro σ hc i v _
  refine (holds_callBox (a := argsEnv i v) rfl).2 ?_
  show Prog.runSt (σ.withEnv (argsEnv i v)) pointerBody ≠ _
  by_cases h : i.1 = 42 ∧ v.1 = 64 ∧ LenIs σ.storage (arrR rfl) 0
  · have hk := (holds_cleanTail.1 hc).2 (slotR rfl) (SRef.shadowed_index (C := SolcLoops) (arrR rfl)
      (PrimTy.ofLit .uint 0 rfl) (Nat.le_of_eq h.2.2.2))
    obtain ⟨τ, hτ⟩ := pointerBody_returns_iff.2 ⟨h.1, h.2.1, h.2.2, hk⟩
    exact fun he => nomatch hτ.symm.trans he
  · exact fun he => nomatch (pointerBody_reverts h).symm.trans he

/-- An empty `array2d` whose slot `0` holds an old `uint[]` of length `1`: a storage of the model,
which `Fml.Valid` ranges over.  Nothing here says that `SolcLoops` reaches it. -/
def staleState : State SolcLoops [] := { State.init SolcLoops with
  storage := .cons (.array .nil (.cons (.array (.cons (.prim (PrimTy.dflt .uint)) .nil) .nil
    (by decide)) .nil) (by decide)) (.cons (.array .nil .nil (by decide)) .nil) }

/-- **`pushNoArgs2dLoop_obligation` is not valid in every storage**: from `staleState` the
arguments `42` and `64` pass the `require`s and `assert(ll == 43)` sees `44`. -/
theorem pushNoArgs2dLoop_not_valid : ¬ Fml.Valid pushNoArgs2dLoop_obligation := fun h => by
  have h' := h staleState (PrimTy.ofLit .uint 42 rfl) (PrimTy.ofLit .uint 64 rfl)
    (by simp only [holds]; decide)
  refine (holds_callBox (a := argsEnv _ _) rfl).1 h' ?_
  exact ((pointerBody_run (σ := staleState) (k := 1) ⟨rfl, rfl⟩
    (by
      rw [Storage.obs_len_ref, SVal.obs_len]
      show SVal.lenOf ((SVal.array _ _ _).findM (.at _ .nil)) = 1
      rw [SVal.findM_at']
      simp [SVec.toList, SList.toList, SVal.findM_nil', SVal.lenOf, PrimTy.ofLit,
        SVal.view_array])).1 (by decide)).elim
    fun _ e => e.trans (if_neg (by decide))

/-! ## The control: one push fewer -/

/-- `pushNoArgs2dLoop` with `i < index` for `i <= index`. -/
def OneFewer : Contract := contract!{
  uint[][] array2d;
  function pushOneFewer(uint index, uint value) public {
    require(index == 42 && value == 64);
    require(array2d.length == 0);
    uint[] storage pointer = array2d.push();
    for (uint i = 0; i < index; ++i) { pointer.push(); }
    pointer[index] = value;
    uint l = array2d.length;
    uint ll = array2d[0].length;
    uint a = array2d[0][42];
    assert(l == 1);
    assert(ll == 43);
    assert(a == 64);
  }
}

section
local instance : InContract := ⟨OneFewer⟩
open scoped Scoped in
/-- The body of `pushOneFewer`. -/
def oneFewerBody := call_part% 2 (dl!{ [ pushOneFewer(index, value); ] true } : Fml OneFewer [])
end

/-- **The control reverts** where slot `0` holds no old length: after `42` pushes
`pointer[42] = 64` is out of bounds. -/
theorem oneFewerBody_reverts {σ : State OneFewer []} (h0 : LenIs σ.storage (arrR rfl) 0)
    (hk : σ.storage.obs.len (.ref (slotR rfl)) = 0) :
    Prog.runSt (called σ) oneFewerBody = .error .revert := by
  obtain ⟨s, _, hs, hl⟩ := (pointerPushes_run (h := rfl) (x := .fresh "sp" 3) (y := .fresh "se" 4)
    (a := .auto) (hd := rfl) (hd' := rfl) (hi := rfl) (σ := called σ)
    (c := .binop .lt rfl rfl (.simple (.local .here))
      (.simple (.local (.there (.there (.there .here))))))
    (n := 42) (by decide) h0 (fun s v => by
      have := PrimTy.uint_nonneg v
      show Except.ok (decide (v.1 < 42)) = _
      exact congrArg _ (decide_eq_decide.2 (by omega))) hk).1 (by decide)
  refine (Prog.runSt_require_true rfl _).trans ((Prog.runSt_require_true (evalT_empty
    (σ := called σ) (b := arrP rfl) rfl h0) _).trans ((hl _).trans ?_))
  rw [Prog.runSt_cons]
  have hi := hs.index_none (i := PrimTy.ofLit .uint 42 rfl) (by decide)
  have he : (Loc.index (.arr .dyn) (.alias (.there .here))
      (.simple (.local (.there (.there (.there .here)))))).resolveT
      (entered rfl (called σ) s (lenU 42 (by decide))) = .error .revert := by
    show (TRes.ofOpt (s.checkIndex (slotR rfl) (.arr .dyn) (PrimTy.ofLit .uint 42 rfl)) >>=
      fun _ => _) = _
    rw [hi]; rfl
  show (((TRun.assign _ _ _).map _)).bind _ = _
  simp only [TRun.assign, he]
  rfl

/-! ## `multiArrayFillByPushLoops` -/

/-- `while (b.length < n) { b.push(); }`, as the elaborator writes it. -/
abbrev whileLen (b : SPath C Γ (.array E)) (n : Int) (hn : PrimTy.uint.inRange n = true)
    (hd : E.defaultOkS = true) : Stmt C Γ Γ :=
  .loop .auto (.binop .lt rfl rfl (.len b rfl) (.simple (.lit n hn))) (.cons (.push b none hd) .nil)

/-- **A guard on the length**: `while (b.length < n) { b.push(); }` from `k` live elements, `b`
naming the array at `r` as long as only that array changes, returns with `max k n`. -/
theorem whileLen_run {b : SPath C Γ (.array E)} {n : Int} {hn hd} {r : SRef C (.ref (.array E))}
    {σ : State C Γ} {k : Nat} (hk : LenIs σ.storage r k)
    (hb : ∀ s, OnlyArray r σ.storage s → b.resolveT (σ.withStorage s) = .ok r) :
    ∃ s, Stmt.runSt σ (whileLen b n hn hd) = .ok (σ.withStorage s) ∧
      LenIs s r (max k n.toNat) ∧ OnlyArray r σ.storage s := by
  have hr : 0 ≤ n ∧ n < 2 ^ 256 := by
    have := hn; simp only [PrimTy.inRange, decide_eq_true_eq] at this; omega
  have hlt := hk.lt
  obtain ⟨τ, h₁, ⟨s, j, rfl, ho, hj, hj₁, hj₂⟩, -, -⟩ := (pushLoop_run .auto
    (.binop .lt rfl rfl (.len b rfl) (.simple (.lit n hn))) (.cons (.push b none hd) .nil) r
    (fun t τ => ∃ s j, τ = σ.withStorage s ∧ OnlyArray r σ.storage s ∧ LenIs s r j ∧
      j + t = max k n.toNat ∧ k ≤ j)
    (by
      rintro t _ ⟨s, j, rfl, ho, hj, hj₁, hj₂⟩
      have e := evalT_len (hb s ho) (σ := σ.withStorage s) hj
      show ((Val.len b rfl).evalT _ >>= fun x => _) = _
      rw [e]
      show Except.ok (decide ((j : Int) < n)) = _
      congr 1; apply decide_eq_decide.2; omega)
    (by
      rintro t _ ⟨s, j, rfl, ho, hj, hj₁, hj₂⟩
      have hp := runSt_push (hd := hd) (hb s ho)
      refine ⟨fun hf => ?_, fun s' hf hs => ⟨σ.withStorage s', ?_, rfl, s', j + 1, rfl, ?_, ?_, ?_⟩⟩
      · rw [Prog.runSt_cons, hp.1 hf]; rfl
      · rw [Prog.runSt_cons, hp.2 s' hf hs]; rfl
      all_goals
        have hc : j + 1 < 2 ^ 256 := by omega
        obtain ⟨_, s₁, hs₁, hl, ho'⟩ := hj.push.1 hc
        cases hs.symm.trans hs₁
      · exact ho.trans ho'
      · exact hl
      · omega)
    (n.toNat - k) σ k ⟨_, k, rfl, .refl r _, hk, by omega, Nat.le_refl _⟩ hk).1 (by omega)
  exact ⟨s, h₁, (show j = max k n.toNat by omega) ▸ hj, ho⟩

theorem has_field {S f : Name} {T : Ty} {s : Storage C} {r : SRef C (.ref (.struct S))}
    (h : C.fieldType S f = some T) (hr : s.obs.has (.ref r) = true) :
    s.obs.has (.ref (r.field h)) = true := by
  obtain ⟨v, hv⟩ := has_iff.1 hr
  cases v with
  | struct fs =>
    rw [Storage.find, SVal.find_eq_findM] at hv
    rw [Storage.obs_has_ref, SVal.obs_has]
    show Option.isSome ((s.get r.hroot).findM (r.path.append (.field h .nil))) = true
    rw [SVal.findM_append, hv, Option.bind_some, SVal.findM_field', SVal.findM_nil']
    rfl

/-- `delete l;` of a dynamic array leaves it empty. -/
theorem runSt_delete {l : Loc C Γ (.ref (.array E))} {σ : State C Γ} {r : SRef C (.ref (.array E))}
    {n : Nat} (hl : l.resolveT σ = .ok r) (hn : LenIs σ.storage r n) :
    ∃ s, σ.storage.delete r = some s ∧ Stmt.runSt σ (.delete l) = .ok (σ.withStorage s) ∧
      LenIs s r 0 := by
  obtain ⟨e, sh, h, hv⟩ := lenIs_iff.1 hn
  obtain ⟨s, hs⟩ := save_of_has hn.1 (SVal.array e sh h).defaultOf
  have hd : σ.storage.delete r = some s := by
    simp only [Storage.delete, hv, Option.bind_eq_bind, Option.bind_some, hs]
  refine ⟨s, hd, ?_, lenIs_iff.2 ?_⟩
  · show (TRun.delete l σ).map _ = _
    simp only [TRun.delete, hl, ok_bind, hd, TRes.ofOpt]; rfl
  · rw [Storage.find_save_same hs, SVal.defaultOf_array]
    exact ⟨_, _, _, rfl⟩

section Fill

unseal Path.append Path.index

abbrev nestsP : SPath SolcLoops Γ (.array (.ref (.struct "Nest"))) := .loc (.root "nests" rfl)
/-- `nests[2].d` -/
abbrev dP : SPath SolcLoops Γ (.array (.ref (.array (.prim .uint)))) :=
  .loc (.field (.loc (.index (.arr .dyn) nestsP (.simple (.lit 2 rfl)))) "d" rfl)
/-- `nests[2].d[3]` -/
abbrev rowP : SPath SolcLoops Γ (.array (.prim .uint)) :=
  .loc (.index (.arr .dyn) dP (.simple (.lit 3 rfl)))
/-- `nests[2].d[3][4]` -/
abbrev cellL : Loc SolcLoops Γ (.prim .uint) := .index (.arr .dyn) rowP (.simple (.lit 4 rfl))

abbrev nestsR : SRef SolcLoops (.ref (.array (.ref (.struct "Nest")))) := .ofRoot "nests" rfl
/-- `.d`, from an element of `nests`. -/
abbrev dPath : Path (.ref (.struct "Nest")) (.ref (.array (.ref (.array (.prim .uint))))) :=
  .field (f := "d") rfl .nil

abbrev dR : SRef SolcLoops (.ref (.array (.ref (.array (.prim .uint))))) :=
  ⟨"nests", rfl, .at (PrimTy.ofLit .uint 2 rfl) dPath⟩
abbrev rowR : SRef SolcLoops (.ref (.array (.prim .uint))) :=
  ⟨"nests", rfl, .at (PrimTy.ofLit .uint 2 rfl)
    (.field (f := "d") rfl (.at (PrimTy.ofLit .uint 3 rfl) .nil))⟩
abbrev cellR : SRef SolcLoops (.prim .uint) :=
  ⟨"nests", rfl, .at (PrimTy.ofLit .uint 2 rfl) (.field (f := "d") rfl
    (.at (PrimTy.ofLit .uint 3 rfl) (.at (PrimTy.ofLit .uint 4 rfl) .nil)))⟩

/-- The three loops, before `P`. -/
abbrev fillLoops {Γ'} (P : Prog SolcLoops Γ Γ') : Prog SolcLoops Γ Γ' :=
  .cons (whileLen nestsP 3 rfl rfl) (.cons (whileLen dP 4 rfl rfl)
    (.cons (whileLen rowP 5 rfl rfl) P))

/-- The three loops, and what they leave. -/
theorem fillLoops_run {σ : State SolcLoops Γ} (h : LenIs σ.storage nestsR 0) :
    ∃ s, LenIs s nestsR 3 ∧ LenIs s dR (max (σ.storage.obs.len (.ref dR)) 4) ∧
      LenIs s rowR (max (σ.storage.obs.len (.ref rowR)) 5) ∧
      ∀ {Γ'} (P : Prog SolcLoops Γ Γ'), Prog.runSt σ (fillLoops P) = Prog.runSt (σ.withStorage s) P := by
  obtain ⟨s₁, h₁, hn₁, ho₁⟩ := whileLen_run (n := 3) (hn := rfl) (hd := rfl) h
    (b := nestsP) (fun _ _ => rfl)
  have hd : s₁.obs.has (.ref dR) = true := by
    exact has_field (f := "d") rfl (hn₁.index (i := PrimTy.ofLit .uint 2 rfl) (by decide)).2
  have hd₁ : LenIs s₁ dR (σ.storage.obs.len (.ref dR)) :=
    ⟨hd, ho₁.slot rfl (PrimTy.ofLit .uint 2 rfl) dPath trivial⟩
  have hrd : ∀ (s : Storage SolcLoops), LenIs s nestsR 3 →
      (dP (Γ := Γ)).resolveT (σ.withStorage s) = .ok dR := fun s hs =>
    resolve_loc (resolve_field (r := nestsR.index (.arr .dyn) (PrimTy.ofLit .uint 2 rfl))
      (resolve_loc (resolve_index (b := nestsP) (σ := σ.withStorage s) rfl evalT_lit hs
        (by decide))))
  obtain ⟨s₂, h₂, hn₂, ho₂⟩ := whileLen_run (n := 4) (hn := rfl) (hd := rfl) (b := dP)
    (σ := σ.withStorage s₁) hd₁ (fun s ho => hrd s (ho.lenIs hn₁ rfl))
  have hn₂' : LenIs s₂ nestsR 3 := ho₂.lenIs hn₁ rfl
  have hr₂ : LenIs s₂ rowR (σ.storage.obs.len (.ref rowR)) :=
    ⟨(hn₂.index (i := PrimTy.ofLit .uint 3 rfl)
        (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_right _ 4))).2,
      (ho₂.slot rfl (PrimTy.ofLit .uint 3 rfl) .nil trivial).trans
        (ho₁.slot rfl (PrimTy.ofLit .uint 2 rfl)
          (.field (f := "d") rfl (.at (PrimTy.ofLit .uint 3 rfl) .nil)) trivial)⟩
  obtain ⟨s₃, h₃, hn₃, ho₃⟩ := whileLen_run (n := 5) (hn := rfl) (hd := rfl) (b := rowP)
    (σ := σ.withStorage s₂) hr₂ (fun s ho => resolve_loc <| resolve_index
      (hrd s (ho.lenIs hn₂' rfl)) evalT_lit (ho.lenIs hn₂ rfl)
      (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_right _ 4)))
  refine ⟨s₃, ho₃.lenIs hn₂' rfl, ho₃.lenIs hn₂ rfl, hn₃, fun P => ?_⟩
  rw [Prog.runSt_cons, h₁]
  show Prog.runSt (σ.withStorage s₁) _ = _
  rw [Prog.runSt_cons, h₂]
  show Prog.runSt (σ.withStorage s₂) _ = _
  rw [Prog.runSt_cons, h₃]
  rfl

/-- **From clean tails the lengths are exactly `3`, `4` and `5`**: the slots the pushes expose hold
no old length. -/
theorem fillLoops_clean {σ : State SolcLoops Γ} (h : LenIs σ.storage nestsR 0)
    (hc : TSto.CleanTails σ.storage.obs) :
    ∃ s, LenIs s nestsR 3 ∧ LenIs s dR 4 ∧ LenIs s rowR 5 ∧
      ∀ {Γ'} (P : Prog SolcLoops Γ Γ'), Prog.runSt σ (fillLoops P) = Prog.runSt (σ.withStorage s) P := by
  have hz : σ.storage.obs.len (.ref nestsR) ≤ 2 := by rw [h.2]; decide
  have hd := hc.2 dR ⟨_, nestsR, PrimTy.ofLit .uint 2 rfl, dPath, trivial, hz, rfl⟩
  have hr := hc.2 rowR ⟨_, nestsR, PrimTy.ofLit .uint 2 rfl,
    .field (f := "d") rfl (.at (PrimTy.ofLit .uint 3 rfl) .nil), trivial, hz, rfl⟩
  have H := fillLoops_run h
  rw [hd, hr] at H
  exact H

/-- The body of `multiArrayFillByPushLoops`, as its obligation runs it. -/
def fillBody := call_part% 2 multiArrayFillByPushLoops_obligation

/-- Under its `require` the body returns, with `nests` empty. -/
theorem fillBody_returns {σ : State SolcLoops []} (h : LenIs σ.storage nestsR 0) :
    ∃ τ, Prog.runSt σ fillBody = .ok τ ∧ LenIs τ.storage nestsR 0 := by
  obtain ⟨s, hn, hd, hr, hl⟩ := fillLoops_run h
  have hrd : ∀ {Γ} (σ : State SolcLoops Γ), LenIs σ.storage nestsR 3 → ∀ {j k},
      LenIs σ.storage dR (max j 4) → LenIs σ.storage rowR (max k 5) →
      (cellL (Γ := Γ)).resolveT σ = .ok cellR := fun σ hn _ _ hd hr =>
    resolve_index (resolve_loc (resolve_index (resolve_loc (resolve_field
      (r := nestsR.index (.arr .dyn) (PrimTy.ofLit .uint 2 rfl)) (resolve_loc
        (resolve_index (b := nestsP) rfl evalT_lit hn (by decide)))))
      evalT_lit hd (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_right _ 4))))
      evalT_lit hr (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_right _ 5))
  obtain ⟨s₁, hs₁, ha⟩ := runSt_assign (e := .simple (.lit 8 rfl)) (hrd (σ.withStorage s) hn hd hr)
    evalT_lit (hr.index (i := PrimTy.ofLit .uint 4 rfl)
      (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_right _ 5))).2
  have hn₁ : LenIs s₁ nestsR 3 := hn.save hs₁ rfl
  have hv := evalT_read (hrd (σ.withStorage s₁) hn₁ (hd.save hs₁ rfl) (hr.save hs₁ rfl))
    (Storage.find_save_same hs₁)
  obtain ⟨s₂, hs₂, hdel, hn₂⟩ := runSt_delete
    (σ := (σ.withStorage s₁).push (t := .val .uint) (PrimTy.ofLit .uint 8 rfl))
    (l := .root "nests" rfl) (r := nestsR) rfl hn₁
  refine ⟨((((σ.withStorage s₁).push (t := .val .uint) (PrimTy.ofLit .uint 8 rfl)).withStorage
    s₂).push (t := .val .uint) (PrimTy.ofLit .uint 0 rfl)), ?_, hn₂⟩
  refine (Prog.runSt_require_true (evalT_empty (b := nestsP) rfl h) _).trans ((hl _).trans ?_)
  rw [Prog.runSt_cons, ha]
  show Prog.runSt (σ.withStorage s₁) _ = _
  rw [Prog.runSt_declLocal_cons, hv]
  show Prog.runSt ((σ.withStorage s₁).push (t := .val .uint) (PrimTy.ofLit .uint 8 rfl)) _ = _
  rw [runSt_assert (b := true) rfl, if_pos rfl, Prog.runSt_cons, hdel]
  show Prog.runSt (State.withStorage _ s₂) _ = _
  rw [Prog.runSt_declLocal_cons, evalT_len (b := nestsP) rfl hn₂]
  exact (runSt_assert (b := true) rfl _).trans (if_pos rfl)

/-- Where its `require` fails the body reverts. -/
theorem fillBody_reverts {σ : State SolcLoops []} (h : ¬ LenIs σ.storage nestsR 0) :
    Prog.runSt σ fillBody = .error .revert :=
  Prog.runSt_require_false ((evalT_empty (b := nestsP) rfl ⟨Decide.has_root _ _ rfl, rfl⟩).trans
    (congrArg _ (decide_eq_false fun h' => h ⟨Decide.has_root _ _ rfl, h'⟩))) _

end Fill

/-- **`multiArrayFillByPushLoops_obligation` is valid**, in every storage. -/
theorem multiArrayFillByPushLoops_valid : Fml.Valid multiArrayFillByPushLoops_obligation := by
  intro σ _
  refine (holds_callBox (args := .nil) (a := ()) rfl).2 ?_
  by_cases h : LenIs σ.storage nestsR 0
  · obtain ⟨τ, hτ, _⟩ := fillBody_returns (σ := σ.withEnv ()) h
    exact fun he => nomatch hτ.symm.trans he
  · exact fun he => nomatch (fillBody_reverts (σ := σ.withEnv ()) h).symm.trans he

/-! ## Axioms -/

/-- info: 'Solidity.Examples.TotalSpecs.OpenPushLoops.pushLoop_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pushLoop_run
/-- info: 'Solidity.Examples.TotalSpecs.OpenPushLoops.pointerPushes_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pointerPushes_run
/-- info: 'Solidity.Examples.TotalSpecs.OpenPushLoops.pointerBody_returns_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pointerBody_returns_iff
/-- info: 'Solidity.Examples.TotalSpecs.OpenPushLoops.pushNoArgs2dLoop_valid_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pushNoArgs2dLoop_valid_clean
/-- info: 'Solidity.Examples.TotalSpecs.OpenPushLoops.pushNoArgs2dLoop_not_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pushNoArgs2dLoop_not_valid
/-- info: 'Solidity.Examples.TotalSpecs.OpenPushLoops.oneFewerBody_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms oneFewerBody_reverts
/-- info: 'Solidity.Examples.TotalSpecs.OpenPushLoops.fillLoops_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fillLoops_clean
/-- info: 'Solidity.Examples.TotalSpecs.OpenPushLoops.fillBody_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fillBody_returns
/-- info: 'Solidity.Examples.TotalSpecs.OpenPushLoops.multiArrayFillByPushLoops_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms multiArrayFillByPushLoops_valid

end Solidity.Examples.TotalSpecs.OpenPushLoops
