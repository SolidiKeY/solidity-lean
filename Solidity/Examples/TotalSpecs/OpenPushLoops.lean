import Solidity.Calculus.TailMode
import Solidity.Examples.SolkeyOpen.SolcLoops
import Solidity.Examples.TotalSpecs.Support
import Solidity.Theory.Bridge.Denote

/-!
# Loops whose turns are one storage push, by one lemma

`pushLoop_run` is about loops where the whole storage effect of a turn is one empty `push()` onto
the array at a fixed storage path.  Its premises are an invariant that counts the turns left,
decides the guard and is kept by each turn, and that a turn leaves exactly the storage
`Storage.push` gives, or exhausts where that array is full.  A turn that also changes another
storage word is not covered.  From `n` elements and `t` turns left such a loop returns with exactly
`n + t`, every location outside the array kept, if `n + t < 2^256`; otherwise it exhausts.  The
proof is by induction on `t`.

`pointerPushes_run` applies it to the opening of `pushNoArgs2dLoop`
(`Examples/SolkeyOpen/SolcLoops.lean`) on an empty `array2d`: `n` pushes through a storage pointer
to `array2d[0]`, for any `n < 2^256` and any guard that says `i < n` (the function makes `43`; that
instance is not taken here).  It exhausts where `k + n`, with `k` as below, reaches `2^256`.

An empty `push()` of a reference type exposes the slot past the live end as it is (as solc does),
so the lemma carries the length `k` which that slot already has.

This file decides neither `pushNoArgs2dLoop_obligation` nor `multiArrayFillByPushLoops_obligation`.
Its lemmas are semantic statements about the typed run; the strategy has derived neither box.
`LenIs.index_none`, `evalT_len`, `evalT_empty` and the lemmas of "Statements around the loops" other
than `runSt_declPush` are for running the rest of those bodies: neither theorem above uses them.
-/

namespace Solidity.Examples.TotalSpecs.OpenPushLoops

open Solidity.Examples.SolkeyOpen.SolcLoops

variable {C : Contract} {Γ Γ₁ : Ctx} {E : Ty}

/-! ## The storage a push leaves -/

/-- The dynamic array at `r` is there and has `n` live elements. -/
def LenIs (s : Storage C) (r : SRef C (.ref (.array E))) (n : Nat) : Prop :=
  s.obs.has (.ref r) = true ∧ s.obs.len (.ref r) = n

/-- `s'` differs from `s` only at the array `r`: every location neither `r` nor below it (its own
ancestors among them) has the same word, the same length and is there or not as before.
Where the elements are references, every length at or below an element, along no mapping key, is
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

/-- `r[i]` is in bounds, and there, for `i < n`. -/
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

/-- An empty push of an element of reference type changes no length at or below an element, along no
mapping key, if the lengths of an absent element read `0`. -/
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

/-! ## Loops whose turns are one push -/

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

/-- **A loop whose turns are one push**, by induction on the number `t` of turns left.
`J t τ` is what holds with `t` turns to go.  It decides the guard (`guard`), and a turn from
`J (t + 1)` leaves exactly the storage of one empty push onto the array at `r`, and `J t`, or
exhausts where that array is full (`turn`): a turn with any other storage effect is not covered.
From `n` live elements the loop returns with exactly `n + t`, every location outside the array
kept, where a `uint` counts them; it exhausts where none does. -/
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

/-- **A guard on a counter**: `for (; c; ++i) { b.push(); }`, where `c` says `i < n` in every
storage and at every `i`, `n < 2^256`, and `b` names the array `r` in every storage that differs
from the first only at `r`.  From `k` live elements and `i = 0` it returns with `k + n` live
elements and `i = n` if `k + n < 2^256`; otherwise it exhausts. -/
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
on an empty `array2d`, for `n < 2^256` and a guard that says `i < n` in every storage and at every
`i`.  `k` is the length the slot `array2d[0]` already has: a push of a reference type exposes the
slot as it is.  If `k + n < 2^256` the rest runs with `array2d` of length `1` and `array2d[0]` of
length `k + n`; otherwise the run exhausts. -/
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

end Pointer

/-! ## Axioms -/

/-- info: 'Solidity.Examples.TotalSpecs.OpenPushLoops.pushLoop_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pushLoop_run
/-- info: 'Solidity.Examples.TotalSpecs.OpenPushLoops.pointerPushes_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pointerPushes_run

end Solidity.Examples.TotalSpecs.OpenPushLoops
