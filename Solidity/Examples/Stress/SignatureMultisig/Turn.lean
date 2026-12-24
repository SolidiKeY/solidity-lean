import Solidity.Examples.Stress.SignatureMultisig.Writes
import Solidity.Calculus.HashSwap

/-!
# One turn of the signature loop
-/

namespace Solidity.SignatureMultisig
noncomputable section

/-- The words of the array a memory reference names. -/
abbrev elems {H : HTy} (hp : Heap H) (r : HRef H bytesR) : List Int := MObj.words bytesR (hp.get r)

/-- The 128 bytes `ecrecover` hashes: digest, `v` as a `uint8`, `r` and `s`, each a big-endian word. -/
def sigInput (d v r s : Int) : List Int :=
  (List.range 128).map fun j => [d, v % 256, r, s].getD (j / 32) 0 / 2 ^ (248 - 8 * (j % 32)) % 256

theorem emod_div_zero (v : Int) (n : Nat) (h : 8 ≤ n) : v % 256 / 2 ^ n % 256 = 0 := by
  have h2 : (256 : Int) ≤ 2 ^ n := by
    have h3 := Int.ofNat_le.2 (Nat.pow_le_pow_right (n := 2) (by decide) h)
    rw [Int.natCast_pow] at h3; simpa using h3
  rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]; rfl

theorem sigInput_eq (l : List Int) (w : Nat → Int) (d v r s : Int) (hl : l.length = 128)
    (hw : w 0 = d ∧ w 1 = v ∧ w 2 = r ∧ w 3 = s)
    (h : ∀ j, j < 128 → l[j]? = if j ∈ ks then some (w (j / 32) / 2 ^ (248 - 8 * (j % 32)) % 256)
      else some 0) : l = sigInput d v r s := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
  apply List.ext_getElem?
  intro j
  by_cases hj : j < 128
  · rw [h j hj, sigInput, List.getElem?_map, List.getElem?_range hj, Option.map_some]
    have hk : j ∈ ks ↔ (j < 32 ∨ 63 ≤ j) := by
      revert hj; revert j; decide
    have hc : j / 32 = 0 ∨ j / 32 = 1 ∨ j / 32 = 2 ∨ j / 32 = 3 := by omega
    rcases hc with hc | hc | hc | hc <;> rw [hc]
    · rw [if_pos (hk.2 (by omega))]; rfl
    · by_cases h63 : j = 63
      · subst h63; rw [if_pos (hk.2 (by omega))]
        show some (w 1 / 2 ^ 0 % 256) = some (w 1 % 256 / 2 ^ 0 % 256)
        simp
      · rw [if_neg (by rw [hk]; omega)]
        exact congrArg some (emod_div_zero _ _ (by omega)).symm
    · rw [if_pos (hk.2 (by omega))]; rfl
    · rw [if_pos (hk.2 (by omega))]; rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [sigInput]; omega)]

theorem copy_inv {C : Contract} {Γ : Ctx} {σ : State C Γ} {p : PrimTy} {x : Var} {s : Simple C Γ p}
    {o : Out C σ.H (.val p :: Γ)} (h : Stmt.run σ (.declLocal p x (some (.simple s))) = .ok o) :
    o = ⟨σ.push (t := .val p) (s.evalT σ), List.prefix_refl _⟩ := by
  obtain ⟨v, hv, rfl⟩ := decl_inv h
  cases hv; rfl

/-- The state in which the inlined `ecrecover` starts: the turn's five locals pushed. -/
abbrev pushed (σ : State Port Γturn) (vi ri si : PrimTy.uint.Denote) :
    State Port (U :: U :: U :: U :: U :: Γturn) :=
  ((((σ.push (t := U) vi).push (t := U) ri).push (t := U) si).push (t := U)
    (PrimTy.ofLit .uint halfOrder (by decide))).push (t := U) si

theorem gt_inv {x y : PrimTy.uint.Denote}
    (h : TRes.ofOpt (BinOp.evalT (p := .uint) .gt rfl x y) = .ok false) : x.val ≤ y.val := by
  have h := TRes.ofOpt_ok h
  have h : (some (decide (x.val > y.val)) : Option Bool) = some false := h
  simpa using h
theorem le_inv {x y : PrimTy.uint.Denote}
    (h : TRes.ofOpt (BinOp.evalT (p := .uint) .le rfl x y) = .ok false) : y.val < x.val := by
  have h := TRes.ofOpt_ok h
  have h : (some (decide (x.val ≤ y.val)) : Option Bool) = some false := h
  simpa using h

theorem head_ok {σ : State Port Γturn} {o : Out Port σ.H (inner (after 4 checkBody).2).2.1}
    (h : Prog.run σ turn = .ok o) {rv rr rs : HRef σ.H bytesR}
    (hv : TEnv.get v5 σ.env = some rv) (hr : TEnv.get (.there (.there (.there (.there .here)))) σ.env = some rr)
    (hs : TEnv.get (.there v2) σ.env = some rs) :
    ∃ (vi ri si : PrimTy.uint.Denote),
      let i := (TEnv.get .here σ.env : PrimTy.uint.Denote).val
      (elems σ.heap rv)[i.toNat]? = some vi.val ∧ (elems σ.heap rr)[i.toNat]? = some ri.val ∧
      (elems σ.heap rs)[i.toNat]? = some si.val ∧ si.val ≤ halfOrder ∧
      ∃ o' : Out Port σ.H _, Prog.run (pushed σ vi ri si) (after 6 turn).2 = .ok o' ∧ o.st = o'.st := by
  obtain ⟨_, A, hA, e⟩ := turn_head
  revert e
  generalize (after 6 turn).2 = P
  intro e
  rw [e] at h
  obtain ⟨o₁, h₁, p₁, h, q₁⟩ := run_cons_inv h
  obtain ⟨vi, hvi, rfl⟩ := decl_inv h₁
  obtain ⟨o₂, h₂, p₂, h, q₂⟩ := run_cons_inv h
  obtain ⟨ri, hri, rfl⟩ := decl_inv h₂
  obtain ⟨o₃, h₃, p₃, h, q₃⟩ := run_cons_inv h
  obtain ⟨si, hsi, rfl⟩ := decl_inv h₃
  obtain ⟨o₄, h₄, p₄, h, q₄⟩ := run_cons_inv h
  obtain rfl := copy_inv h₄
  obtain ⟨o₅, h₅, p₅, h, q₅⟩ := run_cons_inv h
  obtain rfl := copy_inv h₅
  obtain ⟨o₆, h₆, p₆, h, q₆⟩ := run_cons_inv h
  obtain ⟨hg, rfl⟩ := guard_inv hA h₆
  exact ⟨vi, ri, si, elem_inv hv hvi, elem_inv (σ := σ.push (t := U) vi) hr hri,
    elem_inv (σ := (σ.push (t := U) vi).push (t := U) ri) hs hsi, gt_inv hg, p₆, h,
    q₁.trans (q₂.trans (q₃.trans (q₄.trans (q₅.trans q₆))))⟩
end
end Solidity.SignatureMultisig

namespace Solidity.SignatureMultisig
noncomputable section

theorem alloc_inv {C : Contract} {Γ : Ctx} {σ : State C Γ} {x : Var} {i : Idx Γ U} {n : Nat}
    (hn : n < 2 ^ 256) {v : PrimTy.uint.Denote} (hv : v.val = n) {hk h1 h2} {o : Out C σ.H (.mem bytesR :: Γ)}
    (hi : TEnv.get i σ.env = v)
    (h : Stmt.run σ (.declMem bytesR x (some (.newArr (.local i) hk)) h1 h2) = .ok o) :
    o = ⟨σ.allocPush (zerosObj σ.H n hn), List.prefix_append _ _⟩ := by
  obtain rfl : v = PrimTy.ofLit .uint n (PrimTy.inRange_uint_of_lt hn) := Subtype.ext hv
  have e : MRhs.evalT σ (.newArr (R := bytesR) (.local i) hk) =
      MRhs.evalT σ (.newArr (.lit (n : Int) (PrimTy.inRange_uint_of_lt hn)) rfl) := by
    exact congrArg (fun v => (let g := σ.copyStToMG (newArrT bytesR v hk) (RefTy.mapFree_of_newArrOk hk)
      (.ok ⟨g.st, g.ext, g.val⟩ : TRes (Grew C Γ σ.H (HRef · bytesR))))) hi
  have h : TRun.declMem bytesR (some (.newArr (.local i) hk)) h2 σ = .ok o := h
  have h' := TRun.declMem_newArr_bytes σ n hn
  simp only [TRun.declMem] at h h'
  rw [e, h'] at h
  exact (Except.ok.inj h).symm

theorem zeros_words {C : Contract} {Γ : Ctx} (σ : State C Γ) (n : Nat) (hn : n < 2 ^ 256) :
    elems (σ.allocPush (zerosObj σ.H n hn)).heap (σ.alloc (zerosObj σ.H n hn)).2 =
      List.replicate n 0 := by
  rw [elems, State.allocPush_get, MObj.words_wk]
  simp only [MObj.words, zerosObj, List.map_replicate]; rfl

theorem run_copy {C : Contract} {Γ Δ : Ctx} {σ : State C Γ} {p : PrimTy} {x : Var} {s : Simple C Γ p}
    {P : Prog C (.val p :: Γ) Δ} {o : Out C σ.H Δ}
    (h : Prog.run σ (.cons (.declLocal p x (some (.simple s))) P) = .ok o) :
    ∃ o' : Out C (σ.push (t := .val p) (s.evalT σ)).H Δ, Prog.run (σ.push (t := .val p) (s.evalT σ)) P = .ok o' ∧ o.st = o'.st := by
  obtain ⟨o₁, h₁, p₁, h, q⟩ := run_cons_inv h
  obtain rfl := copy_inv h₁
  exact ⟨p₁, h, q⟩

theorem run_alloc {C : Contract} {Γ Δ : Ctx} {σ : State C Γ} {x : Var} {i : Idx Γ U} {n : Nat}
    (hn : n < 2 ^ 256) {v : PrimTy.uint.Denote} (hv : v.val = n) {hk h1 h2}
    {P : Prog C (.mem bytesR :: Γ) Δ} {o : Out C σ.H Δ} (hi : TEnv.get i σ.env = v)
    (h : Prog.run σ (.cons (.declMem bytesR x (some (.newArr (.local i) hk)) h1 h2) P) = .ok o) :
    ∃ o' : Out C (σ.allocPush (zerosObj σ.H n hn)).H Δ,
      Prog.run (σ.allocPush (zerosObj σ.H n hn)) P = .ok o' ∧ o.st = o'.st := by
  obtain ⟨o₁, h₁, p₁, h, q⟩ := run_cons_inv h
  obtain rfl := alloc_inv hn hv hi h₁
  exact ⟨p₁, h, q⟩

/-- A memory array the local `i` names, with the words `l`. -/
def Arr {C : Contract} {Γ : Ctx} (σ : State C Γ) (i : Idx Γ B) (l : List Int) : Prop :=
  ∃ r, TEnv.get i σ.env = some r ∧ elems σ.heap r = l

/-- A turn's locals but `i` and `previous`, read through `f` before and through `g` after, and the storage. -/
structure Kept {Γ Δ : Ctx} (σ : State Port Γ) (f : ∀ {t}, Idx Γturn t → Idx Γ t) (τ : State Port Δ)
    (g : ∀ {t}, Idx Γturn t → Idx Δ t) : Prop where
  storage : τ.storage = σ.storage
  vals : ∀ i : Idx Γturn U, 2 ≤ i.toNat → TEnv.get (g i) τ.env = TEnv.get (f i) σ.env
  arrs : ∀ (i : Idx Γturn B) l, Arr σ (f i) l → Arr τ (g i) l

theorem Kept.trans {Γ Δ Ε : Ctx} {σ : State Port Γ} {τ : State Port Δ} {υ : State Port Ε}
    {f : ∀ {t}, Idx Γturn t → Idx Γ t} {g : ∀ {t}, Idx Γturn t → Idx Δ t} {k : ∀ {t}, Idx Γturn t → Idx Ε t}
    (h : Kept σ f τ g) (h' : Kept τ g υ k) : Kept σ f υ k :=
  ⟨h'.storage.trans h.storage, fun i hi => (h'.vals i hi).trans (h.vals i hi),
    fun i l hl => h'.arrs i l (h.arrs i l hl)⟩

theorem arr_pos : (i : Idx Γturn B) → 2 ≤ i.toNat
  | .there (.there i) => Nat.le_add_left 2 i.toNat

theorem alloc_arr {C : Contract} {Γ : Ctx} (σ : State C Γ) (o : MObj σ.H bytesR) (v : PrimTy.uint.Denote)
    {i : Idx Γ B} {l : List Int} (h : Arr σ i l) :
    Arr ((σ.allocPush o).push (t := U) v) (.there (.there i)) l := by
  obtain ⟨r, hr, hl⟩ := h
  refine ⟨r.wk (List.prefix_append _ _), ?_, ?_⟩
  · refine (TEnv.get_wk _ i _).trans ?_
    rw [hr]; rfl
  · refine Eq.trans ?_ hl
    show MObj.words bytesR ((σ.heap.alloc o).1.get _) = _
    rw [Heap.keeps_alloc, MObj.words_wk]

theorem alloc_ne {C : Contract} {Γ : Ctx} (σ : State C Γ) (o : MObj σ.H bytesR) (v : PrimTy.uint.Denote)
    (i : Idx Γ B) (r) (h : TEnv.get (.there (.there i)) ((σ.allocPush o).push (t := U) v).env = some r) :
    r.id ≠ (σ.alloc o).2.id := by
  have h := (TEnv.get_wk (List.prefix_append _ _) i _).symm.trans h
  obtain ⟨r', -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact Nat.ne_of_lt r'.id_lt

theorem zeros_buf {C : Contract} {Γ : Ctx} (σ : State C Γ) (n : Nat) (hn : n < 2 ^ 256) (v : PrimTy.uint.Denote) :
    ∃ r, TEnv.get (.there .here) ((σ.allocPush (zerosObj σ.H n hn)).push (t := U) v).env = some r ∧
      (∀ (i : Idx Γ B) r', TEnv.get (.there (.there i)) ((σ.allocPush (zerosObj σ.H n hn)).push (t := U) v).env = some r' → r'.id ≠ r.id) ∧
      elems ((σ.allocPush (zerosObj σ.H n hn)).push (t := U) v).heap r = List.replicate n 0 :=
  ⟨_, rfl, alloc_ne σ _ v, zeros_words σ n hn⟩

/-- What the turn's code before the byte writes leaves, from the state `τ` it starts in. -/
structure Entered (τ : State Port (U :: U :: U :: U :: U :: Γturn)) (ω : State Port Γbuf) : Prop where
  kept : Kept τ (fun i => .there (.there (.there (.there (.there i))))) ω atBuf
  vals : ∀ i : Idx Γturn U, TEnv.get (.there (.there (.there (.there (.there (.there (.there (.there
    (.there (.there (.there (.there i)))))))))))) ω.env =
    TEnv.get (.there (.there (.there (.there (.there i))))) τ.env
  words : TEnv.get (turnSrc 0) ω.env = TEnv.get (.there (.there (.there (.there (.there (.there v5)))))) τ.env ∧
    TEnv.get (turnSrc 1) ω.env = TEnv.get (.there (.there (.there (.there .here)))) τ.env ∧
    TEnv.get (turnSrc 2) ω.env = TEnv.get (.there (.there (.there .here))) τ.env ∧
    TEnv.get (turnSrc 3) ω.env = TEnv.get v2 τ.env
  buf : ∃ r, TEnv.get (.there .here) ω.env = some r ∧
    (∀ (i : Idx Γturn B) r', TEnv.get (atBuf i) ω.env = some r' → r'.id ≠ r.id) ∧
    elems ω.heap r = List.replicate 128 0

theorem mid_ok {τ : State Port (U :: U :: U :: U :: U :: Γturn)} {Δ : Ctx} {P : Prog Port Γbuf Δ}
    {o : Out Port τ.H Δ} (h : Prog.run τ (mid P) = .ok o) :
    ∃ ω, Entered τ ω ∧ ∃ o' : Out Port ω.H Δ, Prog.run ω P = .ok o' ∧ o.st = o'.st := by
  unfold mid at h
  obtain ⟨p₁, h, q₁⟩ := run_copy h
  obtain ⟨p₂, h, q₂⟩ := run_copy h
  obtain ⟨p₃, h, q₃⟩ := run_copy h
  obtain ⟨p₄, h, q₄⟩ := run_copy h
  obtain ⟨p₅, h, q₅⟩ := run_copy h
  obtain ⟨p₆, h, q₆⟩ := run_alloc (n := 128) (by decide) rfl rfl h
  obtain ⟨p₇, h, q₇⟩ := run_copy h
  refine ⟨_, ?_, p₇, h, q₁.trans (q₂.trans (q₃.trans (q₄.trans (q₅.trans (q₆.trans q₇)))))⟩
  refine ⟨⟨rfl, fun i _ => ?_, fun i l hl => ?_⟩, fun i => ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact TEnv.get_wk _ _ _
  · exact alloc_arr _ _ _ hl
  · exact TEnv.get_wk _ _ _
  · exact TEnv.get_wk _ (.there (.there (.there (.there .here)))) _
  · exact TEnv.get_wk _ (.there (.there (.there .here))) _
  · exact TEnv.get_wk _ v2 _
  · exact TEnv.get_wk _ (.there .here) _
  · obtain ⟨r, hr, hn, hz⟩ := zeros_buf _ 128 _ _
    exact ⟨r, hr, fun i => hn (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there i)))))))))), hz⟩
end
end Solidity.SignatureMultisig

namespace Solidity.SignatureMultisig
noncomputable section
set_option maxRecDepth 20000

theorem run_guard {C : Contract} {Γ Γ₁ Δ : Ctx} {σ : State C Γ} {c : Val C Γ .bool} {A : Prog C Γ Γ₁}
    (hA : ends A = true) {P : Prog C Γ Δ} {o : Out C σ.H Δ} (h : Prog.run σ (.cons (.ite c A .nil) P) = .ok o) :
    c.evalT σ = .ok false ∧ ∃ o' : Out C σ.H Δ, Prog.run σ P = .ok o' ∧ o.st = o'.st := by
  obtain ⟨o₁, h₁, p₁, h, q⟩ := run_cons_inv h
  obtain ⟨hc, rfl⟩ := guard_inv hA h₁
  exact ⟨hc, p₁, h, q⟩

theorem run_set {C : Contract} {Γ Δ : Ctx} {σ : State C Γ} {p : PrimTy} {i : Idx Γ (.val p)}
    {e : Val C Γ p} {P : Prog C Γ Δ} {o : Out C σ.H Δ} (h : Prog.run σ (.cons (.assignLocal i e) P) = .ok o) :
    ∃ v, e.evalT σ = .ok v ∧ ∃ o' : Out C (σ.setLocal i v).H Δ,
      Prog.run (σ.setLocal i v) P = .ok o' ∧ o.st = o'.st := by
  obtain ⟨o₁, h₁, p₁, h, q⟩ := run_cons_inv h
  obtain ⟨v, hv, rfl⟩ := set_inv h₁
  exact ⟨v, hv, p₁, h, q⟩

theorem not_inv {C : Contract} {Γ : Ctx} {σ : State C Γ} {e : Val C Γ .bool}
    (h : Val.evalT σ (.unop .not rfl rfl e) = .ok false) : e.evalT σ = .ok true := by
  obtain ⟨b, hb, h⟩ := tbind_ok_inv h
  cases b with
  | true => exact hb
  | false => cases h

theorem owner_inv {Γ : Ctx} {σ : State Port Γ} {i : Idx Γ U} (h : Val.evalT σ (isOwnerAt i) = .ok true) :
    IsOwner σ.storage (TEnv.get i σ.env) := by
  obtain ⟨r, hr, h⟩ := tbind_ok_inv h
  cases hr
  obtain ⟨v, hv, h⟩ := tbind_ok_inv h
  exact ⟨v, TRes.ofOpt_ok hv, Except.ok.inj h⟩

theorem ofInt_val {m : Int} {w : PrimTy.uint.Denote} (h : TRes.ofOpt (PrimTy.ofInt? .uint m) = .ok w) :
    w.val = m := by
  unfold PrimTy.ofInt? at h
  dsimp only at h
  split at h
  · cases h; rfl
  · cases h

theorem inc_inv {C : Contract} {Γ : Ctx} {σ : State C Γ} {i : Idx Γ U} {v : PrimTy.uint.Denote}
    (h : Val.evalT σ (.binop (p := .uint) .addW rfl rfl (.simple (.local i))
      (.simple (.lit 1 (by decide : PrimTy.uint.inRange 1 = true)))) = .ok v) :
    v.val = ((TEnv.get i σ.env : PrimTy.uint.Denote).val + 1) % 2 ^ 256 := by
  exact ofInt_val (m := ((TEnv.get i σ.env : PrimTy.uint.Denote).val + 1) % Semantics.uintBound) h

/-- `x = z; unchecked { ++y; }`. -/
theorem run_step {C : Contract} {Γ : Ctx} {σ : State C Γ} {i j k : Idx Γ U} (hij : j.toNat ≠ i.toNat)
    {o : Out C σ.H Γ} (h : Prog.run σ (.cons (.assignLocal i (.simple (.local k)))
      (.cons (.assignLocal j (.binop (p := .uint) .addW rfl rfl (.simple (.local j))
        (.simple (.lit 1 (by decide : PrimTy.uint.inRange 1 = true))))) .nil)) = .ok o) :
    (∃ a n, o.st = (σ.setLocal i a).setLocal j n) ∧ TEnv.get i o.st.env = TEnv.get k σ.env ∧ (TEnv.get j o.st.env : PrimTy.uint.Denote).val =
      ((TEnv.get j σ.env : PrimTy.uint.Denote).val + 1) % 2 ^ 256 := by
  obtain ⟨b, hb, p₅, h, q₅⟩ := run_set h
  obtain ⟨n, hn, p₆, h, q₆⟩ := run_set h
  cases hb
  cases h
  rw [q₅.trans q₆]
  refine ⟨⟨_, n, rfl⟩, (TEnv.get_set_ne _ _ _ _ hij).trans (TEnv.get_set _ _ _), ?_⟩
  refine (congrArg Subtype.val (TEnv.get_set _ _ _)).trans ((inc_inv hn).trans ?_)
  exact congrArg (fun x : PrimTy.uint.Denote => (x.val + 1) % 2 ^ 256) (TEnv.get_set_ne _ _ _ _ hij.symm)

theorem up_toNat : (n : Nat) → {Γ : Ctx} → {t : LTy} → (i : Idx Γ t) → (up n i).toNat = i.toNat + n
  | 0, _, _, _ => rfl
  | n + 1, _, _, i => (up_toNat n (.there i)).trans (by simp only [Idx.toNat]; omega)

theorem sets_kept {Γ : Ctx} (σ : State Port Γ) {i j : Idx Γ U} (a n : PrimTy.uint.Denote)
    {f : ∀ {t}, Idx Γturn t → Idx Γ t}
    (hf : ∀ {t} (k : Idx Γturn t), 2 ≤ k.toNat → i.toNat ≠ (f k).toNat ∧ j.toNat ≠ (f k).toNat) :
    Kept σ f ((σ.setLocal i a).setLocal j n) f := by
  have hn : ∀ {t} (k : Idx Γturn t), 2 ≤ k.toNat →
      TEnv.get (f k) ((σ.setLocal i a).setLocal j n).env = TEnv.get (f k) σ.env := fun k hk =>
    (TEnv.get_set_ne _ _ _ _ (hf k hk).2).trans (TEnv.get_set_ne _ _ _ _ (hf k hk).1)
  exact ⟨rfl, fun k hk => hn k hk, fun k l ⟨r, hr, hl⟩ => ⟨r, (hn k (arr_pos k)).trans hr, hl⟩⟩

theorem atTail_ne {t : LTy} (k : Idx Γturn t) (hk : 2 ≤ k.toNat) :
    (Idx.there (u := U) (Idx.there (u := U) (atTail (.there .here)))).toNat ≠ (Idx.there (u := U) (Idx.there (u := U) (atTail k))).toNat ∧
    (Idx.there (u := U) (Idx.there (u := U) (atTail .here))).toNat ≠ (Idx.there (u := U) (Idx.there (u := U) (atTail k))).toNat := by
  simp only [atTail, Idx.toNat, up_toNat]; omega

theorem push_kept {Γ : Ctx} {ω : State Port Γ} {f : ∀ {t}, Idx Γturn t → Idx Γ t}
    (a b : PrimTy.uint.Denote) : Kept ω f ((ω.push (t := U) a).push (t := U) b) (fun i => .there (.there (f i))) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ h => h⟩

theorem tail_ok {ω : State Port (ctxN 97 Γbuf)} {Γ₁ Γ₂ : Ctx} {A : Prog Port (U :: U :: ctxN 97 Γbuf) Γ₁}
    {B : Prog Port (U :: U :: ctxN 97 Γbuf) Γ₂} (hA : ends A = true) (hB : ends B = true)
    {o : Out Port ω.H (U :: U :: ctxN 97 Γbuf)} (h : Prog.run ω (tailP A B) = .ok o)
    {r : HRef ω.H bytesR} (hr : TEnv.get (up 97 (.there .here)) ω.env = some r) :
    Kept ω atTail o.st (fun i => .there (.there (atTail i))) ∧ ∃ a, a = ecrecoverBytes (elems ω.heap r) ∧ IsOwner ω.storage a ∧
      (TEnv.get (atTail (.there .here)) ω.env : PrimTy.uint.Denote).val < a.val ∧
      TEnv.get (.there (.there (atTail (.there .here)))) o.st.env = a ∧
      (TEnv.get (.there (.there (atTail .here))) o.st.env : PrimTy.uint.Denote).val =
        ((TEnv.get (atTail .here) ω.env : PrimTy.uint.Denote).val + 1) % 2 ^ 256 := by
  unfold tailP at h
  obtain ⟨o₁, h₁, p₁, h, q₁⟩ := run_cons_inv h
  obtain ⟨a, ha, rfl⟩ := decl_inv h₁
  obtain ⟨p₂, h, q₂⟩ := run_copy h
  obtain ⟨g₁, p₃, h, q₃⟩ := run_guard hA h
  obtain ⟨g₂, p₄, h, q₄⟩ := run_guard hB h
  obtain ⟨⟨x, n, e₀⟩, e₁, e₂⟩ := run_step (by simp only [atTail, Idx.toNat, up_toNat]; decide) h
  rw [q₁.trans (q₂.trans (q₃.trans q₄))]
  refine ⟨?_, a, hash_inv hr ha, owner_inv (not_inv g₂), le_inv g₁, e₁, e₂⟩
  rw [e₀]
  exact Kept.trans (push_kept a a) (sets_kept _ x n atTail_ne)
end
end Solidity.SignatureMultisig

namespace Solidity.SignatureMultisig
noncomputable section
set_option maxRecDepth 20000

theorem ks_lt : ∀ k ∈ ks, k < 256 := by decide

/-- The 97 byte writes: the buffer holds the four ABI words. -/
theorem writes_ok {ω : State Port Γbuf} {Δ : Ctx} {P : Prog Port (ctxN 97 Γbuf) Δ} {o : Out Port ω.H Δ}
    (h : Prog.run ω (wr 489 ks turnSrc (.there .here) P) = .ok o)
    (hb : ∃ r, TEnv.get (.there .here) ω.env = some r ∧
      (∀ (i : Idx Γturn B) r', TEnv.get (atBuf i) ω.env = some r' → r'.id ≠ r.id) ∧
      elems ω.heap r = List.replicate 128 0) :
    ∃ ω' : State Port (ctxN 97 Γbuf), Kept ω atBuf ω' atTail ∧
      (∀ i : Idx Γturn U, TEnv.get (atTail i) ω'.env = TEnv.get (atBuf i) ω.env) ∧
      Arr ω' (up 97 (.there .here)) (sigInput (TEnv.get (turnSrc 0) ω.env : PrimTy.uint.Denote).val
        (TEnv.get (turnSrc 1) ω.env : PrimTy.uint.Denote).val (TEnv.get (turnSrc 2) ω.env : PrimTy.uint.Denote).val
        (TEnv.get (turnSrc 3) ω.env : PrimTy.uint.Denote).val) ∧
      ∃ o' : Out Port ω'.H Δ, Prog.run ω' P = .ok o' ∧ o.st = o'.st := by
  obtain ⟨r, hr, hne, hz⟩ := hb
  obtain ⟨hp, env, ho, henv, hoth, hlen, hby⟩ := wr_run ks 489 ks_lt turnSrc (.there .here) P ω r hr h
  refine ⟨⟨ω.storage, ω.H, hp, env, ω.net, ω.selfBalance, ω.tx⟩,
    ⟨rfl, fun i _ => henv U (atBuf i), fun i l ⟨r', hr', hl⟩ => ⟨r', (henv _ _).trans hr',
      (congrArg (MObj.words bytesR) (hoth r' (hne i r' hr'))).trans hl⟩⟩,
    fun i => henv U (atBuf i), ⟨r, (henv _ _).trans hr, ?_⟩, ho⟩
  change (elems hp r).length = (elems ω.heap r).length at hlen
  change ∀ j, j < (elems ω.heap r).length → (elems hp r)[j]? = _ at hby
  rw [hz] at hlen hby
  refine sigInput_eq _ (fun j => (TEnv.get (turnSrc j) ω.env : PrimTy.uint.Denote).val) _ _ _ _
    (hlen.trans List.length_replicate) ⟨rfl, rfl, rfl, rfl⟩ fun j hj => ?_
  refine (hby j (by rwa [List.length_replicate])).trans ?_
  split
  · rfl
  · exact (congrArg (fun l : List Int => l[j]?) hz).trans (List.getElem?_replicate_of_lt hj)

theorem pushed_kept (σ : State Port Γturn) (vi ri si : PrimTy.uint.Denote) : Kept σ (fun i => i)
    (pushed σ vi ri si) (fun i => .there (.there (.there (.there (.there i))))) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ h => h⟩

/-- What a returning turn did, from `σ` to `τ`: the signature at `i` is `s`-low and recovers, over the
digest, an owner above `previous`, which becomes `previous`. -/
structure Turned {Δ : Ctx} (σ : State Port Γturn) (τ : State Port Δ) (g : ∀ {t}, Idx Γturn t → Idx Δ t)
    (vs rs ss : List Int) : Prop where
  kept : Kept σ (fun i => i) τ g
  next : (TEnv.get (g .here) τ.env : PrimTy.uint.Denote).val =
    ((TEnv.get .here σ.env : PrimTy.uint.Denote).val + 1) % 2 ^ 256
  owner : IsOwner σ.storage (TEnv.get (g (.there .here)) τ.env)
  above : (TEnv.get (.there .here) σ.env : PrimTy.uint.Denote).val <
    (TEnv.get (g (.there .here)) τ.env : PrimTy.uint.Denote).val
  signed : ∃ vi ri si : Int, vs[(TEnv.get .here σ.env : PrimTy.uint.Denote).val.toNat]? = some vi ∧
    rs[(TEnv.get .here σ.env : PrimTy.uint.Denote).val.toNat]? = some ri ∧
    ss[(TEnv.get .here σ.env : PrimTy.uint.Denote).val.toNat]? = some si ∧ si ≤ halfOrder ∧
    ecrecoverBytes (sigInput (TEnv.get (.there v5) σ.env : PrimTy.uint.Denote).val vi ri si) =
      TEnv.get (g (.there .here)) τ.env

theorem Turned.drop {Δ : Ctx} {σ : State Port Γturn} {τ : State Port Δ} {vs rs ss} (e : Ext Γturn Δ)
    (h : Turned σ τ (fun i => i.ext e) vs rs ss) : Turned σ (τ.drop e) (fun i => i) vs rs ss := by
  have hd : ∀ {t} (i : Idx Γturn t), TEnv.get i (τ.drop e).env = TEnv.get (i.ext e) τ.env :=
    fun i => (TEnv.get_ext_drop i e _).symm
  obtain ⟨⟨k₁, k₂, k₃⟩, h₁, h₂, h₃, h₄⟩ := h
  refine ⟨⟨k₁, fun i hi => (hd i).trans (k₂ i hi), fun i l hl => ?_⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨r, hr, hl⟩ := k₃ i l hl
    exact ⟨r, (hd i).trans hr, hl⟩
  · rw [hd]; exact h₁
  · rw [hd]; exact h₂
  · rw [hd]; exact h₃
  · rw [hd]; exact h₄

theorem turn_run {σ : State Port Γturn} {o : Out Port σ.H (U :: U :: ctxN 97 Γbuf)}
    (h : Prog.run σ turn = .ok o) {vs rs ss : List Int} (hv : Arr σ v5 vs)
    (hr : Arr σ (.there (.there (.there (.there .here)))) rs) (hs : Arr σ (.there v2) ss) :
    Turned σ o.st (fun i => .there (.there (atTail i))) vs rs ss := by
  obtain ⟨rv, hv, rfl⟩ := hv
  obtain ⟨rr, hr, rfl⟩ := hr
  obtain ⟨rs, hs, rfl⟩ := hs
  obtain ⟨vi, ri, si, hvi, hri, hsi, hlow, o₁, h₁, e₁⟩ := head_ok h hv hr hs
  rw [turn_mid] at h₁
  obtain ⟨ω, hω, o₂, h₂, e₂⟩ := mid_ok h₁
  obtain ⟨w₀, w₁, w₂, w₃⟩ := hω.words
  obtain ⟨Γ₁, Γ₂, A, B, hA, hB, et⟩ := turn_tail
  rw [turn_writes, et] at h₂
  obtain ⟨ω', hk', hv', ⟨r, hr, hb⟩, o₃, h₃, e₃⟩ := writes_ok h₂ hω.buf
  obtain ⟨hk, a, ha, hown, hlt, hp, hi⟩ := tail_ok hA hB h₃ hr
  rw [hb, w₀, w₁, w₂, w₃] at ha
  rw [hv', hω.vals] at hlt hi
  rw [hk'.storage, hω.kept.storage] at hown
  rw [e₁.trans (e₂.trans e₃)]
  subst hp
  exact ⟨((pushed_kept σ vi ri si).trans hω.kept).trans (hk'.trans hk), hi, hown, hlt,
    vi.val, ri.val, si.val, hvi, hri, hsi, hlow, ha.symm⟩

theorem turn_ok {σ : State Port Γturn} {o : Out Port σ.H (U :: U :: ctxN 97 Γbuf)}
    (h : Prog.run σ turn = .ok o) {vs rs ss : List Int} (hv : Arr σ v5 vs)
    (hr : Arr σ (.there (.there (.there (.there .here)))) rs) (hs : Arr σ (.there v2) ss) :
    Turned σ (o.st.drop turn.ext) (fun i => i) vs rs ss :=
  Turned.drop turn.ext (turn_run h hv hr hs)
end
end Solidity.SignatureMultisig
