import Solidity.Examples.Stress.Eip712Hashing.Encoding
import Solidity.Theory.Typed.Mem
import Solidity.Semantics.RunFrame

/-!
# Running the ABI lowering's byte writes, one word at a time

The frontend lowers `keccak256(abi.encode(…))` to one statement per byte. `Live` is what a
run keeps while it fills the buffer, and `Live.word` runs the 2 `w` statements of a word at once.
-/

namespace Solidity.Examples.Stress.Eip712Hashing

variable {C : Contract} {Γ Γ₁ Γ₂ : Ctx}

def Ends (σ : State C Γ) (P : Prog C Γ Γ₁) (Q : State C Γ₁ → Prop) : Prop :=
  ∃ o, Prog.run σ P = .ok o ∧ Q o.st

theorem Ends.cons {σ : State C Γ} {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂} {Q} (o : Out C σ.H Γ₁)
    (h : s.run σ = .ok o) (k : Ends o.st P Q) : Ends σ (.cons s P) Q := by
  obtain ⟨o', h', q⟩ := k
  exact ⟨_, by rw [Prog.run_cons_ok h, h']; rfl, q⟩

theorem Ends.nil {σ : State C Γ} {Q : State C Γ → Prop} (h : Q σ) : Ends σ .nil Q := ⟨_, rfl, h⟩

/-- Byte `k / 8` of a word, from the right. -/
def byteD (v : Word) (k : Nat) : Word := uintOfNat (v.1.toNat / 2 ^ k % 256)

theorem ofInt_nat {n : Nat} (h : n < 2 ^ 256) : PrimTy.uint.ofInt? (n : Int) = some (uintOfNat n) := by
  have h' : PrimTy.uint.inRange (n : Int) = true := PrimTy.inRange_uint_of_lt h
  unfold PrimTy.ofInt?
  simp only [h', dite_true, uintOfNat, dif_pos h]
  rfl

theorem shr_word (v : Word) (k : Nat) (hk : k < 256) {h hl} :
    BinOp.evalT .shr h v (PrimTy.ofLit .uint (k : Int) hl) = some (uintOfNat (v.1.toNat / 2 ^ k)) := by
  obtain ⟨h0, h1⟩ := word_range v
  have e : BinOp.arithInt .shr v.1 (k : Int) = some ((v.1.toNat / 2 ^ k : Nat) : Int) := by
    rw [BinOp.arithInt, if_pos (by omega), Int.toNat_natCast, Int.natCast_ediv, Int.natCast_pow,
      Int.toNat_of_nonneg h0, Int.cast_ofNat_Int]
  have hv : BinOp.evalT .shr h v (PrimTy.ofLit .uint (k : Int) hl) =
    (BinOp.arithInt .shr v.1 (k : Int)).bind PrimTy.uint.ofInt? := rfl
  rw [hv, e, Option.bind_some,
    ofInt_nat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]

theorem mod_word {n : Nat} (hn : n < 2 ^ 256) {h hl} :
    BinOp.evalT .mod h (uintOfNat n) (PrimTy.ofLit .uint 256 hl) = some (uintOfNat (n % 256)) := by
  have hv : BinOp.evalT .mod h (uintOfNat n) (PrimTy.ofLit .uint 256 hl) =
    (BinOp.arithInt .mod (uintOfNat n).1 (256 : Nat)).bind PrimTy.uint.ofInt? := rfl
  have e : BinOp.arithInt .mod (n : Int) (256 : Nat) = some ((n % 256 : Nat) : Int) := by
    rw [BinOp.arithInt, if_neg (by decide), Int.ofNat_tmod]
  rw [hv, uintOfNat_val hn, e, Option.bind_some, ofInt_nat (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hn)]

theorem evalT_byte (σ : State C Γ) (j : Idx Γ (.val .uint)) (k : Nat) (hk : k < 256)
    {h h' hl hl'} {hq : BinOp.ret .mod .uint = .uint} {hq' : BinOp.ret .shr .uint = .uint} :
    Val.evalT σ (.binop .mod h hq (.binop .shr h' hq' (.simple (.local j)) (.simple (.lit (k : Int) hl)))
      (.simple (.lit 256 hl'))) = .ok (byteD (TEnv.get j σ.env) k) := by
  have hn : (TEnv.get j σ.env : Word).1.toNat / 2 ^ k < 2 ^ 256 := by
    have := word_range (TEnv.get j σ.env)
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  simp only [Val.evalT, Simple.evalT, BinOp.shortT, bind, Except.bind, shr_word _ k hk, TRes.ofOpt,
    mod_word hn, byteD]

theorem run_declLocal (σ : State C Γ) {p : PrimTy} (x : Var) (e : Val C Γ p) :
    Stmt.run σ (.declLocal p x (some e)) = (do
      let v ← e.evalT σ
      pure ⟨σ.push (t := .val p) v, List.prefix_refl _⟩) := rfl

theorem run_declMem (σ : State C Γ) {R : RefTy} (x : Var) (e : MRhs C Γ R) (h₂ h₃) :
    Stmt.run σ (.declMem R x (some e) h₂ h₃) = TRun.declMem R (some e) h₃ σ := rfl

theorem declMem_congr (σ : State C Γ) {a b : Simple C Γ .uint} (e : a.evalT σ = b.evalT σ) {h₁ h₃} :
    TRun.declMem bytesR (some (.newArr a h₁)) h₃ σ = TRun.declMem bytesR (some (.newArr b h₁)) h₃ σ := by
  let F (w : Word) : TRes (Out C σ.H (.mem bytesR :: Γ)) :=
    let g := σ.copyStToMG (newArrT bytesR w h₁) (RefTy.mapFree_of_newArrOk h₁)
    .ok ⟨g.st.push (t := .mem bytesR) (some g.val), g.ext⟩
  exact (show _ = F (a.evalT σ) from rfl).trans ((congrArg F e).trans rfl)

theorem run_assignMem (σ : State C Γ) {T : Ty} (l : MLoc C Γ T) (e : MSrc C Γ T) :
    Stmt.run σ (.assignMem l e) = TRun.assignMem l e σ := rfl

/-- What a run keeps while it fills the buffer `i`: the storage, the buffer's words, the word locals `xs`. -/
structure Live (σ : State C Γ) (st : Storage C) (i : Idx Γ (.mem bytesR)) (ws : List Word)
    (xs : List (Idx Γ (.val .uint) × Word)) : Prop where
  store : σ.storage = st
  buf : ∃ r : HRef σ.H bytesR, (TEnv.get i σ.env : Option (HRef σ.H bytesR)) = some r ∧
    (σ.heap.get r : {l : List (MVal σ.H (.prim .uint)) // l.length < 2 ^ 256}).1 = ws
  vals : ∀ p ∈ xs, (TEnv.get p.1 σ.env : Word) = p.2

def shift (t : LTy) (xs : List (Idx Γ (.val .uint) × Word)) : List (Idx (t :: Γ) (.val .uint) × Word) :=
  xs.map fun p => (p.1.there, p.2)

theorem Live.push {σ : State C Γ} {st i ws xs} (h : Live σ st i ws xs) (v : Word) :
    Live (σ.push (t := .val .uint) v) st i.there ws ((.here, v) :: shift _ xs) where
  store := h.store
  buf := h.buf
  vals p hp := by
    rcases List.mem_cons.1 hp with rfl | hp
    · rfl
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact h.vals q hq

theorem Live.write {σ : State C Γ} {st i ws xs} (h : Live σ st i ws xs) {p : Nat} {hp hm}
    (hl : p < ws.length) {j : Idx Γ (.val .uint)} :
    ∃ o, Stmt.run σ (.assignMem (.index .dyn (.var i hm) (.simple (.lit (p : Int) hp)))
      (.val (.simple (.local j)))) = .ok o ∧ Live o.st st i (ws.set p (TEnv.get j σ.env)) xs := by
  obtain ⟨r, hr, hw⟩ := h.buf
  have hlen : p < (MObj.elems .dyn (σ.heap.get r)).length := by
    rw [MObj.elems_dyn, hw]; exact hl
  have hp' : ((PrimTy.ofLit .uint (p : Int) hp).1).toNat = p := rfl
  refine ⟨⟨σ.withHeap (σ.heap.set r (MObj.setElem .dyn (σ.heap.get r) p (TEnv.get j σ.env))),
    List.prefix_refl _⟩, ?_, h.store, ⟨r, hr, ?_⟩, h.vals⟩
  · rw [run_assignMem]
    simp only [TRun.assignMem, MSrc.mvalT, Val.evalT, MLoc.addrT, MPath.mvalT, hr, Simple.evalT, bind,
      Except.bind, pure, Except.pure, Heap.writeAddr, Heap.setIndex, hp', if_pos hlen, TRes.ofOpt]
  · show ((σ.heap.set r _).get r : {l : List (MVal σ.H (.prim .uint)) // l.length < 2 ^ 256}).1 = _
    rw [Heap.get_set_same, MObj.setElem_dyn]
    show List.set _ _ _ = _
    rw [hw]

theorem Live.byte {σ : State C Γ} {st i ws xs P Q} (h : Live σ st i ws xs) {x : Var} (n p k : Nat)
    {j : Idx Γ (.val .uint)} {v : Word} (hj : xs[n]? = some (j, v)) (hl : p < ws.length) (hk : k < 256)
    {h₁ h₂ hl₁ hl₂ hp hm} {hq : BinOp.ret .mod .uint = .uint} {hq' : BinOp.ret .shr .uint = .uint}
    (next : ∀ σ' : State C (.val .uint :: Γ), Live σ' st i.there (ws.set p (byteD v k)) (shift _ xs) →
      Ends σ' P Q) :
    Ends σ (.cons (.declLocal .uint x (some (.binop .mod h₁ hq (.binop .shr h₂ hq'
        (.simple (.local j)) (.simple (.lit (k : Int) hl₁))) (.simple (.lit 256 hl₂)))))
      (.cons (.assignMem (.index .dyn (.var i.there hm) (.simple (.lit (p : Int) hp)))
        (.val (.simple (.local .here)))) P)) (Γ₁ := Γ₁) Q := by
  have hv : (TEnv.get j σ.env : Word) = v := h.vals _ (List.mem_of_getElem? hj)
  obtain ⟨o, ho, hL⟩ := (h.push (byteD v k)).write (hp := hp) (hm := hm) hl (j := .here)
  refine .cons ⟨σ.push (t := .val .uint) (byteD v k), List.prefix_refl _⟩ ?_ (.cons o ho (next _ ?_))
  · rw [run_declLocal]
    simp only [evalT_byte σ j k hk, hv, bind, Except.bind, pure, Except.pure]
  · exact ⟨hL.store, hL.buf, fun p hp => hL.vals p (.tail _ hp)⟩

theorem Live.copy {σ : State C Γ} {st i ws xs P Q} (h : Live σ st i ws xs) {x : Var}
    {j : Idx Γ (.val .uint)} (n : Nat) {v : Word} (hj : xs[n]? = some (j, v))
    (next : ∀ σ' : State C (.val .uint :: Γ), Live σ' st i.there ws ((.here, v) :: shift _ xs) →
      Ends σ' P Q) :
    Ends σ (.cons (.declLocal .uint x (some (.simple (.local j)))) P) (Γ₁ := Γ₁) Q := by
  have hv : (TEnv.get j σ.env : Word) = v := h.vals _ (List.mem_of_getElem? hj)
  exact .cons _ rfl (next _ (hv ▸ h.push _))

theorem Live.lit {σ : State C Γ} {st i ws xs P Q} (h : Live σ st i ws xs) {x : Var} {n : Int} {hn}
    (next : ∀ σ' : State C (.val .uint :: Γ),
      Live σ' st i.there ws ((.here, PrimTy.ofLit .uint n hn) :: shift _ xs) → Ends σ' P Q) :
    Ends σ (.cons (.declLocal .uint x (some (.simple (.lit n hn)))) P) (Γ₁ := Γ₁) Q :=
  .cons _ rfl (next _ (h.push _))

/-- The hash of the live buffer, as a word. -/
def hashWords (ws : List Word) : Word := keccakBytes (ws.map (·.1))

theorem Live.hash {σ : State C Γ} {st i ws xs P Q} (h : Live σ st i ws xs) {x : Var} {hm hp}
    (next : ∀ σ' : State C (.val .uint :: Γ),
      Live σ' st i.there ws ((.here, hashWords ws) :: shift _ xs) → Ends σ' P Q) :
    Ends σ (.cons (.declLocal .uint x (some (.hash .keccak (.var i hm) hp))) P) (Γ₁ := Γ₁) Q := by
  obtain ⟨r, hr, hw⟩ := h.buf
  refine .cons ⟨σ.push (t := .val .uint) (hashWords ws), List.prefix_refl _⟩ ?_ (next _ (h.push _))
  rw [run_declLocal]
  simp only [Val.evalT, MPath.mvalT, hr, bind, Except.bind, pure, Except.pure]
  show Except.ok _ = _
  simp only [Heap.hash, HashKind.apply, MObj.words, hashWords, ← hw]

theorem Live.alloc {σ : State C Γ} {st i ws xs P Q} (h : Live σ st i ws xs) {x : Var}
    {j : Idx Γ (.val .uint)} (n m : Nat) {v : Word} (hj : xs[n]? = some (j, v)) (hm : m < 2 ^ 256)
    (hv : v = PrimTy.ofLit .uint (m : Int) (PrimTy.inRange_uint_of_lt hm)) {h₁ h₂ h₃}
    (next : ∀ σ' : State C (.mem bytesR :: Γ),
      Live σ' st .here (List.replicate m (PrimTy.dflt .uint)) (shift _ xs) → Ends σ' P Q) :
    Ends σ (.cons (.declMem bytesR x (some (.newArr (.local j) h₁)) h₂ h₃) P) (Γ₁ := Γ₁) Q := by
  have hv' : (TEnv.get j σ.env : Word) = v := h.vals _ (List.mem_of_getElem? hj)
  refine .cons ⟨σ.allocPush (zerosObj σ.H m hm), List.prefix_append _ _⟩ ?_ (next _ ?_)
  · rw [← TRun.declMem_newArr_bytes σ m hm]
    rw [run_declMem]
    exact declMem_congr σ (a := .local j) (b := .lit (m : Int) (PrimTy.inRange_uint_of_lt hm)) (hv'.trans hv)
  · refine ⟨h.store, ⟨_, rfl, ?_⟩, ?_⟩
    · exact (congrArg (fun o : MObj _ bytesR => (o : {l : List (MVal _ (.prim .uint)) //
        l.length < 2 ^ 256}).1) (State.allocPush_get σ (zerosObj σ.H m hm))).trans (List.map_id' _)
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact (TEnv.get_wk _ q.1 σ.env).trans (h.vals q hq)

theorem Ends.literal {σ : State C Γ} {x : Var} {xs : List (Idx Γ (.val .uint) × Word)}
    (hx : ∀ p ∈ xs, (TEnv.get p.1 σ.env : Word) = p.2) (bs : List UInt8)
    (hn : bs.length < 2 ^ 256) {P : Prog C (.mem bytesR :: Γ) Γ₁} {Q}
    (next : ∀ σ' : State C (.mem bytesR :: Γ),
      Live σ' σ.storage .here (bs.map byteWord) (shift _ xs) → Ends σ' P Q) :
    Ends σ (litBytes x bs P) Q := by
  have hL : Live (σ.allocPush (bytesObj σ.H bs hn)) σ.storage .here (bs.map byteWord) (shift _ xs) := by
    refine ⟨rfl, ⟨_, rfl, ?_⟩, ?_⟩
    · exact (congrArg (fun o : MObj _ bytesR => (o : {l : List (MVal _ (.prim .uint)) //
        l.length < 2 ^ 256}).1) (State.allocPush_get σ (bytesObj σ.H bs hn))).trans (List.map_id' _)
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact (TEnv.get_wk _ q.1 σ.env).trans (hx q hq)
  obtain ⟨o, ho, hQ⟩ := next _ hL
  have hm := TRun.litBytesT_alloc σ bs hn P.runR
  rw [← Prog.run_litBytes x] at hm
  have hr : P.runR (σ.allocPush (bytesObj σ.H bs hn)) = .ok o := ho
  rw [hr] at hm
  cases e : Prog.run σ (litBytes x bs P) with
  | error e' => rw [e] at hm; cases hm
  | ok o' =>
    rw [e] at hm
    exact ⟨o', e, (Except.ok.inj hm : o'.st = o.st) ▸ hQ⟩

theorem Live.assign {σ : State C Γ} {st i ws xs P Q} (h : Live σ st i ws xs) {j k : Idx Γ (.val .uint)}
    {v : Word} (n : Nat) (hj : xs[n]? = some (j, v))
    (next : ∀ σ' : State C Γ, σ'.storage = st → (TEnv.get k σ'.env : Word) = v → Ends σ' P Q) :
    Ends σ (.cons (.assignLocal k (.simple (.local j))) P) (Γ₁ := Γ₁) Q := by
  have hv : (TEnv.get j σ.env : Word) = v := h.vals _ (List.mem_of_getElem? hj)
  exact .cons ⟨σ.setLocal k v, List.prefix_refl _⟩ (by rw [← hv]; rfl) (next _ h.store (TEnv.get_set k v σ.env))


theorem Ends.start {σ : State C Γ} {x : Var} {p : PrimTy} {P Q}
    (k : Ends (σ.push (t := .val p) (PrimTy.dflt p)) P Q) : Ends σ (.cons (.declLocal p x none) P) (Γ₁ := Γ₁) Q :=
  .cons _ rfl k

theorem shift_get {xs : List (Idx Γ (.val .uint) × Word)} {n : Nat} {j : Idx Γ (.val .uint)} {v : Word} {t}
    (h : xs[n]? = some (j, v)) :
    (shift t xs)[n]? = some (j.there, v) := by simp [shift, List.getElem?_map, h]

/-- `n` word locals declared. -/
def pushN : Nat → Ctx → Ctx
  | 0, Γ => Γ
  | n + 1, Γ => pushN n (.val .uint :: Γ)

def up {t : LTy} : (n : Nat) → {Γ : Ctx} → Idx Γ t → Idx (pushN n Γ) t
  | 0, _, i => i
  | n + 1, _, i => up n i.there

def shiftN : (n : Nat) → {Γ : Ctx} → List (Idx Γ (.val .uint) × Word) → List (Idx (pushN n Γ) (.val .uint) × Word)
  | 0, _, xs => xs
  | n + 1, _, xs => shiftN n (shift _ xs)

/-- A word's last `w` bytes, big-endian. -/
def be (v : Word) : Nat → List Word
  | 0 => []
  | w + 1 => byteD v (8 * w) :: be v w

/-- What the ABI lowering writes for the last `w` bytes of the local `j` at position `p`. -/
def wordProg : (w p x : Nat) → w ≤ 32 → p + w < 2 ^ 256 → {Γ : Ctx} → Idx Γ (.mem bytesR) →
    Idx Γ (.val .uint) → Prog C (pushN w Γ) Γ₁ → Prog C Γ Γ₁
  | 0, _, _, _, _, _, _, _, P => P
  | w + 1, p, x, hw, hp, _, i, j, P =>
    .cons (.declLocal .uint (.fresh "se" x) (some (.binop (p := .uint) .mod rfl rfl
      (.binop (p := .uint) .shr rfl rfl (.simple (.local j))
        (.simple (.lit ((8 * w : Nat) : Int) (PrimTy.inRange_uint_of_lt (by omega)))))
      (.simple (.lit 256 (by decide))))))
    (.cons (.assignMem (.index .dyn (.var i.there rfl) (.simple (.lit (p : Int)
        (PrimTy.inRange_uint_of_lt (by omega))))) (.val (.simple (.local .here))))
      (wordProg w (p + 1) (x + 1) (by omega) (by omega) i.there j.there P))

theorem Live.word {st : Storage C} {Q : State C Γ₁ → Prop} {v : Word} (n : Nat) : (w p x : Nat) → {hw : w ≤ 32} →
    {hp : p + w < 2 ^ 256} → {Γ : Ctx} → {σ : State C Γ} → {i : Idx Γ (.mem bytesR)} →
    {j : Idx Γ (.val .uint)} → {xs : List (Idx Γ (.val .uint) × Word)} → {P : Prog C (pushN w Γ) Γ₁} →
    (pre post : List Word) → pre.length = p →
    Live σ st i (pre ++ (List.replicate w (PrimTy.dflt .uint) ++ post)) xs → xs[n]? = some (j, v) →
    (∀ σ' : State C (pushN w Γ), Live σ' st (up w i) (pre ++ (be v w ++ post)) (shiftN w xs) → Ends σ' P Q) →
    Ends σ (wordProg w p x hw hp i j P) Q
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, next => next _ h
  | w + 1, p, x, hw, hp, Γ, σ, i, j, xs, P, pre, post, hl, h, hj, next => by
    refine h.byte n p (8 * w) hj ?_ (by omega) fun σ' h' => ?_
    · simp only [List.length_append, List.length_replicate]; omega
    · refine Live.word (st := st) (v := v) n w (p + 1) (x + 1) (pre ++ [byteD v (8 * w)]) post
        (by rw [List.length_append, hl]; rfl) ?_ (shift_get hj) fun σ'' h'' => ?_
      · simpa only [← hl, List.replicate_succ, List.cons_append, List.set_append_right _ _ (Nat.le_refl _),
          Nat.sub_self, List.set_cons_zero, List.append_assoc, List.nil_append] using h'
      · refine next _ ?_
        simpa only [be, List.append_assoc, List.cons_append, List.nil_append] using h''

theorem hashWords_bytes (bs : List UInt8) : hashWords (bs.map byteWord) = hashBytes bs := by
  unfold hashWords hashBytes; rw [List.map_map]; rfl

theorem byteWord_byteD (v : Word) (k : Nat) : byteWord (v.1.toNat / 256 ^ k % 256).toUInt8 = byteD v (8 * k) := by
  have h : v.1.toNat / 256 ^ k % 256 < 256 := Nat.mod_lt _ (by decide)
  rw [byteD, Nat.pow_mul]
  apply Subtype.ext
  rw [uintOfNat_val (Nat.lt_trans h (by decide))]
  show ((v.1.toNat / 256 ^ k % 256).toUInt8.toNat : Int) = _
  rw [UInt8.toNat_ofNat_of_lt' h]

theorem word32_be (v : Word) : (word32 v).map byteWord = be v 32 := by
  simp only [word32, Semantics.wordBytes, List.range, List.range.loop, List.map_cons, List.map_nil,
    byteWord_byteD, be]

/-- An `address` is its low 160 bits. -/
def addr (v : Word) : Word := uintOfNat (v.1.toNat % 2 ^ 160)

theorem byteD_addr_lo (v : Word) {k : Nat} (hk : k + 8 ≤ 160) : byteD (addr v) k = byteD v k := by
  unfold byteD addr
  rw [uintOfNat_val (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)), Int.toNat_natCast]
  congr 1
  obtain ⟨d, hd⟩ : ∃ d, 160 = k + (8 + d) := ⟨152 - k, by omega⟩
  rw [hd, Nat.pow_add 2 k, Nat.mod_mul_right_div_self, Nat.pow_add 2 8]
  exact Nat.mod_mul_right_mod _ 256 _

theorem byteD_addr_hi (v : Word) {k : Nat} (hk : 160 ≤ k) : byteD (addr v) k = PrimTy.dflt .uint := by
  unfold byteD addr
  rw [uintOfNat_val (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)), Int.toNat_natCast,
    Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (Nat.pow_le_pow_right (by decide) hk))]
  rfl

theorem word32_addr (v : Word) :
    (word32 (addr v)).map byteWord = List.replicate 12 (PrimTy.dflt .uint) ++ be v 20 := by
  rw [word32_be]
  simp (discharger := omega) only [be, byteD_addr_lo, byteD_addr_hi]
  rfl

/-- The word local at position `n`, the innermost first. -/
def wordAt {H : HTy} : {Γ : Ctx} → TEnv C H Γ → Nat → Option Word
  | [], _, _ => none
  | .val .uint :: _, e, 0 => some e.1
  | _ :: _, _, 0 => none
  | _ :: _, e, n + 1 => wordAt e.2 n

/-- What a function of `params` parameters returns: its return local, declared first. -/
def returned (params : Nat) (s : State C Γ) : Option Word := wordAt s.env (Γ.length - 1 - params)

theorem run_highS (σ : State C Γ) (i j k : Idx Γ (.val .uint)) {Γ' h h' hn} (E : Prog C Γ Γ')
    (e : (TEnv.get j σ.env : Word).1 < (TEnv.get i σ.env : Word).1) :
    Stmt.run σ (.ite (.binop (p := .uint) (q := .bool) .gt h h' (.simple (.local i)) (.simple (.local j)))
      (.cons (.assignLocal k (.simple (.lit 0 hn))) .nil) E) =
      .ok ⟨σ.setLocal k (PrimTy.dflt .uint), List.prefix_refl _⟩ := by
  have hc : Val.evalT σ (.binop (p := .uint) (q := .bool) .gt h h' (.simple (.local i)) (.simple (.local j))) =
      .ok (show PrimTy.bool.Denote from true) := by
    simp only [Val.evalT, Simple.evalT, BinOp.evalT, BinOp.evalNum, BinOp.shortT, bind, Except.bind, TRes.ofOpt,
      e, decide_true]
  show TRun.ite _ _ _ _ _ σ = _
  simp only [TRun.ite, hc, bind, Except.bind, boolT, if_true]
  rfl

end Solidity.Examples.Stress.Eip712Hashing
