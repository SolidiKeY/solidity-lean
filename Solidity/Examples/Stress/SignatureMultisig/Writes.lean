import Solidity.Examples.Stress.SignatureMultisig.Port
import Solidity.Semantics.AllocBytes
import Solidity.Calculus.RunFrameMem

/-!
# The byte writes of one `ecrecover` call

Lemmas on returning runs of the loop body of `_checkSignatures` in `SignatureMultisigPort`:
inversions of its statements, its shape, and the 97 byte writes the importer inlines for
`ecrecover(digest, vi, ri, si)`.
-/

namespace Solidity.SignatureMultisig

section
variable {C : Contract} {Γ Γ' : Ctx}

abbrev ctxN : Nat → Ctx → Ctx
  | 0, Γ => Γ
  | n + 1, Γ => ctxN n (.val .uint :: Γ)

def up : (n : Nat) → {Γ : Ctx} → {t : LTy} → Idx Γ t → Idx (ctxN n Γ) t
  | 0, _, _, i => i
  | n + 1, _, _, i => up n (.there i)

/-- The writes of `abi.encode` at the bytes `ks`, from the word each byte lies in, then `P`. -/
def wr : (b : Nat) → (ks : List Nat) → {Γ : Ctx} → (Nat → Idx Γ (.val .uint)) →
    Idx Γ (.mem bytesR) → Prog C (ctxN ks.length Γ) Γ' → Prog C Γ Γ'
  | _, [], _, _, _, P => P
  | b, k :: ks, _, src, buf, P =>
    .cons (.declLocal .uint (.fresh "se" b) (some (.binop .mod rfl rfl
        (.binop .shr rfl rfl (.simple (.local (src (k / 32))))
          (.simple (.lit ((248 - 8 * (k % 32) : Nat) : Int) (PrimTy.inRange_uint_of_lt (by omega)))))
        (.simple (.lit 256 (by decide))))))
      (.cons (.assignMem (.index .dyn (.var (.there buf) rfl)
          (.simple (.lit ((k % 256 : Nat) : Int) (PrimTy.inRange_uint_of_lt (by omega)))))
          (.val (.simple (.local .here))))
        (wr (b + 1) ks (fun j => .there (src j)) (.there buf) P))

/-- A run of `s; P` is a run of `s`, then one of `P`. -/
theorem run_cons_inv {Γ₁ Γ₂ : Ctx} {σ : State C Γ} {o : Out C σ.H Γ₂} {s : Stmt C Γ Γ₁}
    {P : Prog C Γ₁ Γ₂} (h : Prog.run σ (.cons s P) = .ok o) :
    ∃ o₁, Stmt.run σ s = .ok o₁ ∧ ∃ o₂, Prog.run o₁.st P = .ok o₂ ∧ o.st = o₂.st := by
  cases hs : Stmt.run σ s with
  | error e =>
    change TRun.seq s.runR P.runR σ = _ at h
    unfold TRun.seq at h
    rw [show s.runR σ = Stmt.run σ s from rfl, hs] at h; cases h
  | ok o₁ =>
    rw [Prog.run_cons_ok hs] at h
    obtain ⟨o₂, h₂, rfl⟩ := tmap_ok_inv h
    exact ⟨o₁, rfl, o₂, h₂, rfl⟩

set_option maxRecDepth 4000 in
/-- `uint x = i / 2^a % 256;` declares that byte of `i`. -/
theorem byte_step (σ : State C Γ) (i : Idx Γ (.val .uint)) (x : Var) (a : Nat) (ha : a < 256)
    (h2 h3) {o : Out C σ.H (.val .uint :: Γ)}
    (hh : Stmt.run σ (.declLocal .uint x (some (Val.binop (p := .uint) (q := .uint) .mod rfl rfl
      (Val.binop (p := .uint) (q := .uint) .shr rfl rfl (.simple (.local i))
        (.simple (.lit (a : Int) h2))) (.simple (.lit 256 h3))))) = .ok o) :
    ∃ v : PrimTy.uint.Denote, o.st = σ.push (t := .val .uint) v ∧
      v.val = (TEnv.get i σ.env : PrimTy.uint.Denote).val / 2 ^ a % 256 := by
  change TRun.declLocal .uint (some _) σ = _ at hh
  unfold TRun.declLocal at hh
  obtain ⟨v, hv, hh⟩ := tbind_ok_inv hh
  cases hh
  change (Except.bind (Except.ok (TEnv.get i σ.env : PrimTy.uint.Denote) : TRes PrimTy.uint.Denote) fun x =>
    TRes.ofOpt (BinOp.evalT .shr (p := .uint) rfl x (PrimTy.ofLit .uint a h2))) >>= (fun y =>
    TRes.ofOpt (BinOp.evalT .mod (p := .uint) rfl y (PrimTy.ofLit .uint 256 h3))) = .ok v at hv
  obtain ⟨y, hy, hv⟩ := tbind_ok_inv hv
  change TRes.ofOpt (BinOp.evalT .shr (p := .uint) rfl _ _) = .ok y at hy
  refine ⟨v, rfl, ?_⟩
  have key : ∀ {m : Int} {w : PrimTy.uint.Denote}, TRes.ofOpt (PrimTy.ofInt? .uint m) = .ok w → w.val = m := by
    intro m w h
    unfold PrimTy.ofInt? at h
    dsimp only at h
    split at h
    · cases h; rfl
    · cases h
  have e1 : y.val = (TEnv.get i σ.env : PrimTy.uint.Denote).val / 2 ^ a := by
    have h := key (m := if (a : Int) < 256 then _ / 2 ^ (a : Int).toNat else _) hy
    rw [if_pos (by omega)] at h; exact h
  have e2 : v.val = Int.tmod y.val 256 := key hv
  have h0 : 0 ≤ y.val := (of_decide_eq_true y.2).1
  rw [e2, Int.tmod_eq_emod_of_nonneg h0, e1]

/-- `buf[k] = i;` writes one byte and keeps every other object. -/
theorem write_step (σ : State C Γ) (buf : Idx Γ (.mem bytesR)) (i : Idx Γ (.val .uint)) (k : Nat)
    (h h2) {o : Out C σ.H Γ} (r : HRef σ.H bytesR) (hb : TEnv.get buf σ.env = some r)
    (hh : Stmt.run σ (.assignMem (.index .dyn (.var buf h) (.simple (.lit (k : Int) h2)))
      (.val (.simple (.local i)))) = .ok o) :
    ∃ hp : Heap σ.H, o.st = σ.withHeap hp ∧
      MObj.words bytesR (hp.get r) =
        (MObj.words bytesR (σ.heap.get r)).set k (TEnv.get i σ.env : PrimTy.uint.Denote).val ∧
      ∀ r' : HRef σ.H bytesR, r'.id ≠ r.id → hp.get r' = σ.heap.get r' := by
  change TRun.assignMem _ _ σ = _ at hh
  unfold TRun.assignMem at hh
  obtain ⟨mv, hmv, hh⟩ := tbind_ok_inv hh
  obtain ⟨ad, had, hh⟩ := tbind_ok_inv hh
  obtain ⟨hp, hhp, hh⟩ := tbind_ok_inv hh
  cases hh
  refine ⟨hp, rfl, ?_⟩
  cases hmv
  simp only [MLoc.addrT, MPath.mvalT, hb, bind, Except.bind, Val.evalT, pure, Except.pure] at had
  cases had
  simp only [Heap.writeAddr, Heap.setIndex] at hhp
  split at hhp
  · cases hhp
    refine ⟨?_, fun r' hr => (Heap.get_set_ne σ.heap r r' (Ne.symm hr) _ :)⟩
    rw [Heap.get_set_same]
    simp only [MObj.setElem_dyn, MObj.words, List.map_set]
    rfl
  · cases hhp

/-- A run of byte writes at the positions `ks` puts each byte there and keeps everything else. -/
theorem wr_run : ∀ (ks : List Nat) (b : Nat) (_ : ∀ k ∈ ks, k < 256) {Γ : Ctx}
    (src : Nat → Idx Γ (.val .uint)) (buf : Idx Γ (.mem bytesR)) (P : Prog C (ctxN ks.length Γ) Γ')
    (σ : State C Γ) {o : Out C σ.H Γ'} (r : HRef σ.H bytesR), TEnv.get buf σ.env = some r →
    Prog.run σ (wr b ks src buf P) = .ok o →
    ∃ (hp : Heap σ.H) (env : TEnv C σ.H (ctxN ks.length Γ)),
      (∃ o', Prog.run (⟨σ.storage, σ.H, hp, env, σ.net, σ.selfBalance, σ.tx⟩ : State C _) P
        = .ok o' ∧ o.st = o'.st) ∧
      (∀ t (i : Idx Γ t), TEnv.get (up ks.length i) env = TEnv.get i σ.env) ∧
      (∀ r' : HRef σ.H bytesR, r'.id ≠ r.id → hp.get r' = σ.heap.get r') ∧
      (MObj.words bytesR (hp.get r)).length = (MObj.words bytesR (σ.heap.get r)).length ∧
      ∀ j, j < (MObj.words bytesR (σ.heap.get r)).length → (MObj.words bytesR (hp.get r))[j]? =
        if j ∈ ks then
          some ((TEnv.get (src (j / 32)) σ.env : PrimTy.uint.Denote).val / 2 ^ (248 - 8 * (j % 32)) % 256)
        else (MObj.words bytesR (σ.heap.get r))[j]?
  | [], _, _, Γ, src, buf, P, σ, o, r, hb, h =>
    ⟨σ.heap, σ.env, ⟨o, h, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, rfl, fun j _ => by rw [if_neg (by simp)]⟩
  | k :: ks, b, hk, Γ, src, buf, P, σ, o, r, hb, h => by
    unfold wr at h
    obtain ⟨o₁, h₁, o₂, h₂, e₂⟩ := run_cons_inv h
    obtain ⟨v, e₁, hv⟩ := byte_step σ (src (k / 32)) _ _ (by omega) _ _ h₁
    obtain ⟨st₁, x₁⟩ := o₁
    cases e₁
    obtain ⟨o₃, h₃, o₄, h₄, e₄⟩ := run_cons_inv h₂
    obtain ⟨hp, e₃, hw, hne⟩ :=
      write_step (σ.push (t := .val .uint) v) (.there buf) .here (k % 256) _ _ r hb h₃
    rw [Nat.mod_eq_of_lt (hk k (.head _))] at hw
    obtain ⟨st₃, x₃⟩ := o₃
    cases e₃
    obtain ⟨hp', env', ⟨o', ho', eo'⟩, henv, hoth, hlen, hby⟩ :=
      wr_run ks (b + 1) (fun j hj => hk j (.tail _ hj)) _ _ P _ r hb h₄
    refine ⟨hp', env', ⟨o', ho', e₂.trans (e₄.trans eo')⟩, fun t i => henv t (.there i),
      fun r' hr => (hoth r' hr).trans (hne r' hr),
      hlen.trans ?_, fun j hj => ?_⟩
    · show (MObj.words bytesR (hp.get r)).length = _
      rw [hw, List.length_set]; rfl
    · have hj' : j < (MObj.words bytesR (hp.get r)).length := by rw [hw, List.length_set]; exact hj
      refine (hby j hj').trans ?_
      show (if _ then _ else (MObj.words bytesR (hp.get r))[j]?) = _
      by_cases hr : j ∈ ks
      · rw [if_pos hr, if_pos (.tail _ hr)]; rfl
      · rw [if_neg hr]
        by_cases hjk : j = k
        · subst hjk
          rw [if_pos (.head _), hw]
          exact (List.getElem?_set_self hj).trans (congrArg some hv)
        · rw [hw, List.getElem?_set_ne (Ne.symm hjk), if_neg (by simp [hjk, hr])]; rfl
end

noncomputable section
abbrev Port := SignatureMultisigPort
abbrev U : LTy := .val .uint
abbrev B : LTy := .mem bytesR

/-- The program after its first `n` statements. -/
def after {C : Contract} : Nat → {Γ Γ' : Ctx} → Prog C Γ Γ' → (Δ : Ctx) × Prog C Δ Γ'
  | n + 1, _, _, .cons _ P => after n P
  | _, Γ, _, P => ⟨Γ, P⟩

/-- The body of the call or loop a program starts with. -/
def inner {C : Contract} : {Γ Γ' : Ctx} → Prog C Γ Γ' → (Δ : Ctx) × (Δ' : Ctx) × Prog C Δ Δ'
  | _, _, .cons (.call _ _ _ body) _ => ⟨_, _, body⟩
  | _, _, .cons (.loop _ _ body) _ => ⟨_, _, body⟩
  | Γ, Γ', P => ⟨Γ, Γ', P⟩

/-- `execute`'s own body, its calls inlined by the elaborator. -/
abbrev execBody := (inner (after 7 SignatureMultisigPort.execute).2).2.2
abbrev checkBody := (inner (after 15 execBody).2).2.2
abbrev Γturn : Ctx := [U, U, U, B, B, B, U]
/-- One turn of `_checkSignatures`' loop. -/
def turn : Prog Port Γturn (inner (after 4 checkBody).2).2.1 := (inner (after 4 checkBody).2).2.2
def turnSrc : Nat → Idx (U :: B :: U :: U :: U :: U :: U :: U :: U :: U :: U :: U :: Γturn) U
  | 0 => .there (.there (.there (.there (.there (.there .here)))))
  | 1 => .there (.there (.there (.there (.there .here))))
  | 2 => .there (.there (.there (.there .here)))
  | _ => .there (.there (.there .here))
def ks : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,63,
  64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,
  96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127]
abbrev Γbuf : Ctx := U :: B :: U :: U :: U :: U :: U :: U :: U :: U :: U :: U :: Γturn
def turnTail : Prog Port (ctxN 97 Γbuf) (inner (after 4 checkBody).2).2.1 := (after (13 + 194) turn).2
set_option maxRecDepth 20000 in
/-- After its first 13 statements a turn is the 97 byte writes of the ABI encoding. -/
theorem turn_writes : (after 13 turn).2 = wr 489 ks turnSrc (.there .here) turnTail := by rfl
end

section
variable {C : Contract} {Γ Γ' : Ctx}

/-- `p x = e;` pushes the value of `e`. -/
theorem decl_inv {σ : State C Γ} {p : PrimTy} {x : Var} {e : Val C Γ p} {o : Out C σ.H (.val p :: Γ)}
    (h : Stmt.run σ (.declLocal p x (some e)) = .ok o) :
    ∃ v, e.evalT σ = .ok v ∧ o = ⟨σ.push (t := .val p) v, List.prefix_refl _⟩ := by
  obtain ⟨v, hv, h⟩ := tbind_ok_inv (show TRun.declLocal p (some e) σ = _ from h)
  cases h; exact ⟨v, hv, rfl⟩

/-- A program that ends in `revert`. -/
def ends : {Γ Γ' : Ctx} → Prog C Γ Γ' → Bool
  | _, _, .cons .revert _ => true
  | _, _, .cons _ P => ends P
  | _, _, .nil => false

/-- A program that ends in `revert` never returns. -/
theorem ends_run : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → ends P = true → (σ : State C Γ) →
    (o : Out C σ.H Γ') → Prog.run σ P ≠ .ok o
  | _, _, .nil, h, _, _, _ => by cases h
  | _, _, .cons s P, h, σ, o, hr => by
    obtain ⟨o₁, h₁, o₂, h₂, -⟩ := run_cons_inv hr
    by_cases hP : ends P = true
    · exact ends_run P hP _ _ h₂
    · cases s <;> first | exact hP h | cases h₁

/-- `if (c) revert …;` returned: `c` was false and nothing changed. -/
theorem guard_inv {σ : State C Γ} {Γ₁ : Ctx} {c : Val C Γ .bool} {A : Prog C Γ Γ₁}
    (hA : ends A = true) {o : Out C σ.H Γ} (h : Stmt.run σ (.ite c A .nil) = .ok o) :
    c.evalT σ = .ok false ∧ o = ⟨σ, List.prefix_refl _⟩ := by
  obtain ⟨v, hv, h⟩ := tbind_ok_inv
    (show TRun.ite c A.ext A.runR (Prog.ext (.nil : Prog C Γ Γ)) (Prog.runR .nil) σ = _ from h)
  cases v with
  | true =>
    obtain ⟨o', h', -⟩ := tmap_ok_inv (show (Prog.run σ A).map _ = _ from h)
    exact (ends_run A hA σ o' h').elim
  | false => cases h; exact ⟨hv, rfl⟩

/-- `x = e;` stores the value of `e`. -/
theorem set_inv {σ : State C Γ} {p : PrimTy} {i : Idx Γ (.val p)} {e : Val C Γ p} {o : Out C σ.H Γ}
    (h : Stmt.run σ (.assignLocal i e) = .ok o) :
    ∃ v, e.evalT σ = .ok v ∧ o = ⟨σ.setLocal i v, List.prefix_refl _⟩ := by
  obtain ⟨v, hv, h⟩ := tbind_ok_inv (show TRun.assignLocal i e σ = _ from h)
  cases h; exact ⟨v, hv, rfl⟩

/-- `a[i]` of a memory array read: the element is there. -/
theorem elem_inv {σ : State C Γ} {b : Idx Γ (.mem bytesR)} {hm} {s : Simple C Γ .uint}
    {r : HRef σ.H bytesR} (hb : TEnv.get b σ.env = some r) {v : PrimTy.uint.Denote}
    (h : Val.evalT σ (.readMem (.index .dyn (.var b hm) (.simple s))) = .ok v) :
    (MObj.words bytesR (σ.heap.get r))[(s.evalT σ).val.toNat]? = some v.val := by
  obtain ⟨a, ha, h⟩ := tbind_ok_inv h
  simp only [MLoc.addrT, MPath.mvalT, hb, bind, Except.bind, pure, Except.pure] at ha
  cases ha
  have h : σ.heap.index r .dyn (s.evalT σ) = some v := TRes.ofOpt_ok h
  rw [Heap.index, MObj.elems_dyn] at h
  simp only [MObj.words, List.getElem?_map]
  exact (congrArg (Option.map fun v : PrimTy.uint.Denote => v.val) h :)

/-- `keccak256(buf)` and `ecrecover(buf)` read the words of `buf`. -/
theorem hash_inv {σ : State C Γ} {b : Idx Γ (.mem bytesR)} {hm} {k : HashKind}
    {r : HRef σ.H bytesR} (hb : TEnv.get b σ.env = some r) {v : PrimTy.uint.Denote}
    (h : Val.evalT σ (.hash k (.var b hm) rfl) = .ok v) :
    v = k.apply (MObj.words bytesR (σ.heap.get r)) := by
  simp only [Val.evalT, MPath.mvalT, hb, bind, Except.bind, pure, Except.pure] at h
  cases h; rfl

noncomputable section
/-- `isOwner[a]` in the storage `st`. -/
def IsOwner (st : Storage Port) (a : PrimTy.uint.Denote) : Prop :=
  ∃ v, st.find ((SRef.ofRoot (C := Port) "isOwner" rfl).index .map a) = some v ∧ SVal.view v = true
end
end

noncomputable section

/-- Half the secp256k1 order, `HALF_ORDER`. -/
abbrev halfOrder : Int := 57896044618658097711785492504343953926418782139537452191302581570759080747168

abbrev v2 {Γ : Ctx} {a b : LTy} {t} : Idx (a :: b :: t :: Γ) t := .there (.there .here)
abbrev v5 {Γ : Ctx} {a b c d e : LTy} {t} : Idx (a :: b :: c :: d :: e :: t :: Γ) t :=
  .there (.there (.there (.there (.there .here))))

set_option maxRecDepth 20000 in
/-- The head of a turn: read `v[i]`, `r[i]`, `s[i]` and refuse a high `s`. -/
theorem turn_head : ∃ (Γ₁ : Ctx) (A : Prog Port (U :: U :: U :: U :: U :: Γturn) Γ₁), ends A = true ∧
    turn = (.cons (.declLocal .uint (.fresh "se" 473) (some (.readMem (.index .dyn (.var v5 rfl) (.simple (.local .here))))))
    (.cons (.declLocal .uint (.fresh "se" 474) (some (.readMem (.index .dyn (.var v5 rfl) (.simple (.local (.there .here)))))))
    (.cons (.declLocal .uint (.fresh "se" 475) (some (.readMem (.index .dyn (.var v5 rfl) (.simple (.local v2))))))
    (.cons (.declLocal .uint (.fresh "se" 479) (some (.simple (.lit halfOrder (by decide)))))
    (.cons (.declLocal .uint (.fresh "se" 480) (some (.simple (.local (.there .here)))))
    (.cons (.ite (.binop .gt rfl rfl (.simple (.local .here)) (.simple (.local (.there .here)))) A .nil)
      (after 6 turn).2)))))) := ⟨_, _, rfl, rfl⟩

/-- The statements that enter the inlined `ecrecover` and allocate its buffer, then `P`. -/
def mid {Δ : Ctx} (P : Prog Port Γbuf Δ) : Prog Port (U :: U :: U :: U :: U :: Γturn) Δ :=
    (.cons (.declLocal .uint (.fresh "se" 482) (some (.simple (.local (.there (.there (.there (.there (.there (.there v5))))))))))
    (.cons (.declLocal .uint (.fresh "se" 483) (some (.simple (.local v5))))
    (.cons (.declLocal .uint (.fresh "se" 484) (some (.simple (.local v5))))
    (.cons (.declLocal .uint (.fresh "se" 485) (some (.simple (.local v5))))
    (.cons (.declLocal .uint (.fresh "se" 487) (some (.simple (.lit 128 (by decide)))))
    (.cons (.declMem bytesR (.fresh "mv" 486) (some (.newArr (.local .here) rfl)) rfl rfl)
    (.cons (.declLocal .uint (.fresh "se" 488) (some (.simple (.lit 128 (by decide)))))
      P)))))))

set_option maxRecDepth 20000 in
/-- The middle of a turn: the arguments and the 128-byte buffer. -/
theorem turn_mid : (after 6 turn).2 = mid (after 13 turn).2 := rfl
/-- A local of the turn, below the call's twelve locals. -/
abbrev atBuf {t : LTy} (i : Idx Γturn t) : Idx Γbuf t :=
  .there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there i)))))))))))
/-- A local of the turn, below the 97 bytes too. -/
def atTail {t : LTy} (i : Idx Γturn t) : Idx (ctxN 97 Γbuf) t := up 97 (atBuf i)
abbrev isOwnerAt {Γ : Ctx} (i : Idx Γ U) : Val Port Γ .bool :=
  .read (.index .map (.loc (.root "isOwner" rfl)) (.simple (.local i)))

/-- The statements after the byte writes: hash the buffer, check the signer, step. -/
def tailP {Γ₁ Γ₂ : Ctx} (A : Prog Port (U :: U :: ctxN 97 Γbuf) Γ₁)
    (B : Prog Port (U :: U :: ctxN 97 Γbuf) Γ₂) : Prog Port (ctxN 97 Γbuf) (U :: U :: ctxN 97 Γbuf) :=
    (.cons (.declLocal .uint (.fresh "se" 586) (some (.hash .ecrecover (.var (up 97 (.there .here)) rfl) rfl)))
    (.cons (.declLocal .uint (.fresh "se" 476) (some (.simple (.local .here))))
    (.cons (.ite (.binop .le rfl rfl (.simple (.local .here)) (.simple (.local (.there (.there (atTail (.there .here))))))) A .nil)
    (.cons (.ite (.unop .not rfl rfl (isOwnerAt .here)) B .nil)
    (.cons (.assignLocal (.there (.there (atTail (.there .here)))) (.simple (.local .here)))
    (.cons (.assignLocal (.there (.there (atTail .here))) (.binop (p := .uint) .addW rfl rfl
      (.simple (.local (.there (.there (atTail .here))))) (.simple (.lit 1 (by decide : PrimTy.uint.inRange 1 = true)))))
      .nil))))))

set_option maxRecDepth 20000 in
/-- The end of a turn is `tailP` with two reverting branches. -/
theorem turn_tail : ∃ (Γ₁ Γ₂ : Ctx) (A : Prog Port (U :: U :: ctxN 97 Γbuf) Γ₁)
    (B : Prog Port (U :: U :: ctxN 97 Γbuf) Γ₂), ends A = true ∧ ends B = true ∧ turnTail = tailP A B :=
  ⟨_, _, _, _, rfl, rfl, rfl⟩
end

end Solidity.SignatureMultisig

/-- info: 'Solidity.SignatureMultisig.wr_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SignatureMultisig.wr_run
