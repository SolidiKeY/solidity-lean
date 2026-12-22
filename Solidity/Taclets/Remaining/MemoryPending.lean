import Solidity.Solkey.Taclets.Memory
import Solidity.Taclets.Remaining.StorageBitwise

/-! Two functions of `taclets/Memory.sol` derived by `⊢`: `storagePushMemoryPathArgument` and
`memoryBitwiseAssign`.

The closer walks a read of memory past a write where it can tell the two objects apart: one
fresh over a memory the other is older than (`LTm.identApart?`).  It misses two cases these
functions need, and `skipF` adds them:

* `older`: an object allocated before writes that have further allocations above them
  (`LTm.boundedIn` keeps the writes below a default allocation, `addM`);
* `elemFresh?`: a struct element of a new array, `list[0]` of `new Account[](1)`, is fresh over
  the memory the array was allocated in (`LTm.copyFresh?` knows members only).

`checkSkip` is `LFml.decideMem` with this pass before its walk of the reads (`LFml.closeMem`),
within the scoped closer's bounds (`LFml.boundsOk`). -/

namespace Solidity.Taclets.Remaining
open Solidity Decide
variable {C : Contract}

/-- `stripA` at a unary symbol: an allocation kept, over the stripped memory. -/
def strip1 {a s : Srt} (o : Op1 C a s) (x ihx : LTm C a) : LTm C s :=
  match o, ihx with
  | .addM R h, ihx => .app1 (.addM R h) ihx
  | o, _ => .app1 o x

/-- A memory without the writes on its spine, under its allocations too. -/
def stripA : {s : Srt} → LTm C s → LTm C s
  | _, .app1 o x => strip1 o x (stripA x)
  | _, .app2 o x y => o.stripStep x y (stripA x)
  | _, .app3 o x y z => o.stripStep x y z (stripA x)
  | _, t => t

section
variable {g : State C []} {ν : AEnv}

/-- The writes dropped, a memory has the same objects. -/
theorem stripA_sameH {u : Srt} (t : LTm C u) :
    Srt.SameHL (C := C) u (t.eval g ν) ((stripA t).eval g ν) := by
  induction t with
  | app1 o x ihx =>
    cases o
    case addM R hR =>
      intro μ hμ
      rw [LTm.eval_app1, Op1.eval_eq_evalM] at hμ
      simp only [Op1.evalM, Option.map_eq_some_iff] at hμ
      obtain ⟨μ₀, hμ₀, rfl⟩ := hμ
      obtain ⟨μ₁, h₁, e₁⟩ := ihx μ₀ hμ₀
      refine ⟨μ₁.then (μ₁.heap.allocDefault R hR), ?_, ?_⟩
      · show (LTm.app1 (.addM R hR) (stripA x)).eval g ν = _
        rw [LTm.eval_app1, Op1.eval_eq_evalM]
        simp only [Op1.evalM, h₁, Option.map_some]
      · exact SVal.copyStToM_H' _ hR μ₁.heap μ₀.heap e₁
    all_goals exact Srt.SameHL.refl _ _
  | app2 o x y ihx _ihy =>
    cases o
    case copySt =>
      rename_i hT
      intro μ hμ
      rw [LTm.eval_app2, Op2.eval_eq_evalM] at hμ
      simp only [Op2.evalM, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at hμ
      obtain ⟨μ₀, hμ₀, v, hv, rfl⟩ := hμ
      obtain ⟨μ₁, h₁, e₁⟩ := ihx μ₀ hμ₀
      refine ⟨μ₁.then (v.copyStToM μ₁.heap hT), ?_, ?_⟩
      · show (LTm.app2 (.copySt hT) (stripA x) y).eval g ν = _
        rw [LTm.eval_app2, Op2.eval_eq_evalM]
        simp only [Op2.evalM, h₁, hv, Option.bind_eq_bind, Option.bind_some]
      · exact SVal.copyStToM_H' v hT μ₁.heap μ₀.heap e₁
    all_goals exact Srt.SameHL.refl _ _
  | app3 o x y z ihx _ _ =>
    cases o
    case write =>
      intro μ hμ
      obtain ⟨μ₀, ad, w, hμ₀, -, -, hw⟩ := LTm.write_some hμ
      obtain ⟨μ₁, h₁, e₁⟩ := ihx μ₀ hμ₀
      refine ⟨μ₁, h₁, e₁.trans ?_⟩
      simp only [Grown.writeT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hw
      obtain ⟨_, -, _, -, _, -, rfl⟩ := hw
      rfl
    all_goals exact Srt.SameHL.refl _ _
  | _ => exact Srt.SameHL.refl _ _

/-- `older` at a unary symbol. -/
def older1 (W : LTm C .mem) {a s : Srt} (o : Op1 C a s) (x : LTm C a) (ih : Bool) : Bool :=
  match o, x with
  | .alloc R h, m₀ => W.onSpine (stripA (.app1 (.addM R h) m₀))
  | .mfield _, _ => ih
  | _, _ => false

/-- `older` at a binary symbol. -/
def older2 (W : LTm C .mem) {a b s : Srt} (o : Op2 C a b s) (x : LTm C a) (y : LTm C b)
    (ih : Bool) : Bool :=
  match o, x, y with
  | .copy h, m₀, v => W.onSpine (stripA (.app2 (.copySt h) m₀ v))
  | .iread, X, _ => W.onSpine (stripA X)
  | .mat _, _, _ => ih
  | _, _, _ => false

/-- The object a term names was allocated on the spine `W`, a memory without its writes. -/
def older (W : LTm C .mem) : {u : Srt} → LTm C u → Bool
  | _, .app1 o x => older1 W o x (older W x)
  | _, .app2 o x y => older2 W o x y (older W x)
  | _, _ => false

/-- A memory on the spine of another holds no object the other lacks. -/
theorem grows_of_onSpine {M A : LTm C .mem} (h : (stripA M).onSpine (stripA A) = true)
    {μ μA : Grown g.H (fun _ => Unit)} (hM : M.eval g ν = some μ) (hA : A.eval g ν = some μA) :
    μA.H' <+: μ.H' := by
  obtain ⟨μ₁, h₁, e₁⟩ := stripA_sameH M μ hM
  obtain ⟨μ₂, h₂, e₂⟩ := stripA_sameH A μA hA
  rw [← e₁, ← e₂]
  exact LTm.onSpine_grows h h₁ h₂

/-- What `older` accepts names an object of the memory. -/
theorem older_eval {M : LTm C .mem} {μ : Grown g.H (fun _ => Unit)}
    (hM : M.eval g ν = some μ) {u : Srt} (t : LTm C u) (h : older (stripA M) t = true) :
    Srt.BndL (C := C) μ.H'.length u (t.eval g ν) := by
  induction t with
  | app1 o x ihx =>
    cases o with
    | alloc R hR =>
      intro id hid
      simp only [older, older1] at h
      rw [LTm.eval_app1, Op1.eval_eq_evalM] at hid
      simp only [Op1.evalM, Option.map_eq_some_iff] at hid
      obtain ⟨μ₀, hμ₀, rfl⟩ := hid
      have hA : (LTm.app1 (.addM R hR) x).eval g ν =
          some (μ₀.then (μ₀.heap.allocDefault R hR)) := by
        rw [LTm.eval_app1, Op1.eval_eq_evalM]
        simp only [Op1.evalM, hμ₀, Option.map_some]
      exact Nat.lt_of_lt_of_le (HRef.id_lt _) (grows_of_onSpine h hM hA).length_le
    | mfield hf =>
      intro ad had
      simp only [older, older1] at h
      rw [LTm.eval_app1, Op1.eval_eq_evalM] at had
      simp only [Op1.evalM, Option.map_eq_some_iff] at had
      obtain ⟨id, hid, rfl⟩ := had
      exact ihx h id hid
    | _ => cases u <;> trivial
  | app2 o x y ihx _ =>
    cases o with
    | copy hR =>
      intro id hid
      simp only [older, older2] at h
      rw [LTm.eval_app2, Op2.eval_eq_evalM] at hid
      simp only [Op2.evalM, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at hid
      obtain ⟨μ₀, hμ₀, v, hv, rfl⟩ := hid
      exact Nat.lt_of_lt_of_le (HRef.id_lt _)
        (grows_of_onSpine h hM (LTm.copySt_eval (hU := hR) hμ₀ hv)).length_le
    | iread =>
      intro id hid
      simp only [older, older2] at h
      rw [LTm.eval_app2, Op2.eval_eq_evalM] at hid
      simp only [Op2.evalM, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at hid
      obtain ⟨μ₀, hμ₀, ad, -, r, -, rfl⟩ := hid
      exact Nat.lt_of_lt_of_le (HRef.id_lt r) (grows_of_onSpine h hM hμ₀).length_le
    | mat a =>
      intro ad had
      simp only [older, older2] at h
      rw [LTm.eval_app2, Op2.eval_eq_evalM] at had
      simp only [Op2.evalM, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at had
      obtain ⟨id, hid, k, -, rfl⟩ := had
      exact ihx h id hid
    | _ => cases u <;> trivial
  | _ => cases u <;> trivial

/-! ## The elements of a new array -/

/-- `o` an element address of an array the copy `X = copySt(m, S)` made. -/
def elemObj (X m : LTm C .mem) {U : Ty} (S : LTm C (.sv U)) {a b s : Srt} (o : Op2 C a b s)
    (x : LTm C a) : Bool :=
  match o, x with
  | .mat _, x => (copyObjN X m S memFuel x).isSome
  | _, _ => false

/-- `elemFresh?` at a binary symbol. -/
def elemStep {a b s : Srt} (o : Op2 C a b s) (X : LTm C a) (b : LTm C b) : Option (LTm C .mem) :=
  match o, X, b with
  | .iread, X, .app2 o' x _ =>
    match X.memView with
    | .copySt m _ S => if elemObj X m S o' x then some m else none
    | _ => none
  | _, _, _ => none

/-- An object a copy made, read at the copy in an array it made, is fresh over the memory
the copy grows. -/
def elemFresh? {s : Srt} (t : LTm C s) : Option (LTm C .mem) :=
  match t with
  | .app2 o X b => elemStep o X b
  | _ => none

/-- `elemFresh?` is sound: what the copy holds mirrors `S`, in objects the copy made. -/
theorem elemFresh?_eval {R : RefTy} {t : LTm C (.ident R)} {m : LTm C .mem}
    (h : elemFresh? t = some m) {id : Nat} (ht : (t.eval g ν : Option Nat) = some id) :
    ∃ μ : Grown g.H (fun _ => Unit), m.eval g ν = some μ ∧ μ.H'.length ≤ id := by
  cases t with
  | app2 o X b =>
    cases o
    case iread =>
      cases b with
      | app2 o' x i =>
        change (match X.memView with
          | .copySt m _ S => if elemObj X m S o' x then some m else none
          | _ => none) = some _ at h
        split at h
        case h_1 m' U hU S hX =>
          obtain rfl := LTm.memView_copySt hX
          split at h
          case isFalse => cases h
          case isTrue hc =>
            cases h
            cases o'
            case mat R₁ ak =>
              obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.1 hc
              cases hm : (m.eval g ν : Option (Grown g.H (fun _ => Unit))) with
              | none =>
                rw [LTm.eval_app2_none _ _ _ (LTm.eval_app2_none _ _ _ hm)] at ht; cases ht
              | some μ =>
                cases hS : (S.eval g ν : Option (SVal U)) with
                | none =>
                  have hX : (LTm.app2 (.copySt hU) m S).eval g ν = none := by
                    rw [LTm.eval_app2, hm, hS, Op2.eval_none_right g _ rfl]
                  rw [LTm.eval_app2_none _ _ _ hX] at ht; cases ht
                | some v =>
                  obtain ⟨r, v', hr, -, hM⟩ := copyObjN_eval hm hS memFuel _ S' hS'
                  refine ⟨μ, rfl, ?_⟩
                  rw [LTm.iread_evalT, LTm.copySt_eval hm hS, Option.bind_some] at ht
                  obtain ⟨bd, hbd, ht⟩ := Option.bind_eq_some_iff.1 ht
                  rw [LTm.eval_app2, Op2.eval_eq_evalM] at hbd
                  simp only [Op2.evalM, hr, Option.bind_eq_bind, Option.bind_some,
                    Option.bind_eq_some_iff, Option.some.injEq] at hbd
                  obtain ⟨k, -, rfl⟩ := hbd
                  obtain ⟨r₁, hr₁, ht⟩ := Option.bind_eq_some_iff.1 ht
                  cases ht
                  simp only [MAddrT.resolve_eq_resolveM, MAddrT.resolveM] at hr₁
                  change (((HRef.ofId? (v.copyStToM μ.heap hU).H' R₁ r.id).map
                    (MAddr.index · ak k)).bind (v.copyStToM μ.heap hU).heap.readAddr) = some r₁ at hr₁
                  rw [HRef.ofId?_self (r := r)] at hr₁
                  have hl : (MObj.elems ak ((v.copyStToM μ.heap hU).heap.get r))[k.1.toNat]? =
                      some r₁ := hr₁
                  have go : ∀ {n : Nat} (e : SVec _ n),
                      e.Mirrors (v.copyStToM μ.heap hU).heap μ.H'.length
                        (MObj.elems ak ((v.copyStToM μ.heap hU).heap.get r)) →
                      μ.H'.length ≤ (r₁ : HRef _ R).id := fun e he => by
                    rcases SVec.Mirrors.getElem e _ he k.1.toNat with ⟨-, hn⟩ | ⟨v₁, w, -, hw, hM₁⟩
                    · rw [hn] at hl; cases hl
                    · rw [hw] at hl; cases hl
                      exact SVal.Mirrors.id_ge v₁ _ hM₁
                  cases ak with
                  | dyn => cases v' with
                    | array e _ _ => simp only [SVal.Mirrors] at hM; exact go e hM.2
                  | fixed => cases v' with
                    | fixed e => simp only [SVal.Mirrors] at hM; exact go e hM.2
            all_goals cases hc
        all_goals cases h
      | _ => cases h
    all_goals cases h
  | _ => cases h

/-- The memory an identity is fresh over. -/
def fresh? {R : RefTy} (t : LTm C (.ident R)) : Option (LTm C .mem) :=
  match t.freshOverC? with
  | some m => some m
  | none => elemFresh? t

/-- `fresh?` is sound. -/
theorem fresh?_eval {R : RefTy} {t : LTm C (.ident R)} {m : LTm C .mem}
    (h : fresh? t = some m) {id : Nat} (ht : (t.eval g ν : Option Nat) = some id) :
    ∃ μ : Grown g.H (fun _ => Unit), m.eval g ν = some μ ∧ μ.H'.length ≤ id := by
  unfold fresh? at h
  split at h
  · rename_i m' hm
    cases h
    exact LTm.freshOverC?_eval hm ht
  · exact elemFresh?_eval h ht

/-- `t` is fresh over a memory `t'` is older than. -/
def fresher {R R' : RefTy} (t : LTm C (.ident R)) (t' : LTm C (.ident R')) : Bool :=
  match fresh? t with
  | some m => older (stripA m) t'
  | none => false

/-- The fresher object has the larger identity. -/
theorem fresher_lt {R R' : RefTy} {t : LTm C (.ident R)} {t' : LTm C (.ident R')}
    (h : fresher t t' = true) {id id' : Nat} (ht : (t.eval g ν : Option Nat) = some id)
    (ht' : (t'.eval g ν : Option Nat) = some id') : id' < id := by
  unfold fresher at h
  split at h
  · rename_i m hm
    obtain ⟨μ, hμ, hle⟩ := fresh?_eval hm ht
    exact Nat.lt_of_lt_of_le (older_eval hμ t' h id' ht') hle
  · cases h

/-- The object of an address. -/
def objOf : AddrShapeL C → (R : RefTy) × LTm C (.ident R)
  | .field _ o => o
  | .index i _ => i

/-- Two addresses of two objects, one of them fresh over a memory the other is older than. -/
def apartO {T U : Ty} (a : LTm C (.addr T)) (b : LTm C (.addr U)) : Bool :=
  match a.hoistA.2.addrShape?, b.hoistA.2.addrShape? with
  | some x, some y => fresher (objOf x).2 (objOf y).2 || fresher (objOf y).2 (objOf x).2
  | _, _ => false

/-- The object of an address reads the address's identity. -/
theorem objOf_eval {T : Ty} {sh : AddrShapeL C} {ad : MAddrT T} (h : sh.Reads g ν ad) :
    ((objOf sh).2.eval g ν : Option Nat) = some ad.id := by
  cases sh with
  | field f o => obtain ⟨s, id, h, rfl, hid⟩ := h; exact hid
  | index i k => obtain ⟨id, a, j, hid, rfl, -⟩ := h; exact hid

/-- Addresses of two objects are apart. -/
theorem apart_of_id_ne {T U : Ty} {ad : MAddrT T} {bd : MAddrT U} (h : ad.id ≠ bd.id) :
    ad.Apart bd := by
  cases ad <;> cases bd <;> first | trivial | exact .inl h

/-- `apartO` is sound. -/
theorem apartO_resolve {T U : Ty} {a : LTm C (.addr T)} {b : LTm C (.addr U)}
    (h : apartO a b = true) {ad : MAddrT T} {bd : MAddrT U}
    (ha : (a.eval g ν : Option (MAddrT T)) = some ad)
    (hb : (b.eval g ν : Option (MAddrT U)) = some bd) : ad.Apart bd := by
  have ha := LTm.hoistA_some ha
  have hb := LTm.hoistA_some hb
  unfold apartO at h
  split at h
  · rename_i x y hx hy
    have hx := objOf_eval (LTm.addrShape?_eval hx ha)
    have hy := objOf_eval (LTm.addrShape?_eval hy hb)
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact apart_of_id_ne (Nat.ne_of_gt (fresher_lt h hx hy))
    · exact apart_of_id_ne (Nat.ne_of_lt (fresher_lt h hy hx))
  · cases h

/-! ## The walk -/

/-- What an address reads in a memory. -/
noncomputable def rd (g : State C []) (ν : AEnv) (X : LTm C .mem) {T : Ty} (b : LTm C (.addr T)) :
    Option (MvT T) :=
  (X.eval g ν : Option (Grown g.H (fun _ => Unit))).bind fun μ =>
    (b.eval g ν : Option (MAddrT T)).bind fun bd => μ.readId bd

/-- The memory below the writes apart from `b` and the allocations `b` is older than. -/
def skipN {T : Ty} (b : LTm C (.addr T)) (n : Nat) : LTm C .mem → LTm C .mem :=
  Nat.rec (motive := fun _ => LTm C .mem → LTm C .mem) (fun X => X)
    (fun _ ih X =>
      match X.memView with
      | .write m a _ => if a.apart? b || apartO a b then ih m else X
      | .addM m _ _ => if older (stripA m) b then ih m else X
      | .copySt m _ _ => if older (stripA m) b then ih m else X
      | .other => X) n

/-- The memory `skipN` leaves reads the same at `b`. -/
theorem skipN_eval {T : Ty} (b : LTm C (.addr T)) (n : Nat) : ∀ (X : LTm C .mem)
    {μ : Grown g.H (fun _ => Unit)}, X.eval g ν = some μ → rd g ν X b = rd g ν (skipN b n X) b := by
  induction n with
  | zero => intro X μ _; rfl
  | succ n ih =>
    intro X μ hX
    show _ = rd g ν (match X.memView with
      | .write m a _ => if a.apart? b || apartO a b then skipN b n m else X
      | .addM m _ _ => if older (stripA m) b then skipN b n m else X
      | .copySt m _ _ => if older (stripA m) b then skipN b n m else X
      | .other => X) b
    split
    · rename_i m U a v hv
      obtain rfl := LTm.memView_write hv
      split
      · rename_i h
        obtain ⟨μ₀, ad, w, hm, ha, -, hw⟩ := LTm.write_some hX
        rw [← ih m hm]
        unfold rd
        rw [hX, hm, Option.bind_some, Option.bind_some]
        cases hb : (b.eval g ν : Option (MAddrT T)) with
        | none => rfl
        | some bd =>
          refine (Grown.writeT_facts hw).2 bd ?_
          rcases Bool.or_eq_true_iff.1 h with h | h
          · exact LTm.apart?_resolve h ha hb
          · exact apartO_resolve h ha hb
      · rfl
    · rename_i m R hR hv
      obtain rfl := LTm.memView_addM hv
      split
      · rename_i h
        rw [LTm.eval_app1, Op1.eval_eq_evalM] at hX
        simp only [Op1.evalM, Option.map_eq_some_iff] at hX
        obtain ⟨μ₀, hm, -⟩ := hX
        rw [← ih m hm]
        unfold rd
        rw [LTm.eval_app1, Op1.eval_eq_evalM]
        simp only [Op1.evalM, hm, Option.map_some, Option.bind_some]
        cases hb : (b.eval g ν : Option (MAddrT T)) with
        | none => rfl
        | some bd =>
          exact Grown.readId_then_old μ₀ _ (SVal.keeps_copyStToM _ hR μ₀.heap) bd
            (older_eval hm b h bd hb)
      · rfl
    · rename_i m U hU S hv
      obtain rfl := LTm.memView_copySt hv
      split
      · rename_i h
        rw [LTm.eval_app2, Op2.eval_eq_evalM] at hX
        simp only [Op2.evalM, Option.bind_eq_bind, Option.bind_eq_some_iff] at hX
        obtain ⟨μ₀, hm, v, hS, -⟩ := hX
        rw [← ih m hm]
        unfold rd
        rw [LTm.copySt_eval hm hS, hm, Option.bind_some, Option.bind_some]
        cases hb : (b.eval g ν : Option (MAddrT T)) with
        | none => rfl
        | some bd =>
          exact Grown.readId_then_old μ₀ _ (SVal.keeps_copyStToM v hU μ₀.heap) bd
            (older_eval hm b h bd hb)
      · rfl
    · rfl

/-- A read of memory at the memory `skipN` leaves, then walked as `Op2.memRes` walks it. -/
def Op2.skip {a b s : Srt} (o : Op2 C a b s) (x : LTm C a) (y : LTm C b) : LTm C s :=
  match o, x, y with
  | .read, X, b =>
    wrapG b.hoistA.1 (seqMemL X (memReadN memFuel (skipN b.hoistA.2 memFuel X) b.hoistA.2))
  | .iread, X, b =>
    wrapG b.hoistA.1 (seqMemL X (memIReadN memFuel (skipN b.hoistA.2 memFuel X) b.hoistA.2))
  | .copy h, X, S => copyRes h X S
  | o, x, y => .app2 o x y

/-- `Op2.skip` keeps what the term reads. -/
theorem Op2.skip_eval {a b s : Srt} (o : Op2 C a b s) (x : LTm C a) (y : LTm C b) :
    (Op2.skip o x y).eval g ν = (LTm.app2 o x y).eval g ν := by
  cases o
  case read =>
    simp only [Op2.skip]
    rw [LTm.app2_hoistA .read rfl x y]
    refine wrapG_congr _ ?_
    rw [seqMemL_eval, LTm.eval_seq, memReadN_eval, LTm.read_eval_readId, LTm.read_eval_readId]
    cases hx : (x.eval g ν : Option (Grown g.H (fun _ => Unit))) with
    | none => rfl
    | some μ =>
      have := skipN_eval (ν := ν) y.hoistA.2 memFuel x hx
      rw [rd, hx] at this
      exact this.symm
  case iread =>
    simp only [Op2.skip]
    rw [LTm.app2_hoistA .iread rfl x y]
    refine wrapG_congr _ ?_
    rw [seqMemL_eval, LTm.eval_seq, memIReadN_eval, LTm.iread_eval_readId, LTm.iread_eval_readId]
    cases hx : (x.eval g ν : Option (Grown g.H (fun _ => Unit))) with
    | none => rfl
    | some μ =>
      have := skipN_eval (ν := ν) y.hoistA.2 memFuel x hx
      rw [rd, hx] at this
      exact this.symm
  case copy h => simp only [Op2.skip]; exact copyRes_eval h x y
  all_goals simp only [Op2.skip]

/-- Every read of memory in a term walked by `Op2.skip`, bottom-up. -/
def skip : {s : Srt} → LTm C s → LTm C s
  | _, .var k => .var k
  | _, .app0 o => .app0 o
  | _, .app1 o x => .app1 o (skip x)
  | _, .app2 o x y => Op2.skip o (skip x) (skip y)
  | _, .app3 o x y z => .app3 o (skip x) (skip y) (skip z)
  | _, .index it q i => .index it (skip q) (skip i)
  | _, .obsW q => .obsW (skip q)
  | _, .obsL q => .obsL (skip q)
  | _, .obsH q => .obsH (skip q)
  | _, .seq d a => .seq (skip d) (skip a)
  | _, .orElse a b => .orElse (skip a) (skip b)
  | _, .kite a b t e => .kite (skip a) (skip b) (skip t) (skip e)
  | _, .err => .err

/-- `skip` keeps what a term reads. -/
theorem skip_eval {s : Srt} (t : LTm C s) : (skip t).eval g ν = t.eval g ν := by
  induction t with
  | var | app0 | err => rfl
  | app1 o x ih => rw [skip, LTm.eval_app1, LTm.eval_app1, ih]
  | app2 o x y ihx ihy => rw [skip, Op2.skip_eval, LTm.eval_app2, LTm.eval_app2, ihx, ihy]
  | app3 o x y z ihx ihy ihz => rw [skip, LTm.eval_app3, LTm.eval_app3, ihx, ihy, ihz]
  | index it q i ihq ihi => rw [skip, LTm.eval_index, LTm.eval_index, ihq, ihi]
  | obsW q ih => rw [skip, LTm.eval_obsW, LTm.eval_obsW, ih]
  | obsL q ih => rw [skip, LTm.eval_obsL, LTm.eval_obsL, ih]
  | obsH q ih => rw [skip, LTm.eval_obsH, LTm.eval_obsH, ih]
  | seq d a ihd iha => rw [skip, LTm.eval_seq, LTm.eval_seq, ihd, iha]
  | orElse a b iha ihb => rw [skip, LTm.eval_orElse, LTm.eval_orElse, iha, ihb]
  | kite a b t e iha ihb iht ihe => rw [skip, LTm.eval_kite, LTm.eval_kite, iha, ihb, iht, ihe]

/-- Every read of memory in a formula walked past what its address is older than. -/
def skipF : LFml C → LFml C
  | .tt => .tt
  | .eq a b => .eq (skip (({} : Facts C).nf a)).seqMem (skip (({} : Facts C).nf b)).seqMem
  | .not φ => .not (skipF φ)
  | .and φ ψ => .and (skipF φ) (skipF ψ)
  | .imp φ ψ => .imp (skipF φ) (skipF ψ)
  | .all k p φ => .all k p (skipF φ)

/-- `skipF` keeps what a formula says. -/
theorem skipF_holds (φ : LFml C) : ∀ (ν : AEnv), (skipF φ).holds g ν ↔ φ.holds g ν := by
  induction φ with
  | tt => intro ν; exact Iff.rfl
  | eq a b =>
    intro ν
    rw [skipF, LFml.holds_eq_iff, LFml.holds_eq_iff, LTm.seqMem_eval, LTm.seqMem_eval, skip_eval,
      skip_eval, Facts.nf_eval (Facts.ok_empty ν), Facts.nf_eval (Facts.ok_empty ν)]
  | not φ ih => intro ν; exact not_congr (ih ν)
  | and φ ψ ihφ ihψ => intro ν; exact and_congr (ihφ ν) (ihψ ν)
  | imp φ ψ ihφ ihψ => intro ν; exact imp_congr (ihφ ν) (ihψ ν)
  | all k p φ ih => intro ν; exact forall_congr' fun v => ih _

/-- `LFml.decideMem` with `skipF` before `LFml.closeMem`. -/
def decideSkip (φ : LFml C) : Bool := (skipF (φ.nfE.elimF {})).closeMem

/-- What `decideSkip` closes is valid. -/
theorem decideSkip_valid {φ : LFml C} (h : decideSkip φ = true) : φ.Valid := fun g ν =>
  (LFml.nfE_holds φ ν).1 ((LFml.elimF_holds g _ {} ν (Facts.ok_empty ν)).1
    ((skipF_holds _ ν).1 (LFml.closeMem_valid h g ν)))
end

/-- `decideSkip` on a leaf, within `Seq.checkCore`'s bounds. -/
def checkSkip (ψ : Fml C []) : Bool :=
  match ψ.toLS true SymS.init with
  | some l => l.boundsOk && decideSkip l
  | none => false

/-- What `checkSkip` closes is valid. -/
theorem checkSkip_valid {ψ : Fml C []} (h : checkSkip ψ = true) : Fml.Valid ψ := by
  unfold checkSkip at h
  split at h
  · rename_i l hl
    rw [Bool.and_eq_true] at h
    exact Fml.Valid.of_toLS hl (decideSkip_valid h.2)
  · cases h
end Solidity.Taclets.Remaining

open Solidity
open scoped Scoped
open Solidity.Taclets.Remaining

theorem Solkey.Taclets.Memory.storagePushMemoryPathArgument.proved :
    ⊢ Solkey.Taclets.Memory.storagePushMemoryPathArgument.problem :=
  of_walkBy checkSkip_valid 256 (by decide +kernel)

theorem Solkey.Taclets.Memory.memoryBitwiseAssign.proved :
    ⊢ Solkey.Taclets.Memory.memoryBitwiseAssign.problem :=
  of_walkBy checkSkip_valid 512 (by decide +kernel)

/--
info: 'Solkey.Taclets.Memory.storagePushMemoryPathArgument.proved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Solkey.Taclets.Memory.storagePushMemoryPathArgument.proved

/--
info: 'Solkey.Taclets.Memory.memoryBitwiseAssign.proved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Solkey.Taclets.Memory.memoryBitwiseAssign.proved
