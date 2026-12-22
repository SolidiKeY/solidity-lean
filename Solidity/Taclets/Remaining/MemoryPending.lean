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

/-- A memory without the writes on its spine, under its allocations too. -/
def stripA : {s : Srt} → LTm C s → LTm C s
  | _, .app1 (.addM R h) x => .app1 (.addM R h) (stripA x)
  | _, .app2 (.copySt h) x y => .app2 (.copySt h) (stripA x) y
  | _, .app3 .write x _ _ => stripA x
  | _, t => t

section
variable {g : State C []} {ν : AEnv} {μ : Grown g.H (fun _ => Unit)}

/-- What a symbol of the memory reads where it returns, its operands' values out. -/
local macro "evalAt" h:ident : tactic => `(tactic| simp only [LTm.eval_app1, LTm.eval_app2,
  Op1.eval_eq_evalM, Op2.eval_eq_evalM, Op1.evalM, Op2.evalM, Option.map_eq_some_iff,
  Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at $h:ident)

/-- An allocation read: the memory grown by the default of its type. -/
theorem addM_eval {R : RefTy} {hR : (Ty.ref R).mapFree = true} {m : LTm C .mem}
    (hm : m.eval g ν = some μ) :
    (LTm.app1 (.addM R hR) m).eval g ν = some (μ.then (μ.heap.allocDefault R hR)) := by
  rw [LTm.eval_app1, hm]; rfl

/-- The writes dropped, a memory has the same objects. -/
theorem stripA_sameH {u : Srt} (t : LTm C u) :
    Srt.SameHL (C := C) u (t.eval g ν) ((stripA t).eval g ν) := by
  induction t with
  | app1 o x ih =>
    cases o
    case addM R hR =>
      intro μ hμ
      evalAt hμ
      obtain ⟨μ₀, hμ₀, rfl⟩ := hμ
      obtain ⟨μ₁, h₁, e₁⟩ := ih μ₀ hμ₀
      exact ⟨_, addM_eval h₁, SVal.copyStToM_H' _ hR μ₁.heap μ₀.heap e₁⟩
    all_goals exact Srt.SameHL.refl _ _
  | app2 o x y ih _ih =>
    cases o
    case copySt =>
      rename_i hT
      intro μ hμ
      evalAt hμ
      obtain ⟨μ₀, hμ₀, v, hv, rfl⟩ := hμ
      obtain ⟨μ₁, h₁, e₁⟩ := ih μ₀ hμ₀
      exact ⟨_, LTm.copySt_eval h₁ hv, SVal.copyStToM_H' v hT μ₁.heap μ₀.heap e₁⟩
    all_goals exact Srt.SameHL.refl _ _
  | app3 o x y z ih _ _ =>
    cases o
    case write =>
      intro μ hμ
      obtain ⟨μ₀, ad, w, hμ₀, -, -, hw⟩ := LTm.write_some hμ
      obtain ⟨μ₁, h₁, e₁⟩ := ih μ₀ hμ₀
      refine ⟨μ₁, h₁, e₁.trans ?_⟩
      simp only [Grown.writeT, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at hw
      obtain ⟨_, -, _, -, _, -, rfl⟩ := hw
      rfl
    all_goals exact Srt.SameHL.refl _ _
  | _ => exact Srt.SameHL.refl _ _

/-- The object a term names was allocated on the spine `W`, a memory without its writes. -/
def older (W : LTm C .mem) : {u : Srt} → LTm C u → Bool
  | _, .app1 (.alloc R h) x => W.onSpine (stripA (.app1 (.addM R h) x))
  | _, .app2 (.copy h) x v => W.onSpine (stripA (.app2 (.copySt h) x v))
  | _, .app2 .iread x _ => W.onSpine (stripA x)
  | _, .app1 (.mfield _) x | _, .app2 (.mat _) x _ => older W x
  | _, _ => false

/-- A memory on the spine of another holds no object the other lacks. -/
theorem grows_of_onSpine {M A : LTm C .mem} (h : (stripA M).onSpine (stripA A) = true)
    {μA : Grown g.H (fun _ => Unit)} (hM : M.eval g ν = some μ) (hA : A.eval g ν = some μA) :
    μA.H' <+: μ.H' := by
  obtain ⟨μ₁, h₁, e₁⟩ := stripA_sameH M μ hM
  obtain ⟨μ₂, h₂, e₂⟩ := stripA_sameH A μA hA
  rw [← e₁, ← e₂]
  exact LTm.onSpine_grows h h₁ h₂

/-- What `older` accepts names an object of the memory. -/
theorem older_eval {M : LTm C .mem} (hM : M.eval g ν = some μ) {u : Srt} (t : LTm C u)
    (h : older (stripA M) t = true) : Srt.BndL (C := C) μ.H'.length u (t.eval g ν) := by
  induction t with
  | app1 o x ih =>
    cases o with
    | alloc R hR =>
      intro id hid
      evalAt hid
      obtain ⟨μ₀, hμ₀, rfl⟩ := hid
      exact Nat.lt_of_lt_of_le (HRef.id_lt _) (grows_of_onSpine h hM (addM_eval hμ₀)).length_le
    | mfield hf =>
      intro ad had
      evalAt had
      obtain ⟨id, hid, rfl⟩ := had
      exact ih h id hid
    | _ => cases u <;> trivial
  | app2 o x y ih _ =>
    cases o with
    | copy hR =>
      intro id hid
      evalAt hid
      obtain ⟨μ₀, hμ₀, v, hv, rfl⟩ := hid
      exact Nat.lt_of_lt_of_le (HRef.id_lt _)
        (grows_of_onSpine h hM (LTm.copySt_eval (hU := hR) hμ₀ hv)).length_le
    | iread =>
      intro id hid
      evalAt hid
      obtain ⟨μ₀, hμ₀, ad, -, r, -, rfl⟩ := hid
      exact Nat.lt_of_lt_of_le (HRef.id_lt r) (grows_of_onSpine h hM hμ₀).length_le
    | mat a =>
      intro ad had
      evalAt had
      obtain ⟨id, hid, k, -, rfl⟩ := had
      exact ih h id hid
    | _ => cases u <;> trivial
  | _ => cases u <;> trivial

/-- An object a copy made, read at the copy in an array it made, is fresh over the memory
the copy grows. -/
def elemFresh? : {s : Srt} → LTm C s → Option (LTm C .mem)
  | _, .app2 .iread X b => match X.memView, arrayV? b with
    | .copySt m _ S, some v => if (copyObjN X m S memFuel v.t).isSome then some m else none
    | _, _ => none
  | _, _ => none

/-- `elemFresh?` is sound: what the copy holds mirrors `S`, in objects the copy made. -/
theorem elemFresh?_eval {R : RefTy} {t : LTm C (.ident R)} {m : LTm C .mem}
    (h : elemFresh? t = some m) {id : Nat} (ht : (t.eval g ν : Option Nat) = some id) :
    ∃ μ : Grown g.H (fun _ => Unit), m.eval g ν = some μ ∧ μ.H'.length ≤ id := by
  cases t with | app2 o X b => ?_ | _ => cases h
  cases o with | iread => ?_ | _ => cases h
  simp only [elemFresh?] at h
  split at h
  case h_2 => cases h
  rename_i U hU S w hX hw
  obtain rfl := LTm.memView_copySt hX
  split at h <;> cases h
  rename_i hc
  cases b with | app2 o' x i => ?_ | _ => cases hw
  cases o' with | @mat R₁ _ ak => ?_ | _ => cases hw
  cases hw
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.1 hc
  simp only [LTm.iread_evalT, Option.bind_eq_some_iff] at ht
  obtain ⟨μ', hX', bd, hbd, r₁, hr₁, ht⟩ := ht
  evalAt hX'
  obtain ⟨μ, hm, v, hS, rfl⟩ := hX'
  obtain ⟨r, v', hr, -, hM⟩ := copyObjN_eval hm hS memFuel _ S' hS'
  evalAt hbd
  obtain ⟨id₀, hr₀, k, -, rfl⟩ := hbd
  cases hr.symm.trans hr₀
  cases ht
  refine ⟨μ, hm, ?_⟩
  simp only [MAddrT.resolve_eq_resolveM, MAddrT.resolveM] at hr₁
  obtain ⟨_, he, hr₁⟩ := hr₁
  change (HRef.ofId? (v.copyStToM μ.heap hU).H' R₁ r.id).map _ = _ at he
  rw [HRef.ofId?_self (r := r)] at he
  cases he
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
  cases ak <;> cases v' <;> (simp only [SVal.Mirrors] at hM; exact go _ hM.2)

/-- `t` is fresh over a memory `t'` is older than. -/
def fresher {R R' : RefTy} (t : LTm C (.ident R)) (t' : LTm C (.ident R')) : Bool :=
  t.freshOverC?.any (fun m => older (stripA m) t') || (elemFresh? t).any fun m => older (stripA m) t'

/-- The fresher object has the larger identity. -/
theorem fresher_lt {R R' : RefTy} {t : LTm C (.ident R)} {t' : LTm C (.ident R')}
    (h : fresher t t' = true) {id id' : Nat} (ht : (t.eval g ν : Option Nat) = some id)
    (ht' : (t'.eval g ν : Option Nat) = some id') : id' < id := by
  simp only [fresher, Bool.or_eq_true, Option.any_eq_true] at h
  obtain ⟨m, ho, μ, hμ, hle⟩ := h.elim
    (fun ⟨m, hm, ho⟩ => (⟨m, ho, LTm.freshOverC?_eval hm ht⟩ : ∃ m, older (stripA m) t' = true ∧
      ∃ μ : Grown g.H (fun _ => Unit), m.eval g ν = some μ ∧ μ.H'.length ≤ id))
    (fun ⟨m, hm, ho⟩ => ⟨m, ho, elemFresh?_eval hm ht⟩)
  exact Nat.lt_of_lt_of_le (older_eval hμ t' ho id' ht') hle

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

/-- `apartO` is sound. -/
theorem apartO_resolve {T U : Ty} {a : LTm C (.addr T)} {b : LTm C (.addr U)}
    (h : apartO a b = true) {ad : MAddrT T} {bd : MAddrT U}
    (ha : (a.eval g ν : Option (MAddrT T)) = some ad)
    (hb : (b.eval g ν : Option (MAddrT U)) = some bd) : ad.Apart bd := by
  suffices ad.id ≠ bd.id by cases ad <;> cases bd <;> first | trivial | exact .inl this
  unfold apartO at h
  split at h
  · rename_i hx hy
    have hx := objOf_eval (LTm.addrShape?_eval hx (LTm.hoistA_some ha))
    have hy := objOf_eval (LTm.addrShape?_eval hy (LTm.hoistA_some hb))
    exact (Bool.or_eq_true_iff.1 h).elim (Nat.ne_of_gt <| fresher_lt · hx hy)
      (Nat.ne_of_lt <| fresher_lt · hy hx)
  · cases h

/-- What an address reads in a memory. -/
noncomputable def rd (g : State C []) (ν : AEnv) (X : LTm C .mem) {T : Ty} (b : LTm C (.addr T)) :
    Option (MvT T) :=
  (X.eval g ν : Option (Grown g.H (fun _ => Unit))).bind fun μ =>
    (b.eval g ν : Option (MAddrT T)).bind fun bd => μ.readId bd

/-- An address older than what a memory was grown by reads below it. -/
theorem rd_old {T : Ty} {X m : LTm C .mem} {b : LTm C (.addr T)}
    {α : HTy → Type} {e : Grown μ.H' α} (hX : X.eval g ν = some (μ.then e))
    (hm : m.eval g ν = some μ) (he : Heap.Keeps e.ext μ.heap e.heap)
    (h : older (stripA m) b = true) : rd g ν X b = rd g ν m b := by
  unfold rd
  rw [hX, hm]
  cases hb : (b.eval g ν : Option (MAddrT T)) with
  | none => rfl
  | some bd => exact Grown.readId_then_old μ e he bd (older_eval hm b h bd hb)

/-- The memory below the writes apart from `b` and the allocations `b` is older than. -/
def skipN {T : Ty} (b : LTm C (.addr T)) : Nat → LTm C .mem → LTm C .mem
  | 0, X => X
  | n + 1, X =>
    match X.memView with
    | .write m a _ => if a.apart? b || apartO a b then skipN b n m else X
    | .addM m _ _ | .copySt m _ _ => if older (stripA m) b then skipN b n m else X
    | .other => X

/-- The memory `skipN` leaves reads the same at `b`. -/
theorem skipN_eval {T : Ty} (b : LTm C (.addr T)) (n : Nat) (X : LTm C .mem)
    (hX : X.eval g ν = some μ) :
    rd g ν X b = rd g ν (skipN b n X) b := by
  fun_induction skipN b n X generalizing μ
  case case2 m U a v hv h ih =>
    obtain rfl := LTm.memView_write hv
    obtain ⟨μ₀, ad, w, hm, ha, -, hw⟩ := LTm.write_some hX
    rw [← ih hm]
    unfold rd
    rw [hX, hm]
    cases hb : (b.eval g ν : Option (MAddrT T)) with
    | none => rfl
    | some bd =>
      exact (Grown.writeT_facts hw).2 bd ((Bool.or_eq_true_iff.1 h).elim
        (LTm.apart?_resolve · ha hb) (apartO_resolve · ha hb))
  case case4 m R hR hv h ih =>
    obtain rfl := LTm.memView_addM hv
    evalAt hX
    obtain ⟨μ₀, hm, -⟩ := hX
    exact (rd_old (addM_eval hm) hm (SVal.keeps_copyStToM _ hR _) h).trans (ih hm)
  case case6 m U hU S hv h ih =>
    obtain rfl := LTm.memView_copySt hv
    evalAt hX
    obtain ⟨μ₀, hm, v, hS, -⟩ := hX
    exact (rd_old (LTm.copySt_eval hm hS) hm (SVal.keeps_copyStToM v hU _) h).trans (ih hm)
  all_goals rfl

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
  case read | iread =>
    simp only [Op2.skip]
    rw [LTm.app2_hoistA _ rfl x y]
    refine wrapG_congr _ ?_
    first
    | rw [seqMemL_eval, LTm.eval_seq, memReadN_eval, LTm.read_eval_readId, LTm.read_eval_readId]
    | rw [seqMemL_eval, LTm.eval_seq, memIReadN_eval, LTm.iread_eval_readId,
        LTm.iread_eval_readId]
    cases hx : (x.eval g ν : Option (Grown g.H (fun _ => Unit))) with
    | none => rfl
    | some μ =>
      have := skipN_eval (ν := ν) y.hoistA.2 memFuel x hx
      rw [rd, hx] at this
      exact this.symm
  case copy h => exact copyRes_eval h x y
  all_goals simp only [Op2.skip]

/-- The reads of memory in a term, under symbols, sequences and guards, walked by `Op2.skip`. -/
def skip : {s : Srt} → LTm C s → LTm C s
  | _, .app1 o x => .app1 o (skip x)
  | _, .app2 o x y => Op2.skip o (skip x) (skip y)
  | _, .app3 o x y z => .app3 o (skip x) (skip y) (skip z)
  | _, .seq d a => .seq (skip d) (skip a)
  | _, .kite a b t e => .kite (skip a) (skip b) (skip t) (skip e)
  | _, t => t

/-- `skip` keeps what a term reads. -/
theorem skip_eval {s : Srt} (t : LTm C s) : (skip t).eval g ν = t.eval g ν := by
  induction t <;> simp only [skip, Op2.skip_eval, LTm.eval_app1, LTm.eval_app2, LTm.eval_app3,
    LTm.eval_seq, LTm.eval_kite, *]

/-- The reads of memory in a formula walked past what its address is older than. -/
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
  | tt => exact fun _ => Iff.rfl
  | eq a b =>
    intro ν
    rw [skipF, LFml.holds_eq_iff, LFml.holds_eq_iff, LTm.seqMem_eval, LTm.seqMem_eval, skip_eval,
      skip_eval, Facts.nf_eval (Facts.ok_empty ν), Facts.nf_eval (Facts.ok_empty ν)]
  | not φ ih => exact fun ν => not_congr (ih ν)
  | and φ ψ ihφ ihψ => exact fun ν => and_congr (ihφ ν) (ihψ ν)
  | imp φ ψ ihφ ihψ => exact fun ν => imp_congr (ihφ ν) (ihψ ν)
  | all k p φ ih => exact fun ν => forall_congr' fun v => ih _
end

/-- `LFml.decideMem` with `skipF` before `LFml.closeMem`, on a leaf within `Seq.checkCore`'s
bounds. -/
def checkSkip (ψ : Fml C []) : Bool :=
  (ψ.toLS true SymS.init).any fun l => l.boundsOk && (skipF (l.nfE.elimF {})).closeMem

/-- What `checkSkip` closes is valid. -/
theorem checkSkip_valid {ψ : Fml C []} (h : checkSkip ψ = true) : Fml.Valid ψ := by
  simp only [checkSkip, Option.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨l, hl, -, h⟩ := h
  exact Fml.Valid.of_toLS hl fun g ν => (LFml.nfE_holds l ν).1
    ((LFml.elimF_holds g _ {} ν (Facts.ok_empty ν)).1 ((skipF_holds _ ν).1 (LFml.closeMem_valid h g ν)))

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
