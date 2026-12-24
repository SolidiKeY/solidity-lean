import Solidity.Examples.Benchmark.SolkeyData.IterableMapping
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of the iterable mapping

`IterableMapping` (`Examples/Benchmark/SolkeyData/IterableMapping.lean`) under the conjunction
`classInv` of its three class invariants, which the initial storage satisfies (`classInv_init`).

* Getters: `get_total`, `size_total` (`requires true`) and `key_total` (`requires index <
  map.keys.length`), each with every member of `map` and every balance unchanged as its frame.
* `set_total`: `setInMapping` has no revert, so `requires true`; a `push` onto `2^256 - 1` keys is
  `exhausted` (out of gas), which the diamond accepts and which is not a revert.  `set_returns`: a
  known sender, or a shorter array, returns.
* The port's obligations, valid (`⊨ᶠ`, not derived): `getFromMap_target`, `sizeOfMapping_target`,
  `getKeyAtIndex_target`, `setInMapping_target`.

The proofs run the bodies in the typed semantics and read the storage as the formulas do
(`rlen`, `rkey`, `rval`, `ridx`, `rins`).  An `address` is a `uint`, as the port has it.
-/

namespace Solidity.Examples.TotalSpecs.IterableMapping

open scoped Scoped
open Solidity.Semantics (lookupBy setBy)
open Solidity.Examples.Benchmark.SolkeyData.IterableMapping

local instance : InContract := ⟨IterableMapping⟩

/-! ## The storage -/

/-- A `uint` (or `address`) value. -/
abbrev W := PrimTy.uint.Denote
abbrev B := PrimTy.bool.Denote
abbrev St := Storage IterableMapping

abbrev mapName : Name :=
  "Map{keys:address[];values:mapping(address=>uint);indexOf:mapping(address=>uint);inserted:mapping(address=>bool)}"

def mapR : SRef IterableMapping (.ref (.struct mapName)) := SRef.ofRoot "map" (by rfl)
def keysR : SRef IterableMapping (.ref (.array (.prim .uint))) := mapR.field (f := "keys") (by rfl)
def keyR (k : W) : SRef IterableMapping (.prim .uint) := keysR.index (.arr .dyn) k
def valR (k : W) : SRef IterableMapping (.prim .uint) := (mapR.field (f := "values") (by rfl)).index .map k
def idxR (k : W) : SRef IterableMapping (.prim .uint) := (mapR.field (f := "indexOf") (by rfl)).index .map k
def insR (k : W) : SRef IterableMapping (.prim .bool) := (mapR.field (f := "inserted") (by rfl)).index .map k

/-- `map.keys.length`, `map.keys[i]`, `map.values[k]`, `map.indexOf[k]`, `map.inserted[k]`, as formulas read them. -/
def rlen (S : St) : Nat := S.obs.len (.ref keysR)
def rkey (S : St) (i : W) : W := S.obs.word (.ref (keyR i))
def rval (S : St) (k : W) : W := S.obs.word (.ref (valR k))
def ridx (S : St) (k : W) : W := S.obs.word (.ref (idxR k))
def rins (S : St) (k : W) : B := S.obs.word (.ref (insR k))

abbrev WL := List (SVal (.prim .uint))

/-- A storage by its parts: the keys `l`, the slots `sh` past them, the three mappings with their defaults. -/
def mk (l sh : WL) (h : l.length < 2 ^ 256) (vm im : SMap .uint (.prim .uint))
    (vd id : SVal (.prim .uint)) (bm : SMap .uint (.prim .bool)) (bd : SVal (.prim .bool)) : St :=
  .cons (.struct (.cons (.array (.ofList l) (.ofList sh) h) (.cons (.map vm vd)
    (.cons (.map im id) (.cons (.map bm bd) .nil))))) .nil

/-- A dynamic array by the lists of its live elements and of the slots past them. -/
theorem array_eq {n : Nat} (e : SVec (.prim .uint) n) (sh : SList (.prim .uint)) (h : n < 2 ^ 256)
    (l sh' : WL) (h' : l.length < 2 ^ 256) (hl : e.toList = l) (hs : sh.toList = sh') :
    SVal.array e sh h = .array (.ofList l) (.ofList sh') h' := by
  subst hl hs
  have key : ∀ (m : Nat) (e' : SVec (.prim .uint) m) (hm : m < 2 ^ 256), n = m →
      e'.toList = e.toList → SVal.array e sh h = .array e' sh hm := by
    intro m e' hm hnm he; subst hnm; rw [SVec.eq_of_toList_eq _ _ he]
  rw [SList.ofList_toList]
  exact key _ _ _ (SVec.length_toList e).symm (SVec.toList_ofList _)

/-- Every storage has these parts. -/
theorem exists_mk (S : St) : ∃ l sh h vm im vd id bm bd, S = mk l sh h vm im vd id bm bd := by
  let .cons v r := S
  cases r
  let .struct (.cons a (.cons b (.cons c (.cons d r)))) := v
  cases r; cases a; cases b; cases c; cases d
  rename_i n hn e s vd vm id im bd bm
  have hl : (SVec.toList (E := .prim .uint) e).length < 2 ^ 256 := by rw [SVec.length_toList]; exact hn
  exact ⟨_, _, hl, vm, im, vd, id, bm, bd, congrArg (fun a => SFields.cons (SVal.struct (s := mapName)
    (.cons a (.cons (.map vm vd) (.cons (.map im id) (.cons (.map bm bd) .nil))))) .nil)
    (array_eq e s hn _ _ hl rfl rfl)⟩
theorem find_map {K : PrimTy} {V : Ty} (m : SMap K V) (d : SVal V) (k : K.Denote) :
    (SVal.map m d).find (.key k .nil) = some ((lookupBy k m.toList).getD d) := by
  rw [SVal.find_key]; cases lookupBy k m.toList <;> rfl

/-- The word a formula reads at `r` is what `find` finds there. -/
theorem word_find {p : PrimTy} (S : St) (r : SRef IterableMapping (.prim p)) :
    S.obs.word (.ref r) = SVal.wordOf (S.find r) := by
  rw [Storage.obs_word_ref, SVal.obs_word, ← SVal.find_eq_findM]; rfl

section
variable {l sh : WL} {h : l.length < 2 ^ 256} {vm im : SMap .uint (.prim .uint)} {vd id : SVal (.prim .uint)}
  {bm : SMap .uint (.prim .bool)} {bd : SVal (.prim .bool)} (k : W)

theorem find_keys : (mk l sh h vm im vd id bm bd).find keysR = some (.array (.ofList l) (.ofList sh) h) := by
  with_unfolding_all rfl
theorem find_key : (mk l sh h vm im vd id bm bd).find (keyR k) = (l ++ sh)[k.1.toNat]? := by
  rw [show (mk l sh h vm im vd id bm bd).find (keyR k) = (SVal.array (.ofList l) (.ofList sh) h).find (.at k .nil)
    by with_unfolding_all rfl, SVal.find_at, SVec.toList_ofList, SList.toList_ofList]
  cases (l ++ sh)[k.1.toNat]? <;> rfl
theorem find_val : (mk l sh h vm im vd id bm bd).find (valR k) = some ((lookupBy k vm.toList).getD vd) :=
  (show _ = (SVal.map vm vd).find (.key k .nil) by with_unfolding_all rfl).trans (find_map ..)
theorem find_idx : (mk l sh h vm im vd id bm bd).find (idxR k) = some ((lookupBy k im.toList).getD id) :=
  (show _ = (SVal.map im id).find (.key k .nil) by with_unfolding_all rfl).trans (find_map ..)
theorem find_ins : (mk l sh h vm im vd id bm bd).find (insR k) = some ((lookupBy k bm.toList).getD bd) :=
  (show _ = (SVal.map bm bd).find (.key k .nil) by with_unfolding_all rfl).trans (find_map ..)
theorem rlen_mk : rlen (mk l sh h vm im vd id bm bd) = l.length := by
  rw [rlen, Storage.obs_len_ref, SVal.obs_len, ← SVal.find_eq_findM]
  exact congrArg SVal.lenOf (find_keys (l := l))
end

theorem rlen_lt (S : St) : rlen S < 2 ^ 256 := by
  obtain ⟨l, sh, hl, vm, im, vd, id, bm, bd, rfl⟩ := exists_mk S
  rw [rlen_mk]; exact hl

/-! ## Reading the mapping -/

section
variable {Γ : Ctx} {σ : State IterableMapping Γ}

/-- `map.f`, a reference member, as a storage path. -/
abbrev fld {R : RefTy} (f : Name) (h : IterableMapping.rootType "map" = some (.ref (.struct mapName)))
    (hf : IterableMapping.fieldType mapName f = some (.ref R)) :
    SPath IterableMapping Γ (.ref R) := .loc (.field (.loc (.root "map" h)) f hf)

theorem res_map {R : RefTy} {V : Ty} {it : IndexTy R .uint V} {f : Name} (h hf)
    {i : Val IterableMapping Γ .uint} {k} (hi : i.evalT σ = .ok k)
    (hc : σ.storage.checkIndex (mapR.field hf) it k = some ()) :
    (Loc.index it (fld f h hf) i).resolveT σ = .ok ((mapR.field hf).index it k) := by
  have : (Loc.index it (fld f h hf) i).resolveT σ = ((i.evalT σ).bind fun k =>
    (TRes.ofOpt (σ.storage.checkIndex (mapR.field hf) it k)).bind fun _ => .ok ((mapR.field hf).index it k)) := by
    with_unfolding_all rfl
  rw [this, hi]; show (TRes.ofOpt (σ.storage.checkIndex _ _ _)).bind _ = _; rw [hc]; rfl

/-- `map.f[i]` of a mapping member names its cell. -/
theorem res_cell {V : Ty} {f : Name} (h) (hf : IterableMapping.fieldType mapName f = some (.ref (.mapping .uint V)))
    {i : Val IterableMapping Γ .uint} {k} (hi : i.evalT σ = .ok k) :
    (Loc.index .map (fld f h hf) i).resolveT σ = .ok ((mapR.field hf).index .map k) := res_map h hf hi (by
      obtain ⟨l, sh, hl, vm, im, vd, id, bm, bd, e⟩ := exists_mk σ.storage
      rw [e]; with_unfolding_all rfl)

/-- `map.keys[i]` names its element, or reverts past the length. -/
theorem res_key (h hf) {i : Val IterableMapping Γ .uint} {k} (hi : i.evalT σ = .ok k) :
    (Loc.index (.arr .dyn) (fld "keys" h hf) i).resolveT σ =
      if k.1.toNat < rlen σ.storage then .ok (keyR k) else .error .revert := by
  obtain ⟨l, sh, hl, vm, im, vd, id, bm, bd, e⟩ := exists_mk σ.storage
  have : (Loc.index (.arr .dyn) (fld "keys" h hf) i).resolveT σ = ((i.evalT σ).bind fun k =>
    (TRes.ofOpt (σ.storage.checkIndex (mapR.field hf) (.arr .dyn) k)).bind fun _ => .ok (keyR k)) := by
    with_unfolding_all rfl
  have h2 : (mk l sh hl vm im vd id bm bd).checkIndex (mapR.field hf) (.arr .dyn) k =
    if k.1.toNat < l.length then some () else none := by with_unfolding_all rfl
  rw [this, hi, e, rlen_mk]
  show (TRes.ofOpt _).bind _ = _
  rw [h2]; split <;> rfl

/-- A read is the word formulas read. -/
theorem read_of {l : Loc IterableMapping Γ (.prim p)} {r} {v} (hl : l.resolveT σ = .ok r)
    (hv : σ.storage.find r = some v) : (Val.read l).evalT σ = .ok (σ.storage.obs.word (.ref r)) := by
  rw [Val.evalT, hl, word_find]; show (TRes.ofOpt (σ.storage.find r)).bind _ = _
  rw [hv]; cases v; rfl
abbrev keysP (h : IterableMapping.rootType "map" = some (.ref (.struct mapName)))
    (hf : IterableMapping.fieldType mapName "keys" = some (.ref (.array (.prim .uint)))) :
    SPath IterableMapping Γ (.ref (.array (.prim .uint))) := fld "keys" h hf
variable {i : Val IterableMapping Γ .uint} {k : W}
theorem read_val (hr hf) (hi : i.evalT σ = .ok k) :
    (Val.read (Loc.index .map (fld "values" hr hf) i)).evalT σ = .ok (rval σ.storage k) := by
  obtain ⟨l, sh, hl, vm, im, vd, id, bm, bd, e⟩ := exists_mk σ.storage
  exact read_of (res_cell hr hf hi) (e ▸ find_val k)
theorem read_idx (hr hf) (hi : i.evalT σ = .ok k) :
    (Val.read (Loc.index .map (fld "indexOf" hr hf) i)).evalT σ = .ok (ridx σ.storage k) := by
  obtain ⟨l, sh, hl, vm, im, vd, id, bm, bd, e⟩ := exists_mk σ.storage
  exact read_of (res_cell hr hf hi) (e ▸ find_idx k)
theorem read_ins (hr hf) (hi : i.evalT σ = .ok k) :
    (Val.read (Loc.index .map (fld "inserted" hr hf) i)).evalT σ = .ok (rins σ.storage k) := by
  obtain ⟨l, sh, hl, vm, im, vd, id, bm, bd, e⟩ := exists_mk σ.storage
  exact read_of (res_cell hr hf hi) (e ▸ find_ins k)
theorem read_key (hr hf) (hi : i.evalT σ = .ok k) :
    (Val.read (Loc.index (.arr .dyn) (keysP hr hf) i)).evalT σ =
      if k.1.toNat < rlen σ.storage then .ok (rkey σ.storage k) else .error .revert := by
  split
  · rename_i hk
    obtain ⟨l, sh, hl, vm, im, vd, id, bm, bd, e⟩ := exists_mk σ.storage
    refine read_of ((res_key hr hf hi).trans (if_pos hk)) (e ▸ (find_key k).trans (List.getElem?_eq_getElem ?_))
    rw [e, rlen_mk] at hk; rw [List.length_append]; omega
  · rename_i hk; rw [Val.evalT, res_key hr hf hi, if_neg hk]; rfl
theorem read_len (hr hf hp) :
    (Val.len (p := .uint) (keysP hr hf) hp).evalT σ = .ok (lenU (rlen σ.storage) (rlen_lt _)) := by
  obtain ⟨l, sh, hl, vm, im, vd, id, bm, bd, e⟩ := exists_mk σ.storage
  have : (Val.len (p := .uint) (keysP hr hf) hp).evalT σ = (TRes.ofOpt (σ.storage.len keysR)) := by
    show (TRes.ofOpt (σ.storage.len keysR)).bind _ = _
    cases σ.storage.len keysR <;> rfl
  rw [this, Storage.len, show σ.storage.find keysR = _ from e ▸ find_keys]
  exact congrArg Except.ok (Subtype.ext (congrArg Int.ofNat (show l.length = rlen σ.storage by rw [e, rlen_mk])))
end

/-! ## The class invariants -/

theorem u_ext {a b : W} (h : a.1 = b.1) : a = b := Subtype.ext h
theorem u_nat (a : W) : (a.1.toNat : Int) = a.1 := Int.toNat_of_nonneg (PrimTy.uint_nonneg a)

/-- **The class invariants**, the port's three clauses: an absent key's value is `0`; an inserted
key sits in `keys` at its `indexOf`; every live element of `keys` is inserted, at its index. -/
def classInv : Fml IterableMapping [] := cdlIn![]{
  (∀ uint a; (find(storage, map.values[a]) >= 0 ∧
      (¬ find(storage, map.inserted[a]) = true → find(storage, map.values[a]) = 0))) ∧
  (∀ uint a; (find(storage, map.inserted[a]) = true →
      (find(storage, map.indexOf[a]) >= 0 ∧ find(storage, map.indexOf[a]) < map.keys.length) ∧
        find(storage, map.keys[find(storage, map.indexOf[a])]) = a)) ∧
  (∀ uint i; ((0 <= i ∧ i < map.keys.length) →
      find(storage, map.inserted[find(storage, map.keys[i])]) = true ∧
        find(storage, map.indexOf[find(storage, map.keys[i])]) = i)) }

/-- `classInv` in a context `Γ`. -/
def inv (Γ : Ctx) : Fml IterableMapping Γ := classInv.wkD (Thin.nilTo Γ)

theorem b_ge (a b : W) (h) : (binopT (p := .uint) .ge h a (some b) = some true) ↔ b.1 ≤ a.1 := by
  show (some (decide (a.1 ≥ b.1)) : Option Bool) = some true ↔ _
  simp
theorem b_le (a b : W) (h) : (binopT (p := .uint) .le h a (some b) = some true) ↔ a.1 ≤ b.1 := by
  show (some (decide (a.1 ≤ b.1)) : Option Bool) = some true ↔ _
  simp
theorem b_lt (a b : W) (h) : (binopT (p := .uint) .lt h a (some b) = some true) ↔ a.1 < b.1 := by
  show (some (decide (a.1 < b.1)) : Option Bool) = some true ↔ _
  simp

/-- `classInv`, on the storage's reads. -/
def InvP (S : St) : Prop :=
  (∀ a, 0 ≤ (rval S a).1 ∧ (¬ rins S a = true → rval S a = PrimTy.dflt .uint)) ∧
  (∀ a, rins S a = true → (0 ≤ (ridx S a).1 ∧ (ridx S a).1 < rlen S) ∧ rkey S (ridx S a) = a) ∧
  (∀ i : W, 0 ≤ i.1 ∧ i.1 < rlen S → rins S (rkey S i) = true ∧ ridx S (rkey S i) = i)

/-- `map.keys.length`, as a formula reads it. -/
theorem w_len (S : St) : lenW (S.obs.len (.ref keysR)) = some (lenU (rlen S) (rlen_lt S)) := by
  exact dif_pos (rlen_lt S)

theorem holds_classInv (σ : State IterableMapping []) : holds σ classInv ↔ InvP σ.storage := by
  obtain ⟨S, H, hp, u, net, sb, tx⟩ := σ
  show ((∀ v : W, binopT (p := .uint) .ge rfl (S.obs.word (.ref (valR v))) (some (PrimTy.dflt .uint)) = some true ∧
      (¬ some (S.obs.word (.ref (insR v))) = some true →
        some (S.obs.word (.ref (valR v))) = some (PrimTy.dflt .uint))) ∧
    (∀ v : W, some (S.obs.word (.ref (insR v))) = some true →
      (binopT (p := .uint) .ge rfl (S.obs.word (.ref (idxR v))) (some (PrimTy.dflt .uint)) = some true ∧
        binopT (p := .uint) .lt rfl (S.obs.word (.ref (idxR v))) (lenW (S.obs.len (.ref keysR))) = some true) ∧
        some (S.obs.word (.ref (keyR (S.obs.word (.ref (idxR v)))))) = some v) ∧
    (∀ v : W, (binopT (p := .uint) .le rfl (PrimTy.dflt .uint) (some v) = some true ∧
        binopT (p := .uint) .lt rfl v (lenW (S.obs.len (.ref keysR))) = some true) →
      some (S.obs.word (.ref (insR (S.obs.word (.ref (keyR v)))))) = some true ∧
        some (S.obs.word (.ref (idxR (S.obs.word (.ref (keyR v)))))) = some v)) ↔ InvP S
  simp only [w_len, Option.some.injEq, b_ge, b_le, b_lt]
  exact Iff.rfl

/-- `classInv` in any context is `InvP` of the storage. -/
theorem holds_inv {Γ : Ctx} (σ : State IterableMapping Γ) : holds σ (inv Γ) ↔ InvP σ.storage :=
  (holds_wkFO (Thin.nilTo Γ) classInv (by rfl) σ).trans (holds_classInv _)

/-- The class invariants hold of the initial storage. -/
theorem classInv_init : holds (State.init IterableMapping) classInv := by
  refine (holds_classInv _).2 ⟨fun a => ⟨PrimTy.uint_nonneg _, fun _ => ?_⟩, fun a h => ?_, fun i h => ?_⟩
  · with_unfolding_all rfl
  · rw [show rins (State.init IterableMapping).storage a = false by with_unfolding_all rfl] at h; cases h
  · rw [show rlen (State.init IterableMapping).storage = 0 by with_unfolding_all rfl] at h; omega

/-! ## The getters -/

def getCall : Fml IterableMapping [] := dl!{ [ uint y = getFromMap(); ] true }
def sizeCall : Fml IterableMapping [] := dl!{ [ uint y = sizeOfMapping(); ] true }
def keyCall : Fml IterableMapping [] := dl!{ [ address y = getKeyAtIndex(i); ] true }

/-- No member of `map` and no balance change (`getFromMap`, `sizeOfMapping`). -/
def getFrame : Fml IterableMapping ([.val .uint] ++ (Olds ++ [])) := cdlIn![old, oldNet, uint v]{
  (∀ uint a; net(a) = net(oldNet, a)) ∧
  find(storage, map.keys.length) = find(old, map.keys.length) ∧
  (∀ uint a; (find(storage, map.values[a]) = find(old, map.values[a]) ∧
    find(storage, map.indexOf[a]) = find(old, map.indexOf[a]) ∧
      find(storage, map.inserted[a]) = find(old, map.inserted[a]))) ∧
  (∀ uint i; find(storage, map.keys[i]) = find(old, map.keys[i])) }

/-- No member of `map` and no balance change (`getKeyAtIndex`). -/
def keyFrame : Fml IterableMapping ([.val .uint] ++ (Olds ++ [.val .uint])) := cdlIn![uint se1, old, oldNet, uint v]{
  (∀ uint a; net(a) = net(oldNet, a)) ∧
  find(storage, map.keys.length) = find(old, map.keys.length) ∧
  (∀ uint a; (find(storage, map.values[a]) = find(old, map.values[a]) ∧
    find(storage, map.indexOf[a]) = find(old, map.indexOf[a]) ∧
      find(storage, map.inserted[a]) = find(old, map.inserted[a]))) ∧
  (∀ uint i; find(storage, map.keys[i]) = find(old, map.keys[i])) }

/-- `σ` with a new `uint` local, `0`. -/
abbrev zero {Γ : Ctx} (σ : State IterableMapping Γ) : State IterableMapping (.val .uint :: Γ) :=
  σ.push (t := .val .uint) (PrimTy.dflt .uint)

/-- A call with one `uint` result enters its body with that result at `0`. -/
theorem enter_uint {Γ Γ' ps : Ctx} (ret : CallRet Γ [.val .uint] Γ') (σ : State IterableMapping ps) :
    (ret.enterT σ).st = zero σ := by
  cases ret with
  | val => rfl
  | rets bs => cases bs with | snoc bs => cases bs; rfl

/-- A total specification of a body `return v;`, from `v`'s value. -/
theorem getter_total {Γ Γ' ps : Ctx} {ret : CallRet Γ [.val .uint] Γ'}
    {v : Val IterableMapping (.val .uint :: ps) .uint}
    {req : Fml IterableMapping ps} {ens frame : Fml IterableMapping ([.val .uint] ++ (Olds ++ ps))}
    (hn : ∀ σ : State IterableMapping ps, holds σ req → ∃ x, v.evalT (zero σ) = .ok x ∧
      holds ((σ.push (t := .val .uint) x).withOlds [.val .uint] σ.net σ.storage) (.and ens frame))
    (hr : ∀ σ, ¬ holds σ req → v.evalT (zero σ) = .error .revert) :
    TotalSpec ret (.cons (.assignLocal .here v) .nil) req ens frame := by
  have run : ∀ (σ : State IterableMapping ps) x, v.evalT (zero σ) = x →
      (Prog.run (zero σ) (.cons (.assignLocal .here v) .nil)).map (·.st) = x.map (σ.push (t := .val .uint)) := by
    intro σ x h
    show Prog.runSt _ _ = _
    rw [Prog.runSt_cons, Stmt.runSt_assignLocal, h]; cases x <;> rfl
  refine ⟨fun σ h => ?_, fun σ h => ?_⟩ <;> rw [enter_uint]
  · obtain ⟨x, hx, hp⟩ := hn σ h
    have h := run σ _ hx
    cases e : Prog.run (zero σ) (.cons (.assignLocal .here v) .nil) <;> rw [e] at h
    · cases h
    · refine ⟨?_, nofun⟩
      rename_i o
      show holds (State.withOlds [.val .uint] σ.net σ.storage o.st) _
      rw [show o.st = _ from Except.ok.inj h]; exact hp
  · have h := run σ _ (hr σ h)
    cases e : Prog.run (zero σ) (.cons (.assignLocal .here v) .nil) <;> rw [e] at h <;> cases h
    exact ⟨_, rfl, .inl rfl⟩

/-- `function getFromMap() returns (uint256 v) { return map.values[msg.sender]; }`:
`requires true; ensures v == map.values[msg.sender];`, `getFrame`. -/
theorem get_total {Γ Γ' : Ctx} {ret : CallRet Γ [.val .uint] Γ'} :
    TotalSpec ret (call_part% 2 getCall) cdlIn![]{ true }
    cdlIn![old, oldNet, uint v]{ v = find(old, map.values[msg.sender]) } getFrame :=
  getter_total (fun σ _ => ⟨rval σ.storage σ.tx.msgSender, read_val _ _ rfl, rfl,
    fun _ => congrArg some (decide_eq_true rfl), rfl,
    fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl⟩) fun _ h => absurd trivial h

/-- `function sizeOfMapping() returns (uint256 s) { return map.keys.length; }`:
`requires true; ensures s == map.keys.length;`, `getFrame`. -/
theorem size_total {Γ Γ' : Ctx} {ret : CallRet Γ [.val .uint] Γ'} :
    TotalSpec ret (call_part% 2 sizeCall) cdlIn![]{ true }
    cdlIn![old, oldNet, uint v]{ v = find(old, map.keys.length) } getFrame :=
  getter_total (fun σ _ => ⟨_, read_len _ _ _, (w_len σ.storage).symm,
    fun _ => congrArg some (decide_eq_true rfl), rfl,
    fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl⟩) fun _ h => absurd trivial h

/-- `function getKeyAtIndex(uint256 index) returns (address k) { return map.keys[index]; }`:
`requires index < map.keys.length; ensures k == map.keys[index];`, `keyFrame`, a revert otherwise. -/
theorem key_total {Γ Γ' : Ctx} {ret : CallRet Γ [.val .uint] Γ'} :
    TotalSpec ret (call_part% 2 keyCall) cdlIn![uint se1]{ se1 < map.keys.length }
    cdlIn![uint se1, old, oldNet, uint v]{ v = find(old, map.keys[se1]) } keyFrame := by
  have hq : ∀ σ : State IterableMapping [.val .uint], holds σ cdlIn![uint se1]{ se1 < map.keys.length } ↔
      σ.env.1.1.toNat < rlen σ.storage := fun σ => by
    show binopT (p := .uint) .lt rfl σ.env.1 (lenW (σ.storage.obs.len (.ref keysR))) = some true ↔ _
    have := u_nat σ.env.1; rw [w_len, b_lt]; simp only [lenU]; omega
  exact getter_total (fun σ h => ⟨rkey σ.storage σ.env.1,
    (read_key _ _ rfl).trans (if_pos ((hq σ).1 h)), rfl, fun _ => congrArg some (decide_eq_true rfl), rfl,
      fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl⟩)
    fun σ h => (read_key _ _ rfl).trans (if_neg fun h' => h ((hq σ).2 h'))

/-! ### The port's obligations -/

/-- `[ uint n; n = f(args); ] φ` for a body `return v;`, from `v`'s value. -/
theorem box_getter {Γ ps : Ctx} {σ : State IterableMapping Γ} {n r : Var} {f : Name}
    {args : Args IterableMapping (.val .uint :: Γ) ps}
    {v : Val IterableMapping (.val .uint :: ps) .uint}
    {φ : Fml IterableMapping (.val .uint :: .val .uint :: Γ)}
    (a : TEnv IterableMapping σ.H ps) (y : TRes W)
    (ha : args.evalT (zero σ) = .ok a)
    (hv : v.evalT (zero (σ.withEnv a)) = y) (hy : y ≠ .error .panic)
    (hk : ∀ x, y = .ok x → holds ((σ.push (t := .val .uint) x).push (t := .val .uint) x) φ) :
    holds σ (.modal .box (.cons (.declLocal .uint n none) (.cons (.call f args (.rets (.snoc .nil .uint r))
      (.cons (.assignLocal .here v) .nil))
      (.cons (.assignLocal (.there .here) (.simple (.local .here))) .nil))) .nil φ) := by
  have h : Stmt.runSt (zero σ) (.call f args (.rets (.snoc .nil .uint r))
      (.cons (.assignLocal .here v) .nil)) =
      y.map ((zero σ).push (t := .val .uint)) := by
    show (TRun.call args _ _ _ _).map (·.st) = _
    rw [TRun.call_eq, ha]
    have run : Prog.runR (.cons (.assignLocal .here v) .nil) (zero (σ.withEnv a)) =
        y.map fun x => ⟨(σ.withEnv a).push (t := .val .uint) x, List.prefix_refl _⟩ := by
      show TRun.seq (fun τ => (v.evalT τ).bind fun x => .ok ⟨τ.setLocal .here x, List.prefix_refl _⟩) TRun.nil _ = _
      unfold TRun.seq; dsimp only; rw [hv]; cases y <;> rfl
    show Except.map _ (Except.map _ (Prog.runR (.cons (.assignLocal .here v) .nil)
      (zero (σ.withEnv a)))) = _
    rw [run]
    cases y with
    | error => rfl
    | ok x => exact congrArg Except.ok (by simp only [CallRet.leaveT, TEnv.wk_self]; rfl)
  rw [holds_modal_iff, Prog.runSt_cons, Stmt.runSt_declLocal_none]
  show Modality.box.afterRunTR _ ((Prog.runSt _ _).bind _)
  rw [Prog.runSt_cons, h]
  cases y with
  | error e => exact ⟨trivial, fun h => hy (by cases h; rfl)⟩
  | ok x => exact ⟨hk x rfl, nofun⟩

/-- The port's obligation for `getFromMap()`. -/
theorem getFromMap_target : ⊨ᶠ getFromMapTarget := by
  intro σ ⟨_, _, _, _, i1, i2, i3⟩
  refine box_getter () (.ok (rval σ.storage σ.tx.msgSender)) rfl (read_val _ _ rfl) nofun fun x e => ?_
  have j : holds _ (inv [.val .uint, .val .uint]) :=
    (holds_inv ((σ.push (t := .val .uint) x).push (t := .val .uint) x)).2 ((holds_classInv σ).1 ⟨i1, i2, i3⟩)
  cases e; exact ⟨j.1, j.2.1, j.2.2, rfl⟩

/-- The port's obligation for `sizeOfMapping()`. -/
theorem sizeOfMapping_target : ⊨ᶠ sizeOfMappingTarget := by
  intro σ ⟨_, _, _, _, i1, i2, i3⟩
  refine box_getter () (.ok (lenU _ (rlen_lt σ.storage))) rfl (read_len _ _ _) nofun fun x e => ?_
  have j : holds _ (inv [.val .uint, .val .uint]) :=
    (holds_inv ((σ.push (t := .val .uint) x).push (t := .val .uint) x)).2 ((holds_classInv σ).1 ⟨i1, i2, i3⟩)
  cases e; exact ⟨j.1, j.2.1, j.2.2, (w_len _).symm⟩

/-- The port's obligation for `getKeyAtIndex(index)`: at the box, a revert past the length is accepted. -/
theorem getKeyAtIndex_target : ⊨ᶠ getKeyAtIndexTarget := by
  intro σ v ⟨_, _, _, _, _, i1, i2, i3⟩
  let a : TEnv IterableMapping σ.H [.val .uint] := (v, ())
  refine box_getter a _ rfl (read_key _ _ rfl) ?_ fun x e => ?_
  · split <;> nofun
  · have j : holds _ (inv [.val .uint, .val .uint, .val .uint]) :=
      (holds_inv (((σ.push (t := .val .uint) v).push (t := .val .uint) x).push (t := .val .uint) x)).2
        ((holds_classInv (σ.withEnv ())).1 ⟨i1, i2, i3⟩)
    split at e <;> cases e
    exact ⟨j.1, j.2.1, j.2.2, rfl⟩

/-! ## `setInMapping` -/

theorem save_map {K : PrimTy} {V : Ty} (m : SMap K V) (d : SVal V) (k : K.Denote) (w : SVal V) :
    (SVal.map m d).save (.key k .nil) w = some (.map (.ofList (setBy k w m.toList)) d) := by
  rw [SVal.save_eq_saveM, SVal.saveM]; cases lookupBy k m.toList <;> simp [SVal.saveM]

section
variable {l sh : WL} {h : l.length < 2 ^ 256} {vm im : SMap .uint (.prim .uint)} {vd id : SVal (.prim .uint)}
  {bm : SMap .uint (.prim .bool)} {bd : SVal (.prim .bool)} (k : W)

theorem save_val (w : SVal (.prim .uint)) : (mk l sh h vm im vd id bm bd).save (valR k) w =
    some (mk l sh h (.ofList (setBy k w vm.toList)) im vd id bm bd) := by
  rw [show (mk l sh h vm im vd id bm bd).save (valR k) w = (((SVal.map vm vd).save (.key k .nil) w).bind _).bind _
    by with_unfolding_all rfl, save_map]; rfl
theorem save_idx (w : SVal (.prim .uint)) : (mk l sh h vm im vd id bm bd).save (idxR k) w =
    some (mk l sh h vm (.ofList (setBy k w im.toList)) vd id bm bd) := by
  rw [show (mk l sh h vm im vd id bm bd).save (idxR k) w = (((SVal.map im id).save (.key k .nil) w).bind _).bind _
    by with_unfolding_all rfl, save_map]; rfl
theorem save_ins (w : SVal (.prim .bool)) : (mk l sh h vm im vd id bm bd).save (insR k) w =
    some (mk l sh h vm im vd id (.ofList (setBy k w bm.toList)) bd) := by
  rw [show (mk l sh h vm im vd id bm bd).save (insR k) w = (((SVal.map bm bd).save (.key k .nil) w).bind _).bind _
    by with_unfolding_all rfl, save_map]; rfl
theorem save_keys {n : Nat} (e : SVec (.prim .uint) n) (s : SList (.prim .uint)) (hn : n < 2 ^ 256)
    (l' sh' : WL) (h' : l'.length < 2 ^ 256) (hl : e.toList = l') (hs : s.toList = sh') :
    (mk l sh h vm im vd id bm bd).save keysR (.array e s hn) = some (mk l' sh' h' vm im vd id bm bd) := by
  rw [array_eq e s hn l' sh' h' hl hs]; with_unfolding_all rfl
theorem rkey_mk : rkey (mk l sh h vm im vd id bm bd) k = SVal.wordOf (l ++ sh)[k.1.toNat]? := by
  rw [rkey, word_find, find_key]
theorem rval_mk : rval (mk l sh h vm im vd id bm bd) k = ((lookupBy k vm.toList).getD vd).view := by
  rw [rval, word_find, find_val]; rfl
theorem ridx_mk : ridx (mk l sh h vm im vd id bm bd) k = ((lookupBy k im.toList).getD id).view := by
  rw [ridx, word_find, find_idx]; rfl
theorem rins_mk : rins (mk l sh h vm im vd id bm bd) k = ((lookupBy k bm.toList).getD bd).view := by
  rw [rins, word_find, find_ins]; rfl
theorem look_set {V : Ty} (m : SMap .uint V) (d w : SVal V) (s : W) :
    (lookupBy k (SMap.ofList (setBy s w m.toList)).toList).getD d =
      if k = s then w else (lookupBy k m.toList).getD d := by
  rw [SMap.toList_ofList]; split
  · subst k; rw [Solidity.Semantics.lookupBy_setBy_self]; rfl
  · rename_i hk; rw [Solidity.Semantics.lookupBy_setBy_ne hk]
end

section
variable {C : Contract} {Γ Γ₁ Γ₂ : Ctx} {σ : State C Γ}

theorem runSt_assign {p : PrimTy} {l : Loc C Γ (.prim p)} {v : Val C Γ p} {r : SRef C (.prim p)}
    {x : p.Denote} {S : Storage C} (hv : v.evalT σ = .ok x) (hl : l.resolveT σ = .ok r)
    (hs : σ.storage.save r (.prim x) = some S) : Stmt.runSt σ (.assign l (.val v)) = .ok (σ.withStorage S) := by
  show (TRun.assign l (.val v) σ).map _ = _
  simp only [TRun.assign, Src.valueT, hv, hl, ok_bind, Storage.write, SVal.isPrim, Ty.isPrimitive,
    if_true, hs, TRes.ofOpt, pure, Except.pure, Except.map]
theorem runSt_step {τ : State C Γ₁} {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂} (h : Stmt.runSt σ s = .ok τ) :
    Prog.runSt σ (.cons s P) = Prog.runSt τ P := by rw [Prog.runSt_cons, h]; rfl
theorem runSt_if {c : Val C Γ .bool} {v : B} {A : Prog C Γ Γ₁} {A' : Prog C Γ Γ₂} (h : c.evalT σ = .ok v) :
    Prog.runSt σ (.cons (.ite c A A') .nil) = if boolT v then (Prog.runSt σ A).map (State.drop A.ext)
      else (Prog.runSt σ A').map (State.drop A'.ext) := by
  rw [Prog.runSt_cons, Stmt.runSt_ite, h]
  show Except.bind (if _ then _ else _) (fun τ => .ok τ) = _
  cases (if boolT v then (Prog.runSt σ A).map (State.drop A.ext)
      else (Prog.runSt σ A').map (State.drop A'.ext)) <;> rfl
end

section
variable {l sh : WL} {h : l.length < 2 ^ 256} {vm im : SMap .uint (.prim .uint)} {vd id : SVal (.prim .uint)}
  {bm : SMap .uint (.prim .bool)} {bd : SVal (.prim .bool)} {Γ : Ctx} {σ : State IterableMapping Γ}
theorem res_keys (hr hf) : (keysP hr hf).resolveT σ = .ok keysR := by with_unfolding_all rfl

/-- `map.keys.push(v);`: one more key, or exhaustion at the `uint` length bound. -/
theorem runSt_push (hr hf) {v : Val IterableMapping Γ .uint} {x : W} (hp) (hv : v.evalT σ = .ok x)
    (hs : σ.storage = mk l sh h vm im vd id bm bd) :
    Stmt.runSt σ (.push (keysP hr hf) (some (.val v)) hp) =
      if hl : l.length + 1 < 2 ^ 256 then .ok (σ.withStorage (mk (l ++ [.prim x]) sh.tail
        (by rw [List.length_append]; exact hl) vm im vd id bm bd)) else .error .exhausted := by
  show (TRun.push (keysP hr hf) (some (.val v)) σ).map _ = _
  have hfull : σ.storage.full keysR = !decide (l.length + 1 < 2 ^ 256) := by rw [hs, Storage.full, find_keys]; rfl
  simp only [TRun.push, res_keys, ok_bind, Src.valueT, hv, hfull, pure, Except.pure]
  by_cases hl : l.length + 1 < 2 ^ 256
  · have hp : σ.storage.push keysR (fun slot => some ((some (SVal.strip (.prim x))).getD slot)) =
        some (mk (l ++ [.prim x]) sh.tail (by rw [List.length_append]; exact hl) vm im vd id bm bd) := by
      rw [hs, Storage.push, find_keys]
      simp only [Option.bind_eq_bind, Option.bind_some, SVal.view_array, dif_pos hl]
      refine save_keys _ _ _ _ _ _ ?_ ?_
      · rw [SVec.toList_ofList, SVec.toList_ofList, SVal.strip_prim]; rfl
      · rw [SList.toList_ofList, SList.toList_ofList]; cases sh <;> rfl
    simp only [hp, hl, dif_pos, decide_true, Bool.not_true, Bool.false_eq_true, if_false, TRes.ofOpt,
      ok_bind, Except.map]
  · simp only [hl, decide_false, Bool.not_false, if_true, dif_neg, not_false_eq_true, Except.map]
end

def setCall : Fml IterableMapping [] := dl!{ [ setInMapping(x); ] true }
def removeCall : Fml IterableMapping [] := dl!{ [ removeFromMapping(); ] true }

/-- What `setInMapping(x)` from `S`, sent by `s`, leaves in `S'`. -/
structure SetPost (s x : W) (S S' : St) : Prop where
  val : rval S' s = x
  ins : rins S' s = true
  known : rins S s = true → rlen S' = rlen S ∧ ridx S' s = ridx S s
  new : rins S s = false → rlen S' = rlen S + 1 ∧ (∀ i : W, i.1.toNat = rlen S → rkey S' i = s) ∧
    ridx S' s = lenU (rlen S) (rlen_lt S)
  others : ∀ k, k ≠ s → rval S' k = rval S k ∧ ridx S' k = ridx S k ∧ rins S' k = rins S k
  keys : ∀ i : W, i.1.toNat < rlen S → rkey S' i = rkey S i

section
variable {l sh : WL} {h : l.length < 2 ^ 256} {vm im : SMap .uint (.prim .uint)}
  {vd id : SVal (.prim .uint)} {bm : SMap .uint (.prim .bool)} {bd : SVal (.prim .bool)} {s x : W}

theorem setPost_known (hs : rins (mk l sh h vm im vd id bm bd) s = true) :
    SetPost s x (mk l sh h vm im vd id bm bd)
      (mk l sh h (.ofList (setBy s (.prim x) vm.toList)) im vd id bm bd) where
  val := by rw [rval_mk, look_set, if_pos rfl]; rfl
  ins := by rw [rins_mk] at hs ⊢; exact hs
  known _ := by simp only [rlen_mk, ridx_mk, and_self]
  new hn := by rw [hs] at hn; cases hn
  others k hk := by simp only [rval_mk, ridx_mk, rins_mk, look_set, if_neg hk, and_self]
  keys i _ := by simp only [rkey_mk]

theorem setPost_new (hs : ¬ rins (mk l sh h vm im vd id bm bd) s = true) (h') (n : W)
    (hn : n.1 = l.length) :
    SetPost s x (mk l sh h vm im vd id bm bd)
      (mk (l ++ [.prim s]) sh.tail h' (.ofList (setBy s (.prim x) vm.toList))
        (.ofList (setBy s (.prim n) im.toList)) vd id
        (.ofList (setBy s (.prim (p := .bool) true) bm.toList)) bd) where
  val := by rw [rval_mk, look_set, if_pos rfl]; rfl
  ins := by rw [rins_mk, look_set, if_pos rfl]; rfl
  known hk := absurd hk hs
  new _ := by
    refine ⟨by simp only [rlen_mk, List.length_append, List.length_singleton], fun i hi => ?_, ?_⟩
    · rw [rlen_mk] at hi
      rw [rkey_mk, hi, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    · rw [ridx_mk, look_set, if_pos rfl]
      exact Subtype.ext (by simp only [lenU, rlen_mk]; exact hn)
  others k hk := by simp only [rval_mk, ridx_mk, rins_mk, look_set, if_neg hk, and_self]
  keys i hi := by
    rw [rlen_mk] at hi
    rw [rkey_mk, rkey_mk, List.append_assoc, List.getElem?_append_left hi, List.getElem?_append_left hi]
end

/-- The body of `setInMapping`, as the call elaborates it. -/
def setBody := call_part% 2 setCall

/-- `setInMapping(val)` returns with `SetPost`, or is exhausted: a new key on a full array. -/
theorem set_run (σ : State IterableMapping [.val .uint]) :
    (∃ S', SetPost σ.tx.msgSender (σ.env.1) σ.storage S' ∧
      (Prog.runSt σ setBody).map (State.drop setBody.ext) = .ok (σ.withStorage S')) ∨
    rins σ.storage σ.tx.msgSender = false ∧ ¬ rlen σ.storage + 1 < 2 ^ 256 ∧
      (Prog.runSt σ setBody).map (State.drop setBody.ext) = .error .exhausted := by
  obtain ⟨S, H, hp, ⟨x, u⟩, net, sb, tx⟩ := σ
  obtain ⟨l, sh, h, vm, im, vd, id, bm, bd, e⟩ := exists_mk S
  subst e
  unfold setBody
  rw [runSt_step (Stmt.runSt_declLocal ..), runSt_if (read_ins _ _ rfl)]
  split
  · rename_i hb
    rw [runSt_step (runSt_assign rfl (res_cell _ _ rfl) (save_val ..))]
    refine .inl ⟨_, ?_, rfl⟩
    exact setPost_known hb
  · rename_i hb
    rw [runSt_step (runSt_assign rfl (res_cell _ _ rfl) (save_ins ..)),
      runSt_step (runSt_assign rfl (res_cell _ _ rfl) (save_val ..)),
      runSt_step (runSt_assign (read_len ..) (res_cell _ _ rfl) (save_idx ..)),
      Prog.runSt_cons, runSt_push _ _ _ rfl rfl]
    split
    · refine .inl ⟨_, ?_, rfl⟩
      exact setPost_new hb _ _ (congrArg Int.ofNat (rlen_mk ..))
    · rename_i hl
      exact .inr ⟨Bool.eq_false_iff.2 hb, by rw [rlen_mk]; simpa using hl, rfl⟩

/-- `setInMapping`: `requires true`, since nothing in the body reverts. -/
def setReq : Fml IterableMapping ([] ++ [.val .uint]) := cdlIn![uint se1]{ true }

/-- `setInMapping`: the class invariants kept, the entry written; a known key keeps the length and
its index, a new one is appended. -/
def setEns : Fml IterableMapping ([] ++ (Olds ++ [.val .uint])) := cdlIn![uint se1, old, oldNet]{
  ({storage := old} ‹inv _› → ‹inv _›) ∧
  find(storage, map.values[msg.sender]) = se1 ∧ find(storage, map.inserted[msg.sender]) = true ∧
  (find(old, map.inserted[msg.sender]) = true →
    find(storage, map.keys.length) = find(old, map.keys.length) ∧
      find(storage, map.indexOf[msg.sender]) = find(old, map.indexOf[msg.sender])) ∧
  (find(old, map.inserted[msg.sender]) = false →
    find(storage, map.keys.length) = find(old, map.keys.length) + 1 ∧
      find(storage, map.keys[find(old, map.keys.length)]) = msg.sender ∧
        find(storage, map.indexOf[msg.sender]) = find(old, map.keys.length)) }

/-- `setInMapping`: every other key's entry and every old element of `keys`, and the balances, are unchanged. -/
def setFrame : Fml IterableMapping ([] ++ (Olds ++ [.val .uint])) := cdlIn![uint se1, old, oldNet]{
  (∀ uint a; net(a) = net(oldNet, a)) ∧
  (∀ uint a; (¬ a = msg.sender → find(storage, map.values[a]) = find(old, map.values[a]) ∧
    find(storage, map.indexOf[a]) = find(old, map.indexOf[a]) ∧
      find(storage, map.inserted[a]) = find(old, map.inserted[a]))) ∧
  (∀ uint i; (i < find(old, map.keys.length) → find(storage, map.keys[i]) = find(old, map.keys[i]))) }

/-- `setInMapping` keeps the class invariants. -/
theorem inv_set {s x : W} {S S' : St} (hi : InvP S) (h : SetPost s x S S') : InvP S' := by
  obtain ⟨h1, h2, h3⟩ := hi
  refine ⟨fun a => ⟨PrimTy.uint_nonneg _, fun ha => ?_⟩, fun a ha => ⟨⟨PrimTy.uint_nonneg _, ?_⟩, ?_⟩, fun i hl => ?_⟩
  · have hs : a ≠ s := fun e => ha (e ▸ h.ins)
    rw [(h.others a hs).1]; exact (h1 a).2 ((h.others a hs).2.2 ▸ ha)
  · by_cases hs : a = s
    · subst hs
      cases hn : rins S a
      · obtain ⟨e1, -, e2⟩ := h.new hn; rw [e1, e2]; simp only [lenU]; omega
      · obtain ⟨e1, e2⟩ := h.known hn; rw [e1, e2]; exact (h2 a hn).1.2
    · rw [(h.others a hs).2.1]
      have := (h2 a ((h.others a hs).2.2 ▸ ha)).1.2
      cases hn : rins S s
      · rw [(h.new hn).1]; omega
      · rw [(h.known hn).1]; exact this
  · by_cases hs : a = s
    · subst hs
      cases hn : rins S a
      · obtain ⟨-, e1, e2⟩ := h.new hn; exact e1 _ (by rw [e2]; simp only [lenU]; omega)
      · obtain ⟨-, e2⟩ := h.known hn
        obtain ⟨⟨-, q⟩, q'⟩ := h2 a hn
        rw [e2, h.keys _ (by have := u_nat (ridx S a); omega)]; exact q'
    · obtain ⟨⟨-, q⟩, q'⟩ := h2 a ((h.others a hs).2.2 ▸ ha)
      rw [(h.others a hs).2.1, h.keys _ (by have := u_nat (ridx S a); omega)]; exact q'
  · have hu := u_nat i
    by_cases hk : i.1.toNat < rlen S
    · obtain ⟨q, q'⟩ := h3 i ⟨hl.1, by omega⟩
      rw [h.keys i hk]
      by_cases hs : rkey S i = s
      · rw [hs] at q q' ⊢; exact ⟨h.ins, (h.known q).2.trans q'⟩
      · rw [(h.others _ hs).2.1, (h.others _ hs).2.2]; exact ⟨q, q'⟩
    · cases hn : rins S s
      · obtain ⟨e1, e2, e3⟩ := h.new hn
        have hi : i.1.toNat = rlen S := by omega
        rw [e2 i hi, e3]; exact ⟨h.ins, u_ext (by simp only [lenU]; omega)⟩
      · have := (h.known hn).1; omega

/-- `{storage := old} classInv` is `InvP` of the old storage. -/
theorem holds_old {Γ : Ctx} (σ : State IterableMapping Γ) (i : Idx Γ .old)
    (h : Upd.afterT .diamond σ (.snoc .nil (.storage (.pvS i))) (fun τ => holds τ (inv Γ))) :
    InvP (σ.env.get i) :=
  (holds_inv (σ.withStorage (σ.env.get i))).1 ((Upd.afterT_applyV ..).1 h _ rfl fun _ => rfl)

theorem u_add (a b : W) (h) : binopT (p := .uint) .add rfl a (some b) = some ⟨a.1 + b.1, h⟩ := dif_pos h
def oneW : W := ⟨1, rfl⟩
theorem len_add {S S' : St} (h : rlen S' = rlen S + 1) : lenW (S'.obs.len (.ref keysR)) =
    (lenW (S.obs.len (.ref keysR))).bind fun x => binopT (p := .uint) .add rfl x (some oneW) := by
  have := rlen_lt S'
  have e : oneW.1 = 1 := rfl
  rw [w_len, w_len, Option.bind_some, u_add _ _ (by simp only [PrimTy.inRange, decide_eq_true_eq, lenU]; omega)]
  exact congrArg some (u_ext (by simp only [lenU]; omega))

/-- `SetPost` gives `setEns` and `setFrame`. -/
theorem setPost_holds (σ : State IterableMapping [.val .uint]) {S'}
    (h : SetPost σ.tx.msgSender σ.env.1 σ.storage S') :
    holds ((σ.withStorage S').withOlds [] σ.net σ.storage) (.and setEns setFrame) := by
  refine ⟨⟨fun hi => (holds_inv _).2 (inv_set (holds_old _ _ hi) h), congrArg some h.val, congrArg some h.ins,
    fun hk => ?_, fun hn => ?_⟩, fun _ => congrArg some (decide_eq_true rfl),
    fun a ha => ?_, fun i hi => ?_⟩
  · obtain ⟨e1, e2⟩ := h.known (Option.some.inj hk)
    refine ⟨(w_len _).trans (.trans (congrArg some (u_ext ?_)) (w_len _).symm), congrArg some e2⟩
    exact congrArg Int.ofNat e1
  · obtain ⟨e1, e2, e3⟩ := h.new (Option.some.inj hn)
    refine ⟨len_add e1, ?_, (congrArg some e3).trans (w_len _).symm⟩
    show some (rkey S' ((lenW (σ.storage.obs.len (.ref keysR))).getD (PrimTy.dflt .uint))) = _
    rw [w_len]; exact congrArg some (e2 _ rfl)
  · obtain ⟨e1, e2, e3⟩ := h.others a fun h => ha (congrArg some h)
    exact ⟨congrArg some e1, congrArg some e2, congrArg some e3⟩
  · have hl : i.1 < rlen σ.storage := (b_lt i (lenU _ (rlen_lt σ.storage)) rfl).1 (w_len _ ▸ hi)
    exact congrArg some (h.keys i (by have := u_nat i; omega))

/-- `setInMapping(val)` returns, with `setEns` and `setFrame`, for a known sender or below the length bound. -/
theorem set_returns (σ : State IterableMapping [.val .uint])
    (h : rins σ.storage σ.tx.msgSender = true ∨ rlen σ.storage + 1 < 2 ^ 256) : ∃ S',
    (Prog.runSt σ setBody).map (State.drop setBody.ext) = .ok (σ.withStorage S') ∧
      holds ((σ.withStorage S').withOlds [] σ.net σ.storage) (.and setEns setFrame) := by
  rcases set_run σ with ⟨S', hp, hr⟩ | ⟨h1, h2, -⟩
  · exact ⟨S', hr, setPost_holds σ hp⟩
  · rcases h with h | h
    · rw [h] at h1; cases h1
    · exact absurd h h2

/-- A total specification from the exact run of a body with no return. -/
theorem total_of_run {Γ ps Γf : Ctx} {body : Prog IterableMapping ([] ++ ps) Γf} {req : Fml IterableMapping ps}
    {ens frame : Fml IterableMapping ([] ++ (Olds ++ ps))}
    (hn : ∀ σ : State IterableMapping ps, holds σ req →
      (∃ S', holds ((σ.withStorage S').withOlds [] σ.net σ.storage) (.and ens frame) ∧
        (Prog.runSt σ body).map (State.drop body.ext) = .ok (σ.withStorage S')) ∨
      (Prog.runSt σ body).map (State.drop body.ext) = .error .exhausted)
    (hr : ∀ σ : State IterableMapping ps, ¬ holds σ req →
      (Prog.runSt σ body).map (State.drop body.ext) = .error .revert) :
    TotalSpec (CallRet.none (Γ := Γ)) body req ens frame := by
  refine ⟨fun σ h => ?_, fun σ h => ?_⟩
  · have h := hn σ h
    unfold Prog.runSt at h
    show Modality.diamond.afterRunTR _ ((Prog.run σ body).map _)
    cases he : Prog.run σ body <;> rw [he] at h <;> rcases h with ⟨S', hp, h⟩ | h
    · cases h
    · cases h; exact ⟨rfl, nofun⟩
    · refine ⟨?_, nofun⟩
      show holds (State.withOlds [] _ _ (State.drop _ _)) _
      rw [Except.ok.inj h]; exact hp
    · cases h
  · have h := hr σ h
    unfold Prog.runSt at h
    show ∃ e, Prog.run σ body = .error e ∧ _
    cases he : Prog.run σ body <;> rw [he] at h <;> cases h
    exact ⟨_, rfl, .inl rfl⟩

/-- **`setInMapping(uint256 val)`, total**: `requires true`, `setEns` and `setFrame`. -/
theorem set_total {Γ : Ctx} : TotalSpec (CallRet.none (Γ := Γ)) setBody setReq setEns setFrame :=
  total_of_run (fun σ _ => (set_run σ).imp (fun ⟨S', hp, h⟩ => ⟨S', setPost_holds σ hp, h⟩) (·.2.2))
    fun _ h => absurd trivial h

/-- A call with no result, from the run of its body. -/
theorem call_none {Γ ps Γf : Ctx} {f : Name} {args : Args IterableMapping Γ ps}
    {body : Prog IterableMapping ([] ++ ps) Γf} {σ : State IterableMapping Γ} {a : TEnv IterableMapping σ.H ps}
    (ha : args.evalT σ = .ok a) {r : TRes St}
    (h : (Prog.runSt (σ.withEnv a) body).map (State.drop body.ext) = r.map (σ.withEnv a).withStorage) :
    Stmt.runSt σ (.call f args (.rets .nil) body) = r.map σ.withStorage := by
  show (TRun.call args (.rets .nil) body.ext body.runR σ).map (·.st) = _
  rw [TRun.call_eq, ha]
  show (TRun.callFrom (.rets .nil) body.ext body.runR σ ⟨σ.withEnv a, List.prefix_refl _⟩).map _ = _
  unfold TRun.callFrom
  revert h
  unfold Prog.runSt Prog.run
  cases body.runR (σ.withEnv a) with
  | error e => cases r <;> intro h <;> cases h; rfl
  | ok o =>
    cases r with
    | error => nofun
    | ok S' =>
      intro h
      obtain ⟨⟨st, H', hp, env, net, sb, tx⟩, e⟩ := o
      have h := Except.ok.inj h
      injection h with h1 h2 h3 h4 h5 h6 h7
      subst h1 h2 h5 h6 h7
      cases h3
      exact congrArg Except.ok (by simp only [CallRet.leaveT, TEnv.wk_self]; rfl)

/-- `[ f(args); ] φ`, from the run of the body. -/
theorem box_callNone {Γ ps Γf : Ctx} {f : Name} {args : Args IterableMapping Γ ps}
    {body : Prog IterableMapping ([] ++ ps) Γf} {σ : State IterableMapping Γ} {φ : Fml IterableMapping Γ}
    (a : TEnv IterableMapping σ.H ps) (r : TRes St) (ha : args.evalT σ = .ok a)
    (h : (Prog.runSt (σ.withEnv a) body).map (State.drop body.ext) = r.map (σ.withEnv a).withStorage)
    (hr : r ≠ .error .panic) (hk : ∀ S', r = .ok S' → holds (σ.withStorage S') φ) :
    holds σ (.modal .box (.cons (.call f args (.rets .nil) body) .nil) .nil φ) := by
  rw [holds_modal_iff, Prog.runSt_cons, call_none ha h]
  cases r with
  | error e => exact ⟨trivial, fun h => hr (by cases h; rfl)⟩
  | ok S' => exact ⟨hk S' rfl, nofun⟩

/-- The port's obligation for `setInMapping(val)`. -/
theorem setInMapping_target : ⊨ᶠ setInMappingTarget := by
  intro σ v ⟨_, _, _, _, _, i1, i2, i3, _⟩
  have hi := (holds_classInv (σ.withEnv ())).1 ⟨i1, i2, i3⟩
  refine (Upd.afterT_applyV ..).2 fun τ hg he => ?_
  obtain ⟨S, H, hp, ⟨o, x, u⟩, net, sb, tx⟩ := τ
  injection hg with h1 h2 h3 h4 h5 h6 h7
  subst h1
  obtain rfl : o = σ.storage := he .here
  let a : TEnv IterableMapping H [.val .uint] := (x, ())
  rcases set_run ⟨σ.storage, H, hp, a, net, sb, tx⟩ with ⟨S', hs, h⟩ | ⟨-, -, h⟩
  · refine box_callNone a (.ok S') rfl h nofun fun _ e => ?_
    cases e
    obtain ⟨⟨_, a, b, c, d⟩, _⟩ := setPost_holds ⟨σ.storage, H, hp, a, net, sb, tx⟩ hs
    obtain ⟨j1, j2, j3⟩ := (holds_classInv ⟨S', H, hp, (), net, sb, tx⟩).2 (inv_set hi hs)
    refine ⟨j1, j2, j3, ⟨a, b⟩, fun h => (c h).1, fun h => ?_⟩
    obtain ⟨d1, d2, d3⟩ := d (congrArg some (Bool.eq_false_iff.2 fun e => h (congrArg some e)))
    exact ⟨⟨d1, d2⟩, d3⟩
  · exact box_callNone a (.error .exhausted) rfl h nofun nofun

-- The results rest on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [``classInv_init, ``get_total, ``size_total, ``key_total, ``getFromMap_target,
      ``sizeOfMapping_target, ``getKeyAtIndex_target, ``set_total, ``set_returns, ``setInMapping_target] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.IterableMapping
