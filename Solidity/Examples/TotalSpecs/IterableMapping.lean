import Solidity.Examples.Benchmark.SolkeyData.IterableMapping
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of the iterable mapping

`IterableMapping` (`Examples/Benchmark/SolkeyData/IterableMapping.lean`) under the conjunction
`classInv` of its three class invariants, which the initial storage satisfies (`classInv_init`).

* Getters: `get_total`, `size_total` (`requires true`) and `key_total` (`requires index <
  map.keys.length`), each with every member of `map` and every balance unchanged as its frame.
* The port's obligations, valid (`⊨ᶠ`, not derived): `getFromMap_target`, `sizeOfMapping_target`,
  `getKeyAtIndex_target`.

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

-- The results rest on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [``classInv_init, ``get_total, ``size_total, ``key_total, ``getFromMap_target,
      ``sizeOfMapping_target, ``getKeyAtIndex_target] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.IterableMapping
