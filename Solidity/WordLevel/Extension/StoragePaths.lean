import Solidity.WordLevel.Words
import Solidity.Storage.Representation.Transport
import Solidity.Semantics.IntrinsicStorage.Layout
import Solidity.Evm.StorageLemmas

/-! Full-word storage paths through arrays and mappings. The intrinsic path
remains the source of reads and saves; symbolic locations distinguish hash
ancestry, and finite transport supplies the physical separation premise. -/
namespace Solidity.WordLevel.Extension

open Solidity.Goals.Shrink
open Solidity.Yul.Views
open Solidity.Storage.Representation

/-- A path consisting of array and mapping selectors, ending at a primitive.
The shape index records the recursive word-granular storage representation. -/
inductive LeafPath : Ty → Storage.STy → PrimTy → Type where
  | leaf (p : PrimTy) : LeafPath (.prim p) .word p
  | fixed {E t p n} (i : PrimTy.uint.Denote) (tail : LeafPath E t p) :
      LeafPath (.ref (.fixed E n)) (.sarr t n) p
  | dynamic {E t p} (i : PrimTy.uint.Denote) (tail : LeafPath E t p) :
      LeafPath (.ref (.array E)) (.darr t) p
  | mapping {K V t p} (k : K.Denote) (tail : LeafPath V t p) :
      LeafPath (.ref (.mapping K V)) (.map t) p

namespace LeafPath

/-- Forget only the representation shape, retaining every intrinsic selector. -/
def path : {T : Ty} → {t : Storage.STy} → {p : PrimTy} →
    LeafPath T t p → Path T (.prim p)
  | _, _, _, .leaf _ => .nil
  | _, _, _, .fixed i q => .atF i q.path
  | _, _, _, .dynamic i q => .at i q.path
  | _, _, _, .mapping k q => .key k q.path

/-- Layout of the container traversed by a path. -/
def layout : {T : Ty} → {t : Storage.STy} → {p : PrimTy} → LeafPath T t p → Layout
  | _, _, _, .leaf _ => .scalar 32
  | _, _, _, @fixed _ _ _ n _ q => .fixedArray q.layout n
  | _, _, _, .dynamic _ q => .dynArray q.layout
  | _, _, _, .mapping _ q => .mapping q.layout

/-- Canonical symbolic leaf location before hashing into physical words. -/
def locate : {T : Ty} → {t : Storage.STy} → {p : PrimTy} →
    LeafPath T t p → Storage.Loc → Storage.Loc
  | _, _, _, .leaf _, l => l
  | _, _, _, @fixed _ t _ _ i q, l => q.locate (l.add (i.val.toNat * t.size))
  | _, _, _, @dynamic _ t _ i q, l => q.locate (.data l (i.val.toNat * t.size))
  | _, _, _, .mapping k q, l => q.locate (.hash (keyWord k) l 0)

/-- The selected layout has the same inline size as the recursive representation. -/
theorem layout_slots {T t p} (q : LeafPath T t p) : q.layout.slots = t.size := by
  induction q with
  | leaf => rfl
  | @fixed E t p n i q ih =>
    cases q with
    | leaf => simp [layout, Layout.slots, Storage.STy.size]
    | fixed => exact congrArg (n * ·) ih
    | dynamic => exact congrArg (n * ·) ih
    | mapping => exact congrArg (n * ·) ih
  | dynamic => rfl
  | mapping => rfl

end LeafPath

private theorem patch_single {t : Storage.STy} {l x : Storage.Loc} (h : Storage.Occ t l x)
    (w : Store) (v : Semantics.Word) : patch w (write w x v) t l = write w x v := by
  funext y
  by_cases e : y = x
  · subst y; exact patch_inside _ _ _ _ _ h
  · by_cases inside : Storage.Occ t l y
    · exact patch_inside _ _ _ _ _ inside
    · rw [patch_outside _ _ _ _ _ inside, write_other _ _ _ _ e]

namespace LeafPath

/-- A successful intrinsic lookup reaches a represented primitive in the
container footprint; replacing it preserves that entire representation.
Raw lookup includes retained dynamic-array shadow slots. -/
theorem access_symbolic {T t p} (q : LeafPath T t p) {source : SVal T}
    {l : Storage.Loc} {w : Store} (rep : ValueRep source t l w)
    {old : SVal (.prim p)} (found : source.find q.path = some old) :
    ValueRep old .word (q.locate l) w ∧ Storage.Occ t l (q.locate l) ∧
      ∀ new : p.Denote, ∃ target, source.save q.path (.prim new) = some target ∧
        ValueRep target t l (write w (q.locate l) (PrimTy.toWord new)) := by
  induction q generalizing l with
  | leaf p =>
    rw [path, SVal.find_nil] at found
    cases found
    cases source with
    | prim v => exact ⟨rep, .word, fun new => ⟨_, scalar_save v new l w⟩⟩
  | fixed i q ih =>
    cases source with
    | fixed vs =>
      rw [path, SVal.find_atF] at found
      split at found
      · rename_i child hChild
        obtain ⟨read, occ, save⟩ := ih (fixed_read rep hChild).2 found
        have bound := (List.getElem?_eq_some_iff.mp hChild).1
        rw [SVec.length_toList] at bound
        refine ⟨read, .sarr bound occ, fun new => ?_⟩
        obtain ⟨changed, saved, fresh⟩ := save new
        obtain ⟨result, repr⟩ := fixed_path_save rep i q.path (.prim new) child changed hChild saved fresh
        rw [patch_single occ] at repr
        exact ⟨_, result, repr⟩
      · cases found
  | dynamic i q ih =>
    cases source with
    | array vs sh hn =>
      rw [path, SVal.find_at] at found
      split at found
      · rename_i child hChild
        obtain ⟨read, occ, save⟩ := ih (array_read rep hChild).2 found
        have bound : i.val.toNat < Storage.lmax := by
          cases rep with
          | array _ _ _ _ _ _ _ _ extent _ _ =>
            exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hChild).1 extent
        refine ⟨read, .darr bound occ, fun new => ?_⟩
        obtain ⟨changed, saved, fresh⟩ := save new
        obtain ⟨result, repr⟩ := array_path_save rep i q.path (.prim new) child changed hChild saved fresh
        rw [patch_single occ] at repr
        exact ⟨_, result, repr⟩
      · cases found
  | @mapping K V t p k q ih =>
    cases source with
    | map entries d =>
      have childRep : ValueRep ((Semantics.lookupBy k entries.toList).getD d) t
          (.hash (keyWord k) l 0) w := by
        cases rep with
        | mapping _ _ _ _ _ _ values => exact values k
      have inner : ((Semantics.lookupBy k entries.toList).getD d).find q.path = some old := by
        rw [path, SVal.find_key] at found
        cases h : Semantics.lookupBy k entries.toList <;> simpa only [h, Option.getD_none, Option.getD_some] using found
      obtain ⟨read, occ, save⟩ := ih childRep inner
      refine ⟨read, .entry occ, fun new => ?_⟩
      obtain ⟨changed, saved, fresh⟩ := save new
      obtain ⟨result, repr⟩ := mapping_path_save rep k q.path (.prim new) saved fresh
      rw [patch_single occ] at repr
      exact ⟨_, result, repr⟩

/-- The selected numeric slot is obtained from the existing hash interpretation. -/
def slot {T t p} (q : LeafPath T t p) (P : Params) (l : Storage.Loc) : Roadmap.Word :=
  physicalSlot P.hash (q.locate l)

/-- Transport the symbolic representation to actual physical slots over the
finite set of locations relevant to a run. -/
def PhysicalTransport (P : Params) (xs : List Storage.Loc) (w : Store) (m : Phys) : Prop :=
  ∀ x ∈ xs, (m.storage (physicalSlot P.hash x)).val = (w x).val.toNat

/-- Full-word geometry reads the intrinsic primitive's ABI word. -/
theorem read_physical {T t p} (q : LeafPath T t p) {V : LayoutView} (hg : V.Geometric)
    (P : Params) {source : SVal T} {l : Storage.Loc} {w : Store} {m : Phys}
    {xs : List Storage.Loc} (rep : ValueRep source t l w) (transport : PhysicalTransport P xs w m)
    (covered : q.locate l ∈ xs) {v : p.Denote} (found : source.find q.path = some (.prim v)) :
    V.geometry.read P (.scalar 32) ⟨.storage, (q.slot P l).val, 0⟩ m =
      some (.leaf (keyWord v)) := by
  rw [read32 hg P]
  have h := transport _ covered
  rw [scalar_read (q.access_symbolic rep found).1] at h
  simp only [slot, h, keyWord]

/-- A single physical word update respects the finite hash-separation
contract and transports the updated symbolic representation. -/
theorem transport_save (P : Params) {L R : Nat} {pres : List Storage.Pre} {xs : List Storage.Loc}
    (run : FiniteRun (2 ^ 256) L R P.hash pres xs) {w : Store} {m : Phys}
    (transport : PhysicalTransport P xs w m) (x : Storage.Loc) (covered : x ∈ xs)
    {p : PrimTy} (v : p.Denote) :
    PhysicalTransport P xs (write w x (PrimTy.toWord v))
      (m.withStorage (saveSlot m.storage (physicalSlot P.hash x) (toWord (keyWord v)))) := by
  intro y hy
  by_cases eq : y = x
  · subst y
    simp only [Phys.withStorage, find_saveSlot, write_same]
    exact toWord_val (keyWord_lt v)
  · have ne : physicalSlot P.hash y ≠ physicalSlot P.hash x := fun same =>
      eq (run.word_inj hy covered (congrArg Fin.val same))
    simp only [Phys.withStorage, find_saveSlot_other _ _ _ _ ne, write_other _ _ _ _ eq]
    exact transport y hy

end LeafPath

private theorem physical_add (P : Params) (l : Storage.Loc) (i : Nat) :
    physicalSlot P.hash (l.add i) = toWord ((physicalSlot P.hash l).val + i) := by
  apply Fin.ext
  cases l <;> simp only [physicalSlot, Storage.Loc.add, Storage.Loc.word, toWord,
    Nat.mod_add_mod, Nat.add_assoc]

namespace LeafPath

private theorem elem_loc {T t p} (q : LeafPath T t p) {V : LayoutView} (hg : V.Geometric)
    (P : Params) (l : Storage.Loc) (i : Nat) :
    V.geometry.elem P q.layout ⟨.storage, (physicalSlot P.hash l).val, 0⟩ i =
      ⟨.storage, (physicalSlot P.hash (l.add (i * t.size))).val, 0⟩ := by
  rw [physical_add]
  cases q with
  | leaf =>
    rw [layout, hg.elem P .storage 32 _ i (by decide) (by decide)]
    simp [Storage.STy.size, Nat.mod_one]
  | fixed j q =>
    rw [hg.elemAggregate P .storage _ _ i trivial (by intro w; simp [layout]), layout_slots]
  | dynamic j q =>
    rw [hg.elemAggregate P .storage _ _ i trivial (by intro w; simp [layout]), layout_slots]
  | mapping k q =>
    rw [hg.elemAggregate P .storage _ _ i trivial (by intro w; simp [layout]), layout_slots]

/-- Failed intrinsic access cannot become a successful save. This includes
an out-of-extent dynamic index (the intrinsic semantics preserves shadows). -/
theorem save_missing {T t p} (q : LeafPath T t p) {source : SVal T}
    (missing : source.find q.path = none) (v : p.Denote) : source.save q.path (.prim v) = none := by
  rw [SVal.find_eq_findM] at missing
  rw [SVal.save_eq_saveM]
  induction q <;> cases source <;> simp only [path, SVal.findM, SVal.saveM] at missing ⊢
  · contradiction
  all_goals split at missing <;> first | rfl | simp [*]

/-- The selected representation has the intrinsic full-word layout size. -/
theorem type_size {T t p} (q : LeafPath T t p) : Evm.size T = t.size := by
  induction q with
  | leaf => rfl
  | fixed _ _ ih => simp only [Evm.size_fixed, Storage.STy.size, ih]
  | dynamic => rfl
  | mapping => rfl

/-- The symbolic address agrees with the existing intrinsic storage layout. -/
theorem locate_intrinsic {T t p} (q : LeafPath T t p) (l : Storage.Loc) :
    q.locate l = Semantics.IntrinsicStorage.locate q.path l := by
  induction q generalizing l with
  | leaf => rfl
  | fixed i q ih =>
    simp only [locate, path, Semantics.IntrinsicStorage.locate, q.type_size]
    exact ih _
  | dynamic i q ih =>
    simp only [locate, path, Semantics.IntrinsicStorage.locate, q.type_size]
    exact ih _
  | mapping k q ih => exact ih _

/-- The ABI word used by the recursive representation equals the pilot word. -/
theorem keyWord_pilot {p : PrimTy} (v : p.Denote) : keyWord v = PrimTy.word p v := by
  cases p with
  | bool => cases v <;> rfl
  | uint => rfl
  | int =>
    have h := v.property
    simp only [PrimTy.inRange, decide_eq_true_eq] at h
    by_cases nonneg : 0 ≤ v.val
    · simp only [keyWord, PrimTy.toWord, dif_pos nonneg, PrimTy.word]
      rw [Int.emod_eq_of_lt nonneg (by omega)]
    · simp only [keyWord, PrimTy.toWord, dif_neg nonneg, PrimTy.word]
      -- Normalize the negative dividend by adding one modulus.
      have eq : (v.val + 2 ^ 256) % (2 ^ 256 : Int) = v.val + 2 ^ 256 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      have modEq : v.val % (2 ^ 256 : Int) = v.val + 2 ^ 256 := by
        calc
          _ = (v.val + 2 ^ 256) % (2 ^ 256 : Int) := by simp
          _ = _ := eq
      rw [modEq]

/-- A root of actual contract storage, with the original intrinsic lookup
proof, followed by the extension path. -/
def reference {C : Contract} {T t p} (q : LeafPath T t p) (r : Name)
    (h : C.rootType r = some T) : SRef C (.prim p) := ⟨r, h, q.path⟩

/-- The finite observation set for a path includes dynamic length headers
and the final word, including nested hashed locations. -/
def observations : {T : Ty} → {t : Storage.STy} → {p : PrimTy} →
    LeafPath T t p → Storage.Loc → List Storage.Loc
  | _, _, _, .leaf _, l => [l]
  | _, _, _, @fixed _ t _ _ i q, l => q.observations (l.add (i.val.toNat * t.size))
  | _, _, _, @dynamic _ t _ i q, l => l :: q.observations (.data l (i.val.toNat * t.size))
  | _, _, _, .mapping k q, l => q.observations (.hash (keyWord k) l 0)

/-- Run-time Solidity bounds checking: fixed lengths are static, dynamic
lengths come from the physical header, mappings accept every typed key. -/
def liveLoc (G : Geometry) (P : Params) (m : Phys) :
    {T : Ty} → {t : Storage.STy} → {p : PrimTy} → LeafPath T t p → Goals.Shrink.Loc → Option Goals.Shrink.Loc
  | _, _, _, .leaf _, l => some l
  | _, _, _, @fixed _ _ _ n i q, l =>
    if i.val.toNat < n then liveLoc G P m q (G.elem P q.layout l i.val.toNat) else none
  | _, _, _, .dynamic i q, l =>
    if i.val.toNat < G.length P l m then liveLoc G P m q (G.elem P q.layout (G.data P l m) i.val.toNat)
    else none
  | _, _, _, .mapping k q, l => liveLoc G P m q (G.key P l (toWord (keyWord k)))

/-- Every checked physical location is the symbolic leaf location exactly
when the intrinsic live lookup succeeds. This proof uses only the length
headers and current representation, never the source value as a run-time guard. -/
theorem liveLoc_correct {T t p} (q : LeafPath T t p) {V : LayoutView} (hg : V.Geometric)
    (P : Params) {source : SVal T} {l : Storage.Loc} {w : Store} {m : Phys}
    {xs : List Storage.Loc} (rep : ValueRep source t l w) (transport : PhysicalTransport P xs w m)
    (covered : ∀ x ∈ q.observations l, x ∈ xs) :
    q.liveLoc V.geometry P m ⟨.storage, (physicalSlot P.hash l).val, 0⟩ =
      (source.findLive q.path).map (fun _ => ⟨.storage, (q.slot P l).val, 0⟩) := by
  rw [SVal.findLive_eq_findLiveM]
  induction q generalizing l with
  | leaf => cases source; rfl
  | fixed i q ih =>
    cases source with
    | fixed vs =>
      simp only [liveLoc, path, SVal.findLiveM]
      by_cases hi : i.val.toNat < vs.toList.length
      · have hb := hi
        rw [SVec.length_toList] at hb
        rw [if_pos hb, q.elem_loc hg P]
        cases h : vs.toList[i.val.toNat]? with
        | none => exact (Nat.not_lt_of_ge (List.getElem?_eq_none_iff.mp h) hi).elim
        | some child => exact ih (fixed_read rep h).2 covered
      · have hb := Nat.le_of_not_gt hi
        rw [SVec.length_toList] at hb
        rw [if_neg (Nat.not_lt_of_ge hb), List.getElem?_eq_none (Nat.le_of_not_gt hi)]
        rfl
  | dynamic i q ih =>
    cases source with
    | array vs sh hn =>
      have header := transport l (covered l List.mem_cons_self)
      rw [array_header rep] at header
      simp only [Int.toNat_natCast] at header
      have len := (hg.length P .storage (physicalSlot P.hash l).val 0 m).1
      simp only [reduceCtorEq, if_false, Phys.slots, toWord_self] at len
      rw [header] at len
      simp only [liveLoc, path, SVal.findLiveM, len]
      by_cases hi : i.val.toNat < vs.toList.length
      · have hb := hi
        rw [SVec.length_toList] at hb
        rw [if_pos hb, hg.data]
        simp only [reduceCtorEq, if_false]
        have e : physicalSlot P.hash (.data (.root (physicalSlot P.hash l).val) 0) =
            physicalSlot P.hash (.data l 0) := by
          apply Fin.ext
          have bound : Storage.Loc.word (2 ^ 256) P.hash l < 2 ^ 256 := (physicalSlot P.hash l).isLt
          simp only [physicalSlot, Storage.Loc.word, Nat.mod_eq_of_lt bound]
        rw [e, q.elem_loc hg P]
        simp only [Storage.Loc.add, Nat.zero_add]
        cases h : vs.toList[i.val.toNat]? with
        | none => exact (Nat.not_lt_of_ge (List.getElem?_eq_none_iff.mp h) hi).elim
        | some child => exact ih (array_live_read rep h).2 (fun x hx => covered x (List.mem_cons_of_mem _ hx))
      · rw [if_neg (by simpa only [SVec.length_toList] using hi),
          List.getElem?_eq_none (Nat.le_of_not_gt hi)]
        rfl
  | mapping k q ih =>
    cases source with
    | map entries d =>
      rw [liveLoc, hg.key P .storage _ _ trivial]
      have e : physicalSlot P.hash (.hash (toWord (keyWord k)).val (.root (physicalSlot P.hash l).val) 0) =
          physicalSlot P.hash (.hash (keyWord k) l 0) := by
        apply Fin.ext
        have bound : Storage.Loc.word (2 ^ 256) P.hash l < 2 ^ 256 := (physicalSlot P.hash l).isLt
        simp only [toWord_val (keyWord_lt k), physicalSlot, Storage.Loc.word, Nat.mod_eq_of_lt bound]
      rw [e]
      cases rep with
      | mapping _ _ _ _ _ _ values =>
        simp only [path, SVal.findLiveM]
        cases h : Semantics.lookupBy k entries.toList <;>
          exact ih (by simpa only [h, Option.getD_none, Option.getD_some] using values k) covered

theorem leaf_observed {T t p} (q : LeafPath T t p) (l : Storage.Loc) :
    q.locate l ∈ q.observations l := by
  induction q generalizing l with
  | leaf => simp [locate, observations]
  | fixed _ _ ih => exact ih _
  | dynamic _ _ ih => exact List.mem_cons_of_mem _ (ih _)
  | mapping _ _ ih => exact ih _

/-- A live lookup also succeeds under the intrinsic shadow-aware lookup. -/
theorem live_find {T t p} (q : LeafPath T t p) {source : SVal T}
    {old : SVal (.prim p)} (h : source.findLive q.path = some old) : source.find q.path = some old := by
  rw [SVal.findLive_eq_findLiveM] at h
  rw [SVal.find_eq_findM]
  exact Evm.findM_of_findLiveM source q.path h

/-- The run-time read uses only physical state and the statically typed path. -/
def liveRead {T t p} (q : LeafPath T t p) (G : Geometry) (P : Params) (l : Storage.Loc)
    (m : Phys) : Option Tree :=
  (q.liveLoc G P m ⟨.storage, (physicalSlot P.hash l).val, 0⟩).bind fun loc =>
    G.read P (.scalar 32) loc m

/-- The run-time write has no result if any path bounds check fails. -/
def liveWrite {T t p} (q : LeafPath T t p) (G : Geometry) (P : Params) (l : Storage.Loc)
    (m : Phys) (v : p.Denote) : Option Phys :=
  (q.liveLoc G P m ⟨.storage, (physicalSlot P.hash l).val, 0⟩).bind fun loc =>
    G.write P (.scalar 32) loc (.leaf (keyWord v)) m

/-- Checked execution reads exactly the intrinsic live primitive word, or
fails at the same bounds check. -/
theorem live_read_correct {T t p} (q : LeafPath T t p) {V : LayoutView} (hg : V.Geometric)
    (P : Params) {source : SVal T} {l : Storage.Loc} {w : Store} {m : Phys}
    {xs : List Storage.Loc} (rep : ValueRep source t l w) (transport : PhysicalTransport P xs w m)
    (covered : ∀ x ∈ q.observations l, x ∈ xs) :
    q.liveRead V.geometry P l m = (source.findLive q.path).map
      (fun x => Tree.leaf (PrimTy.word p (SVal.prim! x))) := by
  unfold liveRead
  rw [q.liveLoc_correct hg P rep transport covered]
  cases h : source.findLive q.path with
  | none => rfl
  | some v =>
    cases v with
    | prim v =>
      simp only [Option.map_some, Option.bind_some, SVal.prim!]
      rw [q.read_physical hg P rep transport (covered _ (q.leaf_observed l)) (q.live_find h), keyWord_pilot]

/-- A failing live path cannot write into an adjacent slot or a shadow slot. -/
theorem live_write_missing {T t p} (q : LeafPath T t p) {V : LayoutView} (hg : V.Geometric)
    (P : Params) {source : SVal T} {l : Storage.Loc} {w : Store} {m : Phys}
    {xs : List Storage.Loc} (rep : ValueRep source t l w) (transport : PhysicalTransport P xs w m)
    (covered : ∀ x ∈ q.observations l, x ∈ xs) (missing : source.findLive q.path = none)
    (v : p.Denote) : q.liveWrite V.geometry P l m v = none := by
  simp only [liveWrite, q.liveLoc_correct hg P rep transport covered, missing, Option.map_none, Option.bind_none]

/-- A successful live write establishes the updated intrinsic representation
and preserves every unrelated physical word. The finite run supplies the
separation of all observed locations with their complete hash ancestries. -/
theorem live_write_correct {T t p} (q : LeafPath T t p) {V : LayoutView} (hg : V.Geometric)
    (P : Params) {source : SVal T} {l : Storage.Loc} {w : Store} {m : Phys}
    {L R : Nat} {pres : List Storage.Pre} {xs : List Storage.Loc}
    (rep : ValueRep source t l w) (transport : PhysicalTransport P xs w m)
    (run : FiniteRun (2 ^ 256) L R P.hash pres xs)
    (covered : ∀ x ∈ q.observations l, x ∈ xs) {old : SVal (.prim p)}
    (found : source.findLive q.path = some old) (v : p.Denote) :
    ∃ target m', source.save q.path (.prim v) = some target ∧
      q.liveWrite V.geometry P l m v = some m' ∧
      ValueRep target t l (write w (q.locate l) (PrimTy.toWord v)) ∧
      PhysicalTransport P xs (write w (q.locate l) (PrimTy.toWord v)) m' ∧
      (∀ a, a ≠ q.slot P l → m'.storage a = m.storage a) ∧
      m'.transient = m.transient ∧ m'.memory = m.memory := by
  obtain ⟨target, saved, fresh⟩ := (q.access_symbolic rep (q.live_find found)).2.2 v
  refine ⟨target, m.withStorage (saveSlot m.storage (q.slot P l) (toWord (keyWord v))),
    saved, ?_, fresh, transport_save P run transport _ (covered _ (q.leaf_observed l)) v,
    fun a ne => find_saveSlot_other _ _ _ _ ne, rfl, rfl⟩
  simp only [liveWrite, q.liveLoc_correct hg P rep transport covered, found, Option.map_some, Option.bind_some]
  exact write32 hg P _ _ (keyWord_lt v) m

/-- The selected root and path agree with the canonical intrinsic reference address. -/
theorem reference_locate {C : Contract} {T t p} (q : LeafPath T t p) (r : Name)
    (hr : C.rootType r = some T) :
    q.locate (.root (Evm.offsetIn C.vars r)) = Semantics.IntrinsicStorage.reference (q.reference r hr) := by
  simpa only [Semantics.IntrinsicStorage.reference, reference] using
    q.locate_intrinsic (.root (Evm.offsetIn C.vars r))

/-- The intrinsic save leaves every diverging typed path unchanged. -/
theorem save_diverges {T t p U} (q : LeafPath T t p) {source target : SVal T}
    {sibling : Path T U} (apart : Path.Diverges q.path sibling) (v : p.Denote)
    (saved : source.save q.path (.prim v) = some target) : target.find sibling = source.find sibling :=
  source_frame saved apart

end LeafPath
end Solidity.WordLevel.Extension
