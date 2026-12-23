import Solidity.Signature
import Solidity.Semantics.State
import Solidity.Calculus.SpecCollections.Values

/-!
# Specification collections: sorts and symbols

The sorts of specification terms over finite sets, sequences, multisets and maps of
Solidity's primitive values, the symbols between them with what they answer, and the
elements of a storage or memory array as a sequence.  A symbol answers `none` where it
is not defined: an index or a slice out of range, a negative multiplicity, a key
without a value.
-/

namespace Solidity.SpecCollections

variable {C : Contract}

/-! ## Sorts -/

/-- The sorts of specification terms. -/
inductive CSrt where
  /-- A Solidity value. -/
  | val (p : PrimTy)
  /-- A mathematical integer: an index, a cardinality, a multiplicity. -/
  | int
  | set (p : PrimTy)
  | seq (p : PrimTy)
  | mset (p : PrimTy)
  | map (k v : PrimTy)
  deriving DecidableEq, Repr

/-- What a sort denotes. -/
@[reducible] def CSrt.Den : CSrt → Type
  | .val p => p.Denote
  | .int => Int
  | .set p => FSet p.Denote
  | .seq p => List p.Denote
  | .mset p => MSet p.Denote
  | .map k v => FMap k.Denote v.Denote

instance CSrt.decEqDen : (s : CSrt) → DecidableEq s.Den
  | .val p => inferInstanceAs (DecidableEq p.Denote)
  | .int => inferInstanceAs (DecidableEq Int)
  | .set p => inferInstanceAs (DecidableEq (FSet p.Denote))
  | .seq p => inferInstanceAs (DecidableEq (List p.Denote))
  | .mset p => inferInstanceAs (DecidableEq (MSet p.Denote))
  | .map k v => inferInstanceAs (DecidableEq (FMap k.Denote v.Denote))

/-- A collection a comprehension or a quantifier ranges over, with its elements'
type; a map's elements are its keys. -/
inductive Dom : CSrt → PrimTy → Type where
  | set {p : PrimTy} : Dom (.set p) p
  | seq {p : PrimTy} : Dom (.seq p) p
  | mset {p : PrimTy} : Dom (.mset p) p
  | map {k v : PrimTy} : Dom (.map k v) k

/-- The elements, as often as they occur. -/
def Dom.elems : {s : CSrt} → {p : PrimTy} → Dom s p → s.Den → MSet p.Denote
  | _, _, .set, s => FSet.val s
  | _, _, .seq, l => .ofList l
  | _, _, .mset, m => m
  | _, _, .map, m => m.dom.val

/-- The elements `f` holds of kept: a sequence's in order, a map's with their values. -/
def Dom.filter : {s : CSrt} → {p : PrimTy} → Dom s p → (p.Denote → Bool) → s.Den → s.Den
  | _, _, .set, f, s => FSet.filter f s
  | _, _, .seq, f, l => List.filter f l
  | _, _, .mset, f, m => MSet.filter f m
  | _, _, .map, f, m => FMap.filter f m

/-- A collection with an image under a function on its elements. -/
inductive Img : CSrt → PrimTy → CSrt → PrimTy → Type where
  | set {p q : PrimTy} : Img (.set p) p (.set q) q
  | seq {p q : PrimTy} : Img (.seq p) p (.seq q) q
  | mset {p q : PrimTy} : Img (.mset p) p (.mset q) q

/-- The collection an image is taken of, as a domain. -/
def Img.dom : {s t : CSrt} → {p q : PrimTy} → Img s p t q → Dom s p
  | _, _, _, _, .set => .set
  | _, _, _, _, .seq => .seq
  | _, _, _, _, .mset => .mset

/-- An image, as a domain. -/
def Img.cod : {s t : CSrt} → {p q : PrimTy} → Img s p t q → Dom t q
  | _, _, _, _, .set => .set
  | _, _, _, _, .seq => .seq
  | _, _, _, _, .mset => .mset

/-- The image of a collection under a function on its elements. -/
def Img.apply : {s t : CSrt} → {p q : PrimTy} → Img s p t q → (p.Denote → q.Denote) → s.Den → t.Den
  | _, _, _, _, .set, f, s => FSet.image f s
  | _, _, _, _, .seq, f, l => List.map f l
  | _, _, _, _, .mset, f, m => MSet.map f m

/-! ## Symbols -/

/-- Constants. -/
inductive COp0 : CSrt → Type where
  | num (n : Int) : COp0 .int
  | bool (b : Bool) : COp0 (.val .bool)
  | seqEmpty {p : PrimTy} : COp0 (.seq p)
  | mapEmpty {k v : PrimTy} : COp0 (.map k v)

/-- Unary symbols. -/
inductive COp1 : CSrt → CSrt → Type where
  /-- A value read as an integer. -/
  | toInt {p : PrimTy} : COp1 (.val p) .int
  | seqSingleton {p : PrimTy} : COp1 (.val p) (.seq p)
  /-- The set of the elements; of a map, its domain. -/
  | setOf {s : CSrt} {p : PrimTy} (d : Dom s p) : COp1 s (.set p)
  /-- The multiset of the elements. -/
  | msetOf {s : CSrt} {p : PrimTy} (d : Dom s p) : COp1 s (.mset p)
  /-- The length of a sequence, the cardinality of the others. -/
  | card {s : CSrt} {p : PrimTy} (d : Dom s p) : COp1 s .int

/-- Binary symbols. -/
inductive COp2 : CSrt → CSrt → CSrt → Type where
  | eq {s : CSrt} : COp2 s s (.val .bool)
  | lt : COp2 .int .int (.val .bool)
  | le : COp2 .int .int (.val .bool)
  | add : COp2 .int .int .int
  | sub : COp2 .int .int .int
  | mem {s : CSrt} {p : PrimTy} (d : Dom s p) : COp2 (.val p) s (.val .bool)
  | seqConcat {p : PrimTy} : COp2 (.seq p) (.seq p) (.seq p)
  | seqGet {p : PrimTy} : COp2 (.seq p) .int (.val p)
  | union {p : PrimTy} : COp2 (.set p) (.set p) (.set p)
  | intersect {p : PrimTy} : COp2 (.set p) (.set p) (.set p)
  | setMinus {p : PrimTy} : COp2 (.set p) (.set p) (.set p)
  | subset {p : PrimTy} : COp2 (.set p) (.set p) (.val .bool)
  | count {p : PrimTy} : COp2 (.mset p) (.val p) .int
  | msetUnion {p : PrimTy} : COp2 (.mset p) (.mset p) (.mset p)
  | msetInter {p : PrimTy} : COp2 (.mset p) (.mset p) (.mset p)
  | msetMinus {p : PrimTy} : COp2 (.mset p) (.mset p) (.mset p)
  | mapGet {k v : PrimTy} : COp2 (.map k v) (.val k) (.val v)
  | mapRemove {k v : PrimTy} : COp2 (.map k v) (.val k) (.map k v)
  | mapOverride {k v : PrimTy} : COp2 (.map k v) (.map k v) (.map k v)

/-- Ternary symbols. -/
inductive COp3 : CSrt → CSrt → CSrt → CSrt → Type where
  /-- `s[from .. to]`. -/
  | seqSub {p : PrimTy} : COp3 (.seq p) .int .int (.seq p)
  | seqUpd {p : PrimTy} : COp3 (.seq p) .int (.val p) (.seq p)
  | msetUpd {p : PrimTy} : COp3 (.mset p) (.val p) .int (.mset p)
  | mapUpdate {k v : PrimTy} : COp3 (.map k v) (.val k) (.val v) (.map k v)

/-- A constant's value. -/
def COp0.eval : {s : CSrt} → COp0 s → s.Den
  | _, .num n => n
  | _, .bool b => (b : Bool)
  | _, .seqEmpty => []
  | _, .mapEmpty => .empty

/-- A unary symbol's value: always defined. -/
def COp1.eval : {a s : CSrt} → COp1 a s → a.Den → s.Den
  | _, _, .toInt, x => PrimTy.key x
  | _, _, .seqSingleton, x => [x]
  | _, _, .setOf d, x => .ofMSet (d.elems x)
  | _, _, .msetOf d, x => d.elems x
  | _, _, .card d, x => ((d.elems x).card : Int)

/-- A sequence at an integer index: undefined out of range. -/
def getI {α : Type} (l : List α) (i : Int) : Option α := if 0 ≤ i then l[i.toNat]? else none

/-- A binary symbol's value; only a lookup may be undefined. -/
def COp2.eval : {a b s : CSrt} → COp2 a b s → a.Den → b.Den → Option s.Den
  | _, _, _, .eq, x, y => some (decide (x = y) : Bool)
  | _, _, _, .lt, x, y => some (decide (x < y) : Bool)
  | _, _, _, .le, x, y => some (decide (x ≤ y) : Bool)
  | _, _, _, .add, x, y => some (x + y : Int)
  | _, _, _, .sub, x, y => some (x - y : Int)
  | _, _, _, .mem d, x, y => some (decide ((d.elems y).Mem x) : Bool)
  | _, _, _, .seqConcat, x, y => some (List.append x y)
  | _, _, _, .seqGet, x, i => getI x i
  | _, _, _, .union, x, y => some (FSet.union x y)
  | _, _, _, .intersect, x, y => some (FSet.inter x y)
  | _, _, _, .setMinus, x, y => some (FSet.diff x y)
  | _, _, _, .subset, x, y => some (FSet.val x |>.all fun a => decide (FSet.Mem a y))
  | _, _, _, .count, x, y => some ((MSet.count y x : Nat) : Int)
  | _, _, _, .msetUnion, x, y => some (MSet.add x y)
  | _, _, _, .msetInter, x, y => some (MSet.inter x y)
  | _, _, _, .msetMinus, x, y => some (MSet.diff x y)
  | _, _, _, .mapGet, x, y => FMap.get? x y
  | _, _, _, .mapRemove, x, y => some (FMap.remove x y)
  | _, _, _, .mapOverride, x, y => some (FMap.override x y)

/-- A ternary symbol's value: a slice and an update in range, a multiplicity not negative. -/
def COp3.eval : {a b c s : CSrt} → COp3 a b c s → a.Den → b.Den → c.Den → Option s.Den
  | _, _, _, _, .seqSub, l, i, j =>
    if 0 ≤ i ∧ i ≤ j ∧ j ≤ (List.length l : Int) then
      some ((List.take (Int.toNat j) l).drop (Int.toNat i)) else none
  | _, _, _, _, .seqUpd, l, i, x =>
    if 0 ≤ i ∧ i < (List.length l : Int) then some (List.set l (Int.toNat i) x) else none
  | _, _, _, _, .msetUpd, m, x, n => if 0 ≤ n then some (MSet.update m x (Int.toNat n)) else none
  | _, _, _, _, .mapUpdate, m, k, v => some (FMap.update m k v)

/-! ## Array views -/

/-- An array value's live elements. -/
def arrElems {R : RefTy} {E : Ty} (a : ArrTy R E) : SVal (.ref R) → List (SVal E) :=
  @ArrTy.casesOn (fun R E _ => SVal (.ref R) → List (SVal E)) R E a
    (fun {_} v => (SVal.view v).elems.toList) (fun {_} {_} v => SVec.toList (SVal.view v))

/-- The array at `r` in the storage `st`, as a sequence: its live elements. -/
def storSeqV {R : RefTy} {p : PrimTy} (a : ArrTy R (.prim p)) (st : Storage C)
    (r : SRef C (.ref R)) : Option (List p.Denote) :=
  (st.find r).map fun v => (arrElems a v).map fun (x : SVal (.prim p)) => (SVal.view x : p.Denote)

/-- The memory array `id`, as a sequence. -/
def memSeqV {R : RefTy} {p : PrimTy} (a : ArrTy R (.prim p)) {H : HTy} (hp : Heap H) (id : Nat) :
    Option (List p.Denote) :=
  (HRef.ofId? H R id).map fun r => MObj.elems a (hp.get r)

/-! ## Logical variables -/

/-- A position in a context of logical variables. -/
inductive CIdx : List CSrt → CSrt → Type where
  | here {Δ : List CSrt} {s : CSrt} : CIdx (s :: Δ) s
  | there {Δ : List CSrt} {s t : CSrt} (i : CIdx Δ s) : CIdx (t :: Δ) s

/-- The values of the logical variables. -/
def CEnv : List CSrt → Type
  | [] => Unit
  | s :: Δ => s.Den × CEnv Δ

/-- The value at a position. -/
def CEnv.get : {Δ : List CSrt} → {s : CSrt} → CIdx Δ s → CEnv Δ → s.Den
  | _, _, .here, ρ => ρ.1
  | _, _, .there i, ρ => CEnv.get i ρ.2

end Solidity.SpecCollections
