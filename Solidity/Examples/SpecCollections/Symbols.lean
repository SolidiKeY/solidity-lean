import Solidity.Calculus.SpecCollections.Symbols
import Solidity.Syntax.Contract
import Solidity.Theory.Typed.Mem

/-!
# The symbols of specification collections, at concrete values

What each symbol answers, and where it answers nothing; then two storage arrays and a
memory array read as sequences.
-/

namespace Solidity.Examples.SpecCollections.Symbols

open Solidity.SpecCollections

/-- A `uint` value. -/
def u (n : Nat) (h : PrimTy.uint.inRange n = true := by decide) : PrimTy.uint.Denote := ⟨n, h⟩

/-- The sequence `[1, 2, 1]`. -/
def s : (CSrt.seq .uint).Den := [u 1, u 2, u 1]
/-- Its set `{1, 2}`. -/
def S : (CSrt.set .uint).Den := COp1.eval (.setOf .seq) s
/-- Its multiset `{1, 1, 2}`. -/
def m : (CSrt.mset .uint).Den := COp1.eval (.msetOf .seq) s

/-! ## Constants, integers and equality -/

#guard (COp0.num (-3)).eval = (-3 : Int) && (COp0.bool true).eval = true && (COp0.bool false).eval = false
#guard COp2.add.eval (2 : Int) (3 : Int) = some (5 : Int)
-- integers are mathematical: a difference may be negative
#guard COp2.sub.eval (2 : Int) (3 : Int) = some (-1 : Int)
#guard COp2.lt.eval (2 : Int) (3 : Int) = some true && COp2.lt.eval (3 : Int) (3 : Int) = some false
#guard COp2.le.eval (3 : Int) (3 : Int) = some true && COp2.le.eval (4 : Int) (3 : Int) = some false
-- equality is extensional: a set and a multiset have no order, a sequence has
#guard COp2.eq.eval S (.ofList [u 2, u 1]) = some true
#guard COp2.eq.eval m (.ofList [u 2, u 1]) = some false
#guard COp2.eq.eval s [u 1, u 1, u 2] = some false && COp2.eq.eval s s = some true

/-! ## Sequences -/

#guard COp1.eval (.card .seq) s = (3 : Int) && COp1.toInt.eval (u 7) = (7 : Int)
#guard COp2.seqGet.eval s (1 : Int) = some (u 2)
-- an index out of range has no value
#guard COp2.seqGet.eval s (3 : Int) = none && COp2.seqGet.eval s (-1 : Int) = none
#guard COp3.seqSub.eval s (1 : Int) (3 : Int) = some [u 2, u 1]
#guard COp3.seqSub.eval s (2 : Int) (1 : Int) = none && COp3.seqSub.eval s (0 : Int) (4 : Int) = none
#guard COp3.seqUpd.eval s (0 : Int) (u 5) = some [u 5, u 2, u 1]
#guard COp3.seqUpd.eval s (3 : Int) (u 5) = none
#guard COp2.seqConcat.eval (COp1.seqSingleton.eval (u 4)) (COp0.eval .seqEmpty) = some [u 4]

/-! ## Sets and multisets -/

#guard COp1.eval (.card .set) S = (2 : Int) && COp1.eval (.card .mset) m = (3 : Int)
#guard COp2.eval (.mem .set) (u 2) S = some true && COp2.eval (.mem .seq) (u 3) s = some false
#guard COp2.union.eval S (.ofList [u 3]) = some (.ofList [u 3, u 2, u 1])
#guard COp2.intersect.eval S (.ofList [u 2, u 3]) = some (.ofList [u 2])
#guard COp2.setMinus.eval S (.ofList [u 2]) = some (.ofList [u 1])
#guard COp2.subset.eval (.ofList [u 2]) S = some true && COp2.subset.eval S (.ofList [u 2]) = some false
#guard COp2.count.eval m (u 1) = some (2 : Int)
#guard COp2.msetUnion.eval m m = some (.ofList (s ++ s))
#guard COp2.msetInter.eval m (.ofList [u 1]) = some (.ofList [u 1])
#guard COp2.msetMinus.eval m (.ofList [u 1]) = some (.ofList [u 1, u 2])
#guard COp3.msetUpd.eval m (u 1) (0 : Int) = some (.ofList [u 2])
-- a multiplicity is not negative
#guard COp3.msetUpd.eval m (u 1) (-1 : Int) = none

/-! ## Maps -/

/-- The map `{1 ↦ true}`. -/
def f : (CSrt.map .uint .bool).Den := FMap.update (COp0.eval .mapEmpty) (u 1) true

#guard COp3.eval (.mapUpdate (k := .uint) (v := .bool)) (COp0.eval .mapEmpty) (u 1) true = some f
#guard COp2.mapGet.eval f (u 1) = some true && COp2.mapGet.eval f (u 2) = none
#guard COp2.mapRemove.eval f (u 1) = some (COp0.eval .mapEmpty)
#guard COp2.mapOverride.eval f f = some f && COp1.eval (.setOf .map) f = .ofList [u 1]

/-! ## Filters and images -/

/-- Values below 2. -/
def small (x : PrimTy.uint.Denote) : Bool := decide (x.1 < 2)

#guard Dom.seq.filter small s = [u 1, u 1] && Dom.set.filter small S = .ofList [u 1]
#guard Dom.mset.filter small m = .ofList [u 1, u 1] && Dom.map.filter small f = f
#guard Img.seq.apply (q := .bool) small s = [true, false, true]
#guard Img.set.apply (q := .bool) small S = .ofList [false, true]
#guard Img.mset.apply (q := .bool) small m = .ofList [false, true, true]

/-- The elements of an image are the images of the elements. -/
example {a b : CSrt} {p q : PrimTy} (d : Img a p b q) (g : p.Denote → q.Denote) (x : a.Den)
    {v : p.Denote} (h : ((Img.dom d).elems x).Mem v) : ((Img.cod d).elems (d.apply g x)).Mem (g v) := by
  cases d with
  | set => exact FSet.mem_image.2 ⟨v, h, rfl⟩
  | seq => exact List.mem_map_of_mem h
  | mset => exact MSet.mem_map.2 ⟨v, h, rfl⟩

/-! ## Array views -/

/-- A dynamic and a fixed array. -/
def Arrays : Contract := contract!{ uint[] xs; uint[2] ys; }

#guard storSeqV .dyn (State.init Arrays).storage (.ofRoot "xs" rfl) = some ([] : List PrimTy.uint.Denote)
#guard storSeqV .fixed (State.init Arrays).storage (.ofRoot "ys" rfl) = some [u 0, u 0]

/-- A memory array read at its own identity. -/
example {R : RefTy} {p : PrimTy} (a : ArrTy R (.prim p)) {H : HTy} (hp : Heap H) (r : HRef H R) :
    memSeqV a hp r.id = some (MObj.elems a (hp.get r)) := by
  rw [memSeqV, HRef.ofId?_self]; rfl

/-! ## Logical variables -/

#guard CEnv.get (Δ := [.int, .val .bool]) (.there .here) ((3 : Int), true, ()) = true
#guard CEnv.get (Δ := [.int, .val .bool]) .here ((3 : Int), true, ()) = (3 : Int)

end Solidity.Examples.SpecCollections.Symbols
