import Solidity.Tools.DifferentialObservationV2.ReadCorrespondence.FixedStructs

/-! Controls for the R7(a) roots of fixed arrays of structs
(`Tools/DifferentialObservationV2/ReadCorrespondence/FixedStructs.lean`). -/

namespace Solidity.Examples.DifferentialObservationV2.FixedStructs

open Solidity.Tools.DifferentialObservationV2.ReadCorrespondence

private def u (n : Int) (h : PrimTy.uint.inRange n = true := by decide) : PrimTy.uint.Denote := ⟨n, h⟩

private def describe : Root → Scalar × Nat × Nat
  | .value s _ slot start => (s, slot, start)
  | .mapping s _ slot => (s, slot, 32)

-- `uint z; Sub[2] ps;` with `struct Sub { uint x; uint y; }`: `Sub` takes two slots, so
-- `ps[0]` is at slots 1-2 and `ps[1]` at slots 3-4.
private def psC : Contract :=
  { vars := [("z", .prim .uint), ("ps", .ref (.fixed (.ref (.struct "Sub")) 2))] }

private def psSt : Storage psC :=
  .cons (.prim (u 1)) (.cons (.fixed (.cons (.struct (.cons (.prim (u 2)) (.cons (.prim (u 3)) .nil)))
    (.cons (.struct (.cons (.prim (u 4)) (.cons (.prim (u 5)) .nil))) .nil))) .nil)

#guard structSlots "Sub" == some 2

#guard (contractFixedStructRoots psC psSt).map describe ==
  [(.uint 32, 1, 0), (.uint 32, 2, 0), (.uint 32, 3, 0), (.uint 32, 4, 0)]

#guard (obligations (fun _ => 0) (contractFixedStructRoots psC psSt)).map (·.2.getLast?) ==
  [some 2, some 3, some 4, some 5]

-- `contractRoots` leaves the fixed array of structs out; only `z` is there.
#guard (contractRoots psC psSt).map describe == [(.uint 32, 0, 0)]

example : ∀ r ∈ contractFixedStructRoots psC psSt, r.Fits := contractFixedStructRoots_fits _ _

/-- Each root of `ps`'s elements is, unshifted, a member root of the struct that
`SVal.find` reads at `.atF j`, shifted to `ps`'s slot plus `2·j`. -/
example (ms : List Solidity.Tools.DifferentialObservationV2.Layout.Entry) (r : Root)
    (xs : SVec (.ref (.struct "Sub")) 2)
    (h : r ∈ structElemRoots ms 2 1 0 xs.toList) :
    ∃ (j : Nat) (hj : PrimTy.uint.inRange (j : Int) = true) (fs : SFields (Semantics.structDef "Sub"))
      (r' : Root), (SVal.fixed xs).find (.atF ⟨(j : Int), hj⟩ .nil) = some (.struct fs) ∧
      r' ∈ rootsOfFields (Semantics.structWidths "Sub") ms fs ∧ r = r'.shift (1 + j * 2) :=
  structElemRoots_mem ms 2 1 xs (by decide) r h

private theorem psC_bounded (f : Name) (T : Ty) (hf : Semantics.lookupBy f psC.vars = some T) :
    FixedBounded T := by
  intro E n q
  simp only [psC, Semantics.lookupBy] at hf
  repeat' split at hf
  all_goals first
    | (cases hf; cases q; done)
    | (cases hf; cases q with
        | nil => decide
        | atF _ q => cases q with
          | field hm q =>
            rw [show Semantics.structDef "Sub" = [("x", Ty.uint), ("y", Ty.uint)] from rfl] at hm
            simp only [Semantics.lookupBy] at hm
            repeat' split at hm
            all_goals first | (cases hm; cases q; done) | simp at hm)
    | simp at hf

-- `psC`'s fixed array fits, so every root of `ps`'s elements carries the value of a read in
-- some root variable (values only).
example (r : Root) (h : r ∈ contractFixedStructRoots psC psSt) :
    ∃ (f : Name) (T : Ty) (hf : Semantics.lookupBy f psC.vars = some T),
      ReadIn (SFields.get psSt hf) r :=
  contractFixedStructRoots_read psC psSt psC_bounded r h

end Solidity.Examples.DifferentialObservationV2.FixedStructs
