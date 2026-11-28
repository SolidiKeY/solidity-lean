import Solidity.Syntax.Elab.Values

/-!
# Checks: `abiTyExpr?`'s defining equations (et2v-abityexpr-total)

`abiTyExpr?` (`Syntax/Elab/Values.lean`) is a plain `def` by a measure, so it
does not unfold by `rfl`: every theorem here is derived from its five named
equations (`abiTyExpr?_name`, `abiTyExpr?_index`, `abiTyExpr?_array`,
`abiTyExpr?_call`, `abiTyExpr?_other`) with no `native_decide`.  The laws are
parametric (any name, any nest, any enum metadata); the `#guard`s pin the
compiled function on the same shapes and on malformed and non-ASCII input.
-/

namespace Solidity.Examples.ElabTotal.AbiTyExpr

open Solidity

/-! ### Names (`abiTyExpr?_name`) -/

/-- A name without the array suffix is the named type. -/
theorem name_plain (t : String) (h : t.endsWith "[]" = false) :
    abiTyExpr? (.name t) = some (.named t) := by
  rw [abiTyExpr?_name, if_neg (by simp [h])]

/-- A name with the suffix is an array of what the rest of the name spells. -/
theorem name_suffix (t : String) (h : t.endsWith "[]" = true) :
    abiTyExpr? (.name t) = (abiTyExpr? (.name (t.dropRight 2))).map .array := by
  rw [abiTyExpr?_name, if_pos h]

/-- One suffix over a plain name: both steps of the recursion, by equation. -/
theorem name_array_plain (t : String) (h : t.endsWith "[]" = true)
    (h' : (t.dropRight 2).endsWith "[]" = false) :
    abiTyExpr? (.name t) = some (.array (.named (t.dropRight 2))) := by
  rw [name_suffix t h, name_plain _ h']; rfl

/-! ### Fixed and dynamic nests (`abiTyExpr?_index`, `abiTyExpr?_array`) -/

/-- `t[n₁]…[nₖ]`, innermost size first. -/
def fixedNest (t : RawExpr) : List Nat → RawExpr
  | [] => t
  | n :: ns => fixedNest (.index t (.num n)) ns

/-- The type `T[n₁]…[nₖ]`. -/
def fixedTy (T : RawTy) : List Nat → RawTy
  | [] => T
  | n :: ns => fixedTy (.fixed T n) ns

/-- A fixed nest of any depth reads as the nest of fixed types, in order. -/
theorem fixedNest_eq (t : RawExpr) (ns : List Nat) :
    abiTyExpr? (fixedNest t ns) = (abiTyExpr? t).map (fixedTy · ns) := by
  induction ns generalizing t with
  | nil => simp [fixedNest, fixedTy]
  | cons n ns ih =>
    rw [fixedNest, ih, abiTyExpr?_index]
    cases abiTyExpr? t <;> rfl

/-- `k` imported array markers around `t`. -/
def arrayNest (t : RawExpr) : Nat → RawExpr
  | 0 => t
  | k + 1 => .call "#abiArrayType" [arrayNest t k]

/-- `T` under `k` dynamic arrays. -/
def arrayTy (T : RawTy) : Nat → RawTy
  | 0 => T
  | k + 1 => .array (arrayTy T k)

/-- Any number of array markers reads as that many dynamic arrays. -/
theorem arrayNest_eq (t : RawExpr) (k : Nat) :
    abiTyExpr? (arrayNest t k) = (abiTyExpr? t).map (arrayTy · k) := by
  induction k with
  | zero => simp [arrayNest, arrayTy]
  | succ k ih =>
    rw [arrayNest, abiTyExpr?_array, ih]
    cases abiTyExpr? t <;> rfl

/-- A refused component refuses every nest around it. -/
theorem nest_none (t : RawExpr) (ns : List Nat) (k : Nat) (h : abiTyExpr? t = none) :
    abiTyExpr? (arrayNest (fixedNest t ns) k) = none := by
  rw [arrayNest_eq, fixedNest_eq, h]; rfl

/-- A fixed array of a plain name, through three of the equations. -/
theorem fixed_of_name (t : String) (n : Nat) (h : t.endsWith "[]" = false) :
    abiTyExpr? (.call "#abiArrayType" [.index (.name t) (.num n)]) =
      some (.array (.fixed (.named t) n)) := by
  rw [abiTyExpr?_array, abiTyExpr?_index, name_plain t h]; rfl

/-! ### Other calls (`abiTyExpr?_call`) -/

/-- A call that is not the array marker on one argument. -/
theorem not_marker {f : String} (args : List RawExpr) (h : f ≠ "#abiArrayType") :
    ∀ t : RawExpr, f ≠ "#abiArrayType" ∨ args ≠ [t] := fun _ => .inl h

/-- `solcEnumBelow(t, k, n)` with a byte-literal position reads as `t`. -/
theorem enum_one (t k : RawExpr) (n : Nat) (bs : List Nat) (hk : k.bytesLit? = some bs) :
    abiTyExpr? (.call "solcEnumBelow" [t, k, .num n]) = abiTyExpr? t := by
  rw [abiTyExpr?_call _ _ (not_marker _ (by decide))]
  simp [abiEnumBelow?, abiEnumBelow?.pairs, abiEnumBelowName, guard, hk]

/-- Metadata that is not position/count pairs refuses the component. -/
theorem enum_odd (t : RawExpr) (n : Nat) :
    abiTyExpr? (.call "solcEnumBelow" [t, .num n]) = none := by
  rw [abiTyExpr?_call _ _ (not_marker _ (by decide))]
  simp [abiEnumBelow?, abiEnumBelow?.pairs, abiEnumBelowName, guard]

/-- A call under any other name is no type, whatever its arguments. -/
theorem call_other (f : String) (args : List RawExpr) (hm : f ≠ "#abiArrayType")
    (he : f ≠ "solcEnumBelow") : abiTyExpr? (.call f args) = none := by
  rw [abiTyExpr?_call _ _ (not_marker _ hm)]
  cases args <;> simp [abiEnumBelow?, abiEnumBelowName, guard, failure, Alternative.failure, he]

/-- The array marker takes exactly one argument. -/
theorem marker_arity (a b : RawExpr) (rest : List RawExpr) :
    abiTyExpr? (.call "#abiArrayType" []) = none ∧
    abiTyExpr? (.call "#abiArrayType" (a :: b :: rest)) = none := by
  constructor
  · rw [abiTyExpr?_call _ _ (fun _ => .inr (by simp))]; simp [abiEnumBelow?]
  · rw [abiTyExpr?_call _ _ (fun _ => .inr (by simp))]
    simp [abiEnumBelow?, abiEnumBelowName, guard, failure, Alternative.failure]

/-- An enum wrapper inside a nest: the wrapper is transparent. -/
theorem enum_in_nest (t : RawExpr) (ns : List Nat) (k : Nat) :
    abiTyExpr? (arrayNest (fixedNest (.call "solcEnumBelow" [t]) ns) k) =
      abiTyExpr? (arrayNest (fixedNest t ns) k) := by
  have h : abiTyExpr? (.call "solcEnumBelow" [t]) = abiTyExpr? t := by
    rw [abiTyExpr?_call _ _ (not_marker _ (by decide))]
    simp [abiEnumBelow?, abiEnumBelow?.pairs, abiEnumBelowName, guard]
  rw [arrayNest_eq, fixedNest_eq, h, arrayNest_eq, fixedNest_eq]

/-! ### Everything else (`abiTyExpr?_other`) -/

/-- An array size that is not a literal is refused. -/
theorem index_name (t : RawExpr) (x : String) : abiTyExpr? (.index t (.name x)) = none := by
  apply abiTyExpr?_other <;> simp

/-- Literals, tuples and members spell no ABI type. -/
theorem refused (n : Nat) (b : Bool) (es : List RawExpr) (e : RawExpr) (f : String) :
    abiTyExpr? (.num n) = none ∧ abiTyExpr? (.bool b) = none ∧
    abiTyExpr? (.tuple es) = none ∧ abiTyExpr? (.field e f) = none := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply abiTyExpr?_other <;> simp

/-! ### The compiled function -/

private def shown (T : Option RawTy) : String := reprStr T

#guard shown (abiTyExpr? (.name "uint")) == shown (some (.named "uint"))
#guard shown (abiTyExpr? (.name "uint[]")) == shown (some (.array (.named "uint")))
#guard shown (abiTyExpr? (.name "uint[][][]")) ==
  shown (some (.array (.array (.array (.named "uint")))))
#guard shown (abiTyExpr? (.name "")) == shown (some (.named ""))
#guard shown (abiTyExpr? (.name "[]")) == shown (some (.array (.named "")))
#guard shown (abiTyExpr? (.name "[")) == shown (some (.named "["))
#guard shown (abiTyExpr? (.name "]")) == shown (some (.named "]"))
#guard shown (abiTyExpr? (.name "λ[]")) == shown (some (.array (.named "λ")))
#guard shown (abiTyExpr? (.name "T[] ")) == shown (some (.named "T[] "))
#guard shown (abiTyExpr? (fixedNest (.name "S[]") [2, 3])) ==
  shown (some (.fixed (.fixed (.array (.named "S")) 2) 3))
#guard shown (abiTyExpr? (arrayNest (.index (.name "S") (.num 0)) 2)) ==
  shown (some (.array (.array (.fixed (.named "S") 0))))
#guard shown (abiTyExpr? (.call "solcEnumBelow" [.name "uint8[]", .call "#bytes" [], .num 3])) ==
  shown (some (.array (.named "uint8")))
#guard shown (abiTyExpr? (.call "solcEnumBelow"
    [.call "solcEnumBelow" [.name "uint8"], .call "#bytes" [.num 91, .num 93], .num 2])) ==
  shown (some (.named "uint8"))
#guard (abiTyExpr? (.call "solcEnumBelow" [])).isNone
#guard (abiTyExpr? (.call "solcEnumBelow" [.name "uint8", .name "k", .num 3])).isNone
#guard (abiTyExpr? (.call "solcEnumBelow" [.num 1])).isNone
#guard (abiTyExpr? (.call "#abiArrayType" [.name "uint", .name "uint"])).isNone
#guard (abiTyExpr? (.call "#abiArrayType" [.num 1])).isNone
#guard (abiTyExpr? (.call "f" [.name "uint"])).isNone
#guard (abiTyExpr? (.index (.name "uint") (.name "n"))).isNone
#guard (abiTyExpr? (.index (.num 1) (.num 2))).isNone

end Solidity.Examples.ElabTotal.AbiTyExpr
