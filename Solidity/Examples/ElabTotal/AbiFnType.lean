import Solidity.Syntax.Elab.Values
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings

/-!
# Checks: `abiFnType`'s defining equation (et2v-abifntype-total)

`abiFnType` (`Syntax/Elab/Values.lean`) is a plain `def` by the spelling's
character length, so it does not unfold by `rfl`: every theorem here is
derived from its named equation `abiFnType_eq` with no `native_decide`.  The
function and tuple arms are `abiFnType_function` and `abiFnType_tuple` of
`Examples/ElabTotal/Values.lean`; here are the two remaining arms (`array`,
`leaf`), the equation on character lists (`tuple_mk`, `function_mk`, by the
parser laws of Correctness/Lowering/Total/FunctionTypeParserLaws.lean (deleted; no longer checked)), the
round trip on `fnTyStr` spellings and kernel-checked concrete spellings.  The
`#guard`s pin the compiled function on the same shapes and on malformed and
non-ASCII input.
-/

namespace Solidity.Examples.ElabTotal.AbiFnType

open Solidity
open Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws

/-! ### Array suffixes and leaves (the `splitOn` arms) -/

/-- An array spelling normalizes its base and keeps every suffix as written. -/
theorem array (T base r : String) (rest : List String) (hn : fnParts? T = none)
    (ht : (T.startsWith "(" && T.endsWith ")") = false)
    (hs : T.splitOn "[" = base :: r :: rest) :
    abiFnType T = abiFnType base ++ "[" ++ "[".intercalate (r :: rest) := by
  rw [abiFnType_eq, hn]
  simp only [ht, hs, Bool.false_eq_true, if_false]

/-- A spelling `splitOn "["` leaves whole is a leaf: only the two integer
aliases change. -/
theorem leaf (T : String) (hn : fnParts? T = none)
    (ht : (T.startsWith "(" && T.endsWith ")") = false) (hs : (T.splitOn "[").length = 1) :
    abiFnType T = if T == "uint" then "uint256" else if T == "int" then "int256" else T := by
  rw [abiFnType_eq, hn]
  simp only [ht, Bool.false_eq_true, if_false]
  generalize T.splitOn "[" = l at hs ⊢
  match l, hs with
  | [_], _ => rfl

/-- A leaf that is neither alias is a fixed point. -/
theorem leaf_fixed (T : String) (hn : fnParts? T = none)
    (ht : (T.startsWith "(" && T.endsWith ")") = false) (hs : (T.splitOn "[").length = 1)
    (hu : T ≠ "uint") (hi : T ≠ "int") : abiFnType T = T := by
  rw [leaf T hn ht hs]
  simp [hu, hi]

/-! ### The equation on character lists -/

/-- The tuple arm with every `String` test and cut as a list one. -/
theorem tuple_mk (l : List Char) (hn : partsL l = none)
    (ht : l.take 1 = ['('] ∧ l.drop (l.length - 1) = [')']) :
    abiFnType ⟨l⟩ = "(" ++ ",".intercalate
      ((splitL ((l.drop 1).take ((l.drop 1).length - 1))).map abiFnType) ++ ")" := by
  have h1 : "(".length = 1 := rfl
  have h2 : ")".length = 1 := rfl
  rw [abiFnType_eq, fnParts?_mk, hn]
  simp only [startsWith_lit, endsWith_lit, h1, h2, Str.drop_mk, Str.dropRight_mk,
    splitTopCommas_mk]
  simp [ht]

/-- The function arm on character lists. -/
theorem function_mk (l : List Char) (ps rs : List String) (ext : Bool)
    (h : partsL l = some (ps, rs, ext)) :
    abiFnType ⟨l⟩ = fnTyStr (ps.map abiFnType) (rs.map abiFnType) ext := by
  rw [abiFnType_eq, fnParts?_mk, h]

/-! ### The round trip on `fnTyStr` spellings -/

/-- A function type of `Well` parameters and `SplitOk` returns (decidable on a
spelling; every `Covered` component is both) normalizes componentwise, in
order, keeping the visibility flag. -/
theorem function_spelled {ps rs : List String} (ext : Bool)
    (hp : ∀ p ∈ ps, Well p) (hr : ∀ r ∈ rs, SplitOk r) :
    abiFnType (fnTyStr ps rs ext) = fnTyStr (ps.map abiFnType) (rs.map abiFnType) ext := by
  rw [abiFnType_eq, fnParts?_fnTyStr ext hp hr]

/-- A function type whose components are fixed points is one. -/
theorem function_fixed {ps rs : List String} (ext : Bool)
    (hp : ∀ p ∈ ps, Well p) (hr : ∀ r ∈ rs, SplitOk r)
    (fp : ∀ p ∈ ps, abiFnType p = p) (fr : ∀ r ∈ rs, abiFnType r = r) :
    abiFnType (fnTyStr ps rs ext) = fnTyStr ps rs ext := by
  rw [function_spelled ext hp hr, List.map_congr_left fp, List.map_congr_left fr,
    List.map_id', List.map_id']

/-- No parameters and no returns: the spelling is unchanged, at either flag. -/
theorem function_empty (ext : Bool) : abiFnType (fnTyStr [] [] ext) = fnTyStr [] [] ext :=
  function_fixed ext (by simp) (by simp) (by simp) (by simp)

/-! ### Concrete spellings, in the kernel -/

/-- `fnParts?` refuses a spelling: decided on its characters. -/
theorem parts_none (s : String) (h : partsL s.data = none) : fnParts? s = none :=
  (fnParts?_mk s.data).trans h

/-- The tuple test fails: decided on the characters. -/
theorem not_tuple (s : String) (h : s.data.take 1 ≠ ['(']) :
    (s.startsWith "(" && s.endsWith ")") = false := by
  rw [show s.startsWith "(" = decide (s.data.take 1 = ['(']) from startsWith_lit s.data "("]
  simp [h]

/-- `splitOn` on a literal, one `splitOnAux` equation per character. -/
local macro "split_lit" : tactic => `(tactic|
  (simp only [String.splitOn]
   repeat (rw [String.splitOnAux]; simp +decide [String.get, String.utf8GetAux, String.next])))

/-- The two aliases, and a width that is already written. -/
theorem aliases : abiFnType "uint" = "uint256" ∧ abiFnType "int" = "int256" ∧
    abiFnType "uint8" = "uint8" := by
  refine ⟨?_, ?_, ?_⟩
  · rw [leaf _ (parts_none _ (by decide)) (not_tuple _ (by decide)) (by split_lit)]; decide
  · rw [leaf _ (parts_none _ (by decide)) (not_tuple _ (by decide)) (by split_lit)]; decide
  · rw [leaf _ (parts_none _ (by decide)) (not_tuple _ (by decide)) (by split_lit)]; decide

/-- Suffixes are kept as written, a nested array's too; only the base changes. -/
theorem arrays : abiFnType "uint[2][]" = "uint256[2][]" := by
  rw [array _ "uint" "2]" ["]"] (parts_none _ (by decide)) (not_tuple _ (by decide))
    (by split_lit), aliases.1]
  decide

/-- The empty tuple. -/
theorem unit : abiFnType "()" = "()" := by
  rw [show "()" = String.mk ['(', ')'] from rfl, tuple_mk _ (by decide) (by decide)]
  decide

/-- A tuple normalizes its components in order. -/
theorem tuple : abiFnType "(uint,int,uint[2][])" = "(uint256,int256,uint256[2][])" := by
  rw [show "(uint,int,uint[2][])" = String.mk "(uint,int,uint[2][])".data from rfl,
    tuple_mk _ (by decide) (by decide),
    show splitL _ = ["uint", "int", "uint[2][]"] from by decide]
  simp only [List.map, aliases, arrays]
  decide

/-- An external function type: parameters and returns both normalize. -/
theorem function : abiFnType "function(uint,uint8)externalreturns(int)" =
    "function(uint256,uint8)externalreturns(int256)" := by
  rw [show "function(uint,uint8)externalreturns(int)" =
      String.mk "function(uint,uint8)externalreturns(int)".data from rfl,
    function_mk _ ["uint", "uint8"] ["int"] true (by decide)]
  simp only [List.map, aliases]
  decide

/-- A spelling that only starts like a function type is a leaf. -/
theorem unclosed : abiFnType "function(" = "function(" := by
  rw [leaf _ (parts_none _ (by decide)) (not_tuple _ (by decide)) (by split_lit)]
  decide

/-! ### The compiled function -/

#guard abiFnType "uint" == "uint256" && abiFnType "int" == "int256"
#guard abiFnType "uint8" == "uint8" && abiFnType "bytes" == "bytes"
#guard abiFnType "uint[2][]" == "uint256[2][]"
#guard abiFnType "()" == "()" && abiFnType "(())" == "(())"
#guard abiFnType "(uint,int,uint[2][])" == "(uint256,int256,uint256[2][])"
#guard abiFnType "(uint,(int,uint)[])" == "(uint256,(int256,uint256)[])"
#guard abiFnType "function(uint,uint8)externalreturns(int)" ==
  "function(uint256,uint8)externalreturns(int256)"
#guard abiFnType "function()" == "function()"
#guard abiFnType "function(function(uint)returns(int))returns((uint,int))" ==
  "function(function(uint256)returns(int256))returns((uint256,int256))"
-- `fnParts?` refuses a function type under an array suffix: its base is normalized
#guard abiFnType "function(uint)[]" == "function(uint256)[]"
-- malformed: unclosed, unbalanced, stray brackets, spaces are not trimmed
#guard abiFnType "(" == "(" && abiFnType ")" == ")"
#guard abiFnType "(uint" == "(uint" && abiFnType "uint)" == "uint)"
#guard abiFnType "[" == "[" && abiFnType "[[" == "[[" && abiFnType "uint[" == "uint256["
#guard abiFnType " uint" == " uint" && abiFnType "uint " == "uint "
#guard abiFnType "(uint,)" == "(uint256,)" && abiFnType "(,)" == "(,)"
#guard abiFnType "function(uint)returns" == "function(uint)returns"
-- non-ASCII: lengths are in characters
#guard abiFnType "λ" == "λ" && abiFnType "(λ,uint)" == "(λ,uint256)"
#guard abiFnType "uint[λ]" == "uint256[λ]" && abiFnType "function(λ)" == "function(λ)"

end Solidity.Examples.ElabTotal.AbiFnType
