import Solidity.Yul.Views.ObjectMemoryAllocation

namespace Solidity.Yul.Views

/-- The owner's fitBytes padding and the physical calldata zero-extension
agree at every byte in the requested interval, without an input-size cap. -/
theorem abi_fitBytes_byte (bs : Roadmap.Bytes) (n i : Nat) (inside : i<n) :
    (Source.fitBytes n bs)[i]?=some (bs[i]?.getD 0) := by
  rw [Source.fitBytes,List.getElem?_take_of_lt inside]
  by_cases live : i<bs.length
  · rw [List.getElem?_append_left live,List.getElem?_eq_getElem live]
    rfl
  · rw [List.getElem?_append_right (Nat.le_of_not_gt live),List.getElem?_replicate_of_lt (by omega),
      List.getElem?_eq_none (Nat.le_of_not_gt live)]
    rfl

theorem abi_readBytes_fit (input : Roadmap.Bytes) (a n : Nat) :
    readBytes (calldataBytes input) a n=Source.fitBytes n (input.drop a) := by
  apply List.ext_getElem?
  intro i
  by_cases inside : i<n
  · rw [abi_fitBytes_byte _ n i inside]
    simp only [readBytes,List.getElem?_map,List.getElem?_range inside,Option.map_some,calldataBytes,List.getElem?_drop]
  · have left : (readBytes (calldataBytes input) a n).length≤i := by
      simp only [readBytes,List.length_map,List.length_range]
      omega
    have right : (Source.fitBytes n (input.drop a)).length≤i := by rw [Source.fitBytes_length]; omega
    rw [List.getElem?_eq_none left,List.getElem?_eq_none right]




end Solidity.Yul.Views
