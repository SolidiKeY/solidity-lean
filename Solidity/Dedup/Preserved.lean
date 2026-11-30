import Solidity.Goals.DedupStatementsPreserved

/-! Statement preservation for the explicit checked-arithmetic source family.
The goal fixes all twelve specializations. Reflexivity checks them at the
existing complete types; equality of proofs uses kernel proof irrelevance. -/

namespace Solidity.Dedup

/-- Every approved per-case statement accepts its generic specialization. -/
theorem statements_preserved : Solidity.Goals.dedupStatementsPreserved :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Solidity.Dedup
