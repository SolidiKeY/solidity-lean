import Solidity.Correctness.Lowering.Total.PrefixProjection

namespace Solidity.Examples.Lowering.PrefixProjection

open Solidity.Roadmap

private def rich : Prefixes Nat Unit (Sum Bool Unit)
  | 0 => ⟨[], none⟩
  | _ + 1 => ⟨[()], some (.inr ())⟩

private def eraseExhausted : Sum Bool Unit → Option Bool
  | .inl result => some result
  | .inr _ => none

private theorem richConsistent : Prefixes.Consistent rich := by
  intro n m h
  cases n with
  | zero =>
    exact ⟨List.nil_prefix, .inl rfl⟩
  | succ n =>
    cases m with
    | zero => cases h
    | succ m => exact Prefix.Le.refl _

example : Prefixes.Consistent (fun n =>
    (⟨(rich n).events, (rich n).final.bind eraseExhausted⟩ : Prefix Unit Bool)) :=
  Prefixes.consistent_project_final richConsistent eraseExhausted

example : Prefixes.Diverges (fun _ => True) (fun n =>
    (⟨(rich n).events, (rich n).final.bind eraseExhausted⟩ : Prefix Unit Bool)) := by
  intro n _
  exact Prefixes.project_final_none_of_erased_terminal richConsistent eraseExhausted
    (n := 1) (o := .inr ()) rfl rfl n

/-- info: 'Solidity.Roadmap.Prefixes.consistent_project_final' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Prefixes.consistent_project_final
/-- info: 'Solidity.Roadmap.Prefixes.project_final_none_of_erased_terminal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Prefixes.project_final_none_of_erased_terminal

end Solidity.Examples.Lowering.PrefixProjection
