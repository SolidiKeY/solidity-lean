import Solidity.FreshNames

/-! Universal fresh-name laws and rejected-scheme checks. -/
namespace Solidity.Examples.FreshNamesLaw

/-- The default spelling reads back at every index, including zero. -/
example (base : String) (hb : base ∈ ["se", "sp", "ie", "mv", "cnt", "brk", "first", "ret"])
    (index : Nat) :
    (inferInstance : FreshNames).parse ((inferInstance : FreshNames).name base index) =
      some (base, index) :=
  FreshNames.roundTrip base hb index

private def table : FreshNames := .ofTable [("value", "se1"), ("path", "sp2")]

/-- A table certifies unchanged names as well as its explicit aliases. -/
example (base : String) (hb : base ∈ ["se", "sp", "ie", "mv", "cnt", "brk", "first", "ret"])
    (index : Nat) : table.parse (table.name base index) = some (base, index) :=
  table.roundTrip base hb index

/-- A table’s printed names read back at every certified base. -/
example (base : String) (hb : base ∈ ["se", "sp", "ie", "mv", "cnt", "brk", "first", "ret"])
    (index : Nat) :
    letI := table
    Var.ofName (toString (Var.fresh base index)) = .fresh base index :=
  @Var.ofName_toString_fresh table base hb index

example : Var.ofName "se01" = .user "se01" := by decide

/-- The table reads its printed alias and leaves the replaced spelling to the user. -/
example :
    letI := table
    Var.ofName "value" = .fresh "se" 1 ∧ Var.ofName "se1" = .user "se1" := by decide

/-- A custom prefix uses the same exact-spelling rule. -/
example :
    letI := FreshNames.ofPrefixes "tmp" "ref" "idx" "mref"
    Var.ofName "tmp1" = .fresh "se" 1 ∧ Var.ofName "tmp01" = .user "tmp01" := by decide

/-- An alias that masks another default spelling fails the finite table check. -/
example : FreshNames.tableValid [("se2", "se1")] = false := by decide

/-- Reusing a prefix for two required identities fails the finite prefix check. -/
example : FreshNames.prefixesValid "tmp" "tmp" "idx" "mref" = false := by decide

/-- Configurable prefixes cannot steal the fixed source-capture spelling. -/
example : FreshNames.prefixesValid "source" "sp" "ie" "mv" = false := by decide

/-- No FreshNames value can pair a constant printer with a constant parser. -/
example : ¬ ∃ names : FreshNames,
    names.name = (fun _ _ => "alias") ∧ names.parse = (fun _ => some ("se", 0)) := by
  rintro ⟨names, hn, hp⟩
  have h := names.roundTrip "se" (by simp) 1
  rw [hn, hp] at h
  cases h

end Solidity.Examples.FreshNamesLaw
