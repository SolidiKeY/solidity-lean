/-! An abstract import certificate. Edges point from an importing module to its imports.
The inventory is independent of the candidate closure. -/

namespace Solidity.Controls

/-- Reflexive-transitive import closure, including the starting module. -/
inductive ImportClosure (imports : String → String → Prop) (root : String) : String → Prop
  | root : ImportClosure imports root root
  | step {parent child} : ImportClosure imports root parent → imports parent child →
      ImportClosure imports root child

/-- A closed set containing the root separates an independently supplied inventory.
The metadata binding must establish all three fields, including closure under every edge. -/
structure ImportCertificate (imports : String → String → Prop) (root : String)
    (inventory : String → Prop) where
  carrier : String → Prop
  root_mem : carrier root
  closed : ∀ {parent child}, carrier parent → imports parent child → carrier child
  excludes : ∀ {control}, inventory control → ¬ carrier control

/-- Every reachable module belongs to any import-closed carrier containing the root. -/
theorem ImportCertificate.contains {imports root inventory}
    (certificate : ImportCertificate imports root inventory) {moduleName}
    (reachable : ImportClosure imports root moduleName) : certificate.carrier moduleName := by
  induction reachable with
  | root => exact certificate.root_mem
  | step _ edge ih => exact certificate.closed ih edge

/-- Separation excludes the entire reflexive-transitive closure, not only direct imports. -/
theorem ImportCertificate.offPath {imports root inventory}
    (certificate : ImportCertificate imports root inventory) :
    ∀ control, inventory control → ¬ ImportClosure imports root control := by
  intro control member reachable
  exact certificate.excludes member (certificate.contains reachable)

end Solidity.Controls
