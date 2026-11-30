/-! An abstract import certificate. Edges point from an importing module to its imports.
The inventory is independent of the candidate closure. -/

namespace Solidity.Controls

universe u
variable {Module : Type u}

/-- Reflexive-transitive import closure, including the starting module. -/
inductive ImportClosure (imports : Module → Module → Prop) (root : Module) : Module → Prop
  | root : ImportClosure imports root root
  | step {parent child} : ImportClosure imports root parent → imports parent child →
      ImportClosure imports root child

/-- A closed set containing the root separates an independently supplied inventory.
The metadata binding must establish all three fields, including closure under every edge. -/
structure ImportCertificate (imports : Module → Module → Prop) (root : Module)
    (inventory : Module → Prop) where
  carrier : Module → Prop
  root_mem : carrier root
  closed : ∀ {parent child}, carrier parent → imports parent child → carrier child
  excludes : ∀ {control}, inventory control → ¬ carrier control

/-- Every reachable module belongs to any import-closed carrier containing the root. -/
theorem ImportCertificate.contains {imports : Module → Module → Prop} {root : Module} {inventory : Module → Prop}
    (certificate : ImportCertificate imports root inventory) {moduleName}
    (reachable : ImportClosure imports root moduleName) : certificate.carrier moduleName := by
  induction reachable with
  | root => exact certificate.root_mem
  | step _ edge ih => exact certificate.closed ih edge

/-- Separation excludes the entire reflexive-transitive closure, not only direct imports. -/
theorem ImportCertificate.offPath {imports : Module → Module → Prop} {root : Module} {inventory : Module → Prop}
    (certificate : ImportCertificate imports root inventory) :
    ∀ control, inventory control → ¬ ImportClosure imports root control := by
  intro control member reachable
  exact certificate.excludes member (certificate.contains reachable)

/-- Kernel-checked batches keep certificate reduction within the existing budgets. -/
structure ImportChunk (bound : Nat) where
  edges : List (Nat × Nat)
  checked : edges.all (fun edge => decide (edge.1 < bound → edge.2 < bound)) = true

/-- Inventory batches are supplied independently of import traversal. -/
structure InventoryChunk (bound : Nat) where
  members : List Nat
  checked : members.all (fun moduleId => decide (bound ≤ moduleId)) = true

/-- Metadata uses stable module indices, with names supplied alongside the certificate. -/
def chunkImports {bound} (chunks : List (ImportChunk bound)) (parent child : Nat) : Prop :=
  ∃ chunk ∈ chunks, (parent, child) ∈ chunk.edges

def chunkInventory {bound} (chunks : List (InventoryChunk bound)) (control : Nat) : Prop :=
  ∃ chunk ∈ chunks, control ∈ chunk.members

/-- Checked finite metadata yields the abstract certificate without a separation premise. -/
def checkedCertificate {bound root : Nat} (edges : List (ImportChunk bound))
    (inventory : List (InventoryChunk bound)) (rootBound : root < bound) :
    ImportCertificate (chunkImports edges) root (chunkInventory inventory) where
  carrier := fun moduleId => moduleId < bound
  root_mem := rootBound
  closed := by
    intro parent child parentBound edge
    obtain ⟨chunk, _, member⟩ := edge
    have checked := (List.all_eq_true.mp chunk.checked) (parent, child) member
    exact (of_decide_eq_true checked) parentBound
  excludes := by
    intro control member controlBound
    obtain ⟨chunk, _, member⟩ := member
    have checked := (List.all_eq_true.mp chunk.checked) control member
    exact Nat.not_lt_of_ge (of_decide_eq_true checked) controlBound

end Solidity.Controls
