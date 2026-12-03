import Solidity.Controls.ImportMetadata
import Solidity.Controls.ImportFingerprint

namespace Solidity.Controls

universe u
variable {Module : Type u}

inductive ImportClosure (imports : Module → Module → Prop) (root : Module) : Module → Prop
  | root : ImportClosure imports root root
  | step {parent child} : ImportClosure imports root parent → imports parent child →
      ImportClosure imports root child

structure ImportCertificate (imports : Module → Module → Prop) (root : Module)
    (inventory : Module → Prop) where
  carrier : Module → Prop
  root_mem : carrier root
  closed : ∀ {parent child}, carrier parent → imports parent child → carrier child
  excludes : ∀ {control}, inventory control → ¬ carrier control

theorem ImportCertificate.contains {imports : Module → Module → Prop} {root : Module} {inventory : Module → Prop}
    (certificate : ImportCertificate imports root inventory) {moduleName}
    (reachable : ImportClosure imports root moduleName) : certificate.carrier moduleName := by
  induction reachable with
  | root => exact certificate.root_mem
  | step _ edge ih => exact certificate.closed ih edge

theorem ImportCertificate.offPath {imports : Module → Module → Prop} {root : Module} {inventory : Module → Prop}
    (certificate : ImportCertificate imports root inventory) :
    ∀ control, inventory control → ¬ ImportClosure imports root control := by
  intro control member reachable
  exact certificate.excludes member (certificate.contains reachable)

structure ImportChunk (bound : Nat) where
  edges : List (Nat × Nat)
  checked : edges.all (fun edge => decide (edge.1 < bound → edge.2 < bound)) = true

structure InventoryChunk (bound : Nat) where
  members : List Nat
  checked : members.all (fun moduleId => decide (bound ≤ moduleId)) = true

def chunkImports {bound} (chunks : List (ImportChunk bound)) (parent child : Nat) : Prop :=
  ∃ chunk ∈ chunks, (parent, child) ∈ chunk.edges

def chunkInventory {bound} (chunks : List (InventoryChunk bound)) (control : Nat) : Prop :=
  ∃ chunk ∈ chunks, control ∈ chunk.members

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

def namedImports {bound} (lookup : String → Option Nat) (edges : List (ImportChunk bound))
    (parent child : String) : Prop :=
  ∃ p c, lookup parent = some p ∧ lookup child = some c ∧ chunkImports edges p c

def namedInventory {bound} (lookup : String → Option Nat)
    (inventory : List (InventoryChunk bound)) (control : String) : Prop :=
  ∃ c, lookup control = some c ∧ chunkInventory inventory c

def namedCertificate {bound rootId} (lookup : String → Option Nat)
    (edges : List (ImportChunk bound)) (inventory : List (InventoryChunk bound))
    (root : String) (rootLookup : lookup root = some rootId) (rootBound : rootId < bound) :
    ImportCertificate (namedImports lookup edges) root (namedInventory lookup inventory) where
  carrier := fun name => ∃ id, lookup name = some id ∧ id < bound
  root_mem := ⟨rootId, rootLookup, rootBound⟩
  closed := by
    intro parent child reachable edge
    obtain ⟨id, parentLookup, below⟩ := reachable
    obtain ⟨p, c, hp, hc, edge⟩ := edge
    have same : id = p := Option.some.inj (parentLookup.symm.trans hp)
    subst p
    exact ⟨c, hc, (checkedCertificate edges inventory rootBound).closed below edge⟩
  excludes := by
    intro control member reachable
    obtain ⟨c, hc, member⟩ := member
    obtain ⟨id, hi, below⟩ := reachable
    have same : c = id := Option.some.inj (hc.symm.trans hi)
    subst id
    exact (checkedCertificate edges inventory rootBound).excludes member below

open Lean Elab Command in

elab "#controls_import_certificate" : command => do
  let snapshot ← readImportSnapshot
  let digest ← importSnapshotDigest snapshot
  unless digest == importFingerprint do
    throwError "import metadata fixture changed; regenerate its digest: {digest}"
  let bound := snapshot.closureSize
  let namesId := mkIdent `names
  let boundId := mkIdent `bound
  let edgesId := mkIdent `edges
  let inventoryId := mkIdent `inventory
  let snapshotId := mkIdent `snapshot
  let lookupId := mkIdent `lookup
  let rootLookupId := mkIdent `root_lookup
  let rootBoundId := mkIdent `root_bound
  let mut nameRefs : Array (TSyntax `term) := #[]
  for batch in [: (snapshot.names.size + 63) / 64] do
    let id := mkIdent (.mkSimple s!"names_{batch}")
    let values := (snapshot.names.toList.drop (batch * 64)).take 64 |>.toArray
    elabCommand (← `(def $id : Array String := $(quote values)))
    nameRefs := nameRefs.push (← `($id))
  elabCommand (← `(def $namesId : Array String := (#[$nameRefs,*]).flatten))
  elabCommand (← `(def $boundId : Nat := $(quote bound)))
  let mut edgeRefs : Array (TSyntax `term) := #[]
  for batch in [: (snapshot.edges.size + 63) / 64] do
    let id := mkIdent (.mkSimple s!"edges_{batch}")
    let values := (snapshot.edges.toList.drop (batch * 64)).take 64
    elabCommand (← `(def $id : ImportChunk $(quote bound) := ⟨$(quote values), by decide⟩))
    edgeRefs := edgeRefs.push (← `($id))
  elabCommand (← `(def $edgesId : List (ImportChunk $boundId) := [$edgeRefs,*]))
  let mut inventoryRefs : Array (TSyntax `term) := #[]
  for batch in [: (snapshot.controls.size + 63) / 64] do
    let id := mkIdent (.mkSimple s!"inventory_{batch}")
    let values := (snapshot.controls.toList.drop (batch * 64)).take 64
    elabCommand (← `(def $id : InventoryChunk $(quote bound) := ⟨$(quote values), by decide⟩))
    inventoryRefs := inventoryRefs.push (← `($id))
  elabCommand (← `(def $inventoryId : List (InventoryChunk $boundId) := [$inventoryRefs,*]))
  elabCommand (← `(def $snapshotId : ImportSnapshot := {
    names := $namesId
    edges := (($edgesId).flatMap ImportChunk.edges).toArray
    controls := (($inventoryId).flatMap InventoryChunk.members).toArray
    closureSize := $boundId }))
  elabCommand (← `(def $lookupId (name : String) : Option Nat :=
    if name == "Solidity.Finish.Assembly" then some 0 else ($namesId).idxOf? name))
  elabCommand (← `(theorem $rootLookupId : $lookupId "Solidity.Finish.Assembly" = some 0 := rfl))
  elabCommand (← `(theorem $rootBoundId : 0 < $boundId := by decide))

open Lean Meta Elab Command in

private def checkMetadataBody (name : Name) (termSyntax : TSyntax `term) : CommandElabM Unit := do
  let actual ← getConstInfoDefn name
  let expected ← liftTermElabM do
    let term ← Term.elabTermEnsuringType termSyntax actual.type
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars term
  unless ← liftTermElabM (isDefEq actual.value expected) do throwError "noncanonical metadata aggregate: {name}"

open Lean Meta Elab Command in

private def checkMetadataPayload (name constructor : Name) (bound : Nat) (expected : Expr) :
    CommandElabM Unit := do
  let actual := (← getConstInfoDefn name).value
  unless actual.isAppOfArity constructor 3 do throwError "invalid metadata batch: {name}"
  liftTermElabM do
    unless (← isDefEq actual.getAppArgs[0]! (toExpr bound)) &&
        (← isDefEq actual.getAppArgs[1]! expected) do
      throwError "metadata batch changed: {name}"

open Lean Meta Elab Command in

elab "#check_controls_imports " id:ident : command => do
  let current ← readImportSnapshot
  let name ← resolveGlobalConstNoOverload id
  let namespacePrefix := name.getPrefix
  let ref := fun suffix => mkIdent (namespacePrefix ++ Name.mkSimple suffix)
  try
    let mut nameRefs : Array (TSyntax `term) := #[]
    for batch in [: (current.names.size + 63) / 64] do
      let id := ref s!"names_{batch}"
      let values := (current.names.toList.drop (batch * 64)).take 64 |>.toArray
      checkMetadataBody id.getId (← `($(quote values)))
      nameRefs := nameRefs.push (← `($id))
    checkMetadataBody (ref "names").getId (← `((#[$nameRefs,*]).flatten))
    checkMetadataBody (ref "bound").getId (← `($(quote current.closureSize)))
    let mut edgeRefs : Array (TSyntax `term) := #[]
    for batch in [: (current.edges.size + 63) / 64] do
      let id := ref s!"edges_{batch}"
      let values := (current.edges.toList.drop (batch * 64)).take 64
      checkMetadataPayload id.getId ``ImportChunk.mk current.closureSize (toExpr values)
      edgeRefs := edgeRefs.push (← `($id))
    checkMetadataBody (ref "edges").getId (← `([$edgeRefs,*]))
    let mut inventoryRefs : Array (TSyntax `term) := #[]
    for batch in [: (current.controls.size + 63) / 64] do
      let id := ref s!"inventory_{batch}"
      let values := (current.controls.toList.drop (batch * 64)).take 64
      checkMetadataPayload id.getId ``InventoryChunk.mk current.closureSize (toExpr values)
      inventoryRefs := inventoryRefs.push (← `($id))
    checkMetadataBody (ref "inventory").getId (← `([$inventoryRefs,*]))
    let namesId := ref "names"
    let boundId := ref "bound"
    let edgesId := ref "edges"
    let inventoryId := ref "inventory"
    checkMetadataBody (ref "lookup").getId (← `(fun name : String =>
      if name == "Solidity.Finish.Assembly" then some 0 else ($namesId).idxOf? name))
    checkMetadataBody name (← `({
      names := $namesId
      edges := (($edgesId).flatMap ImportChunk.edges).toArray
      controls := (($inventoryId).flatMap InventoryChunk.members).toArray
      closureSize := $boundId }))
  catch exception =>
    throwError "import certificate metadata is stale; rebuild Solidity.Controls.ImportClosure: {exception.toMessageData}"
  logInfo m!"complete import metadata: {current.names.size} modules, {current.edges.size} edges, {current.controls.size} controls, {current.closureSize} closure modules"

namespace Source
#controls_import_certificate
end Source

def sourceImports : String → String → Prop := namedImports Source.lookup Source.edges

def classifiedControl : String → Prop := namedInventory Source.lookup Source.inventory

end Solidity.Controls
