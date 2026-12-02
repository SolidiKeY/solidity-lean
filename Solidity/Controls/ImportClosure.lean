import Lean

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

/-- Named edges use one shared, partial module lookup; unknown names have no edges. -/
def namedImports {bound} (lookup : String → Option Nat) (edges : List (ImportChunk bound))
    (parent child : String) : Prop :=
  ∃ p c, lookup parent = some p ∧ lookup child = some c ∧ chunkImports edges p c

def namedInventory {bound} (lookup : String → Option Nat)
    (inventory : List (InventoryChunk bound)) (control : String) : Prop :=
  ∃ c, lookup control = some c ∧ chunkInventory inventory c

/-- Lift the finite certificate to actual module names, preserving arbitrary import paths. -/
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

/-- Source snapshot for the complete read-only classifier inventory approved in H3449 and re-approved by H4586.
Names are unique; the root and its complete closure form the initial segment.
Imports include implicit Init and all external modules, parsed by Lake's own parser. -/
structure ImportSnapshot where
  names : Array String
  edges : Array (Nat × Nat)
  controls : Array Nat
  closureSize : Nat
  deriving BEq, Repr, Lean.ToJson

/-- Re-read classification, both generated roots and actual source import headers.
This IO boundary is checked afresh by the example; reading files alone does not create
Lake dependencies. Numeric certificate proofs remain ordinary kernel-checked terms. -/
def readImportSnapshot : IO ImportSnapshot := do
  let result ← IO.Process.output { cmd := "python3", args := #["-c", r#"
import json, pathlib, runpy
cc = runpy.run_path('scripts/coord-tools/controls-classify.py', run_name='controls')
modules = cc['tree']()
controls = cc['classify'](modules)[0]
def root(path):
    return {line.split()[1] for line in pathlib.Path(path).read_text().splitlines()
            if line.startswith('import ')}
lib, ctl = root('Solidity.lean'), root('SolidityControls.lean')
assert all((m in lib) != (m in ctl) for m in controls), 'unregistered or duplicate control'
assert {m for m in lib | ctl if cc['is_controls'](m)} == set(controls), 'inventory mismatch'
print(json.dumps([sorted(modules), controls]))
"#] }
  if result.exitCode != 0 then throw <| IO.userError result.stderr
  let data : List String × List String ←
    IO.ofExcept (Lean.Json.parse result.stdout >>= Lean.fromJson?)
  let (modules, controls) := data
  -- The additional source root is registered by lakefile.toml.
  let searchPath := [System.FilePath.mk ".", System.FilePath.mk "vendor/LeanTeX"] ++
    (← Lean.getSrcSearchPath)
  let mut pending := modules.toArray
  let mut graph : Std.HashMap String (Array String) := {}
  let mut pos := 0
  while pos < pending.size do
    let name := pending[pos]!
    pos := pos + 1
    if graph.contains name then continue
    let path ← Lean.findLean searchPath name.toName
    let header ← Lean.parseImports' (← IO.FS.readFile path) path.toString
    let imports := header.imports.map (·.module.toString)
    graph := graph.insert name imports
    pending := pending ++ imports
  let root := "Solidity.Finish.Assembly"
  let mut closure := #[root]
  let mut seen := ({} : Std.HashSet String).insert root
  let mut parents : Std.HashMap String String := {}
  pos := 0
  while pos < closure.size do
    let parent := closure[pos]!
    pos := pos + 1
    let some imports := graph[parent]?
      | throw <| IO.userError s!"missing import metadata: {parent}"
    for child in imports do
      if !seen.contains child then
        seen := seen.insert child
        parents := parents.insert child parent
        closure := closure.push child
  -- Membership was established before, and independently of, this traversal.
  for control in controls do
    if seen.contains control then
      let mut path := [control]
      let mut current := control
      while current != root do
        let some parent := parents[current]?
          | throw <| IO.userError "missing path predecessor"
        path := parent :: path
        current := parent
      throw <| IO.userError s!"control in import closure: {" -> ".intercalate path}"
  let rest := graph.keysArray.filter (!seen.contains ·) |>.qsort (· < ·)
  let names := closure ++ rest
  let indices := names.toList.zipIdx.foldl (init := ({} : Std.HashMap String Nat))
    fun indices (name, index) => indices.insert name index
  let mut edges := #[]
  for parent in names do
    for child in graph[parent]!.qsort (· < ·) do
      edges := edges.push (indices[parent]!, indices[child]!)
  return {
    names := names
    edges := edges
    controls := controls.toArray.map (fun name => indices[name]!)
    closureSize := closure.size }

/-- A checked fixture input makes reflected metadata reproducible under Lake caching.
This digest covers the complete named graph and inventory, not just counts. -/
def importSnapshotDigest (snapshot : ImportSnapshot) : IO String := do
  let result ← IO.Process.output { cmd := "sha256sum" }
    (some (Lean.toJson snapshot).compress)
  if result.exitCode != 0 then throw <| IO.userError result.stderr
  return (result.stdout.splitOn " ").head!

open Lean Elab Command in
/-- Emit small ordinary kernel-checked declarations from complete live metadata.
Refresh the fixture digest after metadata changes; fresh validation still checks exact equality. -/
elab "#controls_import_certificate " expected:str : command => do
  let snapshot ← readImportSnapshot
  let digest ← importSnapshotDigest snapshot
  unless digest == expected.getString do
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
/-- Compare canonical aggregate definitions without evaluating untrusted compiled code. -/
private def checkMetadataBody (name : Name) (termSyntax : TSyntax `term) : CommandElabM Unit := do
  let actual ← getConstInfoDefn name
  let expected ← liftTermElabM do
    let term ← Term.elabTermEnsuringType termSyntax actual.type
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars term
  unless ← liftTermElabM (isDefEq actual.value expected) do throwError "noncanonical metadata aggregate: {name}"

open Lean Meta Elab Command in
/-- Inspect a checked batch's literal payload through ordinary definitional equality. -/
private def checkMetadataPayload (name constructor : Name) (bound : Nat) (expected : Expr) :
    CommandElabM Unit := do
  let actual := (← getConstInfoDefn name).value
  unless actual.isAppOfArity constructor 3 do throwError "invalid metadata batch: {name}"
  liftTermElabM do
    unless (← isDefEq actual.getAppArgs[0]! (toExpr bound)) &&
        (← isDefEq actual.getAppArgs[1]! expected) do
      throwError "metadata batch changed: {name}"

open Lean Meta Elab Command in
/-- Fresh exact validation of every saved payload and aggregate, with no unsafe evaluator.
File reads do not establish Lake dependencies, so run this example freshly at handoff. -/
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

/-! Complete classifier inventory and import metadata, regenerated during elaboration. -/
namespace Source
#controls_import_certificate "527322f467f68f200c30e99fe5f30b2e43370f63fc8f9d34215a82cd9d81522e"
end Source

def sourceImports : String → String → Prop := namedImports Source.lookup Source.edges

def classifiedControl : String → Prop := namedInventory Source.lookup Source.inventory

end Solidity.Controls
