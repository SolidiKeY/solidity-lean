import Solidity.Controls.ImportClosure

namespace Solidity.Controls.VerifierPackage

def compilerRoots : List String :=
  ["Solidity.Backend", "Solidity.Correctness.Lowering", "Solidity.Evm", "Solidity.Lowering",
    "Solidity.Optimizer", "Solidity.Yul"]

def requiredSeeds : List String :=
  ["Solidity.Finish.Verifier", "Solidity.Finish.VerifierAssembly", "Solidity.Finish.Calculus",
    "Solidity.Finish.Taclets", "Solidity.Calculus", "Solidity.Automation", "Solidity.TestSuite",
    "Solidity.Solkey", "SolkeyTestSuite", "Solidity.Corpus", "SolidityCorpus",
    "Solidity.Examples.Benchmark", "Solidity.Examples.BenchmarkCorpus"]

def under (name pre : String) : Bool := name == pre || name.startsWith (pre ++ ".")

def isControls (name : String) : Bool := (name.splitOn ".").getLast!.endsWith "Controls"

def moduleOf (path : String) : Option String :=
  if !path.endsWith ".lean" then none else
  let stem := path.dropRight 5
  if stem.startsWith "vendor/LeanTeX/" then some ((stem.drop 15).replace "/" ".")
  else if stem.startsWith "Solidity/Scratch/" then none
  else if !stem.contains '/' || stem.startsWith "Solidity/" || stem.startsWith "Tools/" then
    some (stem.replace "/" ".")
  else none

structure Snapshot where
  names : Array String
  bound : Nat
  edges : Array (Nat × Nat)
  compiler : Array Nat
  crossings : Array Nat

def Snapshot.fingerprint (s : Snapshot) : String :=
  toString (hash (s.names, s.bound, s.edges, s.compiler))

def reach (seeds : Array String) (next : String → Array String) : Std.HashSet String := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut queue : Array String := #[]
  for seed in seeds do
    unless seen.contains seed do
      seen := seen.insert seed
      queue := queue.push seed
  let mut pos := 0
  while pos < queue.size do
    for child in next queue[pos]! do
      unless seen.contains child do
        seen := seen.insert child
        queue := queue.push child
    pos := pos + 1
  return seen

def readSnapshot : IO Snapshot := do
  let listed ← IO.Process.output { cmd := "git", args := #["ls-files", "-co", "--exclude-standard"] }
  if listed.exitCode != 0 then throw <| IO.userError listed.stderr
  let mut headers : Std.HashMap String (Array String) := {}
  for path in listed.stdout.splitOn "\n" do
    let some name := moduleOf path | continue
    unless ← System.FilePath.pathExists path do continue
    let header ← Lean.parseImports' (← IO.FS.readFile path) path
    headers := headers.insert name (header.imports.map (·.module.toString))
  let known := headers
  let graph := known.map fun _ imports => (imports.filter known.contains).qsort (· < ·)
  let inventory := graph.keysArray.qsort (· < ·)
  let mut importers : Std.HashMap String (Array String) := {}
  for name in inventory do
    for child in graph.getD name #[] do
      importers := importers.insert child ((importers.getD child #[]).push name)
  let compiler := inventory.filter fun name => compilerRoots.any (under name)
  let dependent := reach compiler (importers.getD · #[])
  let seeds := inventory.filter fun name => requiredSeeds.any (under name) ||
    ((under name "Solidity.Examples" || isControls name) && !dependent.contains name)
  let members := reach seeds (graph.getD · #[])
  let names := inventory.filter members.contains ++ inventory.filter (!members.contains ·)
  let index := names.zipIdx.foldl (init := ({} : Std.HashMap String Nat))
    fun index (name, id) => index.insert name id
  let bound := members.size
  let mut edges := #[]
  for parent in names.extract 0 bound do
    for child in graph.getD parent #[] do
      edges := edges.push (index[parent]!, index[child]!)
  let compiler := (compiler.map (index[·]!)).qsort (· < ·)
  return { names, bound, edges, compiler, crossings := compiler.filter (· < bound) }

structure CompilerChunk (bound : Nat) (crossings : List Nat) where
  members : List Nat
  checked : members.all (fun id => decide (bound ≤ id) || crossings.contains id) = true

open Lean Elab Command in

elab "#verifier_package_snapshot" : command => do
  let snapshot ← readSnapshot
  let batches {α} (values : Array α) : List (Nat × List α) :=
    (List.range ((values.size + 63) / 64)).map fun batch =>
      (batch, (values.toList.drop (batch * 64)).take 64)
  let boundId := mkIdent `bound
  let crossingsId := mkIdent `crossings
  let mut nameRefs : Array (TSyntax `term) := #[]
  for (batch, values) in batches snapshot.names do
    let id := mkIdent (.mkSimple s!"names_{batch}")
    elabCommand (← `(def $id : Array String := $(quote values.toArray)))
    nameRefs := nameRefs.push (← `($id))
  elabCommand (← `(def $(mkIdent `names) : Array String := (#[$nameRefs,*]).flatten))
  elabCommand (← `(def $boundId : Nat := $(quote snapshot.bound)))
  elabCommand (← `(def $crossingsId : List Nat := $(quote snapshot.crossings.toList)))
  let mut edgeRefs : Array (TSyntax `term) := #[]
  for (batch, values) in batches snapshot.edges do
    let id := mkIdent (.mkSimple s!"edges_{batch}")
    elabCommand (← `(def $id : ImportChunk $boundId := ⟨$(quote values), by decide +kernel⟩))
    edgeRefs := edgeRefs.push (← `($id))
  elabCommand (← `(def $(mkIdent `edges) : List (ImportChunk $boundId) := [$edgeRefs,*]))
  let mut compilerRefs : Array (TSyntax `term) := #[]
  for (batch, values) in batches snapshot.compiler do
    let id := mkIdent (.mkSimple s!"compiler_{batch}")
    elabCommand (← `(def $id : CompilerChunk $boundId $crossingsId := ⟨$(quote values), by decide +kernel⟩))
    compilerRefs := compilerRefs.push (← `($id))
  elabCommand (← `(def $(mkIdent `compiler) : List (CompilerChunk $boundId $crossingsId) :=
    [$compilerRefs,*]))
  elabCommand (← `(def $(mkIdent `fingerprint) : String := $(quote snapshot.fingerprint)))

#verifier_package_snapshot

def lookup (name : String) : Option Nat := names.idxOf? name

def member (name : String) : Prop := ∃ id, lookup name = some id ∧ id < bound

def imports : String → String → Prop := namedImports lookup edges

def compilerClassified (name : String) : Prop :=
  ∃ id, lookup name = some id ∧ ∃ chunk ∈ compiler, id ∈ chunk.members

def reportedCrossing (name : String) : Prop := ∃ id, lookup name = some id ∧ id ∈ crossings

theorem closed : ∀ parent child, member parent → imports parent child → member child := by
  intro parent child ⟨id, parentLookup, below⟩ ⟨p, c, hp, hc, chunk, _, edge⟩
  have same : id = p := Option.some.inj (parentLookup.symm.trans hp)
  subst p
  exact ⟨c, hc, of_decide_eq_true ((List.all_eq_true.mp chunk.checked) (id, c) edge) below⟩

theorem compiler_outside_or_reported :
    ∀ name, compilerClassified name → member name → reportedCrossing name := by
  intro name ⟨c, hc, chunk, _, listed⟩ ⟨id, hid, below⟩
  have same : c = id := Option.some.inj (hc.symm.trans hid)
  subst id
  cases Bool.or_eq_true _ _ |>.mp ((List.all_eq_true.mp chunk.checked) c listed) with
  | inl outside => exact absurd (of_decide_eq_true outside) (Nat.not_le_of_lt below)
  | inr reported => exact ⟨c, hc, List.contains_iff_mem.mp reported⟩

open Lean Elab Command in

elab "#check_verifier_package_imports" : command => do
  let current ← readSnapshot
  let compiled := (← getConstInfoDefn ``fingerprint).value
  unless compiled == mkStrLit current.fingerprint do
    throwError "verifier package import tables are stale; rebuild Solidity.Controls.VerifierPackageImports"

end Solidity.Controls.VerifierPackage
