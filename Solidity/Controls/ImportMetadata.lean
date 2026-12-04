import Lean

namespace Solidity.Controls

structure ImportSnapshot where
  names : Array String
  edges : Array (Nat × Nat)
  controls : Array Nat
  closureSize : Nat
  deriving BEq, Repr, Lean.ToJson

def importFingerprintHeader : String :=
  "namespace Solidity.Controls\n\n"

def readImportSnapshot (preview : Option System.FilePath := none) : IO ImportSnapshot := do
  let result ← IO.Process.output { cmd := "python3", args := #["-c", r#"
import json, pathlib, runpy, sys
cc = runpy.run_path('scripts/coord-tools/controls-classify.py', run_name='controls')
modules = cc['tree']()
controls = cc['classify'](modules)[0]
def root(path):
    p = pathlib.Path(sys.argv[1]) / path if sys.argv[1] else pathlib.Path(path)
    return {line.split()[1] for line in p.read_text().splitlines()
            if line.startswith('import ')}
lib, ctl = root('Solidity.lean'), root('SolidityControls.lean')
assert all((m in lib) != (m in ctl) for m in controls), 'unregistered or duplicate control'
assert {m for m in lib | ctl if cc['is_controls'](m)} == set(controls), 'inventory mismatch'
print(json.dumps([sorted(modules), controls]))
"#, preview.map (·.toString) |>.getD ""] }
  if result.exitCode != 0 then throw <| IO.userError result.stderr
  let data : List String × List String ←
    IO.ofExcept (Lean.Json.parse result.stdout >>= Lean.fromJson?)
  let (modules, controls) := data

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
    let contents ← if preview.isSome && name == "Solidity.Controls.ImportFingerprint" then
      pure importFingerprintHeader
    else if let some dir := preview then
      let candidate := dir / (name.replace "." "/" ++ ".lean")
      if ← candidate.pathExists then IO.FS.readFile candidate else IO.FS.readFile path
    else IO.FS.readFile path
    let header ← Lean.parseImports' contents path.toString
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

def importSnapshotDigest (snapshot : ImportSnapshot) : IO String := do
  let result ← IO.Process.output { cmd := "sha256sum" }
    (some (Lean.toJson snapshot).compress)
  if result.exitCode != 0 then throw <| IO.userError result.stderr
  return (result.stdout.splitOn " ").head!

def renderImportFingerprint (digest : String) : String :=
  importFingerprintHeader ++ "def importFingerprint : String := \"" ++ digest ++
    "\"\n\nend Solidity.Controls\n"

def runImportMetadata (args : List String) : IO Unit := do
  if args == ["--header"] then
    IO.print Solidity.Controls.importFingerprintHeader
    return
  let preview ← match args with
    | [] => pure none
    | [dir] => pure (some (System.FilePath.mk dir))
    | _ => throw <| IO.userError "usage: ImportMetadata.lean [exact-root-preview-directory]"
  let snapshot ← Solidity.Controls.readImportSnapshot preview
  let digest ← Solidity.Controls.importSnapshotDigest snapshot
  IO.print (Solidity.Controls.renderImportFingerprint digest)

end Solidity.Controls
