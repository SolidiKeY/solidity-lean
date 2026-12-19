/-
Heartbeat recorder for the library ratchet (`ratchet.py` beside this file). A
Lean plugin, compiled on demand and loaded with `lean --plugin`: it leaves the
`.olean` unchanged and writes, for the module being compiled, the heartbeats of
every command to `$HEARTBEATS_DIR/<Module>.tsv` (also when Lean then exits with
an error: the caller drops that record). Counts need `-DElab.async=false`
(one thread; kernel checking counted). Outside the core: imports only Lean.
-/
import Lean
open Lean Elab Command

/-- Heartbeats at the end of the previous command (at first: of the header) and the rows so far. -/
initialize hbState : IO.Ref (Nat × Array String) ← IO.mkRef (0, #[])

/-- Marks the end of the header. Extensions that imported modules register come
after this one, so its first call appends it again to run last; the linter
removes it before the module is written, which keeps it out of the `.olean`. -/
initialize hbExt : PersistentEnvExtension Unit Unit Unit ←
  registerPersistentEnvExtension {
    mkInitial := pure ()
    addImportedFn := fun _ => do
      let first := (← hbState.get).2.isEmpty
      hbState.set (← IO.getNumHeartbeats, #[""])
      if first then
        persistentEnvExtensionsRef.modify fun exts =>
          match exts.find? (·.name == `hbExt) with
          | some ext => exts.push ext
          | none => exts
    addEntryFn := fun _ _ => ()
    exportEntriesFn := fun _ => #[]
  }

/-- Start and end of the outermost source command that `stx` belongs to. Linters see
the syntax `elabCommandTopLevel` received; `#guard_msgs in` (the only command that
calls it again) hands it the guarded command alone, so its docstring and spec fall
outside `stx`. The frontend's `cmdPos` is where the outermost command starts (the
previous command consumed its trailing whitespace), and a wrapper ends where its
last command ends; macro wrappers such as `set_option … in` reach linters whole. -/
def commandRange (stx : Syntax) : CommandElabM (Option String.Pos × Option String.Pos) := do
  let outer := (← read).cmdPos
  pure (stx.getPos?.map (fun pos => if outer < pos then outer else pos), stx.getTailPos?)

def hbLinter : Linter where
  run stx := do
    let now ← IO.getNumHeartbeats
    let (last, rows) ← hbState.get
    let map ← getFileMap
    let line (pos? : Option String.Pos) := pos?.map (map.toPosition · |>.line) |>.getD 0
    let (first, tail) ← commandRange stx
    let kind := if stx.getKind == ``Parser.Command.declaration then stx[1].getKind else stx.getKind
    let kind := kind.replacePrefix `Lean.Parser.Command .anonymous
    let ns ← getCurrNamespace
    let name := (stx.find? (·.isOfKind ``Parser.Command.declId)).map fun id => s!" {ns ++ id[0].getId}"
    let rows := rows.push s!"{line first}\t{line tail}\t{now - last}\t{kind}{name.getD ""}"
    hbState.set (now, rows)
    if Parser.isTerminalCommand stx then
      persistentEnvExtensionsRef.modify (·.filter (·.name != `hbExt))
      let some dir ← IO.getEnv "HEARTBEATS_DIR" | return
      -- rows[0] is the header marker: without it the header was not seen
      if rows[0]? != some "" || Elab.async.get (← getOptions) then return
      IO.FS.writeFile (System.FilePath.mk dir / s!"{← getMainModule}.tsv")
        ("\n".intercalate (rows.toList.drop 1) ++ "\n")

/-- Boundary records belong to a separate, uncounted compiler invocation. -/
private structure BoundaryState where
  rows : Array Json := #[]
  lastEnd : Nat := 0
  source : Option String := none
  failed : Bool := false
  completed : Bool := false
  deriving Inhabited

initialize boundaryState : IO.Ref BoundaryState ← IO.mkRef {}

/-- Original parser structure, without whitespace/comment trivia from source info.
Synthetic source positions are rejected even when marked canonical. -/
private partial def boundaryTree (stx : Syntax) : Except String Json := do
  match stx.getInfo? with
  | some (.synthetic ..) => throw "synthetic parser position"
  | _ => pure ()
  match stx with
  | .missing => pure (.mkObj [("missing", toJson true)])
  | .node _ kind args =>
    pure (.mkObj [("kind", toJson kind.toString),
      ("children", .arr (← args.mapM boundaryTree))])
  | .atom (.original ..) text => pure (.mkObj [("atom", toJson text)])
  | .ident (.original ..) raw name _ =>
    pure (.mkObj [("ident", toJson name.toString), ("raw", toJson raw.toString)])
  | _ => throw "parser token has no original source position"

/-- Linter-time outer options, including defaults, in stable order. Scoped
`set_option ... in` overrides remain bound by the exact source and parser tree;
this does not claim to observe nested elaborator-local option states. -/
private def boundaryOptions (opts : Options) : IO String := do
  let decls ← getOptionDeclsArray
  let mut entries : Array (String × String) := #[]
  for (name, decl) in decls do
    entries := entries.push (name.toString, reprStr (opts.findD name decl.defValue))
  for (name, value) in opts do
    unless decls.any (fun entry => entry.1 == name) do
      entries := entries.push (name.toString, reprStr value)
  let sorted := entries.qsort (fun a b => a.1 < b.1)
  pure (toJson sorted).compress

private def boundaryFail {α : Type} (message : String) : CommandElabM α := do
  boundaryState.modify fun state => { state with failed := true }
  throwError "heartbeat boundaries: {message}"

/-- This callback is never registered in the counted pass. -/
private def boundaryLinter (nonce : String) : Linter where
  run stx := do
    let state ← boundaryState.get
    if state.failed then return
    if state.completed then
      boundaryFail "command after completion"
      return
    unless (← hbState.get).2[0]? == some "" do
      boundaryFail "missing imported-header marker"
      return
    let opts ← getOptions
    if Elab.async.get opts then
      boundaryFail "async elaboration is unsupported"
      return
    let map ← getFileMap
    if let some previous := state.source then
      unless previous == map.source do
        boundaryFail "source changed during boundary recording"
        return
    let terminal := Parser.isTerminalCommand stx
    if terminal && stx.getKind != ``Parser.Command.eoi then
      boundaryFail "premature terminal command"
      return
    let tree ← if terminal then pure (.mkObj [("eof", toJson true)]) else
      match boundaryTree stx with
      | .ok tree => pure tree
      | .error message => boundaryFail message
    let (first, tail) ← commandRange stx
    let range := if terminal then some (map.source.endPos, map.source.endPos) else
      (do pure (← first, ← tail))
    let some (start, stop) := range | boundaryFail "missing original command range"; return
    let validPositions := map.source.toList.foldl
      (fun (acc : Nat × Array Nat) ch =>
        let next := acc.1 + ch.utf8Size
        (next, acc.2.push next)) (0, #[0])
    unless validPositions.2.contains start.byteIdx && validPositions.2.contains stop.byteIdx &&
        start.byteIdx >= state.lastEnd && stop.byteIdx <= map.source.utf8ByteSize &&
        (if terminal then start.byteIdx == stop.byteIdx else start.byteIdx < stop.byteIdx) do
      boundaryFail "invalid UTF-8, overlapping, empty or out-of-range command boundary"
      return
    let kind := if stx.getKind == ``Parser.Command.declaration then stx[1].getKind else stx.getKind
    let kind := kind.replacePrefix `Lean.Parser.Command .anonymous
    let ns ← getCurrNamespace
    let name := (stx.find? (·.isOfKind ``Parser.Command.declId)).map fun id => s!" {ns ++ id[0].getId}"
    -- Line projections match the unchanged counter, including its EOF convention.
    let line (pos? : Option String.Pos) := pos?.map (map.toPosition · |>.line) |>.getD 0
    let row := Json.mkObj [
      ("ordinal", toJson state.rows.size),
      ("start", toJson start.byteIdx), ("end", toJson stop.byteIdx),
      ("first", toJson (line first)), ("last", toJson (line tail)),
      ("label", toJson s!"{kind}{name.getD ""}"), ("terminal", toJson terminal),
      ("parser_tree", tree), ("effective_options", toJson (← boundaryOptions opts))]
    let rows := state.rows.push row
    boundaryState.set { rows := rows, lastEnd := stop.byteIdx, source := some map.source, completed := terminal }
    if terminal then
      persistentEnvExtensionsRef.modify (·.filter (·.name != `hbExt))
      if (← get).messages.hasErrors then
        boundaryFail "elaboration errors prevent completion"
        return
      let some dir ← IO.getEnv "HEARTBEATS_DIR" | boundaryFail "missing output directory"; return
      let path := System.FilePath.mk dir / s!"{← getMainModule}.boundaries.json"
      if ← path.pathExists then
        boundaryFail "output already exists"
        return
      let output := Json.mkObj [("schema", toJson (1 : Nat)),
        ("module", toJson (← getMainModule).toString), ("nonce", toJson nonce), ("rows", .arr rows)]
      let temp := path.addExtension "tmp"
      if ← temp.pathExists then
        boundaryFail "temporary output already exists"
        return
      IO.FS.writeFile temp (output.compress ++ "\n")
      IO.FS.rename temp path

/-- Select the observer once, before the header establishes the counting epoch. -/
initialize do
  match ← IO.getEnv "HEARTBEATS_BOUNDARY_NONCE" with
  | some nonce =>
    if nonce.isEmpty then addLinter hbLinter else addLinter (boundaryLinter nonce)
  | none => addLinter hbLinter
