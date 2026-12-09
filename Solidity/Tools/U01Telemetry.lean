import Lean.Elab.Command
import Lean.AddDecl
import Std.Sync.Mutex

/-! Opt-in U01 events, not admission or complete telemetry acceptance.
The final command closes the event stream, not the OS process lifetime.
-/
namespace Solidity.U01Telemetry
open Lean

private structure Span where
  id : String
  parent : String
  phase : String

private structure Channel where
  handle : IO.FS.Handle
  context : Json
  worker : String
  parent : String

private structure State where
  initialized : Bool := false
  channel : Option Channel := none
  sequence : Nat := 0
  count : Nat := 0
  lastNs : Nat := 0
  stack : List Span := []
  finished : Bool := false

private initialize state : Option (Std.Mutex State) ← some <$> Std.Mutex.new {}

private def atomically (fallback : α) (action : Std.AtomicT State IO α) : IO α := do
  let some mutex := state | return fallback
  mutex.atomically action

private def diagnostic (message : String) : IO Unit := do
  -- Bypass Lean's command IO capture: telemetry diagnostics must not become
  -- elaborator messages or contaminate logical stdout/protocol output.
  try
    let stderr ← IO.FS.Handle.mk "/proc/self/fd/2" .append
    stderr.write s!"U01_TELEMETRY_ERROR: {message}\n".toUTF8
    stderr.flush
  catch _ => pure ()

private def stringField (j : Json) (name : String) : IO String := do
  let value ← IO.ofExcept (j.getObjValAs? String name)
  if value.isEmpty || (value.foldl (fun n c => n + if c.toNat > 65535 then 2 else 1) 0) > 4096 then throw <| IO.userError s!"invalid {name}"
  return value

private def setup : IO (Option Channel) := do
  let some raw ← IO.getEnv "SOLKEY_U01_TELEMETRY" | return none
  let context ← IO.ofExcept (Json.parse raw)
  unless (← IO.ofExcept (context.getObjValAs? Nat "schemaVersion")) == 1 do
    throw <| IO.userError "unknown U01 schema"
  for key in ["runId", "selectionId"] do discard <| stringField context key
  let mode ← stringField context "mode"
  unless mode == "fast" || mode == "certified" do throw <| IO.userError "invalid U01 mode"
  unless (← IO.getEnv "LEAN_NUM_THREADS") == some "1" do
    throw <| IO.userError "U01 Lean events require one thread"
  let directory : System.FilePath := ← stringField context "directory"
  unless directory.isAbsolute do throw <| IO.userError "absolute telemetry directory required"
  let parent ← stringField context "parentSpanId"
  let rawStat ← IO.FS.readFile "/proc/self/stat"
  let fields := ((rawStat.splitOn ")").getLast!).splitOn " " |>.filter (· != "")
  let some started := fields[19]? | throw <| IO.userError "worker start time unavailable"
  unless started.toNat?.isSome do throw <| IO.userError "invalid worker start time"
  let worker := s!"{(← IO.Process.getPID).toNat}:{started}"
  let handle ← IO.FS.Handle.mk (directory / (worker ++ ".jsonl")) .writeNew
  return some {handle, context, worker, parent}

private def ensure : Std.AtomicT State IO Unit := do
  unless (← get).initialized do
    modify fun s => {s with initialized := true}
    try
      let channel ← setup
      modify fun s => {s with channel}
    catch e => diagnostic e.toString

private def invalidate (e : IO.Error) : Std.AtomicT State IO Unit := do
  let s ← get
  if s.finished then
    if let some c := s.channel then
      try c.handle.write "U01_INVALID_AFTER_FINISH\n".toUTF8; c.handle.flush
      catch _ => pure ()
  modify fun s => {s with initialized := true, channel := none}
  diagnostic e.toString

private def emit (fields : List (String × Json)) : Std.AtomicT State IO Unit := do
  let s ← get
  let some c := s.channel | throw <| IO.userError "closed U01 stream"
  if s.finished then throw <| IO.userError "finished U01 stream"
  let now ← IO.monoNanosNow
  if now < s.lastNs then throw <| IO.userError "nonmonotonic U01 clock"
  let common := [("schemaVersion", toJson (1 : Nat)), ("workerId", toJson c.worker),
    ("sequence", toJson (s.sequence + 1)), ("monoNs", toJson (toString now)),
    ("clockId", toJson "lean-mono-nanos")]
  let mut identity := []
  for name in ["runId", "selectionId", "mode"] do
    identity := identity ++ [(name, ← IO.ofExcept (c.context.getObjVal? name))]
  let bytes := ((Json.mkObj (common ++ identity ++ fields)).compress ++ "\n").toUTF8
  if bytes.size > 65536 then throw <| IO.userError "oversized U01 telemetry record"
  c.handle.write bytes
  c.handle.flush
  modify fun s => {s with sequence := s.sequence + 1, lastNs := now}

private def beginPhase (phase : String) : IO (Option String) := atomically none do
  ensure
  let s ← get
  let some c := s.channel | return none
  try
    unless ["source-compile", "import-elaborate", "prepare", "walk", "close", "kernel",
      "audit", "native-prepare", "native-check", "overhead"].contains phase do
      throw <| IO.userError "unknown U01 phase"
    let span : Span := {
      id := s!"{c.worker}:{s.count + 1}"
      parent := (s.stack.head?.map (·.id)).getD c.parent
      phase := phase }
    emit [("event", toJson "begin"), ("spanId", toJson span.id),
      ("parentSpanId", toJson span.parent), ("phase", toJson phase), ("outcome", Json.null)]
    modify fun s => {s with stack := span :: s.stack, count := s.count + 1}
    return some span.id
  catch e => invalidate e; return none

private def endPhase (token : Option String) (ok : Bool) : IO Unit := atomically () do
  let some id := token | return
  let s ← get
  if s.channel.isNone then return
  try
    let some span := s.stack.head? | throw <| IO.userError "unbalanced U01 phase"
    unless span.id == id do throw <| IO.userError "unbalanced U01 phase"
    emit [("event", toJson "end"), ("spanId", toJson id),
      ("parentSpanId", toJson span.parent), ("phase", toJson span.phase),
      ("outcome", toJson (if ok then "ok" else "error"))]
    modify fun s => {s with stack := s.stack.tail}
  catch e => invalidate e

/-- Telemetry failure never replaces the action's result or exception. -/
def withPhase {m : Type → Type} [Monad m] [MonadLiftT IO m] [MonadFinally m]
    {α : Type} (phase : String) (action : m α) : m α := do
  let token ← liftM (beginPhase phase)
  let (result, _) ← tryFinally' action fun result => liftM (endPhase token result.isSome)
  return result

/-- Submission and completion waiting, retaining the existing kernel options.
Earlier pending work is drained before the span; full coverage still requires
all submission sites. This operation is opt-in and does not change heartbeats.
-/
def withKernel {m : Type → Type} [Monad m] [MonadLiftT IO m] [MonadFinally m]
    [MonadEnv m] [MonadLiftT BaseIO m] {α : Type} (action : m α) : m α := do
  let enabled ← liftM (atomically false do ensure; return (← get).channel.isSome)
  if !enabled then return ← action
  discard <| liftM <| IO.wait (← getEnv).checked
  withPhase "kernel" do
    let (result, _) ← tryFinally' action fun _ => do
      discard <| liftM <| IO.wait (← getEnv).checked
    return result

/-- Preserve `Lean.addAndCompile` ordering and compiler-error policy, while
measuring only submission/completion as kernel work. -/
def addAndCompile (decl : Declaration) (logCompileErrors : Bool := true) : CoreM Unit := do
  withKernel <| Lean.addDecl decl
  Lean.compileDecl decl (logErrors := logCompileErrors)

/-- Close producer events at the last generated command; supervisor owns exit. -/
def finish : IO Unit := atomically () do
  ensure
  let s ← get
  if s.channel.isNone then return
  try
    unless s.stack.isEmpty do throw <| IO.userError "unfinished U01 phase"
    emit [("event", toJson "finish"), ("lastSequence", toJson s.sequence),
      ("spanCount", toJson s.count), ("coverageId", toJson "u01-lean-hooks-v1-partial-command")]
    modify fun s => {s with finished := true}
  catch e => invalidate e

elab "#u01_telemetry_finish" : command => do
  Lean.Elab.Command.liftCoreM do
    let enabled ← liftM (atomically false do ensure; return (← get).channel.isSome)
    if enabled then discard <| IO.wait (← getEnv).checked
  liftM finish

end Solidity.U01Telemetry
