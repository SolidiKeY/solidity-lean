import Solidity.Goals

/-! Axiom-closure audit of the statement-first stubs, run by `statement-first.mjs closure`.

That script prepends one import per module that reaches an open stub, and appends
`#stub_audit` with the open stub modules it found in the source. The audit fails when
* an `@[goal]` statement, or the proof a goal names, has `sorryAx` in its axiom closure
  (whatever status the goal's check module pins), or
* the modules under `Solidity.Goals.Stubs` using `sorryAx` are not the ones announced. -/

open Lean Meta Elab Command

private def isStubModule (m : Name) : Bool := (`Solidity.Goals.Stubs).isPrefixOf m

/-- Does the type or value of `c` mention `sorryAx` itself, not through another constant? -/
private def direct (c : ConstantInfo) : Bool :=
  let hits (e : Expr) := e.getUsedConstants.contains ``sorryAx
  hits c.type || (c.value? (allowOpaque := true)).any hits

elab "#stub_audit" announced:ident* : command => do
  let env ← getEnv
  let mut stubs : Array (Name × Name) := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    if isStubModule m then
      for n in data.constNames do
        if (env.find? n).any direct then stubs := stubs.push (m, n)
  let found := stubs.map (·.1)
  for a in announced do
    unless found.contains a.getId do throwError "{a.getId} is announced open but uses no sorryAx"
  for m in found do
    unless announced.any (·.getId == m) do throwError "{m} uses sorryAx but its source shows no stub"
  let entries := Solidity.Goal.goalExt.getState env
  if entries.isEmpty then throwError "no @[goal] in the environment: nothing was audited"
  let targets := entries.flatMap fun e =>
    (#[e.decl, e.proof].filter env.contains).map fun n => (e, n)
  let closure (ns : Array Name) : CollectAxioms.State :=
    ((ns.forM CollectAxioms.collect).run env |>.run {}).2
  -- One shared walk decides; only a refusal walks again, to name the goals and stubs.
  if (closure (targets.map (·.2))).axioms.contains ``sorryAx then
    for (e, n) in targets do
      let s := closure #[n]
      if s.axioms.contains ``sorryAx then
        let via := (stubs.map (·.2)).filter s.visited.contains
        logError m!"goal {e.decl}: the axiom closure of {n} contains sorryAx, through {via.toList}"
  else
    let proofs := (entries.filter fun e => env.contains e.proof).size
    logInfo m!"{stubs.size} open stubs {(stubs.map (·.2)).toList}; {entries.size} goal statements and {
      proofs} named proofs are free of sorryAx"
