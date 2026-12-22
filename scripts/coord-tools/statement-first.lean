import Solidity.Goals

/-! Axiom-closure audit of the statement-first stubs, run by `statement-first.mjs closure`.

That script prepends one import per module that reaches an open or edited stub, and appends
`#stub_audit` with the open stub modules it found in the source. The audit fails when
* an `@[goal]` statement, or the proof a goal names, has `sorryAx` in its axiom closure
  (whatever status the goal's check module pins), or
* the modules under `Solidity.Goals.Stubs` using `sorryAx` are not the ones announced.
`#stub_type`, run after the old text of a stub, prints its theorem and a hash of the
elaborated type; `#stub_fixed` fails unless the edited module still declares that theorem
with that type. -/

namespace StatementFirst

open Lean Meta Elab Command

private def isStubModule (m : Name) : Bool := (`Solidity.Goals.Stubs).isPrefixOf m

/-- Does the type or value of `c` mention `sorryAx` itself, not through another constant? -/
private def direct (c : ConstantInfo) : Bool :=
  let hits (e : Expr) := e.getUsedConstants.contains ``sorryAx
  hits c.type || (c.value? (allowOpaque := true)).any hits

/-- Unfolds the matchers and auxiliary proofs Lean names itself: a helper lemma written above the
theorem can change which name the same statement gets. -/
private partial def unfoldAux (env : Environment) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => do
      guard (n.isInternalDetail && !isPrivateName n)
      let c ← env.find? n
      let v ← c.value? (allowOpaque := true)
      return unfoldAux env (v.instantiateLevelParams c.levelParams us)
    | _ => none

/-- The arguments as a dependent passes them: name and kind of each. -/
private def binders : Expr → List (Name × UInt64)
  | .forallE n _ b i => (n.eraseMacroScopes, Hashable.hash i) :: binders b
  | _ => []

/-- Hash of the elaborated type and of its leading binders' names and kinds; universe parameters
count by position. -/
private def typeHash (env : Environment) (c : ConstantInfo) : UInt64 :=
  let us := (List.range c.levelParams.length).map fun i => Level.param (.num `u i)
  let t := unfoldAux env (c.instantiateTypeLevelParams us)
  mixHash (mixHash t.hash (Hashable.hash (binders t)))
    (Hashable.hash (t.getUsedConstants.qsort Name.lt, c.levelParams.length))

elab "#stub_type" : command => do
  let env ← getEnv
  for (n, c) in env.constants.map₂.toList do
    if c matches .thmInfo _ then if direct c then logInfo m!"stub-type {n} {typeHash env c}"

elab "#stub_fixed " m:ident n:ident h:num : command => do
  let env ← getEnv
  let some c := env.find? n.getId | throwError "{m.getId}: the stub {n.getId} is gone; delete the file if nothing uses it"
  unless (env.getModuleIdxFor? n.getId).map (env.header.moduleNames[·.toNat]!) == some m.getId do
    throwError "{n.getId} is no longer declared in {m.getId}, its stub module"
  unless c matches .thmInfo _ do throwError "{n.getId} is no longer a theorem"
  unless (typeHash env c).toNat == h.getNat do
    throwError "{m.getId}: the statement of {n.getId} changed; dependents rely on it, so state the new form in a new stub"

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

end StatementFirst
