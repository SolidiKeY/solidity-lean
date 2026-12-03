import Solidity.Source.AssumptionV2.Provenance

/-! Local statement refusal origins in the existing typed Source machine.
The edges retain the invocation inputs and the state selecting each child.
They do not claim aggregate root-to-site provenance. -/
namespace Solidity.Source.AssumptionV2.Traversal

/-- Expose only the outer legacy recursive constructor. Retained child
syntax, signature evidence and continuation inputs are unchanged. -/
def statementHead {E R M k Γ Δ} : Stmt E R M k Γ Δ → Stmt E R M k Γ Δ
  | .legacy (.block body) => .block (.legacy body)
  | .legacy (.ifThen cond yes) => .ifThen cond (.legacy yes)
  | .legacy (.ifElse cond yes no) => .ifElse cond (.legacy yes) (.legacy no)
  | .legacy (.whileLoop cond body) => .whileLoop cond (.legacy body)
  | .legacy (.doWhile body cond) => .doWhile (.legacy body) cond
  | .legacy (.forLoop init cond post body) => .forLoop (.legacy init) cond post (.legacy body)
  | .legacy (.tryLibrary decl sig lib args ok cat) => .tryLibrary decl sig lib args (.legacy ok) (.legacy cat)
  | .legacy (.tryCall target decl sig args ok cbind cat) => .tryCall target decl sig args (.legacy ok) cbind (.legacy cat)
  | other => other

/-- Head exposure preserves the complete existing statement action for every
callback family, at the same predecessor horizon and with all inputs retained. -/
theorem statementHead_run {E R M k Γ Δ} (G : Glob E) (F : Fr) (n nps : Nat)
    (ph : Option (Continuation E)) (plan : FailureExecution.RuntimePlan) (known : Bool)
    (ops : StatementCalls E) (path : List Nat) (calls : List Decl)
    (s : Stmt E R M k Γ Δ) (locals : Locals E.layout Γ) :
    StatementStep.run G F n nps ph plan known ops path calls (statementHead s) locals =
      StatementStep.run G F n nps ph plan known ops path calls s locals := by
  cases s
  case legacy s => cases s <;> rfl
  all_goals rfl

/-- Exposing a block through a legacy wrapper costs no additional fuel. -/
inductive StatementBlock {E R M k Γ Δ} : Stmt E R M k Γ Γ → Items E R M k Γ Δ → Prop where
  | decorated (body : Items E R M k Γ Δ) : StatementBlock (.block body) body
  | legacy (body : RItems E R M k Γ Δ) : StatementBlock (.legacy (.block body)) (.legacy body)

/-- The selected branch inputs, including the optional legacy else arm. -/
inductive StatementBranch {E R M k Γ Δ Θ} : Stmt E R M k Γ Γ →
    RExpr E Γ .bool → Stmt E R M k Γ Δ → Option (Stmt E R M k Γ Θ) → Prop where
  | ifThen (cond : RExpr E Γ .bool) (yes : Stmt E R M k Γ Δ) :
      StatementBranch (.ifThen cond yes) cond yes none
  | ifElse (cond : RExpr E Γ .bool) (yes : Stmt E R M k Γ Δ) (no : Stmt E R M k Γ Θ) :
      StatementBranch (.ifElse cond yes no) cond yes (some no)
  | legacyThen (cond : RExpr E Γ .bool) (yes : RStmt E R M k Γ Δ) :
      StatementBranch (.legacy (.ifThen cond yes)) cond (.legacy yes) none
  | legacyElse (cond : RExpr E Γ .bool) (yes : RStmt E R M k Γ Δ) (no : RStmt E R M k Γ Θ) :
      StatementBranch (.legacy (.ifElse cond yes no)) cond (.legacy yes) (some (.legacy no))

/-- For entry delegates iteration to the existing loop invocation. -/
inductive StatementFor {E R M l u Γ Δ Θ} : Stmt E R M ⟨l,u⟩ Γ Γ →
    Stmt E R M ⟨true,u⟩ Γ Δ → ROptBool E Δ → ROptExpr E Δ → Stmt E R M ⟨true,u⟩ Δ Θ → Prop where
  | decorated (init : Stmt E R M ⟨true,u⟩ Γ Δ) cond post (body : Stmt E R M ⟨true,u⟩ Δ Θ) :
      StatementFor (.forLoop init cond post body) init cond post body
  | legacy (init : RStmt E R M ⟨true,u⟩ Γ Δ) cond post (body : RStmt E R M ⟨true,u⟩ Δ Θ) :
      StatementFor (.legacy (.forLoop init cond post body)) (.legacy init) cond post (.legacy body)

/-- Legacy exposure preserves the body, while recursive calls use the
helper's decorated loop constructor. -/
inductive StatementWhile {E R M l u Γ Δ} : Stmt E R M ⟨l,u⟩ Γ Γ →
    RExpr E Γ .bool → Stmt E R M ⟨true,u⟩ Γ Δ → Prop where
  | decorated cond (body : Stmt E R M ⟨true,u⟩ Γ Δ) :
      StatementWhile (.whileLoop cond body) cond body
  | legacy cond (body : RStmt E R M ⟨true,u⟩ Γ Δ) :
      StatementWhile (.legacy (.whileLoop cond body)) cond (.legacy body)

/-- Only normal restoration or continue selects a subsequent loop visit. -/
inductive StatementResume {E : Env} {Γ Δ} : Out E.layout Γ Δ → Locals E.layout Γ → Prop where
  | normal (locals : Locals E.layout Δ) (next : Locals E.layout Γ)
      (restoration : locals.restore Γ = .ok next) : StatementResume (.normal locals) next
  | cont (locals : Locals E.layout Γ) : StatementResume (.cont locals) locals

/-- Primitive expression visits retain conversion and return evidence in the parent. -/
inductive StatementExpression {E R M k Γ} : {Δ : RCtx} → Stmt E R M k Γ Δ →
    {τ : STy} → RExpr E Γ τ → Prop where
  | expr {τ} (e : RExpr E Γ τ) :
      StatementExpression (.legacy (.expr e) : Stmt E R M k Γ Γ) e
  | declInit {σ τ} (e : RExpr E Γ σ) (compat : σ.implicit E.isBase E.mapFree τ = true) :
      StatementExpression (.legacy (.declInit e compat) : Stmt E R M k Γ (τ :: Γ)) e
  | declTuple {σs} (slots : List (Option STy)) (e : RExpr E Γ (.tuple σs))
      (compat : slotsFit E.isBase E.mapFree slots σs = true) :
      StatementExpression (.legacy (.declTuple slots e compat) : Stmt E R M k Γ (pushTys slots Γ)) e
  | retVal {σ τ} (rets : R = [τ]) (e : RExpr E Γ σ) (compat : σ.implicit E.isBase E.mapFree τ = true) :
      StatementExpression (.legacy (.retVal rets e compat) : Stmt E R M k Γ Γ) e

/-- The converted child precedes return storage, encoding, logging and reversion. -/
inductive StatementConverted {E R M k Γ} : {Δ : RCtx} → Stmt E R M k Γ Δ →
    {ps : List STy} → RConvArgs E Γ ps → Prop where
  | retTuple (args : RConvArgs E Γ R) :
      StatementConverted (.legacy (.retTuple args) : Stmt E R M k Γ Γ) args
  | emit {ps} (decl : Decl) (sig : decl.paramTys E = some ps) (args : RConvArgs E Γ ps) :
      StatementConverted (.legacy (.emit decl sig args) : Stmt E R M k Γ Γ) args
  | revertError {ps} (decl : Decl) (sig : decl.paramTys E = some ps) (args : RConvArgs E Γ ps) :
      StatementConverted (.legacy (.revertError decl sig args) : Stmt E R M k Γ Γ) args

/-- These constructors perform only ordinary Source work, including all error exits. -/
inductive StatementTerminal {E R M} : {k : SCtx} → {Γ Δ : RCtx} → Stmt E R M k Γ Δ → Prop where
  | declVar {k Γ} (τ : STy) : StatementTerminal (.legacy (.declVar τ) : Stmt E R M k Γ (τ :: Γ))
  | skip {k Γ} : StatementTerminal (.legacy .skip : Stmt E R M k Γ Γ)
  | brk {u Γ} : StatementTerminal (.legacy .brk : Stmt E R M ⟨true,u⟩ Γ Γ)
  | cont {u Γ} : StatementTerminal (.legacy .cont : Stmt E R M ⟨true,u⟩ Γ Γ)
  | ret {k Γ} (rets : R = []) : StatementTerminal (.legacy (.ret rets) : Stmt E R M k Γ Γ)
  | rethrow {k Γ} (index : Idx Γ (.bytes .memory)) :
      StatementTerminal (.legacy (.rethrow index) : Stmt E R M k Γ Γ)

/-- Legacy primitive constructor classification retains every original typed argument. -/
inductive StatementPrimitive {E R M k Γ Δ} (parent : Stmt E R M k Γ Δ) : Prop where
  | expression {τ} (e : RExpr E Γ τ) (shape : StatementExpression parent e) : StatementPrimitive parent
  | converted {ps} (args : RConvArgs E Γ ps) (shape : StatementConverted parent args) : StatementPrimitive parent
  | terminal (shape : StatementTerminal parent) : StatementPrimitive parent

/-- The actual target expression and contract read inside the caller scope. -/
structure CallTarget {E Γ dn} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls) (target : RExpr E Γ (.contract dn)) (start : State E Γ) where
  value : RVal E.layout (.contract dn)
  address : Roadmap.Address
  evaluated : State E Γ
  readState : State E Γ
  evaluation : ((family G program plan n).expression F known (path ++ [0]) calls target).run start = (.ok value, evaluated)
  read : (AM.lift (getV value)).run evaluated = (.ok (.contract address), readState)

/-- Encoding, account lookup and the hoisted state read precede the code gate.
This record contains run equations, not an alternative evaluator. -/
structure CallReady {E Γ dn ps} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls) (target : RExpr E Γ (.contract dn)) (args : RConvArgs E Γ ps)
    (start : State E Γ) extends CallTarget G program plan n F known path calls target start where
  argv : Vals E.layout ps
  encoded : Roadmap.Bytes
  foundInstance : Option String
  snapshot : St E
  arguments : State E Γ
  encodedState : State E Γ
  instanceState : State E Γ
  readyState : State E Γ
  converted : ((family G program plan n).converted F known (path ++ [1]) calls args).run readState = (.ok argv, arguments)
  encoding : (AM.lift (encodeVals F n false argv.toR)).run arguments = (.ok encoded, encodedState)
  lookup : (AM.lift (instanceAt G address)).run encodedState = (.ok foundInstance, instanceState)
  stateRead : (AM.lift Solidity.Source.EM.st).run instanceState = (.ok snapshot, readyState)
  code : (foundInstance.isNone && !G.hasCode snapshot.events address) = false

/-- Actual predecessor calls selected by statement execution. -/
inductive StatementEdge {E} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) : Config E → Config E → Prop where
  | guard {R M k Γ Δ} (n F known path calls nps ph) (guard : Guard E Γ)
      (next : Stmt E R M k Γ Δ) (locals : Locals E.layout Γ) (before : State E []) :
      StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps ph (.assume guard next) locals) before)
        (Config.of n (.expression F known (path ++ [0]) calls guard.expression) (locals, before.2))
  | next {R M k Γ Δ} (n F known path calls nps ph) (guard : Guard E Γ)
      (next : Stmt E R M k Γ Δ) (locals afterLocals : Locals E.layout Γ)
      (before after : State E [])
      (prior : (AM.sub locals (AM.check (((family G program plan n).blockCalls known).boolean F (path ++ [0]) calls)
        (point G plan F known nps ph path calls (.statement guard next)))).run before =
          (.ok ((), afterLocals), after)) :
      StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps ph (.assume guard next) locals) before)
        (Config.of n (.statement F known (path ++ [1]) calls nps ph next afterLocals) after)

  | block {R M k Γ Δ} (n F known path calls nps ph)
      (parent : Stmt E R M k Γ Γ) (body : Items E R M k Γ Δ)
      (shape : StatementBlock parent body) (locals : Locals E.layout Γ) (before : State E []) :
      StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps ph parent locals) before)
        (Config.of n (.items F known (path ++ [0]) calls nps ph body locals) before)

  | condition {R M k Γ Δ Θ} (n F known path calls nps ph)
      (parent : Stmt E R M k Γ Γ) (cond : RExpr E Γ .bool)
      (yes : Stmt E R M k Γ Δ) (no : Option (Stmt E R M k Γ Θ))
      (shape : StatementBranch parent cond yes no) (locals : Locals E.layout Γ) (before : State E []) :
      StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps ph parent locals) before)
        (Config.of n (.expression F known (path ++ [0]) calls cond) (locals, before.2))
  | yes {R M k Γ Δ Θ} (n F known path calls nps ph)
      (parent : Stmt E R M k Γ Γ) (cond : RExpr E Γ .bool)
      (yes : Stmt E R M k Γ Δ) (no : Option (Stmt E R M k Γ Θ))
      (shape : StatementBranch parent cond yes no)
      (locals next : Locals E.layout Γ) (value : RVal E.layout .bool)
      (before middle after : State E [])
      (prior : (AM.sub locals ((family G program plan n).expression F known (path ++ [0]) calls cond)).run before =
        (.ok (value, next), middle))
      (read : (AM.lift (Solidity.Source.getV value)).run middle = (.ok (.bool true), after)) :
      StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps ph parent locals) before)
        (Config.of n (.statement F known (path ++ [1]) calls nps ph yes next) after)
  | no {R M k Γ Δ Θ} (n F known path calls nps ph)
      (parent : Stmt E R M k Γ Γ) (cond : RExpr E Γ .bool)
      (yes : Stmt E R M k Γ Δ) (no : Stmt E R M k Γ Θ)
      (shape : StatementBranch parent cond yes (some no))
      (locals next : Locals E.layout Γ) (value : RVal E.layout .bool)
      (readValue : Val E.layout .bool) (notTrue : readValue ≠ .bool true)
      (before middle after : State E [])
      (prior : (AM.sub locals ((family G program plan n).expression F known (path ++ [0]) calls cond)).run before =
        (.ok (value, next), middle))
      (read : (AM.lift (Solidity.Source.getV value)).run middle = (.ok readValue, after)) :
      StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps ph parent locals) before)
        (Config.of n (.statement F known (path ++ [2]) calls nps ph no next) after)

  | forInit {R M l u Γ Δ Θ} (n F known path calls nps ph)
      (parent : Stmt E R M ⟨l,u⟩ Γ Γ) (init : Stmt E R M ⟨true,u⟩ Γ Δ) cond post
      (body : Stmt E R M ⟨true,u⟩ Δ Θ) (shape : StatementFor parent init cond post body)
      (locals : Locals E.layout Γ) (before : State E []) :
      StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps ph parent locals) before)
        (Config.of n (.statement F known (path ++ [0]) calls nps ph init locals) before)
  | forLoop {R M l u Γ Δ Θ} (n F known path calls nps ph)
      (parent : Stmt E R M ⟨l,u⟩ Γ Γ) (init : Stmt E R M ⟨true,u⟩ Γ Δ) cond post
      (body : Stmt E R M ⟨true,u⟩ Δ Θ) (shape : StatementFor parent init cond post body)
      (locals : Locals E.layout Γ) (next : Locals E.layout Δ) (before after : State E [])
      (prior : ((family G program plan n).statement F known (path ++ [0]) calls nps ph init locals).run before =
        (.ok (.normal next), after)) :
      StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps ph parent locals) before)
        (Config.of n (.loop F known (path ++ [1]) calls nps ph cond post body next) after)

  | whileCondition {R M l u Γ Δ n F known path calls nps ph}
      {parent : Stmt E R M ⟨l,u⟩ Γ Γ} {cond : RExpr E Γ .bool}
      {body : Stmt E R M ⟨true,u⟩ Γ Δ} {locals : Locals E.layout Γ} {before : State E []}
      (shape : StatementWhile parent cond body) :
      StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps ph parent locals) before)
        (Config.of n (.expression F known (path ++ [0]) calls cond) (locals, before.2))
  | whileBody {R M l u Γ Δ n F known path calls nps ph}
      {parent : Stmt E R M ⟨l,u⟩ Γ Γ} {cond : RExpr E Γ .bool} {body : Stmt E R M ⟨true,u⟩ Γ Δ}
      {locals next : Locals E.layout Γ} {value : RVal E.layout .bool} {before middle after : State E []}
      (shape : StatementWhile parent cond body)
      (prior : (AM.sub locals ((family G program plan n).expression F known (path ++ [0]) calls cond)).run before =
        (.ok (value, next), middle))
      (read : (AM.lift (Solidity.Source.getV value)).run middle = (.ok (.bool true), after)) :
      StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps ph parent locals) before)
        (Config.of n (.statement F known (path ++ [1]) calls nps ph body next) after)
  | whileAgain {R M l u Γ Δ n F known path calls nps ph}
      {parent : Stmt E R M ⟨l,u⟩ Γ Γ} {cond : RExpr E Γ .bool} {body : Stmt E R M ⟨true,u⟩ Γ Δ}
      {locals next restored : Locals E.layout Γ} {value : RVal E.layout .bool}
      {out : Out E.layout Γ Δ} {before middle after afterBody : State E []}
      (shape : StatementWhile parent cond body)
      (prior : (AM.sub locals ((family G program plan n).expression F known (path ++ [0]) calls cond)).run before =
        (.ok (value, next), middle))
      (read : (AM.lift (Solidity.Source.getV value)).run middle = (.ok (.bool true), after))
      (bodyRun : ((family G program plan n).statement F known (path ++ [1]) calls nps ph body next).run after =
        (.ok out, afterBody)) (resumed : StatementResume out restored) :
      StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps ph parent locals) before)
        (Config.of n (.statement F known path calls nps ph (.whileLoop (l := l) cond body) restored) afterBody)

  | doBody {R M l u Γ Δ n F known path calls nps ph}
      {parent : Stmt E R M ⟨l,u⟩ Γ Γ} {body : Stmt E R M ⟨true,u⟩ Γ Δ}
      {cond : RExpr E Γ .bool} {locals : Locals E.layout Γ} {before : State E []}
      (shape : statementHead parent = .doWhile body cond) :
      StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps ph parent locals) before)
        (Config.of n (.statement F known (path ++ [0]) calls nps ph body locals) before)
  | doCondition {R M l u Γ Δ n F known path calls nps ph}
      {parent : Stmt E R M ⟨l,u⟩ Γ Γ} {body : Stmt E R M ⟨true,u⟩ Γ Δ}
      {cond : RExpr E Γ .bool} {locals restored : Locals E.layout Γ}
      {out : Out E.layout Γ Δ} {before afterBody : State E []}
      (shape : statementHead parent = .doWhile body cond)
      (bodyRun : ((family G program plan n).statement F known (path ++ [0]) calls nps ph body locals).run before =
        (.ok out, afterBody)) (resumed : StatementResume out restored) :
      StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps ph parent locals) before)
        (Config.of n (.expression F known (path ++ [1]) calls cond) (restored, afterBody.2))
  | doAgain {R M l u Γ Δ n F known path calls nps ph}
      {parent : Stmt E R M ⟨l,u⟩ Γ Γ} {body : Stmt E R M ⟨true,u⟩ Γ Δ}
      {cond : RExpr E Γ .bool} {locals restored next : Locals E.layout Γ}
      {value : RVal E.layout .bool} {out : Out E.layout Γ Δ}
      {before afterBody middle after : State E []}
      (shape : statementHead parent = .doWhile body cond)
      (bodyRun : ((family G program plan n).statement F known (path ++ [0]) calls nps ph body locals).run before =
        (.ok out, afterBody)) (resumed : StatementResume out restored)
      (prior : (AM.sub restored ((family G program plan n).expression F known (path ++ [1]) calls cond)).run afterBody =
        (.ok (value, next), middle))
      (read : (AM.lift (Solidity.Source.getV value)).run middle = (.ok (.bool true), after)) :
      StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps ph parent locals) before)
        (Config.of n (.statement F known path calls nps ph (.doWhile (l := l) body cond) next) after)

  | primitiveExpression {R M k Γ Δ τ n F known path calls nps ph}
      {parent : Stmt E R M k Γ Δ} {e : RExpr E Γ τ}
      {locals : Locals E.layout Γ} {before : State E []} (shape : StatementExpression parent e) :
      StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps ph parent locals) before)
        (Config.of n (.expression F known (path ++ [0]) calls e) (locals, before.2))
  | primitiveConverted {R M k Γ Δ ps n F known path calls nps ph}
      {parent : Stmt E R M k Γ Δ} {args : RConvArgs E Γ ps}
      {locals : Locals E.layout Γ} {before : State E []} (shape : StatementConverted parent args) :
      StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps ph parent locals) before)
        (Config.of n (.converted F known (path ++ [0]) calls args) (locals, before.2))

  | placeholderLegacy {R M k Γ n F known path calls nps} {cont : Continuation E} {permit : M = true}
      {locals : Locals E.layout Γ} {before afterRead : State E []} {snapshot : St E}
      {current : Locals E.layout cont.body.locals}
      (read : (AM.lift Solidity.Source.EM.st).run before = (.ok snapshot, afterRead))
      (frame : snapshot.fnLocals = ⟨cont.body.locals, current⟩) (pipeline : G.pipeline = .legacy) :
      StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps (some cont)
          (.legacy (.placeholder permit) : Stmt E R M k Γ Γ) locals) before)
        (Config.of n (.modifiers F known cont.body cont.decorated cont.rest current
          cont.bodyPath cont.modsPath cont.calls) afterRead)
  | placeholderViaIR {R M k Γ n F known path calls nps} {cont : Continuation E} {permit : M = true}
      {locals : Locals E.layout Γ} {before afterRead afterInit : State E []} {snapshot : St E}
      {current initialized : Locals E.layout cont.body.locals}
      (read : (AM.lift Solidity.Source.EM.st).run before = (.ok snapshot, afterRead))
      (frame : snapshot.fnLocals = ⟨cont.body.locals, current⟩) (pipeline : G.pipeline = .viaIR)
      (zeroed : (AM.lift (Solidity.Source.zeroInner n cont.body.rs.length cont.orig)).run afterRead =
        (.ok initialized, afterInit)) :
      StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps (some cont)
          (.legacy (.placeholder permit) : Stmt E R M k Γ Γ) locals) before)
        (Config.of n (.modifiers F known cont.body cont.decorated cont.rest initialized
          cont.bodyPath cont.modsPath cont.calls) afterInit)

  | libraryArguments {R M k Γ Δ Θ ps rs n F known path calls nps ph}
      {parent : Stmt E R M k Γ Γ} {decl : Decl} {sig : decl.fnSig E = some (ps,rs)}
      {boundary : libraryBoundary ps rs = true} {args : RConvArgs E Γ ps}
      {ok : Items E R M k (rs.reverseAux Γ) Δ} {cat : Items E R M k (.string .memory :: Γ) Θ}
      {locals : Locals E.layout Γ} {before : State E []}
      (shape : statementHead parent = .tryLibrary decl sig boundary args ok cat)
      : StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps ph parent locals) before)
        (Config.of n (.converted F known (path ++ [0]) calls args) (locals,before.2))
  | libraryCall {R M k Γ Δ Θ ps rs n F known path calls nps ph}
      {parent : Stmt E R M k Γ Γ} {decl : Decl} {sig : decl.fnSig E = some (ps,rs)}
      {boundary : libraryBoundary ps rs = true} {args : RConvArgs E Γ ps}
      {ok : Items E R M k (rs.reverseAux Γ) Δ} {cat : Items E R M k (.string .memory :: Γ) Θ}
      {locals next : Locals E.layout Γ} {argv : Vals E.layout ps} {before afterArgs : State E []}
      (shape : statementHead parent = .tryLibrary decl sig boundary args ok cat)
      (prior : (AM.sub locals ((family G program plan n).converted F known (path ++ [0]) calls args)).run before =
        (.ok (argv,next), afterArgs))
      : StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps ph parent locals) before)
        (Config.of n (.library F (path ++ [1]) calls decl argv rs) afterArgs)
  | libraryOk {R M k Γ Δ Θ ps rs n F known path calls nps ph}
      {parent : Stmt E R M k Γ Γ} {decl : Decl} {sig : decl.fnSig E = some (ps,rs)}
      {boundary : libraryBoundary ps rs = true} {args : RConvArgs E Γ ps}
      {ok : Items E R M k (rs.reverseAux Γ) Δ} {cat : Items E R M k (.string .memory :: Γ) Θ}
      {locals next : Locals E.layout Γ} {argv : Vals E.layout ps} {values : Vals E.layout rs}
      {before afterArgs afterCall : State E []}
      (shape : statementHead parent = .tryLibrary decl sig boundary args ok cat)
      (prior : (AM.sub locals ((family G program plan n).converted F known (path ++ [0]) calls args)).run before =
        (.ok (argv,next), afterArgs))
      (called : ((family G program plan n).library F (path ++ [1]) calls decl argv rs).run afterArgs =
        (.ok (.ok values), afterCall)) :
      StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps ph parent locals) before)
        (Config.of n (.items F known (path ++ [2]) calls nps ph ok (values.onto next)) afterCall)
  | libraryCatch {R M k Γ Δ Θ ps rs n F known path calls nps ph}
      {parent : Stmt E R M k Γ Γ} {decl : Decl} {sig : decl.fnSig E = some (ps,rs)}
      {boundary : libraryBoundary ps rs = true} {args : RConvArgs E Γ ps}
      {ok : Items E R M k (rs.reverseAux Γ) Δ} {cat : Items E R M k (.string .memory :: Γ) Θ}
      {locals next : Locals E.layout Γ} {argv : Vals E.layout ps} {data message : Roadmap.Bytes}
      {text : Val E.layout (.string .memory)} {before afterArgs afterCall afterAlloc : State E []}
      (shape : statementHead parent = .tryLibrary decl sig boundary args ok cat)
      (prior : (AM.sub locals ((family G program plan n).converted F known (path ++ [0]) calls args)).run before =
        (.ok (argv,next), afterArgs))
      (called : ((family G program plan n).library F (path ++ [1]) calls decl argv rs).run afterArgs =
        (.ok (.error data), afterCall)) (decoded : errorStringBytes data = some message)
      (allocated : (AM.lift (allocRef (Data.string (D := E.layout) (l := .memory) message))).run afterCall =
        (.ok text, afterAlloc)) :
      StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps ph parent locals) before)
        (Config.of n (.items F known (path ++ [3]) calls nps ph cat (.cons text next)) afterAlloc)

  | callTarget {R M k Γ Δ Θ dn ps rs n F known path calls nps ph}
      {parent : Stmt E R M k Γ Γ} {target : RExpr E Γ (.contract dn)}
      {decl : Decl} {sig : decl.fnSig E = some (ps,rs)} {args : RConvArgs E Γ ps}
      {ok : Items E R M k (rs.reverseAux Γ) Δ} {cbind : Bool} {cat : Items E R M k (catchCtx cbind Γ) Θ}
      {locals : Locals E.layout Γ} {before : State E []}
      (shape : statementHead parent = .tryCall target decl sig args ok cbind cat) :
      StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps ph parent locals) before)
        (Config.of n (.expression F known (path ++ [0]) calls target) (locals,before.2))
  | callArguments {R M k Γ Δ Θ dn ps rs n F known path calls nps ph}
      {parent : Stmt E R M k Γ Γ} {target : RExpr E Γ (.contract dn)}
      {decl : Decl} {sig : decl.fnSig E = some (ps,rs)} {args : RConvArgs E Γ ps}
      {ok : Items E R M k (rs.reverseAux Γ) Δ} {cbind : Bool} {cat : Items E R M k (catchCtx cbind Γ) Θ}
      {locals : Locals E.layout Γ} {before : State E []}
      {preceding : CallTarget G program plan n F known path calls target (locals,before.2)}
      (shape : statementHead parent = .tryCall target decl sig args ok cbind cat) :
      StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps ph parent locals) before)
        (Config.of n (.converted F known (path ++ [1]) calls args) preceding.readState)
  | callAddress {R M k Γ Δ Θ dn ps rs n F known path calls nps ph}
      {parent : Stmt E R M k Γ Γ} {target : RExpr E Γ (.contract dn)}
      {decl : Decl} {sig : decl.fnSig E = some (ps,rs)} {args : RConvArgs E Γ ps}
      {ok : Items E R M k (rs.reverseAux Γ) Δ} {cbind : Bool} {cat : Items E R M k (catchCtx cbind Γ) Θ}
      {locals : Locals E.layout Γ} {before : State E []}
      {ready : CallReady G program plan n F known path calls target args (locals,before.2)}
      (shape : statementHead parent = .tryCall target decl sig args ok cbind cat) :
      StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps ph parent locals) before)
        (Config.of n (.address F (path ++ [2]) calls ready.address ⟨0, by decide⟩
          (G.selector (sigOf E.layout decl.name (match decl.fnSig E with | some (ps,_) => ps | none => [])) ++ ready.encoded)
          (decl.fnMut == some .view || decl.fnMut == some .pure)) (L0 E,ready.readyState.2))
  | callOk {R M k Γ Δ Θ dn ps rs n F known path calls nps ph}
      {parent : Stmt E R M k Γ Γ} {target : RExpr E Γ (.contract dn)}
      {decl : Decl} {sig : decl.fnSig E = some (ps,rs)} {args : RConvArgs E Γ ps}
      {ok : Items E R M k (rs.reverseAux Γ) Δ} {cbind : Bool} {cat : Items E R M k (catchCtx cbind Γ) Θ}
      {locals : Locals E.layout Γ} {before : State E []}
      {ready : CallReady G program plan n F known path calls target args (locals,before.2)} {data : Roadmap.Bytes} {afterAddress : State E []}
      (shape : statementHead parent = .tryCall target decl sig args ok cbind cat)
      (called : ((family G program plan n).address F (path ++ [2]) calls ready.address ⟨0, by decide⟩
        (G.selector (sigOf E.layout decl.name (match decl.fnSig E with | some (ps,_) => ps | none => [])) ++ ready.encoded)
        (decl.fnMut == some .view || decl.fnMut == some .pure)).run (L0 E,ready.readyState.2) = (.ok (.success data), afterAddress))
      {values : Vals E.layout rs} {afterDecode : State E []}
      (length : ¬ data.length < 32 * rs.length)
      (decoded : (AM.lift (Solidity.Source.EM.lift (decodeVals E.layout data rs 0))).run
        (before.1,afterAddress.2) = (.ok values,afterDecode)) :
      StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps ph parent locals) before)
        (Config.of n (.items F known (path ++ [3]) calls nps ph ok (values.onto ready.readyState.1)) afterDecode)
  | callCatchBound {R M k Γ Δ Θ dn ps rs n F known path calls nps ph}
      {parent : Stmt E R M k Γ Γ} {target : RExpr E Γ (.contract dn)}
      {decl : Decl} {sig : decl.fnSig E = some (ps,rs)} {args : RConvArgs E Γ ps}
      {ok : Items E R M k (rs.reverseAux Γ) Δ}  {cat : Items E R M k (catchCtx true Γ) Θ}
      {locals : Locals E.layout Γ} {before : State E []}
      {ready : CallReady G program plan n F known path calls target args (locals,before.2)} {data : Roadmap.Bytes} {afterAddress : State E []}
      (shape : statementHead parent = .tryCall target decl sig args ok true cat)
      (called : ((family G program plan n).address F (path ++ [2]) calls ready.address ⟨0, by decide⟩
        (G.selector (sigOf E.layout decl.name (match decl.fnSig E with | some (ps,_) => ps | none => [])) ++ ready.encoded)
        (decl.fnMut == some .view || decl.fnMut == some .pure)).run (L0 E,ready.readyState.2) = (.ok (.revert data), afterAddress))
      {ref : Val E.layout (.bytes .memory)} {afterAlloc : State E []}
      (allocated : (AM.lift (allocRef (Data.bytes (D := E.layout) (l := .memory) data))).run
        (before.1,afterAddress.2) = (.ok ref,afterAlloc)) :
      StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps ph parent locals) before)
        (Config.of n (.items F known (path ++ [4]) calls nps ph cat (.cons ref ready.readyState.1)) afterAlloc)
  | callCatchUnbound {R M k Γ Δ Θ dn ps rs n F known path calls nps ph}
      {parent : Stmt E R M k Γ Γ} {target : RExpr E Γ (.contract dn)}
      {decl : Decl} {sig : decl.fnSig E = some (ps,rs)} {args : RConvArgs E Γ ps}
      {ok : Items E R M k (rs.reverseAux Γ) Δ}  {cat : Items E R M k (catchCtx false Γ) Θ}
      {locals : Locals E.layout Γ} {before : State E []}
      {ready : CallReady G program plan n F known path calls target args (locals,before.2)} {data : Roadmap.Bytes} {afterAddress : State E []}
      (shape : statementHead parent = .tryCall target decl sig args ok false cat)
      (called : ((family G program plan n).address F (path ++ [2]) calls ready.address ⟨0, by decide⟩
        (G.selector (sigOf E.layout decl.name (match decl.fnSig E with | some (ps,_) => ps | none => [])) ++ ready.encoded)
        (decl.fnMut == some .view || decl.fnMut == some .pure)).run (L0 E,ready.readyState.2) = (.ok (.revert data), afterAddress))
      : StatementEdge G program plan
        (Config.of (n+1) (.statement F known path calls nps ph parent locals) before)
        (Config.of n (.items F known (path ++ [4]) calls nps ph cat ready.readyState.1) (before.1,afterAddress.2))

theorem StatementEdge.fuel {E G program plan} {parent child : Config E}
    (edge : StatementEdge G program plan parent child) : child.fuel + 1 = parent.fuel := by
  cases edge <;> rfl

/-- Creation retains the false guard's prefix state and path; propagation
retains the same receipt at the actual predecessor-call fuel and successor state. -/
theorem statement_assume_origin {E R M k Γ Δ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls nps ph) (guard : Guard E Γ)
    (next : Stmt E R M k Γ Δ) (locals : Locals E.layout Γ) (before : State E []) (receipt : Refusal E)
    (refused : (Config.of (n+1) (.statement F known path calls nps ph (.assume guard next) locals) before).Refused G program plan receipt) :
    Leaf G program plan (Config.of (n+1) (.statement F known path calls nps ph (.assume guard next) locals) before) receipt ∨
    ∃ child, StatementEdge G program plan
      (Config.of (n+1) (.statement F known path calls nps ph (.assume guard next) locals) before) child ∧
      child.Refused G program plan receipt := by
  rcases bind_origin _ _ before receipt refused with head | ⟨⟨token, afterLocals⟩, after, prior, tail⟩
  · have checked := sub_origin locals _ before receipt head
    rcases AM.check_origin _ _ (locals, before.2) receipt checked with nested | created
    · rcases nested with ⟨after, evaluation⟩
      exact .inr ⟨_, .guard n F known path calls nps ph guard next locals before,
        boolean_origin _ _ _ _ _ _ _ (congrArg Prod.fst evaluation)⟩
    · rcases created with ⟨after, evaluation, same⟩
      subst receipt
      exact .inl (.statement n F known path calls nps ph guard next locals before after evaluation)
  · cases token
    exact .inr ⟨_, .next n F known path calls nps ph guard next locals afterLocals before after prior, tail⟩

/-- Ordinary Source actions cannot create assumption refusals. -/
private theorem lift_not_refused {E Γ α} (action : Solidity.Source.EM E Γ α)
    (before : State E Γ) (receipt : Refusal E) :
    ¬ ((AM.lift action).run before).1 = .error (.refused receipt) :=
  (RefusalInvariant.lift (P := fun _ => False) action) before receipt

/-- Block closure is ordinary Source work, so refusal comes from its actual
items child, at the same state and one less unit of call fuel. -/
theorem statement_block_origin {E R M k Γ Δ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls nps ph)
    (parent : Stmt E R M k Γ Γ) (body : Items E R M k Γ Δ) (shape : StatementBlock parent body)
    (locals : Locals E.layout Γ) (before : State E []) (receipt : Refusal E)
    (refused : (Config.of (n+1) (.statement F known path calls nps ph parent locals) before).Refused G program plan receipt) :
    ∃ child, StatementEdge G program plan
      (Config.of (n+1) (.statement F known path calls nps ph parent locals) before) child ∧
      child.Refused G program plan receipt := by
  have actual : ((StatementStep.block ((family G program plan n).statementCalls known)
      F nps ph path calls body locals).run before).1 = .error (.refused receipt) := by
    cases shape <;> exact refused
  rcases bind_origin _ _ before receipt actual with head | ⟨out, after, prior, tail⟩
  · exact ⟨_, .block n F known path calls nps ph parent body shape locals before, head⟩
  · exact False.elim (lift_not_refused _ after receipt tail)

private theorem close_origin {E Γ Δ} (action : AM E [] (Out E.layout Γ Δ))
    (before : State E []) (receipt : Refusal E)
    (refused : ((do AM.lift (Solidity.Source.EM.lift (← action).close)).run before).1 =
      .error (.refused receipt)) :
    (action.run before).1 = .error (.refused receipt) := by
  rcases bind_origin _ _ before receipt refused with head | ⟨out, after, prior, tail⟩
  · exact head
  · exact False.elim (lift_not_refused _ after receipt tail)

/-- The selected arm is witnessed by the actual condition evaluation and value
read. Both decorated and legacy branches use the same predecessor callbacks. -/
theorem statement_branch_origin {E R M k Γ Δ Θ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls nps ph)
    (parent : Stmt E R M k Γ Γ) (cond : RExpr E Γ .bool)
    (yes : Stmt E R M k Γ Δ) (no : Option (Stmt E R M k Γ Θ))
    (shape : StatementBranch parent cond yes no)
    (locals : Locals E.layout Γ) (before : State E []) (receipt : Refusal E)
    (refused : (Config.of (n+1) (.statement F known path calls nps ph parent locals) before).Refused G program plan receipt) :
    ∃ child, StatementEdge G program plan
      (Config.of (n+1) (.statement F known path calls nps ph parent locals) before) child ∧
      child.Refused G program plan receipt := by
  have actual : ((StatementStep.branch ((family G program plan n).statementCalls known)
      F nps ph path calls cond yes no locals).run before).1 = .error (.refused receipt) := by
    cases shape <;> exact refused
  rcases bind_origin _ _ before receipt actual with head | ⟨⟨value, next⟩, middle, prior, tail⟩
  · exact ⟨_, .condition n F known path calls nps ph parent cond yes no shape locals before,
      sub_origin locals _ before receipt head⟩
  · rcases bind_origin _ _ middle receipt tail with impossible | ⟨readValue, after, read, selected⟩
    · exact False.elim (lift_not_refused _ middle receipt impossible)
    · split at selected
      · exact ⟨_, .yes n F known path calls nps ph parent cond yes no shape locals next value
          before middle after prior read, close_origin _ after receipt selected⟩
      · rename_i notTrue
        cases no with
        | none => cases selected
        | some no =>
          exact ⟨_, .no n F known path calls nps ph parent cond yes no shape locals next value
            readValue notTrue before middle after prior read, close_origin _ after receipt selected⟩

/-- Only normal initializer completion selects the independently defined loop
child. This theorem does not unfold or duplicate ForStep. -/
theorem statement_for_origin {E R M l u Γ Δ Θ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls nps ph)
    (parent : Stmt E R M ⟨l,u⟩ Γ Γ) (init : Stmt E R M ⟨true,u⟩ Γ Δ) cond post
    (body : Stmt E R M ⟨true,u⟩ Δ Θ) (shape : StatementFor parent init cond post body)
    (locals : Locals E.layout Γ) (before : State E []) (receipt : Refusal E)
    (refused : (Config.of (n+1) (.statement F known path calls nps ph parent locals) before).Refused G program plan receipt) :
    ∃ child, StatementEdge G program plan
      (Config.of (n+1) (.statement F known path calls nps ph parent locals) before) child ∧
      child.Refused G program plan receipt := by
  have actual : ((StatementStep.forLoop ((family G program plan n).statementCalls known)
      F nps ph path calls init cond post body locals).run before).1 = .error (.refused receipt) := by
    cases shape <;> exact refused
  rcases bind_origin _ _ before receipt actual with head | ⟨out, after, prior, tail⟩
  · exact ⟨_, .forInit n F known path calls nps ph parent init cond post body shape locals before, head⟩
  · cases out with
    | normal next =>
      rcases bind_origin _ _ after receipt tail with head | ⟨out, final, _, tail⟩
      · exact ⟨_, .forLoop n F known path calls nps ph parent init cond post body shape locals next before after prior, head⟩
      · cases out with
        | normal restored =>
          exact False.elim ((RefusalInvariant.bind (P := fun _ => False) (RefusalInvariant.lift _)
            (fun _ => RefusalInvariant.pure _)) final receipt tail)
        | ret restored =>
          exact False.elim ((RefusalInvariant.bind (P := fun _ => False) (RefusalInvariant.lift _)
            (fun _ => RefusalInvariant.pure _)) final receipt tail)
        | brk _ => cases tail
        | cont _ => cases tail
    | brk _ => cases tail
    | cont _ => cases tail
    | ret _ => cases tail

private theorem statement_restore_origin {E Γ Δ} (locals : Locals E.layout Δ)
    (before after : State E []) (restored : Locals E.layout Γ)
    (success : (AM.lift (Solidity.Source.EM.lift (locals.restore Γ))).run before = (.ok restored, after)) :
    locals.restore Γ = .ok restored ∧ after = before := by
  cases h : locals.restore Γ with
  | error why => rw [h] at success; cases success
  | ok value => rw [h] at success; cases success; exact ⟨rfl, rfl⟩

/-- While extraction retains true-condition prefixes and distinguishes normal
restoration from continue. A legacy visit recurs through the helper's exact
decorated child, without an extra fuel charge for wrapper exposure. -/
theorem statement_while_origin {E R M l u Γ Δ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls nps ph)
    (parent : Stmt E R M ⟨l,u⟩ Γ Γ) (cond : RExpr E Γ .bool)
    (body : Stmt E R M ⟨true,u⟩ Γ Δ) (shape : StatementWhile parent cond body)
    (locals : Locals E.layout Γ) (before : State E []) (receipt : Refusal E)
    (refused : (Config.of (n+1) (.statement F known path calls nps ph parent locals) before).Refused G program plan receipt) :
    ∃ child, StatementEdge G program plan
      (Config.of (n+1) (.statement F known path calls nps ph parent locals) before) child ∧
      child.Refused G program plan receipt := by
  have actual : ((StatementStep.whileLoop ((family G program plan n).statementCalls known)
      F nps ph path calls (lp := l) cond body locals).run before).1 = .error (.refused receipt) := by
    cases shape <;> exact refused
  rcases bind_origin _ _ before receipt actual with head | ⟨⟨value, next⟩, middle, prior, tail⟩
  · exact ⟨_, .whileCondition shape, sub_origin locals _ before receipt head⟩
  · rcases bind_origin _ _ middle receipt tail with impossible | ⟨readValue, after, read, selected⟩
    · exact False.elim (lift_not_refused _ middle receipt impossible)
    · split at selected
      · rcases bind_origin _ _ after receipt selected with head | ⟨out, afterBody, bodyRun, tail⟩
        · exact ⟨_, .whileBody shape prior read, head⟩
        · cases out with
          | normal locals =>
            rcases bind_origin _ _ afterBody receipt tail with bad | ⟨restored, final, restoration, child⟩
            · exact False.elim (lift_not_refused _ afterBody receipt bad)
            · obtain ⟨restore, same⟩ := statement_restore_origin locals afterBody final restored restoration
              subst final
              exact ⟨_, .whileAgain shape prior read bodyRun (.normal locals restored restore), child⟩
          | cont locals => exact ⟨_, .whileAgain shape prior read bodyRun (.cont locals), tail⟩
          | brk _ => cases tail
          | ret _ => cases tail
      · cases selected

/-- Do/while enters its body first. Only a restored normal result or continue
selects the condition; recurrence uses its actual true read and decorated child. -/
theorem statement_do_origin {E R M l u Γ Δ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls nps ph)
    (parent : Stmt E R M ⟨l,u⟩ Γ Γ) (body : Stmt E R M ⟨true,u⟩ Γ Δ)
    (cond : RExpr E Γ .bool) (shape : statementHead parent = .doWhile body cond)
    (locals : Locals E.layout Γ) (before : State E []) (receipt : Refusal E)
    (refused : (Config.of (n+1) (.statement F known path calls nps ph parent locals) before).Refused G program plan receipt) :
    ∃ child, StatementEdge G program plan
      (Config.of (n+1) (.statement F known path calls nps ph parent locals) before) child ∧
      child.Refused G program plan receipt := by
  have actual : ((StatementStep.run G F n nps ph plan known
      ((family G program plan n).statementCalls known) path calls parent locals).run before).1 =
        .error (.refused receipt) := refused
  rw [← statementHead_run G F n nps ph plan known _ path calls parent locals, shape] at actual
  simp only [StatementStep.run, StatementStep.doWhile, pure_bind] at actual
  rcases bind_origin _ _ before receipt actual with head | ⟨out, afterBody, bodyRun, tail⟩
  · exact ⟨_, .doBody shape, head⟩
  · cases out
    case brk value => cases tail
    case ret value => cases tail
    case' normal value =>
      rcases bind_origin _ _ afterBody receipt tail with bad | ⟨restored, final, restoration, tail⟩
      · exact False.elim (lift_not_refused _ afterBody receipt bad)
      · obtain ⟨restore, same⟩ := statement_restore_origin value afterBody final restored restoration
        subst final
        have resumed := StatementResume.normal value restored restore
        rcases bind_origin _ _ afterBody receipt tail with head | ⟨⟨value, next⟩, middle, prior, tail⟩
        · exact ⟨_, .doCondition shape bodyRun resumed, sub_origin _ _ afterBody receipt head⟩
        · rcases bind_origin _ _ middle receipt tail with bad | ⟨readValue, after, read, selected⟩
          · exact False.elim (lift_not_refused _ middle receipt bad)
          · split at selected
            · exact ⟨_, .doAgain shape bodyRun resumed prior read, selected⟩
            · cases selected
    case' cont value =>
      have resumed : StatementResume (Δ := Δ) (.cont value) value := .cont value
    all_goals
      rcases bind_origin _ _ afterBody receipt tail with head | ⟨⟨value, next⟩, middle, prior, tail⟩
      · exact ⟨_, .doCondition shape bodyRun resumed, sub_origin _ _ afterBody receipt head⟩
      · rcases bind_origin _ _ middle receipt tail with bad | ⟨readValue, after, read, selected⟩
        · exact False.elim (lift_not_refused _ middle receipt bad)
        · split at selected
          · exact ⟨_, .doAgain shape bodyRun resumed prior read, selected⟩
          · cases selected

local macro "statement_ordinary" : tactic => `(tactic|
  repeat' first
    | (with_reducible exact RefusalInvariant.pure _)
    | (with_reducible exact RefusalInvariant.lift _)
    | (with_reducible exact RefusalInvariant.halt _)
    | (with_reducible refine RefusalInvariant.sub _ ?_)
    | (with_reducible refine RefusalInvariant.bind ?_ (fun _ => ?_))
    | split)

private theorem bind_ordinary_origin {E Γ α β} (action : AM E Γ α) (next : α → AM E Γ β)
    (ordinary : ∀ value, RefusalInvariant (fun _ => False) (next value))
    (before : State E Γ) (receipt : Refusal E)
    (refused : ((action >>= next).run before).1 = .error (.refused receipt)) :
    (action.run before).1 = .error (.refused receipt) := by
  rcases bind_origin action next before receipt refused with head | ⟨value, after, _, tail⟩
  · exact head
  · exact False.elim (ordinary value after receipt tail)

private theorem statement_terminal_not_refused {E R M k Γ Δ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls nps ph)
    (parent : Stmt E R M k Γ Δ) (shape : StatementTerminal parent)
    (locals : Locals E.layout Γ) (before : State E []) (receipt : Refusal E) :
    ¬ (Config.of (n+1) (.statement F known path calls nps ph parent locals) before).Refused G program plan receipt := by
  intro refused
  have ordinary : RefusalInvariant (fun _ => False) (StatementStep.run G F n nps ph plan known
      ((family G program plan n).statementCalls known) path calls parent locals) := by
    cases shape <;> simp only [StatementStep.run, StatementStep.old] <;> statement_ordinary
  exact ordinary before receipt refused

private theorem statement_expression_origin {E R M k Γ Δ τ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls nps ph)
    (parent : Stmt E R M k Γ Δ) (e : RExpr E Γ τ) (shape : StatementExpression parent e)
    (locals : Locals E.layout Γ) (before : State E []) (receipt : Refusal E)
    (refused : (Config.of (n+1) (.statement F known path calls nps ph parent locals) before).Refused G program plan receipt) :
    ∃ child, StatementEdge G program plan
      (Config.of (n+1) (.statement F known path calls nps ph parent locals) before) child ∧
      child.Refused G program plan receipt := by
  have actual : ((StatementStep.run G F n nps ph plan known
      ((family G program plan n).statementCalls known) path calls parent locals).run before).1 =
        .error (.refused receipt) := refused
  have matching := shape
  cases shape
  all_goals
    simp only [StatementStep.run, StatementStep.old] at actual
    have head := bind_ordinary_origin _ _ (by intro value; statement_ordinary) before receipt actual
    have selected := sub_origin locals _ before receipt head
    first
      | exact ⟨_, .primitiveExpression matching, selected⟩
      | exact ⟨_, .primitiveExpression matching,
          bind_ordinary_origin _ _ (by intro value; statement_ordinary) _ receipt selected⟩

private theorem statement_converted_origin {E R M k Γ Δ ps} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls nps ph)
    (parent : Stmt E R M k Γ Δ) (args : RConvArgs E Γ ps) (shape : StatementConverted parent args)
    (locals : Locals E.layout Γ) (before : State E []) (receipt : Refusal E)
    (refused : (Config.of (n+1) (.statement F known path calls nps ph parent locals) before).Refused G program plan receipt) :
    ∃ child, StatementEdge G program plan
      (Config.of (n+1) (.statement F known path calls nps ph parent locals) before) child ∧
      child.Refused G program plan receipt := by
  have actual : ((StatementStep.run G F n nps ph plan known
      ((family G program plan n).statementCalls known) path calls parent locals).run before).1 =
        .error (.refused receipt) := refused
  have matching := shape
  cases shape
  all_goals
    simp only [StatementStep.run, StatementStep.old] at actual
    have head := bind_ordinary_origin _ _ (by intro value; statement_ordinary) before receipt actual
    exact ⟨_, .primitiveConverted matching, sub_origin locals _ before receipt head⟩

/-- Every legacy primitive either reaches its exact expression/converted child
or cannot refuse. No successful conversion, return storage or layout premise is required. -/
theorem statement_primitive_origin {E R M k Γ Δ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls nps ph)
    (parent : Stmt E R M k Γ Δ) (shape : StatementPrimitive parent)
    (locals : Locals E.layout Γ) (before : State E []) (receipt : Refusal E)
    (refused : (Config.of (n+1) (.statement F known path calls nps ph parent locals) before).Refused G program plan receipt) :
    ∃ child, StatementEdge G program plan
      (Config.of (n+1) (.statement F known path calls nps ph parent locals) before) child ∧
      child.Refused G program plan receipt := by
  cases shape with
  | expression e matching =>
    exact statement_expression_origin G program plan n F known path calls nps ph
      parent e matching locals before receipt refused
  | converted args matching =>
    exact statement_converted_origin G program plan n F known path calls nps ph
      parent args matching locals before receipt refused
  | terminal matching =>
    exact False.elim
      (statement_terminal_not_refused G program plan n F known path calls nps ph parent matching locals before receipt refused)

private theorem statement_frame_eq {E : Env} (frame : Sigma (Locals E.layout)) (ctx : RCtx)
    (same : frame.1 = ctx) : frame = ⟨ctx, same ▸ frame.2⟩ := by
  cases frame
  cases same
  rfl

/-- Placeholder extraction follows the retained continuation, after the actual
frame read and context check. Only viaIR initializes its retained return locals. -/
theorem statement_placeholder_origin {E R M k Γ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls nps ph) (permit : M = true)
    (locals : Locals E.layout Γ) (before : State E []) (receipt : Refusal E)
    (refused : (Config.of (n+1) (.statement F known path calls nps ph
      (.legacy (.placeholder permit) : Stmt E R M k Γ Γ) locals) before).Refused G program plan receipt) :
    ∃ child, StatementEdge G program plan
      (Config.of (n+1) (.statement F known path calls nps ph
        (.legacy (.placeholder permit) : Stmt E R M k Γ Γ) locals) before) child ∧
      child.Refused G program plan receipt := by
  have actual : ((PlaceholderStep.run G.pipeline n ((family G program plan n).resume F known) ph locals).run before).1 =
      .error (.refused receipt) := refused
  cases ph with
  | none => cases actual
  | some cont =>
    simp only [PlaceholderStep.run, Family.resume] at actual
    rcases bind_origin _ _ before receipt actual with bad | ⟨snapshot, afterRead, read, tail⟩
    · exact False.elim (lift_not_refused _ before receipt bad)
    · split at tail
      · rename_i matched
        have frame := statement_frame_eq snapshot.fnLocals cont.body.locals matched
        cases pipeline : G.pipeline with
        | legacy =>
          simp only [pipeline, pure_bind] at tail
          exact ⟨_, .placeholderLegacy read frame pipeline,
            bind_ordinary_origin _ _ (by intro value; statement_ordinary) afterRead receipt tail⟩
        | viaIR =>
          simp only [pipeline] at tail
          rcases bind_origin _ _ afterRead receipt tail with bad | ⟨initialized, afterInit, zeroed, tail⟩
          · exact False.elim (lift_not_refused _ afterRead receipt bad)
          · exact ⟨_, .placeholderViaIR read frame pipeline zeroed,
              bind_ordinary_origin _ _ (by intro value; statement_ordinary) afterInit receipt tail⟩
      · cases tail


/-- Try-library propagation retains the chosen call outcome and the exact
successful decoding/allocation prefix before entering either item continuation. -/
theorem statement_library_origin {E R M k Γ Δ Θ ps rs} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls nps ph)
    (parent : Stmt E R M k Γ Γ) (decl : Decl) (sig : decl.fnSig E = some (ps,rs))
    (boundary : libraryBoundary ps rs = true) (args : RConvArgs E Γ ps)
    (ok : Items E R M k (rs.reverseAux Γ) Δ) (cat : Items E R M k (.string .memory :: Γ) Θ)
    (shape : statementHead parent = .tryLibrary decl sig boundary args ok cat)
    (locals : Locals E.layout Γ) (before : State E []) (receipt : Refusal E)
    (refused : (Config.of (n+1) (.statement F known path calls nps ph parent locals) before).Refused G program plan receipt) :
    ∃ child, StatementEdge G program plan
      (Config.of (n+1) (.statement F known path calls nps ph parent locals) before) child ∧
      child.Refused G program plan receipt := by
  have actual : ((StatementStep.run G F n nps ph plan known
      ((family G program plan n).statementCalls known) path calls parent locals).run before).1 =
        .error (.refused receipt) := refused
  rw [← statementHead_run G F n nps ph plan known _ path calls parent locals, shape] at actual
  rcases bind_origin _ _ before receipt actual with head | ⟨⟨argv,next⟩, afterArgs, prior, tail⟩
  · exact ⟨_, .libraryArguments shape, sub_origin locals _ before receipt head⟩
  · rcases bind_origin _ _ afterArgs receipt tail with head | ⟨out, afterCall, called, tail⟩
    · exact ⟨_, .libraryCall shape prior, head⟩
    · cases out with
      | ok values =>
        exact ⟨_, .libraryOk shape prior called,
          bind_ordinary_origin _ _ (by intro value; statement_ordinary) afterCall receipt tail⟩
      | error data =>
        cases decoded : errorStringBytes data with
        | none => simp only [decoded] at tail; cases tail
        | some message =>
          simp only [decoded] at tail
          rcases bind_origin _ _ afterCall receipt tail with bad | ⟨text, afterAlloc, allocated, tail⟩
          · exact False.elim (lift_not_refused _ afterCall receipt bad)
          · exact ⟨_, .libraryCatch shape prior called decoded allocated,
              bind_ordinary_origin _ _ (by intro value; statement_ordinary) afterAlloc receipt tail⟩

private theorem apply_bind {E Γ α β} (action : AM E Γ α) (next : α → AM E Γ β) (state : State E Γ) :
    (action >>= next) state = match action state with
      | (.ok value, after) => next value after
      | (.error why, after) => (.error why, after) := AM.run_bind action next state

private theorem apply_pure {E Γ α} (value : α) (state : State E Γ) :
    (pure value : AM E Γ α) state = (.ok value,state) := rfl

private theorem up_close_origin {E Γ Δ Θ} (action : AM E [] (Out E.layout Δ Θ))
    (before : State E []) (receipt : Refusal E)
    (refused : ((do let out ← action; AM.lift (do
      let lifted ← Solidity.Source.EM.lift (out.up Γ)
      Solidity.Source.EM.lift lifted.close)).run before).1 = .error (.refused receipt)) :
    (action.run before).1 = .error (.refused receipt) :=
  bind_ordinary_origin _ _ (fun _ => RefusalInvariant.lift _) before receipt refused

local macro "read_ordinary " action:term " from " start:term " into " value:ident after:ident proof:ident " at " actual:ident : tactic => `(tactic|
  (rcases $proof:ident : (AM.lift $action) $start with ⟨result, $after:ident⟩
   rw [($proof)] at $actual:ident
   cases result <;> first
     | (simp only at $actual:ident; cases ($actual) <;>
         exact False.elim (lift_not_refused _ $start _ (congrArg Prod.fst $proof)))
     | (rename_i $value:ident; simp only at $actual:ident)))

/-- Extract the actual recursive try-call child, retaining every execution prefix. -/
theorem statement_call_origin {E R M k Γ Δ Θ dn ps rs} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls nps ph)
    (parent : Stmt E R M k Γ Γ) (target : RExpr E Γ (.contract dn))
    (decl : Decl) (sig : decl.fnSig E = some (ps,rs)) (args : RConvArgs E Γ ps)
    (ok : Items E R M k (rs.reverseAux Γ) Δ) (cbind : Bool) (cat : Items E R M k (catchCtx cbind Γ) Θ)
    (shape : statementHead parent = .tryCall target decl sig args ok cbind cat)
    (locals : Locals E.layout Γ) (before : State E []) (receipt : Refusal E)
    (refused : (Config.of (n+1) (.statement F known path calls nps ph parent locals) before).Refused G program plan receipt) :
    ∃ child, StatementEdge G program plan
      (Config.of (n+1) (.statement F known path calls nps ph parent locals) before) child ∧
      child.Refused G program plan receipt := by
  have actual : ((StatementStep.run G F n nps ph plan known
      ((family G program plan n).statementCalls known) path calls parent locals).run before).1 =
        .error (.refused receipt) := refused
  rw [← statementHead_run G F n nps ph plan known _ path calls parent locals, shape] at actual
  simp only [StatementStep.run, StatementStep.tryCall] at actual
  rw [AM.run_bind] at actual
  simp only [AM.sub, ExceptT.run, ExceptT.mk, apply_bind, Family.statementCalls,
    Family.itemsCalls, Family.blockCalls] at actual
  rcases evaluation : ((family G program plan n).expression F known (path ++ [0]) calls target)
      (locals,before.2) with ⟨result,evaluated⟩
  rw [evaluation] at actual
  cases result with
  | error why =>
    cases why with
    | source why => cases actual
    | refused prior =>
      cases actual
      exact ⟨_, .callTarget shape, congrArg Prod.fst evaluation⟩
  | ok value =>
    simp only at actual
    read_ordinary (getV value) from evaluated into contractValue readState read at actual
    cases contractValue <;> try contradiction
    case contract address =>
      let preceding : CallTarget G program plan n F known path calls target (locals,before.2) :=
        ⟨value,address,evaluated,readState,evaluation,read⟩
      simp only [pure_bind, apply_bind, apply_pure] at actual
      rcases converted : ((family G program plan n).converted F known (path ++ [1]) calls args) readState with
        ⟨result,arguments⟩
      rw [converted] at actual
      cases result with
      | error why =>
        cases why with
        | source why => cases actual
        | refused prior =>
          cases actual
          exact ⟨_, .callArguments (preceding := preceding) shape, congrArg Prod.fst converted⟩
      | ok argv =>
        simp only at actual
        read_ordinary (encodeVals F n false argv.toR) from arguments into encoded encodedState encoding at actual
        read_ordinary (instanceAt G address) from encodedState into foundInstance instanceState lookup at actual
        read_ordinary Solidity.Source.EM.st from instanceState into snapshot readyState stateRead at actual
        by_cases permitted : (foundInstance.isNone && !G.hasCode snapshot.events address) = true
        · rw [if_pos permitted] at actual
          simp only [apply_bind] at actual
          cases actual
        · rw [if_neg permitted] at actual
          have code : (foundInstance.isNone && !G.hasCode snapshot.events address) = false := Bool.eq_false_iff.mpr permitted
          let ready : CallReady G program plan n F known path calls target args (locals,before.2) :=
            ⟨preceding,argv,encoded,foundInstance,snapshot,arguments,encodedState,instanceState,readyState,
              converted,encoding,lookup,stateRead,code⟩
          simp only [apply_bind, apply_pure] at actual
          rcases called : ((family G program plan n).address F (path ++ [2]) calls address ⟨0, by decide⟩
              (G.selector (sigOf E.layout decl.name (match decl.fnSig E with | some (ps,_) => ps | none => [])) ++ encoded)
              (decl.fnMut == some .view || decl.fnMut == some .pure)) (L0 E,readyState.2) with ⟨result,afterAddress⟩
          simp only [sig] at actual called
          rw [called] at actual
          cases result with
          | error why =>
            cases why with
            | source why => cases actual
            | refused prior =>
              cases actual
              exact ⟨_, .callAddress (ready := ready) shape, by simpa only [sig] using congrArg Prod.fst called⟩
          | ok outcome =>
            simp only at actual
            cases outcome with
            | success data =>
              simp only at actual
              by_cases short : data.length < 32 * rs.length
              · rw [if_pos short] at actual
                simp only [apply_bind] at actual
                cases actual
              · rw [if_neg short] at actual
                simp only [apply_bind] at actual
                read_ordinary (Solidity.Source.EM.lift (decodeVals E.layout data rs 0))
                  from (before.1,afterAddress.2) into values afterDecode decoded at actual
                exact ⟨_, .callOk (ready := ready) (afterAddress := afterAddress) shape (by simpa only [sig] using called) short decoded,
                  up_close_origin (Γ := Γ) _ afterDecode receipt (by simpa only [Config.of, Invocation.run, ExceptT.run, apply_bind] using actual)⟩
            | revert data =>
              cases cbind with
              | false =>
                simp only at actual
                exact ⟨_, .callCatchUnbound (ready := ready) (afterAddress := afterAddress) shape (by simpa only [sig] using called),
                  bind_ordinary_origin _ _ (by intro value; statement_ordinary) _ receipt actual⟩
              | true =>
                simp only [apply_bind] at actual
                read_ordinary (allocRef (Data.bytes (D := E.layout) (l := .memory) data))
                  from (before.1,afterAddress.2) into ref afterAlloc allocated at actual
                exact ⟨_, .callCatchBound (ready := ready) (afterAddress := afterAddress) shape (by simpa only [sig] using called) allocated,
                  up_close_origin (Γ := Γ) _ afterAlloc receipt (by simpa only [Config.of, Invocation.run, ExceptT.run, apply_bind] using actual)⟩


/-- Every actual statement refusal is created by its reached false guard or
propagated from an exact predecessor invocation with the same receipt. -/
theorem statement_origin {E R M k Γ Δ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls nps ph)
    (s : Stmt E R M k Γ Δ) (locals : Locals E.layout Γ)
    (before : State E []) (receipt : Refusal E)
    (refused : (Config.of (n+1)
      (.statement F known path calls nps ph s locals) before).Refused G program plan receipt) :
    Leaf G program plan (Config.of (n+1)
      (.statement F known path calls nps ph s locals) before) receipt ∨
    ∃ child, StatementEdge G program plan (Config.of (n+1)
      (.statement F known path calls nps ph s locals) before) child ∧
      child.Refused G program plan receipt := by
  cases s
  case assume guard next =>
    exact statement_assume_origin G program plan n F known path calls nps ph
      guard next locals before receipt refused
  case block =>
    exact .inr (statement_block_origin G program plan n F known path calls nps ph
      _ _ (.decorated _) locals before receipt refused)
  case ifThen =>
    exact .inr (statement_branch_origin (Θ := Γ) G program plan n F known path calls nps ph
      _ _ _ none (.ifThen _ _) locals before receipt refused)
  case ifElse =>
    exact .inr (statement_branch_origin G program plan n F known path calls nps ph
      _ _ _ _ (.ifElse _ _ _) locals before receipt refused)
  case whileLoop =>
    exact .inr (statement_while_origin G program plan n F known path calls nps ph
      _ _ _ (.decorated _ _) locals before receipt refused)
  case doWhile =>
    exact .inr (statement_do_origin G program plan n F known path calls nps ph
      _ _ _ rfl locals before receipt refused)
  case forLoop =>
    exact .inr (statement_for_origin G program plan n F known path calls nps ph
      _ _ _ _ _ (.decorated _ _ _ _) locals before receipt refused)
  case tryLibrary =>
    exact .inr (statement_library_origin G program plan n F known path calls nps ph
      _ _ _ _ _ _ _ rfl locals before receipt refused)
  case tryCall =>
    exact .inr (statement_call_origin G program plan n F known path calls nps ph
      _ _ _ _ _ _ _ _ rfl locals before receipt refused)
  case legacy raw =>
    apply Or.inr
    cases raw
    case placeholder permit =>
      exact statement_placeholder_origin G program plan n F known path calls nps ph
        permit locals before receipt refused
    case block =>
      exact statement_block_origin G program plan n F known path calls nps ph
        _ _ (.legacy _) locals before receipt refused
    case ifThen =>
      exact statement_branch_origin (Θ := Γ) G program plan n F known path calls nps ph
        _ _ _ none (.legacyThen _ _) locals before receipt refused
    case ifElse =>
      exact statement_branch_origin G program plan n F known path calls nps ph
        _ _ _ _ (.legacyElse _ _ _) locals before receipt refused
    case whileLoop =>
      exact statement_while_origin G program plan n F known path calls nps ph
        _ _ _ (.legacy _ _) locals before receipt refused
    case doWhile =>
      exact statement_do_origin G program plan n F known path calls nps ph
        _ _ _ rfl locals before receipt refused
    case forLoop =>
      exact statement_for_origin G program plan n F known path calls nps ph
        _ _ _ _ _ (.legacy _ _ _ _) locals before receipt refused
    case tryLibrary =>
      exact statement_library_origin G program plan n F known path calls nps ph
        _ _ _ _ _ _ _ rfl locals before receipt refused
    case tryCall =>
      exact statement_call_origin G program plan n F known path calls nps ph
        _ _ _ _ _ _ _ _ rfl locals before receipt refused
    all_goals
      refine statement_primitive_origin G program plan n F known path calls nps ph
        _ ?_ locals before receipt refused
      first
      | exact .expression _ (.expr _)
      | exact .expression _ (.declInit _ _)
      | exact .expression _ (.declTuple _ _ _)
      | exact .expression _ (.retVal _ _ _)
      | exact .converted _ (.retTuple _)
      | exact .converted _ (.emit _ _ _)
      | exact .converted _ (.revertError _ _ _)
      | exact .terminal (.declVar _)
      | exact .terminal .skip
      | exact .terminal .brk
      | exact .terminal .cont
      | exact .terminal (.ret _)
      | exact .terminal (.rethrow _)

/-- The condition mutates a local before selecting the yes arm. The selected
child refuses with that local true; the unselected legacy arm succeeds. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let program := Program.legacy G.prog
    let guard : Guard E [.bool] := ⟨"selected-statement", .bool false⟩
    let next : Stmt E [] false .body [.bool] [.bool] := .legacy .skip
    let yes : Stmt E [] false .body [.bool] [.bool] := .assume guard next
    let no : Stmt E [] false .body [.bool] [.bool] := .legacy .skip
    let cond : RExpr E [.bool] .bool := .assign (.local .here) (.bool true)
    let locals : Locals E.layout [.bool] := .cons (.bool false) .nil
    let changed : Locals E.layout [.bool] := .cons (.bool true) .nil
    let child := Config.of 5 (.statement F true [1] [] 0 none yes changed) (.nil, state)
    StatementEdge G program none
      (Config.of 6 (.statement F true [] [] 0 none (.ifElse cond yes no) locals) (.nil, state)) child ∧
    child.run G program none = (.error (.refused ⟨[.bool],
      point G none F true 0 none [1] [] (.statement guard next),
      (changed, state), (changed, state)⟩), (.nil, state)) ∧
    (Config.of 5 (.statement F true [2] [] 0 none no changed) (.nil, state)).run G program none =
      (.ok (.normal changed), (.nil, state)) ∧
    (Config.of 6 (.statement F true [] [] 0 none (.ifElse cond yes no) locals) (.nil, state)).run G program none =
      child.run G program none := by
  refine ⟨.yes 5 F true [] [] 0 none _ _ _ _ (.ifElse _ _ _) _ _ (.val (.bool true)) _ _ _ rfl rfl,
    rfl, rfl, rfl⟩

end Solidity.Source.AssumptionV2.Traversal
