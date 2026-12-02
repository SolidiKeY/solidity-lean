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
