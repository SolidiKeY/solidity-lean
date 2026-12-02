import Solidity.Source.AssumptionV2.Provenance

/-! Local operational edges for the closed expression family. The successful
prefix in a selected-branch edge records both its value and its resulting state.
These edges do not assert the aggregate root-to-site provenance theorem. -/
namespace Solidity.Source.AssumptionV2.Traversal

/-- The calldata wrapper either rejects ordinarily or runs its body unchanged. -/
theorem expression_wrapper_origin {E Γ α} (known : Bool) (ty : STy)
    (action : AM E Γ α) (before : State E Γ) (receipt : Refusal E)
    (refused : ((AM.withLibraryCalldata known ty action).run before).1 =
      .error (.refused receipt)) :
    (action.run before).1 = .error (.refused receipt) := by
  cases known <;> simp only [AM.withLibraryCalldata] at refused
  · split at refused
    · exact False.elim (RefusalInvariant.halt (P := fun _ => False) _ _ _ refused)
    · exact refused
  · exact refused

/-- A refusal proves that the unchanged calldata wrapper admitted execution. -/
theorem expression_wrapper_admitted {E Γ α} (known : Bool) (ty : STy)
    (action : AM E Γ α) (before : State E Γ) (receipt : Refusal E)
    (refused : ((AM.withLibraryCalldata known ty action).run before).1 =
      .error (.refused receipt)) : known = true ∨ ty.containsCalldata = false := by
  cases known with
  | true => exact .inl rfl
  | false =>
    right
    cases h : ty.containsCalldata with
    | false => rfl
    | true =>
      simp only [AM.withLibraryCalldata, h, ↓reduceIte] at refused
      exact False.elim (RefusalInvariant.halt (P := fun _ => False) _ _ _ refused)

/-- An ordinary operation after an evaluated child cannot create a refusal. -/
theorem expression_lift_tail_origin {E Γ α β} (action : AM E Γ α)
    (next : α → Solidity.Source.EM E Γ β) (before : State E Γ) (receipt : Refusal E)
    (refused : ((action >>= fun value => AM.lift (next value)).run before).1 =
      .error (.refused receipt)) :
    (action.run before).1 = .error (.refused receipt) := by
  rcases bind_origin _ _ before receipt refused with head | ⟨value, after, _, tail⟩
  · exact head
  · exact False.elim (RefusalInvariant.lift (P := fun _ => False) _ _ _ tail)

/-- Constructors whose successor layer never invokes a recursive callback. -/
inductive ImmediateExpression {E Γ} : {τ : STy} → RExpr E Γ τ → Prop where
  | const (q) : ImmediateExpression (.const q)
  | bytes (lit len) : ImmediateExpression (.bytesLit lit len)
  | address (digits) : ImmediateExpression (.addressLit digits)
  | bool (value) : ImmediateExpression (.bool value)
  | string (bytes) : ImmediateExpression (.str bytes)
  | local {τ} (index : Idx Γ τ) : ImmediateExpression (.local index)
  | this (name) : ImmediateExpression (.this name)
  | comparison (op a b) : ImmediateExpression (.compareConst op a b)
  | magic {τ} (b name) (typed : b.memberTy name = some τ) :
      ImmediateExpression (.magic b name typed)

/-- Reuse the established step invariant for ordinary effects; these cases
cannot produce an edge merely because a surrounding execution refused. -/
theorem immediate_expression_no_refusal {E Γ τ} (G : Glob E)
    (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls) (e : RExpr E Γ τ) (immediate : ImmediateExpression e) :
    RefusalInvariant (fun _ => False) ((family G program plan (n+1)).expression F known path calls e) := by
  have safe := (FamilyRefusalInvariant.zero (E := E) (P := fun _ => False)).expression_step
    G F n known path calls e
  have same : ExpressionStep.run G F n known
      ((family G program plan n).expressionCalls F known calls) path e =
      ExpressionStep.run G F n known (Family.zero.expressionCalls F known calls) path e := by
    cases immediate <;> rfl
  change RefusalInvariant _ (ExpressionStep.run G F n known
    ((family G program plan n).expressionCalls F known calls) path e)
  rw [same]
  exact safe

/-- A successful ordinary suffix cannot create a refusal. -/
private theorem sole_child_origin {E Γ α β} (action : AM E Γ α) (next : α → AM E Γ β)
    (ordinary : ∀ value, RefusalInvariant (fun _ => False) (next value)) before receipt
    (refused : ((action >>= next).run before).1 = .error (.refused receipt)) :
    (action.run before).1 = .error (.refused receipt) := by
  rcases bind_origin _ _ before receipt refused with head | ⟨value, after, _, tail⟩
  · exact head
  · exact False.elim (ordinary value after receipt tail)

local macro "ordinary_go" : tactic => `(tactic|
  repeat' first
    | (with_reducible exact RefusalInvariant.pure _)
    | (with_reducible exact RefusalInvariant.lift _)
    | (with_reducible exact RefusalInvariant.halt _)
    | (with_reducible refine RefusalInvariant.bind ?_ (fun _ => ?_))
    | contradiction
    | split)

/-- Syntax witnesses for constructors with exactly one recursive callback.
Each constructor fixes the callback kind and complete inputs, not an equality
between arbitrary actions. -/
inductive SoleExpression {E Γ} (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl) :
    {τ : STy} → {α : Type} → RExpr E Γ τ → Invocation E Γ α → Prop where
  | tuple (es) : SoleExpression F known path calls (.tuple es) (.args F known (path ++ [0]) calls es)
  | conv (a h) : SoleExpression F known path calls (.conv a h) (.expression F known (path ++ [0]) calls a)
  | explicit (a h) : SoleExpression F known path calls (.convExplicit a h) (.expression F known (path ++ [0]) calls a)
  | unary (op a) : SoleExpression F known path calls (.unary op a) (.expression F known (path ++ [0]) calls a)
  | incDec (inc pre l) : SoleExpression F known path calls (.incDec inc pre l) (.location F known (path ++ [0]) calls l)
  | delete (l) : SoleExpression F known path calls (.delete l) (.location F known (path ++ [0]) calls l)
  | compare (op a b) : SoleExpression F known path calls (.compare op a b) (.pair F known path calls a b)
  | shift (op a b h) : SoleExpression F known path calls (.shiftLike op a b h) (.pair F known path calls a b)
  | length (a h) : SoleExpression F known path calls (.length a h) (.expression F known (path ++ [0]) calls a)
  | payable (a) : SoleExpression F known path calls (.payable a) (.expression F known (path ++ [0]) calls a)
  | balance (a) : SoleExpression F known path calls (.balance a) (.expression F known (path ++ [0]) calls a)
  | builtin {σs τ} (b) (args : RArgs E Γ σs) (h : b.callTy E.isBase E.mapFree σs = some τ) :
      SoleExpression F known path calls (.builtin b args h) (.builtin F known (path ++ [0]) calls b args τ)
  | member (a i h) : SoleExpression F known path calls (.member a i h) (.expression F known (path ++ [0]) calls a)
  | structure (h args) : SoleExpression F known path calls (.structNew h args) (.converted F known (path ++ [0]) calls args)
  | transfer (a v) : SoleExpression F known path calls (.transfer a v) (.pay F known path calls a v)
  | send (a v) : SoleExpression F known path calls (.send a v) (.pay F known path calls a v)
  | encode (k args) : SoleExpression F known path calls (.abiEncode k args) (.args F known (path ++ [0]) calls args)
  | decode (data hs hd) : SoleExpression F known path calls (.abiDecode data hs hd) (.expression F known (path ++ [0]) calls data)
  | inlineArray (args h) : SoleExpression F known path calls (.inlineArray args h) (.converted F known (path ++ [0]) calls args)
  | newArray (ht len hi) : SoleExpression F known path calls (.newArray ht len hi) (.expression F known (path ++ [0]) calls len)

/-- Invert the single-callback constructor family without executing a copied
interpreter. All remaining effects use the existing ordinary-operation laws. -/
theorem sole_expression_origin {E Γ τ α} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls)
    (e : RExpr E Γ τ) (invocation : Invocation E Γ α)
    (site : SoleExpression F known path calls e invocation) before receipt
    (refused : (Config.of (n+1) (.expression F known path calls e) before).Refused G program plan receipt) :
    (Config.of n invocation before).Refused G program plan receipt := by
  cases site <;>
    change ((ExpressionStep.run G F n known
      ((family G program plan n).expressionCalls F known calls) path _).run before).1 = _ at refused
  all_goals simp only [ExpressionStep.run, Family.expressionCalls, Family.arguments] at refused
  all_goals have body := expression_wrapper_origin _ _ _ before receipt refused
  all_goals first
    | exact body
    | apply sole_child_origin _ _ _ before receipt body
      intro value
      ordinary_go

/-- All three assignment forms evaluate the right side before the location. -/
inductive AssignmentExpression {E Γ} : {τ σ : STy} → RExpr E Γ τ → RExpr E Γ σ → RLVal E Γ τ → Prop where
  | assign (l rhs) : AssignmentExpression (.assign l rhs) rhs l
  | compound (op l rhs h) : AssignmentExpression (.compound op l rhs h) rhs l
  | copy (l rhs h) : AssignmentExpression (.assignCopy l rhs h) rhs l

inductive AssignmentEdge {E} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) :
    Config E → Config E → Prop where
  | rhs {Γ τ σ} (n F known path calls) (e : RExpr E Γ τ) (rhs : RExpr E Γ σ) (l : RLVal E Γ τ)
      (site : AssignmentExpression e rhs l) (before : State E Γ)
      (admitted : known = true ∨ τ.containsCalldata = false) :
      AssignmentEdge G program plan (Config.of (n+1) (.expression F known path calls e) before)
        (Config.of n (.expression F known (path ++ [1]) calls rhs) before)
  | location {Γ τ σ} (n F known path calls) (e : RExpr E Γ τ) (rhs : RExpr E Γ σ) (l : RLVal E Γ τ)
      (site : AssignmentExpression e rhs l) (before after : State E Γ) (value : RVal E.layout σ)
      (admitted : known = true ∨ τ.containsCalldata = false)
      (prior : ((family G program plan n).expression F known (path ++ [1]) calls rhs).run before = (.ok value, after)) :
      AssignmentEdge G program plan (Config.of (n+1) (.expression F known path calls e) before)
        (Config.of n (.location F known (path ++ [0]) calls l) after)

theorem assignment_origin {E Γ τ σ} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls) (e : RExpr E Γ τ) (rhs : RExpr E Γ σ) (l : RLVal E Γ τ)
    (site : AssignmentExpression e rhs l) before receipt
    (refused : (Config.of (n+1) (.expression F known path calls e) before).Refused G program plan receipt) :
    ∃ child, AssignmentEdge G program plan (Config.of (n+1) (.expression F known path calls e) before) child ∧
      child.Refused G program plan receipt := by
  have admitted : known = true ∨ τ.containsCalldata = false := by
    change ((ExpressionStep.run G F n known ((family G program plan n).expressionCalls F known calls) path e).run before).1 = _ at refused
    unfold ExpressionStep.run at refused
    exact expression_wrapper_admitted _ _ _ before receipt refused
  have origin : (((family G program plan n).expression F known (path ++ [1]) calls rhs).run before).1 = .error (.refused receipt) ∨
      ∃ value after, ((family G program plan n).expression F known (path ++ [1]) calls rhs).run before = (.ok value, after) ∧
        (((family G program plan n).location F known (path ++ [0]) calls l).run after).1 = .error (.refused receipt) := by
    cases site <;>
      change ((ExpressionStep.run G F n known ((family G program plan n).expressionCalls F known calls) path _).run before).1 = _ at refused
    all_goals simp only [ExpressionStep.run, Family.expressionCalls, Family.arguments] at refused
    all_goals have body := expression_wrapper_origin _ _ _ before receipt refused
    all_goals rcases bind_origin _ _ before receipt body with head | ⟨value, after, prior, tail⟩
    all_goals first
      | exact .inl head
      | refine .inr ⟨value, after, prior, ?_⟩
        apply sole_child_origin _ _ _ after receipt tail
        intro loc
        ordinary_go
  rcases origin with head | ⟨value, after, prior, tail⟩
  · exact ⟨_, .rhs n F known path calls e rhs l site before admitted, head⟩
  · exact ⟨_, .location n F known path calls e rhs l site before after value admitted prior, tail⟩

/-- Logical operands use short circuiting; other binary operators delegate
pipeline order to the actual pair invocation. -/
inductive BinaryEdge {E} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) :
    Config E → Config E → Prop where
  | pair {Γ τ} (n F known path calls op) (a b : RExpr E Γ τ) before
      (admitted : known = true ∨ τ.containsCalldata = false) (logical : (op = .and || op = .or) = false) :
      BinaryEdge G program plan (Config.of (n+1) (.expression F known path calls (.binary op a b)) before)
        (Config.of n (.pair F known path calls a b) before)
  | left {Γ τ} (n F known path calls op) (a b : RExpr E Γ τ) before
      (admitted : known = true ∨ τ.containsCalldata = false) (logical : (op = .and || op = .or) = true) :
      BinaryEdge G program plan (Config.of (n+1) (.expression F known path calls (.binary op a b)) before)
        (Config.of n (.expression F known (path ++ [0]) calls a) before)
  | right {Γ τ} (n F known path calls op) (a b : RExpr E Γ τ) before after (x : Val E.layout τ) k
      (admitted : known = true ∨ τ.containsCalldata = false) (logical : (op = .and || op = .or) = true)
      (prior : (((family G program plan n).expression F known (path ++ [0]) calls a >>=
        fun v => AM.lift (Solidity.Source.getV v)).run before = (.ok x, after)))
      (key : x.key = some k) (selected : ((op = .and && k = 0) || (op = .or && k = 1)) = false) :
      BinaryEdge G program plan (Config.of (n+1) (.expression F known path calls (.binary op a b)) before)
        (Config.of n (.expression F known (path ++ [1]) calls b) after)

theorem binary_origin {E Γ τ} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls op) (a b : RExpr E Γ τ) before receipt
    (refused : (Config.of (n+1) (.expression F known path calls (.binary op a b)) before).Refused G program plan receipt) :
    ∃ child, BinaryEdge G program plan (Config.of (n+1) (.expression F known path calls (.binary op a b)) before) child ∧
      child.Refused G program plan receipt := by
  change ((ExpressionStep.run G F n known ((family G program plan n).expressionCalls F known calls) path (.binary op a b)).run before).1 = _ at refused
  simp only [ExpressionStep.run, Family.expressionCalls, Family.arguments] at refused
  have admitted := expression_wrapper_admitted _ _ _ before receipt refused
  have body := expression_wrapper_origin _ _ _ before receipt refused
  cases logical : (op = .and || op = .or) with
  | false =>
    simp only [logical, Bool.false_eq_true, ↓reduceIte] at body
    refine ⟨_, .pair n F known path calls op a b before admitted logical, ?_⟩
    apply sole_child_origin _ _ _ before receipt body
    intro values
    ordinary_go
  | true =>
    simp only [logical, ↓reduceIte] at body
    rw [← bind_assoc] at body
    rcases bind_origin _ _ before receipt body with head | ⟨x, after, prior, tail⟩
    · exact ⟨_, .left n F known path calls op a b before admitted logical,
        expression_lift_tail_origin _ _ before receipt head⟩
    · cases key : x.key with
      | none => simp only [key] at tail; cases tail
      | some k =>
        simp only [key] at tail
        cases selected : ((op = .and && k = 0) || (op = .or && k = 1)) with
        | true => simp only [selected, ↓reduceIte] at tail; cases tail
        | false =>
          simp only [selected, Bool.false_eq_true, ↓reduceIte] at tail
          refine ⟨_, .right n F known path calls op a b before after x k admitted logical prior key selected, ?_⟩
          apply sole_child_origin _ _ _ after receipt tail
          intro value
          ordinary_go

/-- Conditional successors retain the actual test evaluation and selected state. -/
inductive ConditionalEdge {E} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) : Config E → Config E → Prop where
  | test {Γ τ} (n F known path calls) (c : RExpr E Γ .bool)
      (yes no : RExpr E Γ τ) (before : State E Γ)
      (admitted : known = true ∨ τ.containsCalldata = false) :
      ConditionalEdge G program plan
        (Config.of (n+1) (.expression F known path calls (.cond c yes no)) before)
        (Config.of n (.expression F known (path ++ [0]) calls c) before)
  | yes {Γ τ} (n F known path calls) (c : RExpr E Γ .bool)
      (yes no : RExpr E Γ τ) (before after : State E Γ)
      (admitted : known = true ∨ τ.containsCalldata = false)
      (prior : (((family G program plan n).expression F known (path ++ [0]) calls c >>=
        fun value => AM.lift (Solidity.Source.getV value)).run before =
          (.ok (.bool true), after))) :
      ConditionalEdge G program plan
        (Config.of (n+1) (.expression F known path calls (.cond c yes no)) before)
        (Config.of n (.expression F known (path ++ [1]) calls yes) after)
  | no {Γ τ} (n F known path calls) (c : RExpr E Γ .bool)
      (yes no : RExpr E Γ τ) (before after : State E Γ)
      (admitted : known = true ∨ τ.containsCalldata = false)
      (prior : (((family G program plan n).expression F known (path ++ [0]) calls c >>=
        fun value => AM.lift (Solidity.Source.getV value)).run before =
          (.ok (.bool false), after))) :
      ConditionalEdge G program plan
        (Config.of (n+1) (.expression F known path calls (.cond c yes no)) before)
        (Config.of n (.expression F known (path ++ [2]) calls no) after)

theorem ConditionalEdge.fuel {E G program plan} {parent child : Config E}
    (edge : ConditionalEdge G program plan parent child) :
    child.fuel + 1 = parent.fuel := by
  cases edge <;> rfl

/-- Extract the actual predecessor invocation, preserving the refusal receipt. -/
theorem conditional_origin {E Γ τ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls)
    (c : RExpr E Γ .bool) (yes no : RExpr E Γ τ) before receipt
    (refused : (Config.of (n+1) (.expression F known path calls (.cond c yes no)) before).Refused G program plan receipt) :
    ∃ child, ConditionalEdge G program plan
      (Config.of (n+1) (.expression F known path calls (.cond c yes no)) before) child ∧
      child.Refused G program plan receipt := by
  change ((ExpressionStep.run G F n known
    ((family G program plan n).expressionCalls F known calls) path (.cond c yes no)).run before).1 = _ at refused
  simp only [ExpressionStep.run, Family.expressionCalls, Family.arguments] at refused
  have admitted := expression_wrapper_admitted _ _ _ before receipt refused
  have body := expression_wrapper_origin _ _ _ before receipt refused
  rw [← bind_assoc] at body
  rcases bind_origin _ _ before receipt body with head | ⟨value, after, prior, tail⟩
  · exact ⟨_, .test n F known path calls c yes no before admitted,
      expression_lift_tail_origin _ _ before receipt head⟩
  · cases value <;> try contradiction
    rename_i selected
    cases selected with
    | false => exact ⟨_, .no n F known path calls c yes no before after admitted prior, tail⟩
    | true => exact ⟨_, .yes n F known path calls c yes no before after admitted prior, tail⟩

/-- Calls evaluate converted arguments before entering the callee in empty
locals. The declaration lookup remains inside the actual internal invocation. -/
inductive CallEdge {E} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) : Config E → Config E → Prop where
  | arguments {Γ ps rs} (n F known path calls) (d : Decl)
      (signature : d.fnSig E = some (ps, rs)) (args : RConvArgs E Γ ps)
      (before : State E Γ) (admitted : known = true ∨ (STy.ret rs).containsCalldata = false) :
      CallEdge G program plan
        (Config.of (n+1) (.expression F known path calls (.call d signature args)) before)
        (Config.of n (.converted F known (path ++ [0]) calls args) before)
  | callee {Γ ps rs} (n F known path calls) (d : Decl)
      (signature : d.fnSig E = some (ps, rs)) (args : RConvArgs E Γ ps)
      (before after : State E Γ) (values : Vals E.layout ps)
      (admitted : known = true ∨ (STy.ret rs).containsCalldata = false)
      (prior : ((family G program plan n).converted F known (path ++ [0]) calls args).run before =
        (.ok values, after)) :
      CallEdge G program plan
        (Config.of (n+1) (.expression F known path calls (.call d signature args)) before)
        (Config.of n (.internal F known (path ++ [1]) calls d values rs) (L0 E, after.2))

theorem CallEdge.fuel {E G program plan} {parent child : Config E}
    (edge : CallEdge G program plan parent child) : child.fuel + 1 = parent.fuel := by
  cases edge <;> rfl

theorem call_origin {E Γ ps rs} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls) (d : Decl)
    (signature : d.fnSig E = some (ps, rs)) (args : RConvArgs E Γ ps) before receipt
    (refused : (Config.of (n+1) (.expression F known path calls (.call d signature args)) before).Refused G program plan receipt) :
    ∃ child, CallEdge G program plan
      (Config.of (n+1) (.expression F known path calls (.call d signature args)) before) child ∧
      child.Refused G program plan receipt := by
  change ((ExpressionStep.run G F n known
    ((family G program plan n).expressionCalls F known calls) path (.call d signature args)).run before).1 = _ at refused
  simp only [ExpressionStep.run, Family.expressionCalls, Family.arguments] at refused
  have admitted := expression_wrapper_admitted _ _ _ before receipt refused
  have body := expression_wrapper_origin _ _ _ before receipt refused
  rcases two_bind_origin _ _ _ before receipt body with head | ⟨values, after, prior, tail⟩
  · exact ⟨_, .arguments n F known path calls d signature args before admitted, head⟩
  · exact ⟨_, .callee n F known path calls d signature args before after values admitted prior,
      sub_origin _ _ after receipt tail⟩

/-- The selected call starts after the mutating test, at path `[1]`. Its
callee refusal has the same receipt at the parent and child invocations. -/
theorem conditional_selected_control {E} (G : Glob E) (F : Fr) (state : St E) :
    let c : RExpr E [.bool] .bool := .assign (.local .here) (.bool true)
    let branch : RExpr E [.bool] (.ret []) := .call FamilyExamples.calleeDecl (by rfl) .nil
    let other : RExpr E [.bool] (.ret []) := .cond (.bool false) branch branch
    let parent := Config.of 12 (.expression F true [] [] (.cond c branch other))
      (.cons (.bool false) .nil, state)
    let child := Config.of 11 (.expression F true [1] [] branch)
      (.cons (.bool true) .nil, state)
    let next : Items E [] false .body [] [] := .nil
    let site : Point E [] := ⟨.items (FamilyExamples.calleeGuard E) next,
      [1, 1, 0, 0], [FamilyExamples.calleeDecl], FamilyExamples.calleeGlob G,
      { F with checked := true }, 0, none, none, true⟩
    let receipt : Refusal E := ⟨[], site, (.nil, state), (.nil, state)⟩
    ConditionalEdge (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none parent child ∧
      child.Refused (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none receipt ∧
      parent.Refused (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none receipt := by
  exact ⟨.yes 11 F true [] [] _ _ _ _ _ (.inl rfl) rfl, by rfl, by rfl⟩

end Solidity.Source.AssumptionV2.Traversal
