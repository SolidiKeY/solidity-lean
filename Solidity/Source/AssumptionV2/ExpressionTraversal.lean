import Solidity.Source.AssumptionV2.Provenance

/-! Local operational expression provenance. Each edge fixes a source branch,
its complete predecessor invocation and the actual successful state prefixes.
This does not assert aggregate root-to-site provenance. -/
namespace Solidity.Source.AssumptionV2.Traversal

/-- These constructors invoke no recursive callback. -/
inductive ImmediateExpression {E Γ} : {τ : STy} → RExpr E Γ τ → Prop where
  | const (q) : ImmediateExpression (.const q)
  | bytes (lit len) : ImmediateExpression (.bytesLit lit len)
  | address (digits) : ImmediateExpression (.addressLit digits)
  | bool (value) : ImmediateExpression (.bool value)
  | string (bytes) : ImmediateExpression (.str bytes)
  | local {τ} (index : Idx Γ τ) : ImmediateExpression (.local index)
  | this (name) : ImmediateExpression (.this name)
  | comparison (op a b) : ImmediateExpression (.compareConst op a b)
  | magic {τ} (b name) (typed : b.memberTy name = some τ) : ImmediateExpression (.magic b name typed)

/-- Syntax witnesses fix the complete sole callback, including its kind and path. -/
inductive SoleExpression {E Γ} (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl) : {τ : STy} → {α : Type} → RExpr E Γ τ → Invocation E Γ α → Prop where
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
  | builtin {σs τ} (b) (args : RArgs E Γ σs) (h : b.callTy E.isBase E.mapFree σs = some τ) : SoleExpression F known path calls (.builtin b args h) (.builtin F known (path ++ [0]) calls b args τ)
  | member (a i h) : SoleExpression F known path calls (.member a i h) (.expression F known (path ++ [0]) calls a)
  | structure (h args) : SoleExpression F known path calls (.structNew h args) (.converted F known (path ++ [0]) calls args)
  | transfer (a v) : SoleExpression F known path calls (.transfer a v) (.pay F known path calls a v)
  | send (a v) : SoleExpression F known path calls (.send a v) (.pay F known path calls a v)
  | encode (k args) : SoleExpression F known path calls (.abiEncode k args) (.args F known (path ++ [0]) calls args)
  | decode (data hs hd) : SoleExpression F known path calls (.abiDecode data hs hd) (.expression F known (path ++ [0]) calls data)
  | inlineArray (args h) : SoleExpression F known path calls (.inlineArray args h) (.converted F known (path ++ [0]) calls args)
  | newArray (ht len hi) : SoleExpression F known path calls (.newArray ht len hi) (.expression F known (path ++ [0]) calls len)

inductive AssignmentExpression {E Γ} : {τ σ : STy} → RExpr E Γ τ → RExpr E Γ σ → RLVal E Γ τ → Prop where
  | assign (l rhs) : AssignmentExpression (.assign l rhs) rhs l
  | compound (op l rhs h) : AssignmentExpression (.compound op l rhs h) rhs l
  | copy (l rhs h) : AssignmentExpression (.assignCopy l rhs h) rhs l

inductive IndexExpression {E Γ} : {τ σ ρ : STy} → RExpr E Γ τ → RExpr E Γ σ → RExpr E Γ ρ → Prop where
  | array (a i h) : IndexExpression (.indexArray a i h) a i
  | bytes (a i h) : IndexExpression (.indexBytes a i h) a i
  | mapping (a i) : IndexExpression (.indexMapping a i) a i

/-- Preserve all typed call inputs, including the looked-up signature evidence. -/
structure ExternalInput (E : Env) (Γ : RCtx) where
  dn : DeclName
  ps : List STy
  rs : List STy
  target : RExpr E Γ (.contract dn)
  declaration : Decl
  signature : declaration.fnSig E = some (ps, rs)
  value : RExpr E Γ (.int IntTy.u256)
  arguments : RConvArgs E Γ ps

def ExternalInput.expression {E Γ} (input : ExternalInput E Γ) : RExpr E Γ (STy.ret input.rs) := .extCall input.target input.declaration input.signature input.value input.arguments

/-- Successful target and value normalization at their actual successor states. -/
structure ExternalValues {E Γ} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n : Nat) (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl) (input : ExternalInput E Γ) (before : State E Γ) where
  targetAfter : State E Γ
  valueAfter : State E Γ
  address : Solidity.Roadmap.Address
  amount : Int
  amountBounds : IntTy.u256.lo ≤ amount ∧ amount ≤ IntTy.u256.hi
  targetPrior : (((family G program plan n).expression F known (path ++ [0]) calls input.target >>= fun v => AM.lift (Solidity.Source.getV v)).run before = (.ok (.contract address), targetAfter))
  valuePrior : (((family G program plan n).expression F known (path ++ [1]) calls input.value >>= fun v => AM.lift (Solidity.Source.getV v)).run targetAfter = (.ok (.int amount amountBounds), valueAfter))

/-- The remaining successful external-call prefix, in evaluation order. -/
structure ExternalPrefix {E Γ} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n : Nat) (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl) (input : ExternalInput E Γ) (before : State E Γ) extends ExternalValues G program plan n F known path calls input before where
  argsAfter : State E Γ
  encodedAfter : State E Γ
  instanceAfter : State E Γ
  after : State E Γ
  values : Vals E.layout input.ps
  encoded : Solidity.Roadmap.Bytes
  resolvedInstance : Option String
  world : St E
  argsPrior : ((family G program plan n).converted F known (path ++ [2]) calls input.arguments).run valueAfter = (.ok values, argsAfter)
  encodedPrior : (AM.lift (Solidity.Source.encodeVals F n false values.toR)).run argsAfter = (.ok encoded, encodedAfter)
  instancePrior : (AM.lift (Solidity.Source.instanceAt G address)).run encodedAfter = (.ok resolvedInstance, instanceAfter)
  worldPrior : (AM.lift (Solidity.Source.EM.st)).run instanceAfter = (.ok world, after)
  codePresent : (resolvedInstance.isNone && !G.hasCode world.events address) = false

/-- Exactly the immediate recursive visits selected by the expression layer. -/
inductive ExpressionEdge {E} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) : Config E → Config E → Prop where
  | sole {Γ τ α} (n F known path calls) (e : RExpr E Γ τ) (invocation : Invocation E Γ α) before (site : SoleExpression F known path calls e invocation) (admitted : known = true ∨ τ.containsCalldata = false) :
      ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls e) before) (Config.of n invocation before)
  | assignmentRhs {Γ τ σ} (n F known path calls) (e : RExpr E Γ τ) (rhs : RExpr E Γ σ) (l : RLVal E Γ τ) (site : AssignmentExpression e rhs l) (before : State E Γ) (admitted : known = true ∨ τ.containsCalldata = false) :
      ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls e) before) (Config.of n (.expression F known (path ++ [1]) calls rhs) before)
  | assignmentLocation {Γ τ σ} (n F known path calls) (e : RExpr E Γ τ) (rhs : RExpr E Γ σ) (l : RLVal E Γ τ) (site : AssignmentExpression e rhs l) (before after : State E Γ) (value : RVal E.layout σ)
      (admitted : known = true ∨ τ.containsCalldata = false) (prior : ((family G program plan n).expression F known (path ++ [1]) calls rhs).run before = (.ok value, after)) :
      ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls e) before) (Config.of n (.location F known (path ++ [0]) calls l) after)
  | binaryPair {Γ τ} (n F known path calls op) (a b : RExpr E Γ τ) before (admitted : known = true ∨ τ.containsCalldata = false) (logical : (op = .and || op = .or) = false) :
      ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls (.binary op a b)) before) (Config.of n (.pair F known path calls a b) before)
  | binaryLeft {Γ τ} (n F known path calls op) (a b : RExpr E Γ τ) before (admitted : known = true ∨ τ.containsCalldata = false) (logical : (op = .and || op = .or) = true) :
      ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls (.binary op a b)) before) (Config.of n (.expression F known (path ++ [0]) calls a) before)
  | binaryRight {Γ τ} (n F known path calls op) (a b : RExpr E Γ τ) before after (x : Val E.layout τ) k (admitted : known = true ∨ τ.containsCalldata = false) (logical : (op = .and || op = .or) = true)
      (prior : (((family G program plan n).expression F known (path ++ [0]) calls a >>= fun v => AM.lift (Solidity.Source.getV v)).run before = (.ok x, after)))
      (key : x.key = some k) (selected : ((op = .and && k = 0) || (op = .or && k = 1)) = false) : ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls (.binary op a b)) before)
        (Config.of n (.expression F known (path ++ [1]) calls b) after)
  | constantInitializer {Γ τ} (n F known path calls) (d : Decl) (typed : d.varTy E = some τ) (ri : RInit E) (before : State E Γ)
      (admitted : known = true ∨ τ.containsCalldata = false) (constant : d.isConst = true) (found : G.prog.consts d = some ri) :
      ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls (.state d typed)) before) (Config.of n (.expression F known (path ++ [0]) calls ri.e) (L0 E, before.2))
  | indexBase {Γ τ σ ρ} (n F known path calls) (e : RExpr E Γ τ) (a : RExpr E Γ σ) (i : RExpr E Γ ρ) (site : IndexExpression e a i) before (admitted : known = true ∨ τ.containsCalldata = false) :
      ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls e) before) (Config.of n (.expression F known (path ++ [0]) calls a) before)
  | indexArray {Γ loc τ len} (n F known path calls) (a : RExpr E Γ (.array loc τ len)) (i h before middle after value av) (admitted : known = true ∨ τ.containsCalldata = false)
      (prior : ((family G program plan n).expression F known (path ++ [0]) calls a).run before = (.ok value, middle)) (normal : (AM.lift (Solidity.Source.getV value)).run middle = (.ok av, after)) :
      ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls (.indexArray a i h)) before) (Config.of n (.expression F known (path ++ [1]) calls i) after)
  | indexBytes (n F known path calls a i h before after value) (admitted : known = true ∨ (STy.fixedBytes 1 (by decide)).containsCalldata = false)
      (prior : ((family G program plan n).expression F known (path ++ [0]) calls a).run before = (.ok value, after)) :
      ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls (.indexBytes a i h)) before) (Config.of n (.expression F known (path ++ [1]) calls i) after)
  | indexMapping {Γ τk τv} (n F known path calls) (a : RExpr E Γ (.mapping τk τv)) (i before middle after value hp p) (admitted : known = true ∨ τv.containsCalldata = false)
      (prior : ((family G program plan n).expression F known (path ++ [0]) calls a).run before = (.ok value, middle)) (normal : (AM.lift (Solidity.Source.getV value)).run middle = (.ok (.storRef hp p), after)) :
      ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls (.indexMapping a i)) before) (Config.of n (.expression F known (path ++ [1]) calls i) after)
  | sliceBase {Γ τ} (n F known path calls) (a : RExpr E Γ τ) (ha s hs e he last before) (admitted : known = true ∨ τ.containsCalldata = false) :
      ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls (.slice a ha s hs e he last)) before) (Config.of n (.expression F known (path ++ [0]) calls a) before)
  | sliceStart {Γ τ} (n F known path calls) (a : RExpr E Γ τ) (ha s hs e he last before after av) (admitted : known = true ∨ τ.containsCalldata = false)
      (prior : (((family G program plan n).expression F known (path ++ [0]) calls a >>= fun v => AM.lift (Solidity.Source.getV v)).run before = (.ok av, after))) :
      ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls (.slice a ha s hs e he last)) before) (Config.of n (.expression F known (path ++ [1]) calls s) after)
  | sliceStop {Γ τ} (n F known path calls) (a : RExpr E Γ τ) (ha s hs e he last before middle after av si) (admitted : known = true ∨ τ.containsCalldata = false)
      (base : (((family G program plan n).expression F known (path ++ [0]) calls a >>= fun v => AM.lift (Solidity.Source.getV v)).run before = (.ok av, middle)))
      (start : (((family G program plan n).expression F known (path ++ [1]) calls s >>= fun v => AM.lift (Solidity.Source.indexNat v)).run middle = (.ok si, after))) :
      ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls (.slice a ha s hs e he last)) before) (Config.of n (.expression F known (path ++ [2]) calls e) after)
  | externalTarget {Γ} (n F known path calls) (input : ExternalInput E Γ) before (admitted : known = true ∨ (STy.ret input.rs).containsCalldata = false) :
      ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls input.expression) before) (Config.of n (.expression F known (path ++ [0]) calls input.target) before)
  | externalValue {Γ} (n F known path calls) (input : ExternalInput E Γ) before after address (admitted : known = true ∨ (STy.ret input.rs).containsCalldata = false)
      (prior : (((family G program plan n).expression F known (path ++ [0]) calls input.target >>= fun v => AM.lift (Solidity.Source.getV v)).run before = (.ok (.contract address), after))) :
      ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls input.expression) before) (Config.of n (.expression F known (path ++ [1]) calls input.value) after)
  | externalArguments {Γ} (n F known path calls) (input : ExternalInput E Γ) before (admitted : known = true ∨ (STy.ret input.rs).containsCalldata = false)
      (executed : ExternalValues G program plan n F known path calls input before) :
      ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls input.expression) before) (Config.of n (.converted F known (path ++ [2]) calls input.arguments) executed.valueAfter)
  | externalAddress {Γ} (n F known path calls) (input : ExternalInput E Γ) before (admitted : known = true ∨ (STy.ret input.rs).containsCalldata = false)
      (executed : ExternalPrefix G program plan n F known path calls input before) : ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls input.expression) before)
        (Config.of n (.address F (path ++ [3]) calls executed.address ⟨executed.amount.toNat % 2^256, Nat.mod_lt _ (by decide)⟩
          (G.selector (Solidity.Source.sigOf E.layout input.declaration.name input.ps) ++ executed.encoded) (input.declaration.fnMut == some .view || input.declaration.fnMut == some .pure)) (L0 E, executed.after.2))
  | conditionalTest {Γ τ} (n F known path calls) (c : RExpr E Γ .bool) (yes no : RExpr E Γ τ) (before : State E Γ) (admitted : known = true ∨ τ.containsCalldata = false) : ExpressionEdge G program plan
        (Config.of (n+1) (.expression F known path calls (.cond c yes no)) before) (Config.of n (.expression F known (path ++ [0]) calls c) before)
  | conditionalYes {Γ τ} (n F known path calls) (c : RExpr E Γ .bool) (yes no : RExpr E Γ τ) (before after : State E Γ) (admitted : known = true ∨ τ.containsCalldata = false)
      (prior : (((family G program plan n).expression F known (path ++ [0]) calls c >>= fun value => AM.lift (Solidity.Source.getV value)).run before = (.ok (.bool true), after))) : ExpressionEdge G program plan
        (Config.of (n+1) (.expression F known path calls (.cond c yes no)) before) (Config.of n (.expression F known (path ++ [1]) calls yes) after)
  | conditionalNo {Γ τ} (n F known path calls) (c : RExpr E Γ .bool) (yes no : RExpr E Γ τ) (before after : State E Γ) (admitted : known = true ∨ τ.containsCalldata = false)
      (prior : (((family G program plan n).expression F known (path ++ [0]) calls c >>= fun value => AM.lift (Solidity.Source.getV value)).run before = (.ok (.bool false), after))) : ExpressionEdge G program plan
        (Config.of (n+1) (.expression F known path calls (.cond c yes no)) before) (Config.of n (.expression F known (path ++ [2]) calls no) after)
  | callArguments {Γ ps rs} (n F known path calls) (d : Decl) (signature : d.fnSig E = some (ps, rs)) (args : RConvArgs E Γ ps) (before : State E Γ) (admitted : known = true ∨ (STy.ret rs).containsCalldata = false) :
      ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls (.call d signature args)) before) (Config.of n (.converted F known (path ++ [0]) calls args) before)
  | callCallee {Γ ps rs} (n F known path calls) (d : Decl) (signature : d.fnSig E = some (ps, rs)) (args : RConvArgs E Γ ps) (before after : State E Γ) (values : Vals E.layout ps)
      (admitted : known = true ∨ (STy.ret rs).containsCalldata = false) (prior : ((family G program plan n).converted F known (path ++ [0]) calls args).run before = (.ok values, after)) : ExpressionEdge G program plan
        (Config.of (n+1) (.expression F known path calls (.call d signature args)) before) (Config.of n (.internal F known (path ++ [1]) calls d values rs) (L0 E, after.2))

theorem expression_wrapper_origin {E Γ α} (known : Bool) (ty : STy) (action : AM E Γ α) (before : State E Γ) (receipt : Refusal E)
    (refused : ((AM.withLibraryCalldata known ty action).run before).1 = .error (.refused receipt)) : (known = true ∨ ty.containsCalldata = false) ∧ (action.run before).1 = .error (.refused receipt) := by
  cases known with
  | true => exact ⟨.inl rfl, refused⟩
  | false =>
    cases h : ty.containsCalldata with
    | true => simp only [AM.withLibraryCalldata, h, ↓reduceIte] at refused; cases refused
    | false => simp only [AM.withLibraryCalldata, h, Bool.false_eq_true, ↓reduceIte] at refused; exact ⟨.inr rfl, refused⟩

/-- Expose the landed successor layer; no evaluator or callback is replaced. -/
local macro "open_expression" h:ident before:ident receipt:ident admitted:ident body:ident : tactic => `(tactic|
  (change ((ExpressionStep.run _ _ _ _ _ _ _).run $before).1 = _ at $h:ident
   simp only [ExpressionStep.run, Family.expressionCalls, Family.arguments] at $h:ident
   obtain ⟨$admitted:ident, $body:ident⟩ := expression_wrapper_origin _ _ _ $before $receipt $h))

theorem expression_lift_tail_origin {E Γ α β} (action : AM E Γ α) (next : α → Solidity.Source.EM E Γ β) (before : State E Γ) (receipt : Refusal E)
    (refused : ((action >>= fun value => AM.lift (next value)).run before).1 = .error (.refused receipt)) : (action.run before).1 = .error (.refused receipt) := by
  rcases bind_origin _ _ before receipt refused with head | ⟨value, after, _, tail⟩
  · exact head
  · exact False.elim (RefusalInvariant.lift (P := fun _ => False) _ _ _ tail)

theorem immediate_expression_no_refusal {E Γ τ} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) (n F known path calls) (e : RExpr E Γ τ) (immediate : ImmediateExpression e) :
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

private theorem sole_child_origin {E Γ α β} (action : AM E Γ α) (next : α → AM E Γ β) (ordinary : ∀ value, RefusalInvariant (fun _ => False) (next value)) before receipt
    (refused : ((action >>= next).run before).1 = .error (.refused receipt)) : (action.run before).1 = .error (.refused receipt) := by
  rcases bind_origin _ _ before receipt refused with head | ⟨value, after, _, tail⟩
  · exact head
  · exact False.elim (ordinary value after receipt tail)

/-- Ordinary effects cannot create a refusal; only recursive callbacks can. -/
local macro "ordinary_go" : tactic => `(tactic|
  repeat' first
    | (with_reducible exact RefusalInvariant.pure _)
    | (with_reducible exact RefusalInvariant.lift _)
    | (with_reducible exact RefusalInvariant.halt _)
    | (with_reducible refine RefusalInvariant.bind ?_ (fun _ => ?_))
    | contradiction
    | split)

theorem sole_expression_origin {E Γ τ α} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) (n F known path calls) (e : RExpr E Γ τ) (invocation : Invocation E Γ α)
    (site : SoleExpression F known path calls e invocation) before receipt (refused : (Config.of (n+1) (.expression F known path calls e) before).Refused G program plan receipt) :
    (Config.of n invocation before).Refused G program plan receipt := by
  cases site
  all_goals open_expression refused before receipt _admitted body
  all_goals first
    | exact body
    | apply sole_child_origin _ _ _ before receipt body
      intro value
      ordinary_go

theorem assignment_origin {E Γ τ σ} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) (n F known path calls) (e : RExpr E Γ τ) (rhs : RExpr E Γ σ) (l : RLVal E Γ τ)
    (site : AssignmentExpression e rhs l) before receipt (refused : (Config.of (n+1) (.expression F known path calls e) before).Refused G program plan receipt) :
    ∃ child, ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls e) before) child ∧ child.Refused G program plan receipt := by
  have admitted : known = true ∨ τ.containsCalldata = false := by
    change ((ExpressionStep.run G F n known ((family G program plan n).expressionCalls F known calls) path e).run before).1 = _ at refused
    unfold ExpressionStep.run at refused
    exact (expression_wrapper_origin _ _ _ before receipt refused).1
  have origin : (((family G program plan n).expression F known (path ++ [1]) calls rhs).run before).1 = .error (.refused receipt) ∨
      ∃ value after, ((family G program plan n).expression F known (path ++ [1]) calls rhs).run before = (.ok value, after) ∧
        (((family G program plan n).location F known (path ++ [0]) calls l).run after).1 = .error (.refused receipt) := by
    cases site
    all_goals open_expression refused before receipt _admitted body
    all_goals rcases bind_origin _ _ before receipt body with head | ⟨value, after, prior, tail⟩
    all_goals first
      | exact .inl head
      | refine .inr ⟨value, after, prior, ?_⟩
        apply sole_child_origin _ _ _ after receipt tail; intro loc; ordinary_go
  rcases origin with head | ⟨value, after, prior, tail⟩
  · exact ⟨_, .assignmentRhs n F known path calls e rhs l site before admitted, head⟩
  · exact ⟨_, .assignmentLocation n F known path calls e rhs l site before after value admitted prior, tail⟩

theorem binary_origin {E Γ τ} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) (n F known path calls op) (a b : RExpr E Γ τ) before receipt
    (refused : (Config.of (n+1) (.expression F known path calls (.binary op a b)) before).Refused G program plan receipt) :
    ∃ child, ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls (.binary op a b)) before) child ∧ child.Refused G program plan receipt := by
  open_expression refused before receipt admitted body
  cases logical : (op = .and || op = .or) with
  | false =>
    simp only [logical, Bool.false_eq_true, ↓reduceIte] at body
    refine ⟨_, .binaryPair n F known path calls op a b before admitted logical, ?_⟩
    apply sole_child_origin _ _ _ before receipt body; intro values; ordinary_go
  | true =>
    simp only [logical, ↓reduceIte] at body
    rw [← bind_assoc] at body
    rcases bind_origin _ _ before receipt body with head | ⟨x, after, prior, tail⟩
    · exact ⟨_, .binaryLeft n F known path calls op a b before admitted logical,
        expression_lift_tail_origin _ _ before receipt head⟩
    · cases key : x.key with
      | none => simp only [key] at tail; cases tail
      | some k =>
        simp only [key] at tail
        cases selected : ((op = .and && k = 0) || (op = .or && k = 1)) with
        | true => simp only [selected, ↓reduceIte] at tail; cases tail
        | false =>
          simp only [selected, Bool.false_eq_true, ↓reduceIte] at tail
          refine ⟨_, .binaryRight n F known path calls op a b before after x k admitted logical prior key selected, ?_⟩
          apply sole_child_origin _ _ _ after receipt tail; intro value; ordinary_go

theorem constant_origin {E Γ τ} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) (n F known path calls) (d : Decl) (typed : d.varTy E = some τ) (before : State E Γ) receipt
    (refused : (Config.of (n+1) (.expression F known path calls (.state d typed)) before).Refused G program plan receipt) :
    ∃ child, ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls (.state d typed)) before) child ∧ child.Refused G program plan receipt := by
  open_expression refused before receipt admitted body
  cases constant : d.isConst with
  | false =>
    simp only [constant, Bool.false_eq_true, ↓reduceIte] at body
    split at body <;> (apply False.elim; apply (show RefusalInvariant (fun _ => False) _ from ?_) before receipt body; ordinary_go)
  | true =>
    simp only [constant, ↓reduceIte] at body
    cases found : G.prog.consts d with
    | none => simp only [found] at body; cases body
    | some ri =>
      simp only [found] at body
      refine ⟨_, .constantInitializer n F known path calls d typed ri before admitted constant found, ?_⟩
      apply sub_origin _ _ before receipt
      apply sole_child_origin _ _ _ before receipt body; intro value; ordinary_go

private theorem lift_prefix_origin {E Γ α β} (action : Solidity.Source.EM E Γ α) (next : α → AM E Γ β) before receipt (refused : ((AM.lift action >>= next).run before).1 = .error (.refused receipt)) :
    ∃ value after, (AM.lift action).run before = (.ok value, after) ∧ (next value |>.run after).1 = .error (.refused receipt) := by
  rcases bind_origin _ _ before receipt refused with head | tail
  · exact False.elim (RefusalInvariant.lift (P := fun _ => False) _ _ _ head)
  · exact tail

theorem index_origin {E Γ τ σ ρ} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls) (e : RExpr E Γ τ) (a : RExpr E Γ σ) (i : RExpr E Γ ρ) (site : IndexExpression e a i) before receipt
    (refused : (Config.of (n+1) (.expression F known path calls e) before).Refused G program plan receipt) :
    ∃ child, ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls e) before) child ∧ child.Refused G program plan receipt := by
  cases site with
  | array a i h =>
    open_expression refused before receipt admitted body
    rcases bind_origin _ _ before receipt body with head | ⟨value, middle, prior, tail⟩
    · exact ⟨_, .indexBase n F known path calls _ a i (.array a i h) before admitted, head⟩
    · obtain ⟨av, after, normal, tail⟩ := lift_prefix_origin _ _ middle receipt tail
      refine ⟨_, .indexArray n F known path calls a i h before middle after value av admitted prior normal, ?_⟩
      apply sole_child_origin _ _ _ after receipt tail; intro value; ordinary_go
  | bytes a i h =>
    open_expression refused before receipt admitted body
    rcases bind_origin _ _ before receipt body with head | ⟨value, after, prior, tail⟩
    · exact ⟨_, .indexBase n F known path calls _ a i (.bytes a i h) before admitted, head⟩
    · refine ⟨_, .indexBytes n F known path calls a i h before after value admitted prior, ?_⟩
      apply sole_child_origin _ _ _ after receipt tail; intro value; ordinary_go
  | mapping a i =>
    open_expression refused before receipt admitted body
    rcases bind_origin _ _ before receipt body with head | ⟨value, middle, prior, tail⟩
    · exact ⟨_, .indexBase n F known path calls _ a i (.mapping a i) before admitted, head⟩
    · obtain ⟨av, after, normal, tail⟩ := lift_prefix_origin _ _ middle receipt tail
      cases av with
      | memRef impossible addr => cases impossible
      | cdRef impossible off len => cases impossible
      | storRef hp p =>
        refine ⟨_, .indexMapping n F known path calls a i before middle after value hp p admitted prior normal, ?_⟩
        apply sole_child_origin _ _ _ after receipt tail; intro value; ordinary_go

theorem slice_origin {E Γ τ σ ρ} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls) (a : RExpr E Γ τ) (ha) (s : RExpr E Γ σ) (hs) (e : RExpr E Γ ρ) (he last) before receipt
    (refused : (Config.of (n+1) (.expression F known path calls (.slice a ha s hs e he last)) before).Refused G program plan receipt) :
    ∃ child, ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls (.slice a ha s hs e he last)) before) child ∧ child.Refused G program plan receipt := by
  open_expression refused before receipt admitted body
  rw [← bind_assoc] at body
  rcases bind_origin _ _ before receipt body with head | ⟨av, middle, base, tail⟩
  · exact ⟨_, .sliceBase n F known path calls a ha s hs e he last before admitted, expression_lift_tail_origin _ _ before receipt head⟩
  · rw [← bind_assoc] at tail
    rcases bind_origin _ _ middle receipt tail with head | ⟨si, after, start, tail⟩
    · exact ⟨_, .sliceStart n F known path calls a ha s hs e he last before middle av admitted base, expression_lift_tail_origin _ _ middle receipt head⟩
    · refine ⟨_, .sliceStop n F known path calls a ha s hs e he last before middle after av si admitted base start, ?_⟩
      apply sole_child_origin _ _ _ after receipt tail; intro value; ordinary_go

theorem external_origin {E Γ} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) (n F known path calls) (input : ExternalInput E Γ) before receipt
    (refused : (Config.of (n+1) (.expression F known path calls input.expression) before).Refused G program plan receipt) :
    ∃ child, ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls input.expression) before) child ∧ child.Refused G program plan receipt := by
  simp only [ExternalInput.expression] at refused
  open_expression refused before receipt admitted body
  rw [← bind_assoc] at body
  rcases bind_origin _ _ before receipt body with head | ⟨av, targetAfter, targetPrior, tail⟩
  · exact ⟨_, .externalTarget n F known path calls input before admitted, expression_lift_tail_origin _ _ before receipt head⟩
  · cases av with
    | memRef impossible addr => cases impossible
    | storRef impossible p => cases impossible
    | cdRef impossible off len => cases impossible
    | contract address =>
      simp only [pure_bind] at tail
      rw [← bind_assoc] at tail
      rcases bind_origin _ _ targetAfter receipt tail with head | ⟨vv, valueAfter, valuePrior, tail⟩
      · exact ⟨_, .externalValue n F known path calls input before targetAfter address admitted targetPrior,
          expression_lift_tail_origin _ _ targetAfter receipt head⟩
      · cases vv with
        | memRef impossible addr => cases impossible
        | storRef impossible p => cases impossible
        | cdRef impossible off len => cases impossible
        | int amount bounds =>
          simp only [input.signature] at tail
          let valuesPrefix : ExternalValues G program plan n F known path calls input before := ⟨targetAfter, valueAfter, address, amount, bounds, targetPrior, valuePrior⟩
          rcases bind_origin _ _ valueAfter receipt tail with head | ⟨values, argsAfter, argsPrior, tail⟩
          · exact ⟨_, .externalArguments n F known path calls input before admitted valuesPrefix, head⟩
          · obtain ⟨encoded, encodedAfter, encodedPrior, tail⟩ := lift_prefix_origin _ _ argsAfter receipt tail
            obtain ⟨resolved, instanceAfter, instancePrior, tail⟩ := lift_prefix_origin _ _ encodedAfter receipt tail
            obtain ⟨world, after, worldPrior, tail⟩ := lift_prefix_origin _ _ instanceAfter receipt tail
            cases present : (resolved.isNone && !G.hasCode world.events address) with
            | true => simp only [present, ↓reduceIte] at tail; cases tail
            | false =>
              simp only [present, Bool.false_eq_true, ↓reduceIte] at tail
              let executed : ExternalPrefix G program plan n F known path calls input before :=
                ⟨valuesPrefix, argsAfter, encodedAfter, instanceAfter, after, values, encoded, resolved, world, argsPrior, encodedPrior, instancePrior, worldPrior, present⟩
              refine ⟨_, .externalAddress n F known path calls input before admitted executed, ?_⟩
              apply sub_origin _ _ after receipt
              apply sole_child_origin _ _ _ after receipt tail; intro value; ordinary_go

theorem conditional_origin {E Γ τ} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) (n F known path calls) (c : RExpr E Γ .bool) (yes no : RExpr E Γ τ) before receipt
    (refused : (Config.of (n+1) (.expression F known path calls (.cond c yes no)) before).Refused G program plan receipt) : ∃ child, ExpressionEdge G program plan
      (Config.of (n+1) (.expression F known path calls (.cond c yes no)) before) child ∧ child.Refused G program plan receipt := by
  open_expression refused before receipt admitted body
  rw [← bind_assoc] at body
  rcases bind_origin _ _ before receipt body with head | ⟨value, after, prior, tail⟩
  · exact ⟨_, .conditionalTest n F known path calls c yes no before admitted,
      expression_lift_tail_origin _ _ before receipt head⟩
  · cases value <;> try contradiction
    rename_i selected
    cases selected with
    | false => exact ⟨_, .conditionalNo n F known path calls c yes no before after admitted prior, tail⟩
    | true => exact ⟨_, .conditionalYes n F known path calls c yes no before after admitted prior, tail⟩

theorem call_origin {E Γ ps rs} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) (n F known path calls) (d : Decl)
    (signature : d.fnSig E = some (ps, rs)) (args : RConvArgs E Γ ps) before receipt (refused : (Config.of (n+1) (.expression F known path calls (.call d signature args)) before).Refused G program plan receipt) :
    ∃ child, ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls (.call d signature args)) before) child ∧ child.Refused G program plan receipt := by
  open_expression refused before receipt admitted body
  rcases two_bind_origin _ _ _ before receipt body with head | ⟨values, after, prior, tail⟩
  · exact ⟨_, .callArguments n F known path calls d signature args before admitted, head⟩
  · exact ⟨_, .callCallee n F known path calls d signature args before after values admitted prior,
      sub_origin _ _ after receipt tail⟩

theorem ExpressionEdge.fuel {E G program plan} {parent child : Config E} (edge : ExpressionEdge G program plan parent child) : child.fuel + 1 = parent.fuel := by
  cases edge <;> rfl

private theorem sole_edge_origin {E Γ τ α} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls) (e : RExpr E Γ τ) (invocation : Invocation E Γ α) (site : SoleExpression F known path calls e invocation) before receipt
    (refused : (Config.of (n+1) (.expression F known path calls e) before).Refused G program plan receipt) :
    ∃ child, ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls e) before) child ∧ child.Refused G program plan receipt := by
  have admitted : known = true ∨ τ.containsCalldata = false := by
    change ((ExpressionStep.run G F n known ((family G program plan n).expressionCalls F known calls) path e).run before).1 = _ at refused
    unfold ExpressionStep.run at refused
    exact (expression_wrapper_origin _ _ _ before receipt refused).1
  exact ⟨_, .sole n F known path calls e invocation before site admitted,
    sole_expression_origin G program plan n F known path calls e invocation site before receipt refused⟩

/-- From actual refusal, extract the selected predecessor-fuel invocation and
its exact state, branch-specific operational edge and unchanged refusal receipt. -/
theorem expression_origin {E Γ τ} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) (n F known path calls) (e : RExpr E Γ τ) before receipt
    (refused : (Config.of (n+1) (.expression F known path calls e) before).Refused G program plan receipt) : ∃ child, ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls e) before) child ∧
      child.fuel = n ∧ child.Refused G program plan receipt := by
  suffices ∃ child, ExpressionEdge G program plan (Config.of (n+1) (.expression F known path calls e) before) child ∧ child.Refused G program plan receipt by
    obtain ⟨child, edge, same⟩ := this
    exact ⟨child, edge, Nat.add_right_cancel edge.fuel, same⟩
  cases e with
  | const q => exact False.elim ((immediate_expression_no_refusal G program plan n F known path calls (.const q) (.const q)) before receipt refused)
  | bytesLit lit len => exact False.elim ((immediate_expression_no_refusal G program plan n F known path calls (.bytesLit lit len) (.bytes lit len)) before receipt refused)
  | addressLit digits => exact False.elim ((immediate_expression_no_refusal G program plan n F known path calls (.addressLit digits) (.address digits)) before receipt refused)
  | bool b => exact False.elim ((immediate_expression_no_refusal G program plan n F known path calls (.bool b) (.bool b)) before receipt refused)
  | str bs => exact False.elim ((immediate_expression_no_refusal G program plan n F known path calls (.str bs) (.string bs)) before receipt refused)
  | «local» i => exact False.elim ((immediate_expression_no_refusal G program plan n F known path calls (.local i) (.local i)) before receipt refused)
  | «this» name => exact False.elim ((immediate_expression_no_refusal G program plan n F known path calls (.this name) (.this name)) before receipt refused)
  | compareConst op a b => exact False.elim ((immediate_expression_no_refusal G program plan n F known path calls (.compareConst op a b) (.comparison op a b)) before receipt refused)
  | magic b name typed => exact False.elim ((immediate_expression_no_refusal G program plan n F known path calls (.magic b name typed) (.magic b name typed)) before receipt refused)
  | tuple args => exact sole_edge_origin G program plan n F known path calls (.tuple args) _ (.tuple args) before receipt refused
  | conv a h => exact sole_edge_origin G program plan n F known path calls (.conv a h) _ (.conv a h) before receipt refused
  | convExplicit a h => exact sole_edge_origin G program plan n F known path calls (.convExplicit a h) _ (.explicit a h) before receipt refused
  | unary op a => exact sole_edge_origin G program plan n F known path calls (.unary op a) _ (.unary op a) before receipt refused
  | incDec inc pre l => exact sole_edge_origin G program plan n F known path calls (.incDec inc pre l) _ (.incDec inc pre l) before receipt refused
  | delete l => exact sole_edge_origin G program plan n F known path calls (.delete l) _ (.delete l) before receipt refused
  | compare op a b => exact sole_edge_origin G program plan n F known path calls (.compare op a b) _ (.compare op a b) before receipt refused
  | shiftLike op a b h => exact sole_edge_origin G program plan n F known path calls (.shiftLike op a b h) _ (.shift op a b h) before receipt refused
  | length a h => exact sole_edge_origin G program plan n F known path calls (.length a h) _ (.length a h) before receipt refused
  | payable a => exact sole_edge_origin G program plan n F known path calls (.payable a) _ (.payable a) before receipt refused
  | balance a => exact sole_edge_origin G program plan n F known path calls (.balance a) _ (.balance a) before receipt refused
  | builtin b args h => exact sole_edge_origin G program plan n F known path calls (.builtin b args h) _ (.builtin b args h) before receipt refused
  | member a i h => exact sole_edge_origin G program plan n F known path calls (.member a i h) _ (.member a i h) before receipt refused
  | structNew h args => exact sole_edge_origin G program plan n F known path calls (.structNew h args) _ (.structure h args) before receipt refused
  | transfer a v => exact sole_edge_origin G program plan n F known path calls (.transfer a v) _ (.transfer a v) before receipt refused
  | send a v => exact sole_edge_origin G program plan n F known path calls (.send a v) _ (.send a v) before receipt refused
  | abiEncode k args => exact sole_edge_origin G program plan n F known path calls (.abiEncode k args) _ (.encode k args) before receipt refused
  | abiDecode data hs hd => exact sole_edge_origin G program plan n F known path calls (.abiDecode data hs hd) _ (.decode data hs hd) before receipt refused
  | inlineArray args h => exact sole_edge_origin G program plan n F known path calls (.inlineArray args h) _ (.inlineArray args h) before receipt refused
  | newArray ht len hi => exact sole_edge_origin G program plan n F known path calls (.newArray ht len hi) _ (.newArray ht len hi) before receipt refused
  | assign l rhs => exact (assignment_origin G program plan n F known path calls (.assign l rhs) rhs l (.assign l rhs) before receipt refused)
  | compound op l rhs h => exact (assignment_origin G program plan n F known path calls (.compound op l rhs h) rhs l (.compound op l rhs h) before receipt refused)
  | assignCopy l rhs h => exact (assignment_origin G program plan n F known path calls (.assignCopy l rhs h) rhs l (.copy l rhs h) before receipt refused)
  | indexArray a i h => exact (index_origin G program plan n F known path calls (.indexArray a i h) a i (.array a i h) before receipt refused)
  | indexBytes a i h => exact (index_origin G program plan n F known path calls (.indexBytes a i h) a i (.bytes a i h) before receipt refused)
  | indexMapping a i => exact (index_origin G program plan n F known path calls (.indexMapping a i) a i (.mapping a i) before receipt refused)
  | binary op a b => exact (binary_origin G program plan n F known path calls op a b before receipt refused)
  | state d typed => exact (constant_origin G program plan n F known path calls d typed before receipt refused)
  | slice a ha start hs stop he last => exact (slice_origin G program plan n F known path calls a ha start hs stop he last before receipt refused)
  | cond c yes no => exact (conditional_origin G program plan n F known path calls c yes no before receipt refused)
  | call d signature args => exact (call_origin G program plan n F known path calls d signature args before receipt refused)
  | extCall target d signature value args => exact (external_origin G program plan n F known path calls ⟨_, _, _, target, d, signature, value, args⟩ before receipt refused)

/-- A mutating test selects a distinct call at `[1]` in the changed local state. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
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
    ExpressionEdge (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none parent child ∧
      child.Refused (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none receipt ∧
      parent.Refused (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none receipt ∧
      ∃ extracted, ExpressionEdge (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none parent extracted ∧
        extracted.fuel = 11 ∧ extracted.Refused (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none receipt := by
  refine ⟨.conditionalYes 11 F true [] [] _ _ _ _ _ (.inl rfl) rfl, by rfl, by rfl, ?_⟩
  apply expression_origin
  rfl

end Solidity.Source.AssumptionV2.Traversal
