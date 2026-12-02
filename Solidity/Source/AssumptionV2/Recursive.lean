import Solidity.Source.AssumptionV2.Execution

/-! Statement successors and closed recursive Source assumption execution.
The closed family preserves every legacy execution and its exact full state at
the same horizon. Actual loop/callee refusal controls use this family; generic
reached-site and runtime-entry provenance remains a separate proof obligation. -/
namespace Solidity.Source.AssumptionV2
open Solidity.Roadmap Solidity.Source.EM

structure StatementCalls (E : Env) extends ItemsCalls E where
  loop : {R : List STy} → {M u : Bool} → {Γ Δ : RCtx} → Fr → List Nat → List Decl →
    Nat → Option (Continuation E) → ROptBool E Γ → ROptExpr E Γ → Stmt E R M ⟨true, u⟩ Γ Δ →
    Locals E.layout Γ → AM E [] (Out E.layout Γ Γ)
  converted : {Γ : RCtx} → {ps : List STy} → Fr → List Nat → List Decl → RConvArgs E Γ ps → AM E Γ (Vals E.layout ps)
  library : Fr → List Nat → List Decl → Decl → {ps : List STy} → Vals E.layout ps →
    (rs : List STy) → AM E [] (Except Bytes (Vals E.layout rs))
  address : Fr → List Nat → List Decl → Address → Word → Bytes → Bool → AM E [] Outcome
  resume : Fr → Resume E

namespace StatementStep
variable {E : Env} {R : List STy} {M : Bool} {k : SCtx} {Γ Δ Θ : RCtx}

private theorem bind_congr {Γ α β} (action : AM E Γ α) (left right : α → AM E Γ β)
    (same : ∀ value, left value = right value) : (action >>= left) = (action >>= right) :=
  congrArg (fun next => action >>= next) (funext same)
private theorem bind_congr₂ {Γ α β} {a b : AM E Γ α} {f g : α → AM E Γ β}
    (head : a = b) (tail : ∀ x, f x = g x) : (a >>= f) = (b >>= g) := by
  rw [head]; exact bind_congr b f g tail
private theorem lift_pure {Γ α} (value : α) : AM.lift (pure value : Solidity.Source.EM E Γ α) = pure value := rfl
private theorem lift_halt {Γ α} (why : Solidity.Source.Halt) :
    AM.lift (Solidity.Source.EM.halt why : Solidity.Source.EM E Γ α) = AM.halt why := rfl

def block (ops : StatementCalls E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
    (path : List Nat) (calls : List Decl) (items : Items E R M k Γ Δ) (locals : Locals E.layout Γ) :
    AM E [] (Out E.layout Γ Γ) := do
  AM.lift (EM.lift (← ops.items F (path ++ [0]) calls nps ph items locals).close)

def branch (ops : StatementCalls E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
    (path : List Nat) (calls : List Decl) (cond : RExpr E Γ .bool)
    (yes : Stmt E R M k Γ Δ) (no : Option (Stmt E R M k Γ Θ)) (locals : Locals E.layout Γ) :
    AM E [] (Out E.layout Γ Γ) := do
  let (cv, l1) ← AM.sub locals (ops.expression F (path ++ [0]) calls cond)
  match ← AM.lift (getV cv) with
  | .bool true => AM.lift (EM.lift (← ops.statement F (path ++ [1]) calls nps ph yes l1).close)
  | _ => match no with
    | none => pure (.normal l1)
    | some no => AM.lift (EM.lift (← ops.statement F (path ++ [2]) calls nps ph no l1).close)

def whileLoop (ops : StatementCalls E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
    (path : List Nat) (calls : List Decl) {lp u : Bool} (cond : RExpr E Γ .bool)
    (body : Stmt E R M ⟨true, u⟩ Γ Δ) (locals : Locals E.layout Γ) :
    AM E [] (Out E.layout Γ Γ) := do
  let (cv, l1) ← AM.sub locals (ops.expression F (path ++ [0]) calls cond)
  match ← AM.lift (getV cv) with
  | .bool true =>
    match ← ops.statement F (path ++ [1]) calls nps ph body l1 with
    | .normal l2 => ops.statement F path calls nps ph (.whileLoop (l := lp) cond body) (← AM.lift (EM.lift (l2.restore _)))
    | .cont l2 => ops.statement F path calls nps ph (.whileLoop (l := lp) cond body) l2
    | .brk l2 => pure (.normal l2)
    | .ret l2 => pure (.ret l2)
  | _ => pure (.normal l1)

def doWhile (ops : StatementCalls E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
    (path : List Nat) (calls : List Decl) {lp u : Bool} (body : Stmt E R M ⟨true, u⟩ Γ Δ)
    (cond : RExpr E Γ .bool) (locals : Locals E.layout Γ) : AM E [] (Out E.layout Γ Γ) := do
  let l1 ← match ← ops.statement F (path ++ [0]) calls nps ph body locals with
    | .normal l2 => AM.lift (EM.lift (l2.restore _))
    | .cont l2 => pure l2
    | .brk l2 => return .normal l2
    | .ret l2 => return .ret l2
  let (cv, l3) ← AM.sub l1 (ops.expression F (path ++ [1]) calls cond)
  match ← AM.lift (getV cv) with
  | .bool true => ops.statement F path calls nps ph (.doWhile (l := lp) body cond) l3
  | _ => pure (.normal l3)

def forLoop (ops : StatementCalls E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
    (path : List Nat) (calls : List Decl) {u : Bool} (init : Stmt E R M ⟨true, u⟩ Γ Δ)
    (cond : ROptBool E Δ) (post : ROptExpr E Δ) (body : Stmt E R M ⟨true, u⟩ Δ Θ)
    (locals : Locals E.layout Γ) : AM E [] (Out E.layout Γ Γ) := do
  match ← ops.statement F (path ++ [0]) calls nps ph init locals with
  | .normal l1 =>
    match ← ops.loop F (path ++ [1]) calls nps ph cond post body l1 with
    | .normal l2 => pure (.normal (← AM.lift (EM.lift (l2.restore _))))
    | .ret l2 => pure (.ret (← AM.lift (EM.lift (l2.restore _))))
    | _ => AM.halt (.stuck "for loop")
  | _ => AM.halt (.stuck "for initializer")

def tryLibrary (ops : StatementCalls E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
    (path : List Nat) (calls : List Decl) {ps rs : List STy} (decl : Decl) (args : RConvArgs E Γ ps)
    (ok : Items E R M k (rs.reverseAux Γ) Δ) (cat : Items E R M k (.string .memory :: Γ) Θ)
    (locals : Locals E.layout Γ) : AM E [] (Out E.layout Γ Γ) := do
  let (argv, l1) ← AM.sub locals (ops.converted F (path ++ [0]) calls args)
  match ← ops.library F (path ++ [1]) calls decl argv rs with
  | .ok values =>
    let o ← ops.items F (path ++ [2]) calls nps ph ok (values.onto l1)
    AM.lift (do lift (← lift (o.up Γ)).close)
  | .error data =>
    match errorStringBytes data with
    | none => AM.halt (.revert data)
    | some message =>
      let text ← AM.lift (allocRef (Data.string (D := E.layout) (l := .memory) message))
      let o ← ops.items F (path ++ [3]) calls nps ph cat (.cons text l1)
      AM.lift (do lift (← lift (o.up Γ)).close)

def tryCall (G : Glob E) (ops : StatementCalls E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (path : List Nat) (calls : List Decl) {dn : DeclName} {ps rs : List STy}
    (target : RExpr E Γ (.contract dn)) (decl : Decl) (args : RConvArgs E Γ ps)
    (ok : Items E R M k (rs.reverseAux Γ) Δ) (cbind : Bool)
    (cat : Items E R M k (catchCtx cbind Γ) Θ) (locals : Locals E.layout Γ) : AM E [] (Out E.layout Γ Γ) := do
  let (out, l1) ← AM.sub locals (do
    let a ← match ← AM.lift (getV (← ops.expression F (path ++ [0]) calls target)) with
      | .contract x => pure x
    let vs ← ops.converted F (path ++ [1]) calls args
    let ps := match decl.fnSig E with | some (ps, _) => ps | none => []
    let input := G.selector (sigOf E.layout decl.name ps) ++ (← AM.lift (encodeVals F n false vs.toR))
    if (← AM.lift (instanceAt G a)).isNone && !G.hasCode (← AM.lift st).events a then AM.halt (.revert [])
    let (out, _) ← AM.sub (L0 E) (ops.address F (path ++ [2]) calls a ⟨0, by decide⟩ input
      (decl.fnMut == some .view || decl.fnMut == some .pure))
    pure out)
  match out with
  | .success data =>
    if data.length < 32 * rs.length then AM.halt (.revert [])
    let vs ← AM.lift (EM.lift (decodeVals E.layout data rs 0))
    let o ← ops.items F (path ++ [3]) calls nps ph ok (vs.onto l1)
    AM.lift (do lift (← lift (o.up Γ)).close)
  | .revert data =>
    match cbind, cat with
    | true, cat =>
      let r ← AM.lift (allocRef (Data.bytes (D := E.layout) (l := .memory) data))
      let o ← ops.items F (path ++ [4]) calls nps ph cat (.cons r l1)
      AM.lift (do lift (← lift (o.up Γ)).close)
    | false, cat =>
      let o ← ops.items F (path ++ [4]) calls nps ph cat l1
      AM.lift (EM.lift o.close)

/-- Expose the old outer constructor immediately. All recursive children go
through the open callbacks, including calls within legacy expressions. -/
def old (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (ops : StatementCalls E) (path : List Nat) (calls : List Decl)
    (s : RStmt E R M k Γ Δ) (l : Locals E.layout Γ) : AM E [] (Out E.layout Γ Δ) :=
  match s with
  | .expr e => do
    let (_, l') ← AM.sub l (ops.expression F (path ++ [0]) calls e)
    pure (.normal l')
  | .placeholder _ => PlaceholderStep.run G.pipeline n (ops.resume F) ph l
  | .declVar τ => do
    let (v, l') ← AM.sub l (AM.lift (zeroVal (E := E) n τ))
    pure (.normal (.cons v l'))
  | .declInit (τ := τ) e _ => do
    let (v, l') ← AM.sub l (do
      let rv ← ops.expression F (path ++ [0]) calls e
      AM.lift (do getV (← convRV F n τ rv)))
    pure (.normal (.cons v l'))
  | .declTuple slots e _ => do
    let (vs, l') ← AM.sub l (do AM.lift (EM.lift (← ops.expression F (path ++ [0]) calls e).untuple))
    let (l'', _) ← AM.sub l' (AM.lift (pushVals F n slots vs l'))
    pure (.normal l'')
  | .block b => block ops F nps ph path calls (.legacy b) l
  | .ifThen c t => branch ops F nps ph path calls c (.legacy t) (Θ := Γ) none l
  | .ifElse c t f => branch ops F nps ph path calls c (.legacy t) (some (.legacy f)) l
  | .whileLoop (l := lp) c body => whileLoop ops F nps ph path calls (lp := lp) c (.legacy body) l
  | .doWhile (l := lp) body c => doWhile ops F nps ph path calls (lp := lp) (.legacy body) c l
  | .forLoop init c post body => forLoop ops F nps ph path calls (.legacy init) c post (.legacy body) l
  | .skip => pure (.normal l)
  | .brk => pure (.brk l)
  | .cont => pure (.cont l)
  | .ret _ => pure (.ret l)
  | .retVal (τ := τ) _ e _ => do
    let (v, l1) ← AM.sub l (do
      let rv ← ops.expression F (path ++ [0]) calls e
      AM.lift (do getV (← convRV F n τ rv)))
    pure (.ret (← AM.lift (EM.lift (l1.setAt (Γ.length - (nps + R.length)) v))))
  | .retTuple es => do
    let (vs, l1) ← AM.sub l (ops.converted F (path ++ [0]) calls es)
    pure (.ret (← AM.lift (EM.lift (setRets l1 (Γ.length - (nps + R.length)) vs))))
  | .emit (ps := ps) ev _ args => do
    let (vs, l1) ← AM.sub l (ops.converted F (path ++ [0]) calls args)
    let data ← AM.lift (encodeVals F n false vs.toR)
    if F.static then AM.halt (.revert [])
    AM.lift (modSt fun s => { s with logs := (F.this, G.selector (sigOf E.layout ev.name ps) ++ data) :: s.logs })
    pure (.normal l1)
  | .revertError (ps := ps) er _ args => do
    let (vs, _) ← AM.sub l (ops.converted F (path ++ [0]) calls args)
    let data ← AM.lift (encodeVals F n false vs.toR)
    AM.halt (.revert (G.selector (sigOf E.layout er.name ps) ++ data))
  | .rethrow i => do
    match l.get i with
    | .memRef _ a => AM.halt (.revert (← AM.lift (heapBytes a)))
    | _ => AM.halt (.stuck "rethrow")
  | .tryLibrary d _ _ args ok cat => tryLibrary ops F nps ph path calls d args (.legacy ok) (.legacy cat) l
  | .tryCall target d _ args ok cbind cat => tryCall G ops F n nps ph path calls target d args (.legacy ok) cbind (.legacy cat) l

def run (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (plan : FailureExecution.RuntimePlan) (known : Bool) (ops : StatementCalls E)
    (path : List Nat) (calls : List Decl) (s : Stmt E R M k Γ Δ) (l : Locals E.layout Γ) :
    AM E [] (Out E.layout Γ Δ) :=
  match s with
  | .legacy s => old G F n nps ph ops path calls s l
  | .assume guard next => do
    let point : Point E Γ := ⟨.statement guard next, path, calls, G, F, nps,
      ph.map Continuation.erase, plan, known⟩
    let (_, after) ← AM.sub l (AM.check (ops.toBlockCalls.boolean F (path ++ [0]) calls) point)
    ops.statement F (path ++ [1]) calls nps ph next after
  | .block b => block ops F nps ph path calls b l
  | .ifThen c t => branch ops F nps ph path calls c t (Θ := Γ) none l
  | .ifElse c t f => branch ops F nps ph path calls c t (some f) l
  | .whileLoop (l := lp) c body => whileLoop ops F nps ph path calls (lp := lp) c body l
  | .doWhile (l := lp) body c => doWhile ops F nps ph path calls (lp := lp) body c l
  | .forLoop init c post body => forLoop ops F nps ph path calls init c post body l
  | .tryLibrary d _ _ args ok cat => tryLibrary ops F nps ph path calls d args ok cat l
  | .tryCall target d _ args ok cbind cat => tryCall G ops F n nps ph path calls target d args ok cbind cat l

/-- Comparison callbacks only; no annotated-family closure is claimed. -/
def legacy (G : Glob E) (n : Nat) (plan : FailureExecution.RuntimePlan) (known : Bool) : StatementCalls E where
  toItemsCalls := ItemsStep.legacy G n plan known
  loop F _ _ nps ph cond post body locals := AM.lift (forIter G F n nps (ph.map Continuation.erase) cond post body.erase locals plan known)
  converted F _ _ args := AM.lift (evalConvArgs G F n args plan known)
  library F _ _ decl _ values rs := AM.lift (callLibrary G F n decl values rs plan)
  address F _ _ a v input static := AM.lift (callAddr G F n a v input static plan)
  resume F := PlaceholderStep.legacy G F n plan known

private theorem tryCall_legacy (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (plan : FailureExecution.RuntimePlan) (known : Bool) (path : List Nat) (calls : List Decl)
    {dn : DeclName} {ps rs : List STy} (target : RExpr E Γ (.contract dn)) (decl : Decl)
    (sig : decl.fnSig E = some (ps, rs)) (args : RConvArgs E Γ ps)
    (ok : RItems E R M k (rs.reverseAux Γ) Δ) (cbind : Bool)
    (cat : RItems E R M k (catchCtx cbind Γ) Θ) (locals : Locals E.layout Γ) :
    tryCall G (legacy G n plan known) F n nps ph path calls target decl args (.legacy ok) cbind (.legacy cat) locals =
      AM.lift (execS G F (n + 1) nps (ph.map Continuation.erase)
        (.tryCall target decl sig args ok cbind cat) locals plan known) := by
  cases cbind <;> simp only [tryCall, legacy, ItemsStep.legacy, BlockCalls.legacy,
    Items.erase_legacy, execS, AM.lift_bind, AM.lift_sub]
  all_goals with_reducible apply bind_congr₂
  all_goals first | apply congrArg (AM.sub locals) | intro result
  all_goals repeat' first
    | (with_reducible rfl)
    | (with_reducible apply bind_congr)
    | intro value
    | simp_all only [AM.lift_bind, AM.lift_sub, lift_pure, lift_halt, Items.erase_legacy, bind_assoc, pure_bind]
    | split

theorem old_legacy (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (plan : FailureExecution.RuntimePlan) (known : Bool) (path : List Nat) (calls : List Decl)
    (s : RStmt E R M k Γ Δ) (locals : Locals E.layout Γ) :
    old G F n nps ph (legacy G n plan known) path calls s locals =
      AM.lift (execS G F (n + 1) nps (ph.map Continuation.erase) s locals plan known) := by
  cases s
  case tryCall => apply tryCall_legacy
  case placeholder h =>
    cases h
    exact PlaceholderStep.run_erased G F n nps plan known ph locals R k
  all_goals simp only [old, block, branch, whileLoop, doWhile, forLoop, tryLibrary,
    legacy, ItemsStep.legacy, BlockCalls.legacy, Stmt.erase_legacy, Items.erase_legacy, execS]
  all_goals try dsimp only [Stmt.erase]
  all_goals repeat' first
    | rfl
    | apply bind_congr
    | intro value
    | simp_all only [AM.lift_bind, AM.lift_sub, lift_pure, lift_halt, Stmt.erase_legacy, Items.erase_legacy, bind_assoc, pure_bind]
    | split

theorem run_legacy (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (plan : FailureExecution.RuntimePlan) (known : Bool) (path : List Nat) (calls : List Decl)
    (s : RStmt E R M k Γ Δ) (locals : Locals E.layout Γ) :
    run G F n nps ph plan known (legacy G n plan known) path calls (.legacy s) locals =
      AM.lift (execS G F (n + 1) nps (ph.map Continuation.erase) s locals plan known) :=
  old_legacy G F n nps ph plan known path calls s locals

end StatementStep
/-- The complete Eval operation family. Calldata knowledge is an argument where
Source accepts it; dispatch and library calls retain their own Source defaults. -/
structure Family (E : Env) where
  expression : {Γ : RCtx} → {τ : STy} → Fr → Bool → List Nat → List Decl → RExpr E Γ τ → AM E Γ (RVal E.layout τ)
  pair : {Γ : RCtx} → {σ τ : STy} → Fr → Bool → List Nat → List Decl → RExpr E Γ σ → RExpr E Γ τ → AM E Γ (RVal E.layout σ × RVal E.layout τ)
  args : {Γ : RCtx} → {τs : List STy} → Fr → Bool → List Nat → List Decl → RArgs E Γ τs → AM E Γ (RVals E.layout τs)
  converted : {Γ : RCtx} → {τs : List STy} → Fr → Bool → List Nat → List Decl → RConvArgs E Γ τs → AM E Γ (Vals E.layout τs)
  reversed : {Γ : RCtx} → {τs : List STy} → Fr → Bool → List Nat → List Decl → RArgs E Γ τs → AM E Γ (RVals E.layout τs)
  location : {Γ : RCtx} → {τ : STy} → Fr → Bool → List Nat → List Decl → RLVal E Γ τ → AM E Γ (Loc E.layout Γ τ)
  builtin : {Γ : RCtx} → {σs : List STy} → Fr → Bool → List Nat → List Decl → Builtin → RArgs E Γ σs → (τ : STy) → AM E Γ (RVal E.layout τ)
  pay : {Γ : RCtx} → Fr → Bool → List Nat → List Decl → RExpr E Γ (.address true) → RExpr E Γ (.int IntTy.u256) → AM E Γ Outcome
  statement : {R : List STy} → {M : Bool} → {k : SCtx} → {Γ Δ : RCtx} → Fr → Bool → List Nat → List Decl → Nat → Option (Continuation E) → Stmt E R M k Γ Δ → Locals E.layout Γ → AM E [] (Out E.layout Γ Δ)
  items : {R : List STy} → {M : Bool} → {k : SCtx} → {Γ Δ : RCtx} → Fr → Bool → List Nat → List Decl → Nat → Option (Continuation E) → Items E R M k Γ Δ → Locals E.layout Γ → AM E [] (Out E.layout Γ Δ)
  loop : {R : List STy} → {M u : Bool} → {Γ Δ : RCtx} → Fr → Bool → List Nat → List Decl → Nat → Option (Continuation E) → ROptBool E Γ → ROptExpr E Γ → Stmt E R M ⟨true, u⟩ Γ Δ → Locals E.layout Γ → AM E [] (Out E.layout Γ Γ)
  modifiers : Fr → Bool → (body : RBody E) → Body body → List (RModInv E body.locals) → Locals E.layout body.locals → List Nat → List Nat → List Decl → AM E [] (Locals E.layout body.locals)
  internal : Fr → Bool → List Nat → List Decl → Decl → {ps : List STy} → Vals E.layout ps → (rs : List STy) → AM E [] (RVal E.layout (.ret rs))
  library : Fr → List Nat → List Decl → Decl → {ps : List STy} → Vals E.layout ps → (rs : List STy) → AM E [] (Except Bytes (Vals E.layout rs))
  address : Fr → List Nat → List Decl → Address → Word → Bytes → Bool → AM E [] Outcome
  entry : List Nat → List Decl → Address → Address → Word → Bytes → Bool → String → Nat → (Nat × Nat × Heap E.layout) → AM E [] Outcome
  environment : List Nat → List Decl → Nat → Bool → AM E [] Outcome
  dispatch : Fr → List Nat → List Decl → Bytes → AM E [] Bytes

namespace Family
variable {E : Env}

/-- Pure callback assembly, never an additional evaluation/fuel step. -/
def arguments (ops : Family E) (F : Fr) (known : Bool) (calls : List Decl) {Γ : RCtx} : ArgumentHandler E Γ :=
  fun path request => match request with
  | .expr e => ops.expression F known path calls e
  | .args es => ops.args F known path calls es
  | .converted es => ops.converted F known path calls es
  | .reversed es => ops.reversed F known path calls es

def expressionCalls (ops : Family E) (F : Fr) (known : Bool) (calls : List Decl) : ExpressionCalls E where
  arguments := ops.arguments F known calls
  pair path _ _ a b := ops.pair F known path calls a b
  location path _ l := ops.location F known path calls l
  builtin path _ b args τ := ops.builtin F known path calls b args τ
  internal path d _ values rs := ops.internal F known path calls d values rs
  address path a value input static := ops.address F path calls a value input static
  pay path a value := ops.pay F known path calls a value

def blockCalls (ops : Family E) (known : Bool) : BlockCalls E where
  expression F path calls e := ops.expression F known path calls e
  statement F path calls nps ph s locals := ops.statement F known path calls nps ph s locals

def itemsCalls (ops : Family E) (known : Bool) : ItemsCalls E where
  toBlockCalls := ops.blockCalls known
  items F path calls nps ph s locals := ops.items F known path calls nps ph s locals

def forCalls (ops : Family E) (known : Bool) : ForCalls E where
  toBlockCalls := ops.blockCalls known
  loop F path calls nps ph cond post body locals := ops.loop F known path calls nps ph cond post body locals

def resume (ops : Family E) (F : Fr) (known : Bool) : Resume E :=
  fun cont locals => ops.modifiers F known cont.body cont.decorated cont.rest locals cont.bodyPath cont.modsPath cont.calls

def statementCalls (ops : Family E) (known : Bool) : StatementCalls E where
  toItemsCalls := ops.itemsCalls known
  loop F path calls nps ph cond post body locals := ops.loop F known path calls nps ph cond post body locals
  converted F path calls args := ops.converted F known path calls args
  library F path calls d _ values rs := ops.library F path calls d values rs
  address F path calls a value input static := ops.address F path calls a value input static
  resume F := ops.resume F known

def modifierCalls (ops : Family E) (F : Fr) (known : Bool) (calls : List Decl) : ModifierCalls E where
  arguments path args := ops.converted F known path calls args
  items path active nps ph s locals := ops.items F known path active nps ph s locals

/-- The declaration is pushed only after the actual lookup and frame checks
reach body entry. Arbitrary initial placeholders do not require such a lookup. -/
def bodyCall (ops : Family E) (G : Glob E) (program : Program G.prog) (calls : List Decl) : BodyCall G :=
  fun path F known d b found locals =>
    ops.modifiers F known b (program.body d b found) b.mods locals (path ++ [0]) (path ++ [1]) (calls ++ [d])

def addressCalls (ops : Family E) (calls : List Decl) : AddressCalls E where
  enter path a sender value input static c depth saved := ops.entry path calls a sender value input static c depth saved
  environment path depth static := ops.environment path calls depth static

def dispatchCalls (ops : Family E) (G : Glob E) (program : Program G.prog)
    (F : Fr) (calls : List Decl) : DispatchCalls G where
  expression path _ _ e := ops.expression F true path calls e
  internal path d _ values rs := ops.internal F true path calls d values rs
  body path d b found locals := ops.bodyCall G program calls path F true d b found locals

/-- Zero fuel preserves the original ordinary timeout category for every field. -/
def zero : Family E where
  expression _ _ _ _ _ := AM.halt .timeout
  pair _ _ _ _ _ _ := AM.halt .timeout
  args _ _ _ _ _ := AM.halt .timeout
  converted _ _ _ _ _ := AM.halt .timeout
  reversed _ _ _ _ _ := AM.halt .timeout
  location _ _ _ _ _ := AM.halt .timeout
  builtin _ _ _ _ _ _ _ := AM.halt .timeout
  pay _ _ _ _ _ _ := AM.halt .timeout
  statement _ _ _ _ _ _ _ _ := AM.halt .timeout
  items _ _ _ _ _ _ _ _ := AM.halt .timeout
  loop _ _ _ _ _ _ _ _ _ _ := AM.halt .timeout
  modifiers _ _ _ _ _ _ _ _ _ := AM.halt .timeout
  internal _ _ _ _ _ _ _ _ := AM.halt .timeout
  library _ _ _ _ _ _ _ := AM.halt .timeout
  address _ _ _ _ _ _ _ := AM.halt .timeout
  entry _ _ _ _ _ _ _ _ _ _ := AM.halt .timeout
  environment _ _ _ _ := AM.halt .timeout
  dispatch _ _ _ _ := AM.halt .timeout

/-- Every recursive edge selects the predecessor family. No legacy evaluator is
used as a callback, including calls inside guard evaluation and reentrant calls. -/
def successor (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n : Nat) (ops : Family E) : Family E where
  expression F known path calls e := ExpressionStep.run G F n known (ops.expressionCalls F known calls) path e
  pair F known path calls a b := ArgumentStep.pair G.pipeline (ops.arguments F known calls) path a b
  args F known path calls es := ArgumentStep.args (ops.arguments F known calls) path es
  converted F known path calls es := ArgumentStep.converted F n (ops.arguments F known calls) path es
  reversed F known path calls es := ArgumentStep.reversed (ops.arguments F known calls) path es
  location F known path calls l := ArgumentStep.location F n (ops.arguments F known calls) path l
  builtin F known path calls b args τ := BuiltinStep.run G F n (ops.arguments F known calls) path b args τ
  pay F known path calls a value := PaymentStep.run (ops.expressionCalls F known calls) path a value
  statement F known path calls nps ph s locals := StatementStep.run G F n nps ph plan known (ops.statementCalls known) path calls s locals
  items F known path calls nps ph s locals := ItemsStep.run G F nps ph plan known (ops.itemsCalls known) path calls s locals
  loop F known path calls nps ph cond post body locals := ForStep.run (ops.forCalls known) F nps ph path calls cond post body locals
  modifiers F known b decorated mods locals bodyPath modsPath calls := ModifierStep.run G F program (ops.modifierCalls F known calls) b decorated mods locals bodyPath modsPath calls
  internal F known path calls d _ values rs := InternalStep.run G F n known (ops.bodyCall G program calls) path d values rs
  library F path calls d _ values rs := LibraryStep.run G F n plan (fun child frame known decl _ vs rs => ops.internal frame known child calls decl vs rs) path d values rs
  address F path calls a value input static := AddressStep.run G F plan (ops.addressCalls calls) path a value input static
  entry path calls a sender value input static c depth saved := EntryStep.run plan (fun child F input => ops.dispatch F child calls input) path a sender value input static c depth saved
  environment path calls depth static := EnvironmentStep.run G plan (ops.addressCalls calls) path depth static
  dispatch F path calls input := DispatchStep.run G F n (ops.dispatchCalls G program F calls) path input

end Family

/-- Closed recursive Source execution over the actual decorated runtime program.
This definition alone does not assert preservation or horizon stability. -/
def family {E : Env} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) : Nat → Family E
  | 0 => Family.zero
  | n + 1 => Family.successor G program plan n (family G program plan n)

namespace FamilyExamples
variable {E : Env}

def loopGuard (E : Env) : Guard E [.bool] := ⟨"after-loop-mutation", .local .here⟩
def loopItems (E : Env) : Items E [] false .body [.bool] [.bool] :=
  .stmt (.whileLoop (.local .here) (.block (.stmt
    (.legacy (.expr (.assign (.local .here) (.bool false))))
    (.assume (loopGuard E) .nil)))) .nil

/-- The guard is initially true. Actual loop-body assignment makes it false
before its first visit; this is execution of the closed decorated family. -/
theorem loop_refusal (G : Glob E) (F : Fr) (state : St E) :
    let next : Items E [] false ⟨true, false⟩ [.bool] [.bool] := .nil
    let point : Point E [.bool] := ⟨.items (loopGuard E) next, [0, 1, 0, 1], [], G, F, 0, none, none, true⟩
    let atGuard : State E [.bool] := (.cons (.bool false) .nil, state)
    ((family G (Program.legacy G.prog) none 12).items F true [] [] 0 none (loopItems E)
      (.cons (.bool true) .nil)).run (.nil, state) =
      (.error (.refused ⟨[.bool], point, atGuard, atGuard⟩), (.nil, state)) := by rfl

/-- With the condition initially false the body is not entered. -/
theorem loop_skipped (G : Glob E) (F : Fr) (state : St E) :
    ((family G (Program.legacy G.prog) none 12).items F true [] [] 0 none (loopItems E)
      (.cons (.bool false) .nil)).run (.nil, state) =
      (.ok (.normal (.cons (.bool false) .nil)), (.nil, state)) := by rfl

def calleeDecl : Decl := ⟨.function, "callee", none, false,
  .function (.ident "callee") .nil (some .internal) none .nil false none .nil (.some (.block .nil))⟩
def calleeBody (E : Env) : RBody E := ⟨[], [], false, [], [], .nil, []⟩
def calleeGlob (G : Glob E) : Glob E := { G with prog := { G.prog with body := fun _ => some (calleeBody E) } }
def calleeGuard (E : Env) : Guard E [] := ⟨"entered-callee", .bool false⟩
def calleeProgram (G : Glob E) : Program (calleeGlob G).prog where
  body _ b found := by
    have same : calleeBody E = b := Option.some.inj found
    subst b
    exact ⟨.assume (calleeGuard E) .nil, rfl⟩
  ctor := (Program.legacy (calleeGlob G).prog).ctor

/-- Actual typed call syntax enters the looked-up decorated body. The receipt
records the resolved declaration and the checked callee frame. -/
theorem callee_refusal (G : Glob E) (F : Fr) (state : St E) :
    let next : Items E [] false .body [] [] := .nil
    let point : Point E [] := ⟨.items (calleeGuard E) next, [1, 0, 0], [calleeDecl],
      calleeGlob G, { F with checked := true }, 0, none, none, true⟩
    ((family (calleeGlob G) (calleeProgram G) none 8).expression F true [] []
      (.call calleeDecl (by rfl) .nil : RExpr E [] (.ret []))).run (.nil, state) =
      (.error (.refused ⟨[], point, (.nil, state), (.nil, state)⟩), (.nil, state)) := by rfl

/-- Zero fuel never becomes refusal, even for an annotated input. -/
theorem items_timeout {R M k Γ Δ} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl) (nps : Nat) (ph : Option (Continuation E))
    (items : Items E R M k Γ Δ) (locals : Locals E.layout Γ) (state : State E []) :
    ((family G program plan 0).items F known path calls nps ph items locals).run state =
      (.error (.source .timeout), state) := by rfl

/-- True guards thread their mutation through actual closed item execution. -/
theorem true_completion (G : Glob E) (F : Fr) (state : St E) :
    let items : Items E [] false .body [.bool] [.bool] :=
      .assume ⟨"true", .assign (.local .here) (.bool true)⟩ .nil
    ((family G (Program.legacy G.prog) none 8).items F true [] [] 0 none items
      (.cons (.bool false) .nil)).run (.nil, state) =
      (.ok (.normal (.cons (.bool true) .nil)), (.nil, state)) := by rfl

/-- The closed family retains ordinary assert panic and revert bytes. -/
theorem ordinary_failures (G : Glob E) (F : Fr) (state : St E) :
    let panic : Items E [] false .body [] [] := .legacy (.stmt (.expr (.builtin .assert (.cons (.bool false) .nil) rfl)) .nil)
    let revert : Items E [] false .body [] [] := .legacy (.stmt (.expr (.builtin .revert .nil rfl)) .nil)
    ((family G (Program.legacy G.prog) none 12).items F true [] [] 0 none panic .nil).run (.nil, state) =
      (.error (.source (.revert (panicData .assert))), (.nil, state)) ∧
    ((family G (Program.legacy G.prog) none 12).items F true [] [] 0 none revert .nil).run (.nil, state) =
      (.error (.source (.revert [])), (.nil, state)) := by exact ⟨rfl, rfl⟩

theorem ordinary_stuck (G : Glob E) (F : Fr) (state : St E) :
    let items : Items E [] false .body [] [] := .legacy (.stmt (.expr (.unary .neg (.bool true))) .nil)
    ((family G (Program.legacy G.prog) none 8).items F true [] [] 0 none items .nil).run (.nil, state) =
      (.error (.source (.stuck "boolean unary")), (.nil, state)) := by rfl

end FamilyExamples

/-! Internal legacy-induction witnesses. These describe absence of annotations,
not admission conditions: every original syntax/body/placeholder embeds below.
Composite cases are required because loop execution reconstructs recursive syntax. -/
mutual
  def Stmt.Unannotated {E R M k Γ Δ} : Stmt E R M k Γ Δ → Prop
    | .legacy _ => True
    | .assume _ _ => False
    | .block items => items.Unannotated
    | .ifThen _ yes => yes.Unannotated
    | .ifElse _ yes no => yes.Unannotated ∧ no.Unannotated
    | .whileLoop _ body => body.Unannotated
    | .doWhile body _ => body.Unannotated
    | .forLoop init _ _ body => init.Unannotated ∧ body.Unannotated
    | .tryCall _ _ _ _ ok _ cat => ok.Unannotated ∧ cat.Unannotated
    | .tryLibrary _ _ _ _ ok cat => ok.Unannotated ∧ cat.Unannotated
  def Items.Unannotated {E R M k Γ Δ} : Items E R M k Γ Δ → Prop
    | .legacy _ | .nil => True
    | .assume _ _ => False
    | .stmt first rest => first.Unannotated ∧ rest.Unannotated
    | .unchecked body rest => body.Unannotated ∧ rest.Unannotated
end

def Body.Unannotated {E} {original : RBody E} (body : Body original) : Prop := body.items.Unannotated
def Continuation.Unannotated {E} (cont : Continuation E) : Prop := cont.decorated.Unannotated
def Program.Unannotated {E} {original : Solidity.Source.Program E} (program : Program original) : Prop :=
  (∀ d b found, (program.body d b found).Unannotated) ∧
  (∀ name b found, (program.ctor name b found).Unannotated)

theorem Stmt.unannotated_legacy {E R M k Γ Δ} (s : RStmt E R M k Γ Δ) :
    (Stmt.legacy s).Unannotated := True.intro
theorem Items.unannotated_legacy {E R M k Γ Δ} (items : RItems E R M k Γ Δ) :
    (Items.legacy items).Unannotated := True.intro
theorem Body.unannotated_legacy {E} (body : RBody E) : (Body.legacy body).Unannotated := True.intro
theorem Program.unannotated_legacy {E} (program : Solidity.Source.Program E) :
    (Program.legacy program).Unannotated := ⟨fun _ _ _ => True.intro, fun _ _ _ => True.intro⟩
theorem Continuation.unannotated_ofSource {E} (ph : Solidity.Source.Ph E)
    (bodyPath modsPath : List Nat) (calls : List Decl) :
    (Continuation.ofSource ph bodyPath modsPath calls).Unannotated := True.intro

/-- The witness survives a reconstructed loop, not just a literal legacy wrapper. -/
example {E R M l u Γ Δ} (cond : RExpr E Γ .bool) (body : RStmt E R M ⟨true, u⟩ Γ Δ) :
    (Stmt.whileLoop (l := l) cond (.legacy body)).Unannotated ∧
    (Items.stmt (.doWhile (l := l) (.legacy body) cond) (.legacy (.nil))).Unannotated :=
  ⟨Stmt.unannotated_legacy body, Stmt.unannotated_legacy body, Items.unannotated_legacy .nil⟩

/-- Arbitrary initial placeholders need no lookup, modifier-suffix or local-equality premise. -/
example {E} (program : Solidity.Source.Program E) (ph : Solidity.Source.Ph E)
    (bodyPath modsPath : List Nat) (calls : List Decl) :
    (Program.legacy program).Unannotated ∧ (Body.legacy ph.body).Unannotated ∧
    (Continuation.ofSource ph bodyPath modsPath calls).Unannotated ∧
    (Continuation.ofSource ph bodyPath modsPath calls).erase = ph :=
  ⟨Program.unannotated_legacy program, Body.unannotated_legacy ph.body,
    Continuation.unannotated_ofSource ph bodyPath modsPath calls, Continuation.erase_ofSource ph bodyPath modsPath calls⟩

/-- Comparison callbacks erase arbitrary unannotated composite item syntax.
This lemma is a successor equation, not closed-family preservation. -/
theorem ItemsStep.run_erased {E R M k Γ Δ} (G : Glob E) (F : Fr) (n nps : Nat)
    (ph : Option (Continuation E)) (plan : FailureExecution.RuntimePlan) (known : Bool)
    (path : List Nat) (calls : List Decl) (items : Items E R M k Γ Δ)
    (clean : items.Unannotated) (locals : Locals E.layout Γ) :
    ItemsStep.run G F nps ph plan known (ItemsStep.legacy G n plan known) path calls items locals =
      AM.lift (execItems G F (n + 1) nps (ph.map Continuation.erase) items.erase locals plan known) := by
  cases items with
  | legacy old => exact ItemsStep.run_legacy G F n nps ph plan known path calls old locals
  | assume guard next => cases clean
  | nil => rfl
  | stmt first rest =>
    simpa only [ItemsStep.run, ItemsStep.stmt, ItemsStep.legacy, BlockCalls.legacy, Items.erase, Stmt.erase_legacy] using
      ItemsStep.run_legacy G F n nps ph plan known path calls (.stmt first.erase rest.erase) locals
  | unchecked inner rest =>
    simpa only [ItemsStep.run, ItemsStep.unchecked, ItemsStep.legacy, BlockCalls.legacy, Items.erase] using
      ItemsStep.run_legacy G F n nps ph plan known path calls (.unchecked inner.erase rest.erase) locals

/-- The comparison factory observes body erasure, even for reconstructed loops.
Actual annotated execution is not being equated with erased execution here. -/
theorem ForStep.run_erased {E R M u Γ Δ} (G : Glob E) (F : Fr) (n nps : Nat)
    (ph : Option (Continuation E)) (plan : FailureExecution.RuntimePlan) (known : Bool)
    (path : List Nat) (calls : List Decl) (cond : ROptBool E Γ) (post : ROptExpr E Γ)
    (body : Stmt E R M ⟨true, u⟩ Γ Δ) (locals : Locals E.layout Γ) :
    ForStep.run (ForStep.legacy G n plan known) F nps ph path calls cond post body locals =
      AM.lift (forIter G F (n + 1) nps (ph.map Continuation.erase) cond post body.erase locals plan known) := by
  simpa only [ForStep.run, ForStep.legacy, BlockCalls.legacy, Stmt.erase_legacy] using
    ForStep.run_legacy G F n nps ph plan known path calls cond post body.erase locals

/-- Pointwise equality on the induction domain, not equality of unrestricted
callback records. The retained placeholder is fixed but otherwise arbitrary. -/
structure BlockCalls.UnannotatedEq {E} (first later : BlockCalls E) (nps : Nat)
    (ph : Option (Continuation E)) : Prop where
  expression : ∀ {Γ τ} F path calls (e : RExpr E Γ τ), first.expression F path calls e = later.expression F path calls e
  statement : ∀ {R M k Γ Δ} F path calls (s : Stmt E R M k Γ Δ), s.Unannotated → ∀ locals,
    first.statement F path calls nps ph s locals = later.statement F path calls nps ph s locals

structure ItemsStep.UnannotatedEq {E} (first later : ItemsCalls E) (nps : Nat)
    (ph : Option (Continuation E)) : Prop where
  block : BlockCalls.UnannotatedEq first.toBlockCalls later.toBlockCalls nps ph
  items : ∀ {R M k Γ Δ} F path calls (s : Items E R M k Γ Δ), s.Unannotated → ∀ locals,
    first.items F path calls nps ph s locals = later.items F path calls nps ph s locals

namespace ItemsStep
variable {E : Env} {R : List STy} {M : Bool} {k : SCtx} {Γ Δ Θ : RCtx}
  {first later : ItemsCalls E} {nps : Nat} {ph : Option (Continuation E)}

theorem stmt_congr (same : UnannotatedEq first later nps ph) (F : Fr)
    (path : List Nat) (calls : List Decl) (s : Stmt E R M k Γ Δ) (rest : Items E R M k Δ Θ)
    (hs : s.Unannotated) (hr : rest.Unannotated) (locals : Locals E.layout Γ) :
    stmt first F nps ph path calls s rest locals = stmt later F nps ph path calls s rest locals := by
  simp only [stmt, same.block.statement F (path ++ [0]) calls s hs locals]
  apply StatementStep.bind_congr
  intro result
  cases result <;> first | rfl | simp only [same.items F (path ++ [1]) calls rest hr]

theorem unchecked_congr (same : UnannotatedEq first later nps ph) (F : Fr)
    (path : List Nat) (calls : List Decl) {lp : Bool} (inner : Items E R M ⟨lp, true⟩ Γ Δ)
    (rest : Items E R M ⟨lp, false⟩ Γ Θ) (hi : inner.Unannotated) (hr : rest.Unannotated)
    (locals : Locals E.layout Γ) :
    unchecked first F nps ph path calls inner rest locals = unchecked later F nps ph path calls inner rest locals := by
  simp only [unchecked, same.items { F with checked := false } (path ++ [0]) calls inner hi locals]
  apply StatementStep.bind_congr
  intro result
  cases result <;> first | rfl | simp only [same.items F (path ++ [1]) calls rest hr]

/-- Only actually traversed unannotated children need the induction equation. -/
theorem run_congr (same : UnannotatedEq first later nps ph) (G : Glob E) (F : Fr)
    (plan : FailureExecution.RuntimePlan) (known : Bool) (path : List Nat) (calls : List Decl)
    (items : Items E R M k Γ Δ) (clean : items.Unannotated) (locals : Locals E.layout Γ) :
    run G F nps ph plan known first path calls items locals =
      run G F nps ph plan known later path calls items locals := by
  cases items with
  | legacy old =>
    cases old with
    | nil => rfl
    | stmt s rest => exact stmt_congr same F path calls (.legacy s) (.legacy rest) True.intro True.intro locals
    | unchecked inner rest => exact unchecked_congr same F path calls (.legacy inner) (.legacy rest) True.intro True.intro locals
  | assume guard next => cases clean
  | nil => rfl
  | stmt s rest => exact stmt_congr same F path calls s rest clean.1 clean.2 locals
  | unchecked inner rest => exact unchecked_congr same F path calls inner rest clean.1 clean.2 locals

/-- Scoped successor preservation for the later simultaneous family induction. -/
theorem run_unannotated (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (plan : FailureExecution.RuntimePlan) (known : Bool) (ops : ItemsCalls E)
    (same : UnannotatedEq ops (legacy G n plan known) nps ph) (path : List Nat) (calls : List Decl)
    (items : Items E R M k Γ Δ) (clean : items.Unannotated) (locals : Locals E.layout Γ) :
    run G F nps ph plan known ops path calls items locals =
      AM.lift (execItems G F (n + 1) nps (ph.map Continuation.erase) items.erase locals plan known) :=
  (run_congr same G F plan known path calls items clean locals).trans
    (run_erased G F n nps ph plan known path calls items clean locals)
end ItemsStep

structure ForStep.UnannotatedEq {E} (first later : ForCalls E) (nps : Nat)
    (ph : Option (Continuation E)) : Prop where
  block : BlockCalls.UnannotatedEq first.toBlockCalls later.toBlockCalls nps ph
  loop : ∀ {R M u Γ Δ} F path calls cond post (body : Stmt E R M ⟨true, u⟩ Γ Δ), body.Unannotated → ∀ locals,
    first.loop F path calls nps ph cond post body locals = later.loop F path calls nps ph cond post body locals

theorem ForStep.run_congr {E R M u Γ Δ} {first later : ForCalls E} {nps : Nat}
    {ph : Option (Continuation E)} (same : ForStep.UnannotatedEq first later nps ph) (F : Fr)
    (path : List Nat) (calls : List Decl) (cond : ROptBool E Γ) (post : ROptExpr E Γ)
    (body : Stmt E R M ⟨true, u⟩ Γ Δ) (clean : body.Unannotated) (locals : Locals E.layout Γ) :
    ForStep.run first F nps ph path calls cond post body locals =
      ForStep.run later F nps ph path calls cond post body locals := by
  simp only [ForStep.run, same.block.expression, same.block.statement F (path ++ [1]) calls body clean,
    same.loop F path calls cond post body clean]

theorem ForStep.run_unannotated {E R M u Γ Δ} (G : Glob E) (F : Fr) (n nps : Nat)
    (ph : Option (Continuation E)) (plan : FailureExecution.RuntimePlan) (known : Bool) (ops : ForCalls E)
    (same : ForStep.UnannotatedEq ops (ForStep.legacy G n plan known) nps ph)
    (path : List Nat) (calls : List Decl) (cond : ROptBool E Γ) (post : ROptExpr E Γ)
    (body : Stmt E R M ⟨true, u⟩ Γ Δ) (clean : body.Unannotated) (locals : Locals E.layout Γ) :
    ForStep.run ops F nps ph path calls cond post body locals =
      AM.lift (forIter G F (n + 1) nps (ph.map Continuation.erase) cond post body.erase locals plan known) :=
  (ForStep.run_congr same F path calls cond post body clean locals).trans
    (ForStep.run_erased G F n nps ph plan known path calls cond post body locals)

/-- The comparison factory erases retained bodies and every actual modifier
lookup decoration; arbitrary modifier lists and initial locals remain admitted. -/
theorem ModifierStep.run_erased {E} (G : Glob E) (F : Fr) (n : Nat)
    (plan : FailureExecution.RuntimePlan) (known : Bool) (program : Program G.prog)
    (b : RBody E) (decorated : Body b) (mods : List (RModInv E b.locals))
    (locals : Locals E.layout b.locals) (bodyPath modsPath : List Nat) (calls : List Decl) :
    ModifierStep.run G F program (ModifierStep.legacy G F n plan known) b decorated
      mods locals bodyPath modsPath calls = AM.lift (runMods G F (n + 1) b mods locals plan known) := by
  cases mods <;> simp only [ModifierStep.run, runMods, ModifierStep.legacy,
    Body.erases, Option.map, Continuation.erase]
  all_goals repeat' first
    | rfl
    | apply StatementStep.bind_congr
    | intro value
    | simp_all only [AM.lift_bind, AM.lift_sub, AM.lift_attempt,
        StatementStep.lift_pure, StatementStep.lift_halt]
    | split
  all_goals grind

def Continuation.UnannotatedOption {E} : Option (Continuation E) → Prop
  | none => True
  | some cont => cont.Unannotated

structure ModifierStep.UnannotatedEq {E} (first later : ModifierCalls E) : Prop where
  arguments : ∀ {Γ τs} path (args : RConvArgs E Γ τs), first.arguments path args = later.arguments path args
  items : ∀ {R M k Γ Δ} path calls nps ph (s : Items E R M k Γ Δ), s.Unannotated →
    Continuation.UnannotatedOption ph → ∀ locals,
    first.items path calls nps ph s locals = later.items path calls nps ph s locals

/-- Actual modifier lookup selects a clean decoration and retains the caller's
clean continuation; no relation between remaining modifiers and lookup is assumed. -/
theorem ModifierStep.run_congr {E} {first later : ModifierCalls E}
    (same : ModifierStep.UnannotatedEq first later) (G : Glob E) (F : Fr)
    (program : Program G.prog) (hp : program.Unannotated) (b : RBody E) (decorated : Body b)
    (hb : decorated.Unannotated) (mods : List (RModInv E b.locals))
    (locals : Locals E.layout b.locals) (bodyPath modsPath : List Nat) (calls : List Decl) :
    ModifierStep.run G F program first b decorated mods locals bodyPath modsPath calls =
      ModifierStep.run G F program later b decorated mods locals bodyPath modsPath calls := by
  have lookup := hp.1
  cases mods <;> simp only [ModifierStep.run, same.arguments]
  all_goals repeat' first
    | rfl
    | simp_all only [same.items, Continuation.UnannotatedOption, Continuation.Unannotated, Body.Unannotated]
    | apply StatementStep.bind_congr
    | intro value
    | split

/-- Scoped modifier successor preservation; its callback premises will be
proved internally by the simultaneous family induction. -/
theorem ModifierStep.run_unannotated {E} (G : Glob E) (F : Fr) (n : Nat)
    (plan : FailureExecution.RuntimePlan) (known : Bool) (program : Program G.prog)
    (hp : program.Unannotated) (ops : ModifierCalls E)
    (same : ModifierStep.UnannotatedEq ops (ModifierStep.legacy G F n plan known))
    (b : RBody E) (decorated : Body b) (hb : decorated.Unannotated) (mods : List (RModInv E b.locals))
    (locals : Locals E.layout b.locals) (bodyPath modsPath : List Nat) (calls : List Decl) :
    ModifierStep.run G F program ops b decorated mods locals bodyPath modsPath calls =
      AM.lift (runMods G F (n + 1) b mods locals plan known) :=
  (ModifierStep.run_congr same G F program hp b decorated hb mods locals bodyPath modsPath calls).trans
    (ModifierStep.run_erased G F n plan known program b decorated mods locals bodyPath modsPath calls)

/-- Comparison callbacks identify recursive composites with their old outer
constructor, including the reconstructed recursive loop nodes. -/
theorem StatementStep.run_erase_eq_old {E R M k Γ Δ} (G : Glob E) (F : Fr) (n nps : Nat)
    (ph : Option (Continuation E)) (plan : FailureExecution.RuntimePlan) (known : Bool)
    (path : List Nat) (calls : List Decl) (s : Stmt E R M k Γ Δ) (clean : s.Unannotated)
    (locals : Locals E.layout Γ) :
    StatementStep.run G F n nps ph plan known (StatementStep.legacy G n plan known) path calls s locals =
      StatementStep.old G F n nps ph (StatementStep.legacy G n plan known) path calls s.erase locals := by
  cases s <;> first | exact False.elim clean | (try rfl)
  case tryCall =>
    rename_i Δ Θ dn ps rs decl sig cbind target args ok cat
    cases cbind <;> rfl

theorem StatementStep.run_erased {E R M k Γ Δ} (G : Glob E) (F : Fr) (n nps : Nat)
    (ph : Option (Continuation E)) (plan : FailureExecution.RuntimePlan) (known : Bool)
    (path : List Nat) (calls : List Decl) (s : Stmt E R M k Γ Δ) (clean : s.Unannotated)
    (locals : Locals E.layout Γ) :
    StatementStep.run G F n nps ph plan known (StatementStep.legacy G n plan known) path calls s locals =
      AM.lift (execS G F (n + 1) nps (ph.map Continuation.erase) s.erase locals plan known) :=
  (StatementStep.run_erase_eq_old G F n nps ph plan known path calls s clean locals).trans
    (StatementStep.old_legacy G F n nps ph plan known path calls s.erase locals)

theorem Stmt.unannotated_assume {E R M k Γ Δ} (g : Guard E Γ) (s : Stmt E R M k Γ Δ) :
    (.assume g s : Stmt E R M k Γ Δ).Unannotated ↔ False := Iff.rfl
theorem Stmt.unannotated_block {E R M k Γ Δ} (items : Items E R M k Γ Δ) :
    (Stmt.block items).Unannotated ↔ items.Unannotated := Iff.rfl
theorem Stmt.unannotated_ifThen {E R M k Γ Δ} (c : RExpr E Γ .bool) (s : Stmt E R M k Γ Δ) :
    (Stmt.ifThen c s).Unannotated ↔ s.Unannotated := Iff.rfl
theorem Stmt.unannotated_ifElse {E R M k Γ Δ Θ} (c : RExpr E Γ .bool)
    (s : Stmt E R M k Γ Δ) (t : Stmt E R M k Γ Θ) :
    (Stmt.ifElse c s t).Unannotated ↔ s.Unannotated ∧ t.Unannotated := Iff.rfl
theorem Stmt.unannotated_while {E R M l u Γ Δ} (c : RExpr E Γ .bool) (s : Stmt E R M ⟨true, u⟩ Γ Δ) :
    (Stmt.whileLoop (l := l) c s).Unannotated ↔ s.Unannotated := Iff.rfl
theorem Stmt.unannotated_doWhile {E R M l u Γ Δ} (s : Stmt E R M ⟨true, u⟩ Γ Δ) (c : RExpr E Γ .bool) :
    (Stmt.doWhile (l := l) s c).Unannotated ↔ s.Unannotated := Iff.rfl
theorem Stmt.unannotated_for {E R M l u Γ Δ Θ} (s : Stmt E R M ⟨true, u⟩ Γ Δ)
    (c : ROptBool E Δ) (p : ROptExpr E Δ) (t : Stmt E R M ⟨true, u⟩ Δ Θ) :
    (Stmt.forLoop (l := l) s c p t).Unannotated ↔ s.Unannotated ∧ t.Unannotated := Iff.rfl
theorem Stmt.unannotated_tryCall {E R M k Γ Δ Θ dn ps rs} (target : RExpr E Γ (.contract dn))
    (d : Decl) (sig : d.fnSig E = some (ps, rs)) (args : RConvArgs E Γ ps)
    (ok : Items E R M k (rs.reverseAux Γ) Δ) (bind : Bool) (cat : Items E R M k (catchCtx bind Γ) Θ) :
    (Stmt.tryCall target d sig args ok bind cat).Unannotated ↔ ok.Unannotated ∧ cat.Unannotated := Iff.rfl
theorem Stmt.unannotated_tryLibrary {E R M k Γ Δ Θ ps rs} (d : Decl) (sig : d.fnSig E = some (ps, rs))
    (boundary : libraryBoundary ps rs = true) (args : RConvArgs E Γ ps)
    (ok : Items E R M k (rs.reverseAux Γ) Δ) (cat : Items E R M k (.string .memory :: Γ) Θ) :
    (Stmt.tryLibrary d sig boundary args ok cat).Unannotated ↔ ok.Unannotated ∧ cat.Unannotated := Iff.rfl

theorem PlaceholderStep.run_congr {E Γ} (pipeline : Roadmap.Pipeline) (n : Nat)
    (first later : Resume E) (same : ∀ cont, cont.Unannotated → ∀ locals, first cont locals = later cont locals)
    (ph : Option (Continuation E)) (clean : Continuation.UnannotatedOption ph) (locals : Locals E.layout Γ) :
    PlaceholderStep.run pipeline n first ph locals = PlaceholderStep.run pipeline n later ph locals := by
  cases ph with
  | none => rfl
  | some cont => simp only [PlaceholderStep.run, same cont clean]

structure StatementStep.UnannotatedEq {E} (first later : StatementCalls E) (nps : Nat)
    (ph : Option (Continuation E)) : Prop where
  items : ItemsStep.UnannotatedEq first.toItemsCalls later.toItemsCalls nps ph
  loop : ∀ {R M u Γ Δ} F path calls cond post (body : Stmt E R M ⟨true, u⟩ Γ Δ), body.Unannotated → ∀ locals,
    first.loop F path calls nps ph cond post body locals = later.loop F path calls nps ph cond post body locals
  converted : ∀ {Γ ps} F path calls (args : RConvArgs E Γ ps), first.converted F path calls args = later.converted F path calls args
  library : ∀ {ps} F path calls d (values : Vals E.layout ps) rs, first.library F path calls d values rs = later.library F path calls d values rs
  address : ∀ F path calls a value input static, first.address F path calls a value input static = later.address F path calls a value input static
  resume : ∀ F cont, cont.Unannotated → ∀ locals, first.resume F cont locals = later.resume F cont locals

namespace StatementStep
variable {E : Env} {R : List STy} {M : Bool} {k : SCtx} {Γ Δ : RCtx}
  {first later : StatementCalls E} {nps : Nat} {ph : Option (Continuation E)}

theorem old_congr (same : UnannotatedEq first later nps ph) (G : Glob E) (F : Fr) (n : Nat)
    (hp : Continuation.UnannotatedOption ph) (path : List Nat) (calls : List Decl)
    (s : RStmt E R M k Γ Δ) (locals : Locals E.layout Γ) :
    old G F n nps ph first path calls s locals = old G F n nps ph later path calls s locals := by
  cases s <;> simp only [old, block, branch, whileLoop, doWhile, forLoop, tryLibrary, tryCall,
    same.items.block.expression, same.converted, same.library, same.address,
    PlaceholderStep.run_congr G.pipeline n _ _ (same.resume F) ph hp]
  all_goals repeat' first
    | rfl
    | simp_all only [same.items.block.statement, same.items.items, same.loop,
        Stmt.unannotated_legacy, Items.unannotated_legacy, Stmt.unannotated_assume, Stmt.unannotated_block,
        Stmt.unannotated_ifThen, Stmt.unannotated_ifElse, Stmt.unannotated_while, Stmt.unannotated_doWhile,
        Stmt.unannotated_for, Stmt.unannotated_tryCall, Stmt.unannotated_tryLibrary]
    | apply bind_congr
    | intro value
    | split

theorem run_congr (same : UnannotatedEq first later nps ph) (G : Glob E) (F : Fr) (n : Nat)
    (hp : Continuation.UnannotatedOption ph) (plan : FailureExecution.RuntimePlan) (known : Bool)
    (path : List Nat) (calls : List Decl) (s : Stmt E R M k Γ Δ) (clean : s.Unannotated)
    (locals : Locals E.layout Γ) :
    run G F n nps ph plan known first path calls s locals =
      run G F n nps ph plan known later path calls s locals := by
  cases s <;> simp only [run, block, branch, whileLoop, doWhile, forLoop, tryLibrary, tryCall,
    same.items.block.expression, same.converted, same.library, same.address, old_congr same G F n hp]
  all_goals repeat' first
    | rfl
    | simp_all only [same.items.block.statement, same.items.items, same.loop,
        Stmt.unannotated_legacy, Items.unannotated_legacy, Stmt.unannotated_assume, Stmt.unannotated_block,
        Stmt.unannotated_ifThen, Stmt.unannotated_ifElse, Stmt.unannotated_while, Stmt.unannotated_doWhile,
        Stmt.unannotated_for, Stmt.unannotated_tryCall, Stmt.unannotated_tryLibrary]
    | apply bind_congr
    | intro value
    | split

theorem run_unannotated (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (hp : Continuation.UnannotatedOption ph) (plan : FailureExecution.RuntimePlan) (known : Bool)
    (ops : StatementCalls E) (same : UnannotatedEq ops (legacy G n plan known) nps ph)
    (path : List Nat) (calls : List Decl) (s : Stmt E R M k Γ Δ) (clean : s.Unannotated)
    (locals : Locals E.layout Γ) :
    run G F n nps ph plan known ops path calls s locals =
      AM.lift (execS G F (n + 1) nps (ph.map Continuation.erase) s.erase locals plan known) :=
  (run_congr same G F n hp plan known path calls s clean locals).trans
    (run_erased G F n nps ph plan known path calls s clean locals)
end StatementStep

/-- Scoped comparison consumers retain complete ordinary failure states as well
as success states. Their callback equations are internal induction obligations. -/
example {E R M k Γ Δ} (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (plan : FailureExecution.RuntimePlan) (known : Bool) (ops : ItemsCalls E)
    (same : ItemsStep.UnannotatedEq ops (ItemsStep.legacy G n plan known) nps ph)
    (items : Items E R M k Γ Δ) (clean : items.Unannotated) (locals : Locals E.layout Γ) (state : State E []) :
    AM.forget ((ItemsStep.run G F nps ph plan known ops [] [] items locals).run state) =
      some ((execItems G F (n + 1) nps (ph.map Continuation.erase) items.erase locals plan known).run state) := by
  rw [ItemsStep.run_unannotated G F n nps ph plan known ops same [] [] items clean locals]
  exact AM.forget_inject _

example {E R M u Γ Δ} (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (plan : FailureExecution.RuntimePlan) (known : Bool) (ops : ForCalls E)
    (same : ForStep.UnannotatedEq ops (ForStep.legacy G n plan known) nps ph)
    (cond : ROptBool E Γ) (post : ROptExpr E Γ) (body : Stmt E R M ⟨true, u⟩ Γ Δ)
    (clean : body.Unannotated) (locals : Locals E.layout Γ) (state : State E []) :
    AM.forget ((ForStep.run ops F nps ph [] [] cond post body locals).run state) =
      some ((forIter G F (n + 1) nps (ph.map Continuation.erase) cond post body.erase locals plan known).run state) := by
  rw [ForStep.run_unannotated G F n nps ph plan known ops same [] [] cond post body clean locals]
  exact AM.forget_inject _

example {E} (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan) (known : Bool)
    (program : Program G.prog) (hp : program.Unannotated) (ops : ModifierCalls E)
    (same : ModifierStep.UnannotatedEq ops (ModifierStep.legacy G F n plan known))
    (b : RBody E) (decorated : Body b) (hb : decorated.Unannotated) (mods : List (RModInv E b.locals))
    (locals : Locals E.layout b.locals) (state : State E []) :
    AM.forget ((ModifierStep.run G F program ops b decorated mods locals [] [] []).run state) =
      some ((runMods G F (n + 1) b mods locals plan known).run state) := by
  rw [ModifierStep.run_unannotated G F n plan known program hp ops same b decorated hb mods locals [] [] []]
  exact AM.forget_inject _

example {E R M k Γ Δ} (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (hp : Continuation.UnannotatedOption ph) (plan : FailureExecution.RuntimePlan) (known : Bool)
    (ops : StatementCalls E) (same : StatementStep.UnannotatedEq ops (StatementStep.legacy G n plan known) nps ph)
    (s : Stmt E R M k Γ Δ) (clean : s.Unannotated) (locals : Locals E.layout Γ) (state : State E []) :
    AM.forget ((StatementStep.run G F n nps ph plan known ops [] [] s locals).run state) =
      some ((execS G F (n + 1) nps (ph.map Continuation.erase) s.erase locals plan known).run state) := by
  rw [StatementStep.run_unannotated G F n nps ph hp plan known ops same [] [] s clean locals]
  exact AM.forget_inject _

/-- Simultaneous induction target. Clean syntax and continuations generalize the
legacy embedding internally; the final embedding theorem must discharge them. -/
structure LegacyFamily {E} (G : Glob E) (plan : FailureExecution.RuntimePlan) (n : Nat) (ops : Family E) : Prop where
  expression : ∀ {Γ τ} F known path calls (e : RExpr E Γ τ), ops.expression F known path calls e = AM.lift (evalE G F n e plan known)
  pair : ∀ {Γ σ τ} F known path calls (a : RExpr E Γ σ) (b : RExpr E Γ τ), ops.pair F known path calls a b = AM.lift (evalPair G F n a b plan known)
  args : ∀ {Γ τs} F known path calls (es : RArgs E Γ τs), ops.args F known path calls es = AM.lift (evalArgs G F n es plan known)
  converted : ∀ {Γ τs} F known path calls (es : RConvArgs E Γ τs), ops.converted F known path calls es = AM.lift (evalConvArgs G F n es plan known)
  reversed : ∀ {Γ τs} F known path calls (es : RArgs E Γ τs), ops.reversed F known path calls es = AM.lift (evalArgsRev G F n es plan known)
  location : ∀ {Γ τ} F known path calls (l : RLVal E Γ τ), ops.location F known path calls l = AM.lift (evalLoc G F n l plan known)
  builtin : ∀ {Γ σs} F known path calls b (args : RArgs E Γ σs) τ, ops.builtin F known path calls b args τ = AM.lift (evalBuiltin G F n b args τ plan known)
  pay : ∀ {Γ} F known path calls (a : RExpr E Γ (.address true)) value, ops.pay F known path calls a value = AM.lift (Solidity.Source.pay G F n a value plan known)
  statement : ∀ {R M k Γ Δ} F known path calls nps ph (s : Stmt E R M k Γ Δ), Continuation.UnannotatedOption ph → s.Unannotated → ∀ locals,
    ops.statement F known path calls nps ph s locals = AM.lift (execS G F n nps (ph.map Continuation.erase) s.erase locals plan known)
  items : ∀ {R M k Γ Δ} F known path calls nps ph (s : Items E R M k Γ Δ), Continuation.UnannotatedOption ph → s.Unannotated → ∀ locals,
    ops.items F known path calls nps ph s locals = AM.lift (execItems G F n nps (ph.map Continuation.erase) s.erase locals plan known)
  loop : ∀ {R M u Γ Δ} F known path calls nps ph cond post (body : Stmt E R M ⟨true, u⟩ Γ Δ), Continuation.UnannotatedOption ph → body.Unannotated → ∀ locals,
    ops.loop F known path calls nps ph cond post body locals = AM.lift (forIter G F n nps (ph.map Continuation.erase) cond post body.erase locals plan known)
  modifiers : ∀ F known b decorated, decorated.Unannotated → ∀ mods locals bodyPath modsPath calls,
    ops.modifiers F known b decorated mods locals bodyPath modsPath calls = AM.lift (runMods G F n b mods locals plan known)
  internal : ∀ {ps} F known path calls d (values : Vals E.layout ps) rs, ops.internal F known path calls d values rs = AM.lift (callInternal G F n d values rs plan known)
  library : ∀ {ps} F path calls d (values : Vals E.layout ps) rs, ops.library F path calls d values rs = AM.lift (callLibrary G F n d values rs plan)
  address : ∀ F path calls a value input static, ops.address F path calls a value input static = AM.lift (callAddr G F n a value input static plan)
  entry : ∀ path calls a sender value input static c depth saved, ops.entry path calls a sender value input static c depth saved = AM.lift (enterInstance G n a sender value input static c depth saved plan)
  environment : ∀ path calls depth static, ops.environment path calls depth static = AM.lift (envLoop G n depth static plan)
  dispatch : ∀ F path calls input, ops.dispatch F path calls input = AM.lift (Solidity.Source.dispatch G F n input plan)

/-- The simultaneous base case keeps every original zero-horizon failure state. -/
theorem LegacyFamily.zero {E} (G : Glob E) (plan : FailureExecution.RuntimePlan) :
    LegacyFamily G plan 0 Family.zero := by
  constructor <;> intros <;> rfl

/-- Every old initial placeholder discharges the internal optional witness. -/
theorem Continuation.unannotatedOption_ofSource {E} (ph : Option (Solidity.Source.Ph E))
    (bodyPath modsPath : List Nat) (calls : List Decl) :
    Continuation.UnannotatedOption (ph.map (fun p => Continuation.ofSource p bodyPath modsPath calls)) := by
  cases ph <;> exact True.intro

example {E R M k Γ Δ} (G : Glob E) (program : Program G.prog) (F : Fr)
    (plan : FailureExecution.RuntimePlan) (known : Bool) (nps : Nat) (ph : Option (Solidity.Source.Ph E))
    (s : RItems E R M k Γ Δ) (locals : Locals E.layout Γ) (state : State E []) :
    AM.forget (((family G program plan 0).items F known [] [] nps
      (ph.map (fun p => Continuation.ofSource p [] [] [])) (.legacy s) locals).run state) =
      some ((execItems G F 0 nps ph s locals plan known).run state) := by
  have base := (LegacyFamily.zero G plan).items F known [] [] nps
    (ph.map (fun p => Continuation.ofSource p [] [] [])) (.legacy s)
    (Continuation.unannotatedOption_ofSource ph [] [] []) (Items.unannotated_legacy s) locals
  change AM.forget ((Family.zero.items F known [] [] nps _ (.legacy s) locals).run state) = _
  rw [base, AM.lift_run, AM.forget_inject]
  cases ph <;> rfl

namespace LegacyFamily
variable {E : Env} {G : Glob E} {plan : FailureExecution.RuntimePlan} {n : Nat} {ops : Family E}

theorem arguments (h : LegacyFamily G plan n ops) (F : Fr) (known : Bool) (calls : List Decl) {Γ : RCtx} :
    (@Family.arguments E ops F known calls Γ) = (@ArgumentStep.legacyHandler E Γ G F n plan known) := by
  funext α path request
  cases request <;> first | exact h.expression _ _ _ _ _ | exact h.args _ _ _ _ _ |
    exact h.converted _ _ _ _ _ | exact h.reversed _ _ _ _ _

theorem expressionCalls (h : LegacyFamily G plan n ops) (F : Fr) (known : Bool) (calls : List Decl) :
    ops.expressionCalls F known calls = ExpressionStep.legacy G F n plan known := by
  unfold Family.expressionCalls ExpressionStep.legacy
  congr 1
  · funext Γ; exact h.arguments F known calls
  · funext Γ path σ τ a b; exact h.pair F known path calls a b
  · funext Γ path τ l; exact h.location F known path calls l
  · funext Γ path σs b args τ; exact h.builtin F known path calls b args τ
  · funext path d ps values rs; exact h.internal F known path calls d values rs
  · funext path a value input static; exact h.address F path calls a value input static
  · funext Γ path a value; exact h.pay F known path calls a value

theorem blockCalls (h : LegacyFamily G plan n ops) (known : Bool) (nps : Nat)
    (ph : Option (Continuation E)) (hp : Continuation.UnannotatedOption ph) :
    BlockCalls.UnannotatedEq (ops.blockCalls known) (BlockCalls.legacy G n plan known) nps ph where
  expression F path calls e := h.expression F known path calls e
  statement F path calls s clean locals := h.statement F known path calls nps ph s hp clean locals

theorem itemsCalls (h : LegacyFamily G plan n ops) (known : Bool) (nps : Nat)
    (ph : Option (Continuation E)) (hp : Continuation.UnannotatedOption ph) :
    ItemsStep.UnannotatedEq (ops.itemsCalls known) (ItemsStep.legacy G n plan known) nps ph where
  block := h.blockCalls known nps ph hp
  items F path calls s clean locals := h.items F known path calls nps ph s hp clean locals

theorem forCalls (h : LegacyFamily G plan n ops) (known : Bool) (nps : Nat)
    (ph : Option (Continuation E)) (hp : Continuation.UnannotatedOption ph) :
    ForStep.UnannotatedEq (ops.forCalls known) (ForStep.legacy G n plan known) nps ph where
  block := h.blockCalls known nps ph hp
  loop F path calls cond post body clean locals := h.loop F known path calls nps ph cond post body hp clean locals

theorem statementCalls (h : LegacyFamily G plan n ops) (known : Bool) (nps : Nat)
    (ph : Option (Continuation E)) (hp : Continuation.UnannotatedOption ph) :
    StatementStep.UnannotatedEq (ops.statementCalls known) (StatementStep.legacy G n plan known) nps ph where
  items := h.itemsCalls known nps ph hp
  loop F path calls cond post body clean locals := h.loop F known path calls nps ph cond post body hp clean locals
  converted F path calls args := h.converted F known path calls args
  library F path calls d values rs := h.library F path calls d values rs
  address F path calls a value input static := h.address F path calls a value input static
  resume F cont clean locals := h.modifiers F known cont.body cont.decorated clean cont.rest locals cont.bodyPath cont.modsPath cont.calls

theorem modifierCalls (h : LegacyFamily G plan n ops) (F : Fr) (known : Bool) (calls : List Decl) :
    ModifierStep.UnannotatedEq (ops.modifierCalls F known calls) (ModifierStep.legacy G F n plan known) where
  arguments path args := h.converted F known path calls args
  items path active nps ph s clean hp locals := h.items F known path active nps ph s hp clean locals

theorem bodyCall (h : LegacyFamily G plan n ops) (program : Program G.prog) (hp : program.Unannotated)
    (calls : List Decl) : ops.bodyCall G program calls = InternalStep.legacy G n plan := by
  funext path F known d b found locals
  exact h.modifiers F known b (program.body d b found) (hp.1 d b found) b.mods locals (path ++ [0]) (path ++ [1]) (calls ++ [d])

theorem addressCalls (h : LegacyFamily G plan n ops) (calls : List Decl) :
    ops.addressCalls calls = AddressStep.legacy G n plan := by
  unfold Family.addressCalls AddressStep.legacy
  congr 1
  · funext path a sender value input static c depth saved; exact h.entry path calls a sender value input static c depth saved
  · funext path depth static; exact h.environment path calls depth static

theorem dispatchCalls (h : LegacyFamily G plan n ops) (program : Program G.prog) (hp : program.Unannotated)
    (F : Fr) (calls : List Decl) : ops.dispatchCalls G program F calls = DispatchStep.legacy G F n plan := by
  unfold Family.dispatchCalls DispatchStep.legacy
  rw [h.bodyCall program hp calls]
  congr 1
  · funext path Γ τ e; exact h.expression F true path calls e
  · funext path d ps values rs; exact h.internal F true path calls d values rs

/-- Every recursive callback is discharged by the same-horizon induction
hypothesis. No callback equation is imposed on the final legacy input domain. -/
theorem successor (h : LegacyFamily G plan n ops) (program : Program G.prog) (hp : program.Unannotated) :
    LegacyFamily G plan (n + 1) (Family.successor G program plan n ops) where
  expression F known path calls e := by
    simpa only [Family.successor, h.expressionCalls] using ExpressionStep.run_legacy G F n plan known path e
  pair F known path calls a b := by
    simpa only [Family.successor, h.arguments] using ArgumentStep.pair_legacy G F n plan known path a b
  args F known path calls es := by
    simpa only [Family.successor, h.arguments] using ArgumentStep.args_legacy G F n plan known path es
  converted F known path calls es := by
    simpa only [Family.successor, h.arguments] using ArgumentStep.converted_legacy G F n plan known path es
  reversed F known path calls es := by
    simpa only [Family.successor, h.arguments] using ArgumentStep.reversed_legacy G F n plan known path es
  location F known path calls l := by
    simpa only [Family.successor, h.arguments] using ArgumentStep.location_legacy G F n plan known path l
  builtin F known path calls b args τ := by
    simpa only [Family.successor, h.arguments] using BuiltinStep.run_legacy G F n plan known path b args τ
  pay F known path calls a value := by
    simpa only [Family.successor, h.expressionCalls] using PaymentStep.run_legacy G F n plan known path a value
  statement F known path calls nps ph s hph clean locals := by
    simpa only [Family.successor] using StatementStep.run_unannotated G F n nps ph hph plan known
      (ops.statementCalls known) (h.statementCalls known nps ph hph) path calls s clean locals
  items F known path calls nps ph s hph clean locals := by
    simpa only [Family.successor] using ItemsStep.run_unannotated G F n nps ph plan known
      (ops.itemsCalls known) (h.itemsCalls known nps ph hph) path calls s clean locals
  loop F known path calls nps ph cond post body hph clean locals := by
    simpa only [Family.successor] using ForStep.run_unannotated G F n nps ph plan known
      (ops.forCalls known) (h.forCalls known nps ph hph) path calls cond post body clean locals
  modifiers F known b decorated clean mods locals bodyPath modsPath calls := by
    simpa only [Family.successor] using ModifierStep.run_unannotated G F n plan known program hp
      (ops.modifierCalls F known calls) (h.modifierCalls F known calls) b decorated clean mods locals bodyPath modsPath calls
  internal F known path calls d values rs := by
    simpa only [Family.successor, h.bodyCall program hp calls] using InternalStep.run_legacy G F n plan known path d values rs
  library F path calls d values rs := by
    simpa only [Family.successor, h.internal, LibraryStep.legacy] using LibraryStep.run_legacy G F n plan path d values rs
  address F path calls a value input static := by
    simpa only [Family.successor, h.addressCalls] using AddressStep.run_legacy G F n plan path a value input static
  entry path calls a sender value input static c depth saved := by
    simpa only [Family.successor, h.dispatch] using EntryStep.run_legacy G n plan path a sender value input static c depth saved
  environment path calls depth static := by
    simpa only [Family.successor, h.addressCalls] using EnvironmentStep.run_legacy G n plan path depth static
  dispatch F path calls input := by
    simpa only [Family.successor, h.dispatchCalls program hp F calls] using DispatchStep.run_legacy G F n plan path input

end LegacyFamily

/-- The actual closed family preserves every unannotated execution at exactly
the original horizon, including arbitrary retained continuations and failures. -/
theorem family_legacy {E} (G : Glob E) (program : Program G.prog) (hp : program.Unannotated)
    (plan : FailureExecution.RuntimePlan) (n : Nat) : LegacyFamily G plan n (family G program plan n) := by
  induction n with
  | zero => exact LegacyFamily.zero G plan
  | succ n ih => exact ih.successor program hp

/-- Unrestricted embedding of every original item execution. All initial
placeholders, runtime plans, calldata knowledge and structural metadata remain
quantified; the internal cleanliness witnesses are discharged by construction. -/
theorem family_items_legacy {E R M k Γ Δ} (G : Glob E) (F : Fr) (n nps : Nat)
    (ph : Option (Solidity.Source.Ph E)) (plan : FailureExecution.RuntimePlan) (known : Bool)
    (path bodyPath modsPath : List Nat) (calls : List Decl) (s : RItems E R M k Γ Δ)
    (locals : Locals E.layout Γ) :
    (family G (Program.legacy G.prog) plan n).items F known path calls nps
      (ph.map (fun p => Continuation.ofSource p bodyPath modsPath calls)) (.legacy s) locals =
      AM.lift (execItems G F n nps ph s locals plan known) := by
  have legacy := (family_legacy G (Program.legacy G.prog) (Program.unannotated_legacy G.prog) plan n).items
    F known path calls nps (ph.map (fun p => Continuation.ofSource p bodyPath modsPath calls))
    (.legacy s) (Continuation.unannotatedOption_ofSource ph bodyPath modsPath calls)
    (Items.unannotated_legacy s) locals
  cases ph <;> exact legacy

/-- The embedding preserves the complete result and post-state, not only a
terminal observation. In particular every event and ordinary failure survives. -/
theorem family_items_legacy_run {E R M k Γ Δ} (G : Glob E) (F : Fr) (n nps : Nat)
    (ph : Option (Solidity.Source.Ph E)) (plan : FailureExecution.RuntimePlan) (known : Bool)
    (path bodyPath modsPath : List Nat) (calls : List Decl) (s : RItems E R M k Γ Δ)
    (locals : Locals E.layout Γ) (state : State E []) :
    ((family G (Program.legacy G.prog) plan n).items F known path calls nps
      (ph.map (fun p => Continuation.ofSource p bodyPath modsPath calls)) (.legacy s) locals).run state =
      AM.inject ((execItems G F n nps ph s locals plan known).run state) := by
  rw [family_items_legacy, AM.lift_run]

/-- Exact rich-to-legacy projection, with no restriction on the original input. -/
theorem family_items_legacy_forget {E R M k Γ Δ} (G : Glob E) (F : Fr) (n nps : Nat)
    (ph : Option (Solidity.Source.Ph E)) (plan : FailureExecution.RuntimePlan) (known : Bool)
    (path bodyPath modsPath : List Nat) (calls : List Decl) (s : RItems E R M k Γ Δ)
    (locals : Locals E.layout Γ) (state : State E []) :
    AM.forget (((family G (Program.legacy G.prog) plan n).items F known path calls nps
      (ph.map (fun p => Continuation.ofSource p bodyPath modsPath calls)) (.legacy s) locals).run state) =
      some ((execItems G F n nps ph s locals plan known).run state) := by
  rw [family_items_legacy_run, AM.forget_inject]

/-- No legacy success, timeout, stuck, revert or panic becomes assumption refusal. -/
theorem family_items_legacy_not_refused {E R M k Γ Δ} (G : Glob E) (F : Fr) (n nps : Nat)
    (ph : Option (Solidity.Source.Ph E)) (plan : FailureExecution.RuntimePlan) (known : Bool)
    (path bodyPath modsPath : List Nat) (calls : List Decl) (s : RItems E R M k Γ Δ)
    (locals : Locals E.layout Γ) (state : State E []) (receipt : Refusal E) :
    (((family G (Program.legacy G.prog) plan n).items F known path calls nps
      (ph.map (fun p => Continuation.ofSource p bodyPath modsPath calls)) (.legacy s) locals).run state).1 ≠
      .error (.refused receipt) := by
  intro refused
  have projected := family_items_legacy_forget G F n nps ph plan known path bodyPath modsPath calls s locals state
  unfold AM.forget at projected
  rw [refused] at projected
  contradiction

example {E R M k Γ Δ} (G : Glob E) (F : Fr) (n nps : Nat)
    (ph : Option (Solidity.Source.Ph E)) (plan : FailureExecution.RuntimePlan) (known : Bool)
    (s : RItems E R M k Γ Δ) (locals : Locals E.layout Γ) (state : State E []) :
    ¬ ∃ receipt, (((family G (Program.legacy G.prog) plan n).items F known [] [] nps
      (ph.map (fun p => Continuation.ofSource p [] [] [])) (.legacy s) locals).run state).1 =
      .error (.refused receipt) := by
  rintro ⟨receipt, refused⟩
  exact family_items_legacy_not_refused G F n nps ph plan known [] [] [] [] s locals state receipt refused

end Solidity.Source.AssumptionV2
