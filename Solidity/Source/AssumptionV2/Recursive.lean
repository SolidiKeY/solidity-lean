import Solidity.Source.AssumptionV2.Execution

/-! Statement successors for recursive Source assumptions. Recursive callbacks
remain open here until the actual decorated horizon family closes them. -/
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
end Solidity.Source.AssumptionV2
