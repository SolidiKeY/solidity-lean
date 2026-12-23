import Solidity.Calculus.GhostState.Types
import Solidity.Source.Eval

/-!
# Ghost code in Source bodies

The calculus's programs have no `emit`, so its runs say nothing of logs.  The
Source evaluator (`Source/Eval.lean`) has them, with the whole transaction
state: accounts and their balances, journal, memory, events and logs.  Here
its resolved bodies get ghost code before any item of any block, in branches,
loops, blocks and `try` clauses, and the evaluator's statement cases are
copied with the ghost state threaded through.

A ghost expression reads the runtime state by a function of the frame, the
locals and the state (`SrcRead`), which can neither change them nor halt.
One body is annotated at a time: every callee, and the function a modifier's
`_` stands for, runs as the program table holds it, with no ghost code.  A
branch or loop body without braces has no place for ghost code; a block has.
-/

namespace Solidity.GhostState.Src

open Solidity.Source
open Solidity.Source.EM

/-- A read of the Source state at a ghost type. -/
abbrev SrcRead (E : Env) (Γ : RCtx) (T : GTy) : Type :=
  Fr → Locals E.layout Γ → St E → T.Den

abbrev Code (E : Env) (F : GCtx) (Γ : RCtx) : GCtx → GCtx → Type := GhostCode (SrcRead E Γ) F

mutual

/-- A Source statement, its bodies annotated. -/
inductive GStmt (E : Env) (F : GCtx) (R : List STy) (M : Bool) :
    SCtx → RCtx → GCtx → RCtx → Type where
  /-- A statement with no ghost code in it. -/
  | code {k : SCtx} {Γ Γ' : RCtx} {Δ : GCtx} (s : RStmt E R M k Γ Γ') : GStmt E F R M k Γ Δ Γ'
  | block {k : SCtx} {Γ Γ' : RCtx} {Δ Δ' : GCtx} (b : GItems E F R M k Γ Δ Γ' Δ') :
      GStmt E F R M k Γ Δ Γ
  | ifThen {k : SCtx} {Γ Γ₁ : RCtx} {Δ : GCtx} (c : RExpr E Γ .bool) (s : GStmt E F R M k Γ Δ Γ₁) :
      GStmt E F R M k Γ Δ Γ
  | ifElse {k : SCtx} {Γ Γ₁ Γ₂ : RCtx} {Δ : GCtx} (c : RExpr E Γ .bool)
      (s : GStmt E F R M k Γ Δ Γ₁) (t : GStmt E F R M k Γ Δ Γ₂) : GStmt E F R M k Γ Δ Γ
  | whileLoop {l u : Bool} {Γ Γ₁ : RCtx} {Δ : GCtx} (c : RExpr E Γ .bool)
      (s : GStmt E F R M ⟨true, u⟩ Γ Δ Γ₁) : GStmt E F R M ⟨l, u⟩ Γ Δ Γ
  | doWhile {l u : Bool} {Γ Γ₁ : RCtx} {Δ : GCtx} (s : GStmt E F R M ⟨true, u⟩ Γ Δ Γ₁)
      (c : RExpr E Γ .bool) : GStmt E F R M ⟨l, u⟩ Γ Δ Γ
  | forLoop {l u : Bool} {Γ Γ₁ Γ₂ : RCtx} {Δ : GCtx} (init : GStmt E F R M ⟨true, u⟩ Γ Δ Γ₁)
      (c : ROptBool E Γ₁) (post : ROptExpr E Γ₁) (s : GStmt E F R M ⟨true, u⟩ Γ₁ Δ Γ₂) :
      GStmt E F R M ⟨l, u⟩ Γ Δ Γ
  | tryCall {k : SCtx} {Γ Γ₁ Γ₂ : RCtx} {Δ Δ₁ Δ₂ : GCtx} {dn : DeclName} {ps rs : List STy}
      (target : RExpr E Γ (.contract dn)) (d : Decl) (h : d.fnSig E = some (ps, rs))
      (args : RConvArgs E Γ ps) (ok : GItems E F R M k (rs.reverseAux Γ) Δ Γ₁ Δ₁) (cbind : Bool)
      (cat : GItems E F R M k (catchCtx cbind Γ) Δ Γ₂ Δ₂) : GStmt E F R M k Γ Δ Γ
  | tryLibrary {k : SCtx} {Γ Γ₁ Γ₂ : RCtx} {Δ Δ₁ Δ₂ : GCtx} {ps rs : List STy} (d : Decl)
      (h : d.fnSig E = some (ps, rs)) (boundary : libraryBoundary ps rs = true)
      (args : RConvArgs E Γ ps) (ok : GItems E F R M k (rs.reverseAux Γ) Δ Γ₁ Δ₁)
      (cat : GItems E F R M k (.string .memory :: Γ) Δ Γ₂ Δ₂) : GStmt E F R M k Γ Δ Γ

/-- Source items, ghost code before each and at the end. -/
inductive GItems (E : Env) (F : GCtx) (R : List STy) (M : Bool) :
    SCtx → RCtx → GCtx → RCtx → GCtx → Type where
  | nil {k : SCtx} {Γ : RCtx} {Δ Δ' : GCtx} (gs : Code E F Γ Δ Δ') : GItems E F R M k Γ Δ Γ Δ'
  | stmt {k : SCtx} {Γ Γ₁ Γ₂ : RCtx} {Δ Δ₁ Δ₂ : GCtx} (gs : Code E F Γ Δ Δ₁)
      (s : GStmt E F R M k Γ Δ₁ Γ₁) (rest : GItems E F R M k Γ₁ Δ₁ Γ₂ Δ₂) :
      GItems E F R M k Γ Δ Γ₂ Δ₂
  | unchecked {l : Bool} {Γ Γ₁ Γ₂ : RCtx} {Δ Δ₁ Δ₂ Δ₃ : GCtx} (gs : Code E F Γ Δ Δ₁)
      (b : GItems E F R M ⟨l, true⟩ Γ Δ₁ Γ₁ Δ₂) (rest : GItems E F R M ⟨l, false⟩ Γ Δ₁ Γ₂ Δ₃) :
      GItems E F R M ⟨l, false⟩ Γ Δ Γ₂ Δ₃

end

variable {E : Env} {F : GCtx} {R : List STy} {M : Bool}

mutual

/-- **The erasure of a Source statement.** -/
def GStmt.erase : {k : SCtx} → {Γ : RCtx} → {Δ : GCtx} → {Γ' : RCtx} →
    GStmt E F R M k Γ Δ Γ' → RStmt E R M k Γ Γ'
  | _, _, _, _, .code s => s
  | _, _, _, _, .block b => .block b.erase
  | _, _, _, _, .ifThen c s => .ifThen c s.erase
  | _, _, _, _, .ifElse c s t => .ifElse c s.erase t.erase
  | _, _, _, _, .whileLoop c s => .whileLoop c s.erase
  | _, _, _, _, .doWhile s c => .doWhile s.erase c
  | _, _, _, _, .forLoop init c post s => .forLoop init.erase c post s.erase
  | _, _, _, _, .tryCall target d h args ok cbind cat =>
    .tryCall target d h args ok.erase cbind cat.erase
  | _, _, _, _, .tryLibrary d h boundary args ok cat =>
    .tryLibrary d h boundary args ok.erase cat.erase

/-- **The erasure of Source items.** -/
def GItems.erase : {k : SCtx} → {Γ : RCtx} → {Δ : GCtx} → {Γ' : RCtx} → {Δ' : GCtx} →
    GItems E F R M k Γ Δ Γ' Δ' → RItems E R M k Γ Γ'
  | _, _, _, _, _, .nil _ => .nil
  | _, _, _, _, _, .stmt _ s rest => .stmt s.erase rest.erase
  | _, _, _, _, _, .unchecked _ b rest => .unchecked b.erase rest.erase

end

/-- The ghost locals a block declares. -/
def GItems.gext : {k : SCtx} → {Γ : RCtx} → {Δ : GCtx} → {Γ' : RCtx} → {Δ' : GCtx} →
    GItems E F R M k Γ Δ Γ' Δ' → GExt Δ Δ'
  | _, _, _, _, _, .nil gs => gs.ext
  | _, _, _, _, _, .stmt gs _ rest => gs.ext.trans rest.gext
  | _, _, _, _, _, .unchecked gs _ rest => gs.ext.trans rest.gext

/-- How annotated code ends: `Out`, with the ghost state it leaves; a jump
leaves the ghost locals its block started with. -/
inductive GOut (D : Layout) (F : GCtx) (Γ : RCtx) (Δ : GCtx) (Γ' : RCtx) (Δ' : GCtx) where
  | normal (l : Locals D Γ') (g : GSt F Δ')
  | brk (l : Locals D Γ) (g : GSt F Δ)
  | cont (l : Locals D Γ) (g : GSt F Δ)
  | ret (l : Locals D Γ) (g : GSt F Δ)

namespace GOut

variable {D : Layout} {Γ Γ' : RCtx} {Δ Δ' : GCtx}

/-- The runtime part: the ghost state forgotten. -/
def rt : GOut D F Γ Δ Γ' Δ' → Source.Out D Γ Γ'
  | .normal l _ => .normal l
  | .brk l _ => .brk l
  | .cont l _ => .cont l
  | .ret l _ => .ret l

/-- A runtime end, with a ghost state. -/
def of (g : GSt F Δ) : Source.Out D Γ Γ' → GOut D F Γ Δ Γ' Δ
  | .normal l => .normal l g
  | .brk l => .brk l g
  | .cont l => .cont l g
  | .ret l => .ret l g

/-- `Out.up`: a jump leaves the scope that started with `Γ₀`, `Δ₀`. -/
def up (Γ₀ : RCtx) {Δ₀ : GCtx} (k : GExt Δ₀ Δ) : GOut D F Γ Δ Γ' Δ' →
    Source.R (GOut D F Γ₀ Δ₀ Γ' Δ')
  | .normal l g => pure (.normal l g)
  | .brk l g => do pure (.brk (← l.restore Γ₀) (g.drop k))
  | .cont l g => do pure (.cont (← l.restore Γ₀) (g.drop k))
  | .ret l g => do pure (.ret (← l.restore Γ₀) (g.drop k))

/-- A jump past the ghost locals declared since `Δ₀`; the runtime locals stay. -/
def pop {Δ₀ : GCtx} (k : GExt Δ₀ Δ) : GOut D F Γ Δ Γ' Δ' → GOut D F Γ Δ₀ Γ' Δ'
  | .normal l g => .normal l g
  | .brk l g => .brk l (g.drop k)
  | .cont l g => .cont l (g.drop k)
  | .ret l g => .ret l (g.drop k)

/-- `Out.close`: a scope ends. -/
def close (k : GExt Δ Δ') : GOut D F Γ Δ Γ' Δ' → Source.R (GOut D F Γ Δ Γ Δ)
  | .normal l g => do pure (.normal (← l.restore Γ) (g.drop k))
  | .brk l g => pure (.brk l g)
  | .cont l g => pure (.cont l g)
  | .ret l g => pure (.ret l g)

end GOut

mutual

/-- `execS` with the ghost state, a statement at a time. -/
def GStmt.exec (G : Glob E) (Fr₀ : Fr) (n : Nat) (nps : Nat) (ph : Option (Ph E)) {k : SCtx}
    {Γ Γ' : RCtx} {Δ : GCtx} (s : GStmt E F R M k Γ Δ Γ') (l : Locals E.layout Γ) (g : GSt F Δ)
    (plan : FailureExecution.RuntimePlan) (cd : Bool) :
    EM E [] (GOut E.layout F Γ Δ Γ' Δ) :=
  match n with
  | 0 => halt .timeout
  | n + 1 =>
  match s with
  | .code s => do return .of g (← execS G Fr₀ (n + 1) nps ph s l plan cd)
  | .block b => do
    let out ← b.exec G Fr₀ n nps ph l g plan cd
    lift (out.close b.gext)
  | .ifThen c t => do
    let (cv, l1) ← sub l (evalE G Fr₀ n c plan cd)
    match ← getV cv with
    | .bool true => do
      let out ← t.exec G Fr₀ n nps ph l1 g plan cd
      lift (out.close .refl)
    | _ => pure (.normal l1 g)
  | .ifElse c t f => do
    let (cv, l1) ← sub l (evalE G Fr₀ n c plan cd)
    match ← getV cv with
    | .bool true => do
      let out ← t.exec G Fr₀ n nps ph l1 g plan cd
      lift (out.close .refl)
    | _ => do
      let out ← f.exec G Fr₀ n nps ph l1 g plan cd
      lift (out.close .refl)
  | .whileLoop (l := lp) c body => do
    let (cv, l1) ← sub l (evalE G Fr₀ n c plan cd)
    match ← getV cv with
    | .bool true =>
      match ← body.exec G Fr₀ n nps ph l1 g plan cd with
      | .normal l2 g' => do
        GStmt.exec G Fr₀ n nps ph (.whileLoop (l := lp) c body) (← lift (l2.restore _)) g' plan cd
      | .cont l2 g' => GStmt.exec G Fr₀ n nps ph (.whileLoop (l := lp) c body) l2 g' plan cd
      | .brk l2 g' => pure (.normal l2 g')
      | .ret l2 g' => pure (.ret l2 g')
    | _ => pure (.normal l1 g)
  | .doWhile (l := lp) body c => do
    let again := fun (l1 : Locals E.layout Γ) (g' : GSt F Δ) => do
      let (cv, l3) ← sub l1 (evalE G Fr₀ n c plan cd)
      match ← getV cv with
      | .bool true => GStmt.exec G Fr₀ n nps ph (.doWhile (l := lp) body c) l3 g' plan cd
      | _ => pure (.normal l3 g')
    match ← body.exec G Fr₀ n nps ph l g plan cd with
    | .normal l2 g' => do again (← lift (l2.restore _)) g'
    | .cont l2 g' => again l2 g'
    | .brk l2 g' => pure (.normal l2 g')
    | .ret l2 g' => pure (.ret l2 g')
  | .forLoop init c post body => do
    match ← init.exec G Fr₀ n nps ph l g plan cd with
    | .normal l1 g₁ =>
      match ← GStmt.forIter G Fr₀ n nps ph c post body l1 g₁ plan cd with
      | .normal l2 g₂ => do pure (.normal (← lift (l2.restore _)) g₂)
      | .ret l2 g₂ => do pure (.ret (← lift (l2.restore _)) g₂)
      | _ => halt (.stuck "for loop")
    | _ => halt (.stuck "for initializer")
  | .tryLibrary (rs := rs) d _ _ args ok cat => do
    let (argv, l1) ← sub l (evalConvArgs G Fr₀ n args plan cd)
    let result ← callLibrary G Fr₀ n d argv rs plan
    match result with
    | .ok values => do
      let o ← ok.exec G Fr₀ n nps ph (values.onto l1) g plan cd
      lift ((← lift (o.up Γ .refl)).close ok.gext)
    | .error data =>
      match errorStringBytes data with
      | none => halt (.revert data)
      | some message => do
        let text ← allocRef (Data.string (D := E.layout) (l := .memory) message)
        let o ← cat.exec G Fr₀ n nps ph (.cons text l1) g plan cd
        lift ((← lift (o.up Γ .refl)).close cat.gext)
  | .tryCall (rs := rs) target d _ args ok cbind cat => do
    let (out, l1) ← sub l (do
      let a ← match ← getV (← evalE G Fr₀ n target plan cd) with
        | .contract x => pure x
      let vs ← evalConvArgs G Fr₀ n args plan cd
      let ps := match d.fnSig E with | some (ps, _) => ps | none => []
      let input := G.selector (sigOf E.layout d.name ps) ++ (← encodeVals Fr₀ n false vs.toR)
      if (← instanceAt G a).isNone && !G.hasCode (← st).events a then halt (.revert [])
      let (out, _) ← sub (L0 E) (callAddr G Fr₀ n a ⟨0, by decide⟩ input
        (d.fnMut == some .view || d.fnMut == some .pure) plan)
      pure out)
    match out with
    | .success data => do
      if data.length < 32 * rs.length then halt (.revert [])
      let vs ← lift (decodeVals E.layout data rs 0)
      let o ← ok.exec G Fr₀ n nps ph (vs.onto l1) g plan cd
      lift ((← lift (o.up Γ .refl)).close ok.gext)
    | .revert data =>
      match cbind, cat with
      | true, cat => do
        let r ← allocRef (Data.bytes (D := E.layout) (l := .memory) data)
        let o ← cat.exec G Fr₀ n nps ph (.cons r l1) g plan cd
        lift ((← lift (o.up Γ .refl)).close cat.gext)
      | false, cat => do
        let o ← cat.exec G Fr₀ n nps ph l1 g plan cd
        lift (o.close cat.gext)
termination_by structural n

/-- `forIter` with the ghost state. -/
def GStmt.forIter (G : Glob E) (Fr₀ : Fr) (n : Nat) (nps : Nat) (ph : Option (Ph E)) {u : Bool}
    {Γ₁ Γ₂ : RCtx} {Δ : GCtx} (c : ROptBool E Γ₁) (post : ROptExpr E Γ₁)
    (body : GStmt E F R M ⟨true, u⟩ Γ₁ Δ Γ₂) (l : Locals E.layout Γ₁) (g : GSt F Δ)
    (plan : FailureExecution.RuntimePlan) (cd : Bool) : EM E [] (GOut E.layout F Γ₁ Δ Γ₁ Δ) :=
  match n with
  | 0 => halt .timeout
  | n + 1 => do
    let (go, l1) ← match c with
      | .none => pure (true, l)
      | .some ce => do
        let (cv, l1) ← sub l (evalE G Fr₀ n ce plan cd)
        match ← getV cv with
        | .bool b => pure (b, l1)
    if !go then pure (.normal l1 g) else
    let next := fun (l2 : Locals E.layout Γ₁) (g' : GSt F Δ) => do
      let l3 ← match post with
        | .none => pure l2
        | .some pe => do pure (← sub l2 (evalE G Fr₀ n pe plan cd)).2
      GStmt.forIter G Fr₀ n nps ph c post body l3 g' plan cd
    match ← body.exec G Fr₀ n nps ph l1 g plan cd with
    | .normal l2 g' => do next (← lift (l2.restore _)) g'
    | .cont l2 g' => next l2 g'
    | .brk l2 g' => pure (.normal l2 g')
    | .ret l2 g' => pure (.ret l2 g')
termination_by structural n

/-- **`execItems` with the ghost state**: the ghost code before an item runs
on the locals and the state the item starts in. -/
def GItems.exec (G : Glob E) (Fr₀ : Fr) (n : Nat) (nps : Nat) (ph : Option (Ph E)) {k : SCtx}
    {Γ Γ' : RCtx} {Δ Δ' : GCtx} (b : GItems E F R M k Γ Δ Γ' Δ') (l : Locals E.layout Γ)
    (g : GSt F Δ) (plan : FailureExecution.RuntimePlan) (cd : Bool) :
    EM E [] (GOut E.layout F Γ Δ Γ' Δ') :=
  match n with
  | 0 => halt .timeout
  | n + 1 => do
  let s₀ ← st
  match b with
  | .nil gs => pure (.normal l (gs.run (fun r => r Fr₀ l s₀) g))
  | .stmt gs s rest => do
    match ← s.exec G Fr₀ n nps ph l (gs.run (fun r => r Fr₀ l s₀) g) plan cd with
    | .normal l1 g₁ => do lift ((← rest.exec G Fr₀ n nps ph l1 g₁ plan cd).up _ gs.ext)
    | .brk l1 g₁ => pure (.brk l1 (g₁.drop gs.ext))
    | .cont l1 g₁ => pure (.cont l1 (g₁.drop gs.ext))
    | .ret l1 g₁ => pure (.ret l1 (g₁.drop gs.ext))
  | .unchecked gs inner rest => do
    match ← inner.exec G { Fr₀ with checked := false } n nps ph l
        (gs.run (fun r => r Fr₀ l s₀) g) plan cd with
    | .normal l1 g₁ => do
      return (← rest.exec G Fr₀ n nps ph (← lift (l1.restore _)) (g₁.drop inner.gext) plan cd).pop
        gs.ext
    | .brk l1 g₁ => pure (.brk l1 (g₁.drop gs.ext))
    | .cont l1 g₁ => pure (.cont l1 (g₁.drop gs.ext))
    | .ret l1 g₁ => pure (.ret l1 (g₁.drop gs.ext))
termination_by structural n

end

end Solidity.GhostState.Src
