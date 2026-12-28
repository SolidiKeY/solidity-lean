import Solidity.Calculus.DelabRules
import Solidity.Calculus.Print
import Solidity.Calculus.LoopFrames.Rule

/-!
# Printing frames of locations

`{ anon(bank.balances[*]; i) } φ` is `φ` past any change of `bank.balances`'
entries and of the local `i`: the locations of the frame, then the locals the
body writes (the rule's own `{ anon(F; body) }`).  `LoopFrame.show` prints a
frame as a value, with the names of its locals; `dl{ … }` prints a premise
(`FrameFml`), below `Calculus/DelabRules.lean`'s formulas.
-/

namespace Solidity.LoopFrames
open Solidity

variable {C : Contract} {Γ : Ctx}

/-! ## Values -/

/-- `*`, or a key. -/
def FKey.show {k : PrimTy} (ns : List Var) : FKey C Γ k → String
  | .any => "*"
  | .at v => v.toStr ns

/-- `bank.balances[*]`, `a.balance`. -/
def FLoc.show (ns : List Var) : {T : Ty} → FLoc C Γ T → String
  | _, .root r _ => r
  | _, .alias i => toString (i.name ns)
  | _, .field b f _ => s!"{b.show ns}.{f}"
  | _, .index _ b k => s!"{b.show ns}[{k.show ns}]"

/-- The slot of an object printed `o`. -/
def FSlot.show (ns : List Var) (o : String) : {R : RefTy} → FSlot C Γ R → String
  | _, .any => o
  | _, .field f => s!"{o}.{f}"
  | _, .index _ i => s!"{o}[{i.show ns}]"

/-- `‹Acc›`: every object of a type. -/
def showAny : RefTy → String
  | .struct s => s!"‹{s.takeWhile (· != '{')}›"
  | R => s!"‹{reprStr R}›"

/-- `xs[*]`, `p.nonce`, `‹Acc›.nonce`. -/
def FMem.show (ns : List Var) (m : FMem C Γ) : String :=
  m.slot.show ns (match m.obj with
    | .at i => toString (i.name ns)
    | .any => showAny m.R)

/-- The locations of a frame, storage first. -/
def LoopFrame.show (ns : List Var) (F : LoopFrame C Γ) : String :=
  ", ".intercalate (F.store.map (·.2.show ns) ++ F.mem.map (·.show ns))

/-! ## `dl{ … }` -/

/-- A location of a frame. -/
declare_syntax_cat dl_floc
syntax ident : dl_floc
syntax dl_floc "." noWs ident : dl_floc
syntax dl_floc "[" "*" "]" : dl_floc
syntax dl_floc "[" sol_expr "]" : dl_floc
syntax "‹" term "›" : dl_floc

/-- `{ anon(F; xs) } φ`: `φ` past any change at the locations of `F` and of
the locals `xs`. -/
syntax:50 "{ " &"anon" "(" dl_floc,* "; " ident,* ")" " } " dl_fml:50 : dl_fml

/-- A loop rule's premise over a frame, as `whileInvariantBox`'s and
`whileInvariantDiamond`'s print: `F` and the body's locals anonymised in place
of the roots the body writes. -/
syntax dl_fml " ; " "{ " &"anon" "(" dl_floc,* "; " sol_block ")" " } " "(" dl_fml:26 " → "
  dl_upd " (" dl_fml:26 " ⟹ " "⟨" "[ " sol_block " ]" "⟩ " dl_fml:50 " ; " dl_fml:26 " ⟹ "
  "⟨" "[ " "]" "⟩" ")" ")" : dl_premise
/-- The same with a break test, `broke`. -/
syntax dl_fml " ; " "{ " &"anon" "(" dl_floc,* "; " sol_block ")" " } " "(" dl_fml:36
  " ∧ " "¬" dl_fml:max " → " dl_upd " (" dl_fml:26 " ⟹ " "⟨" "[ " sol_block " ]" "⟩ "
  "(" "¬" dl_fml:max " → " dl_fml:26 ")" " ∧ " "(" dl_fml:max " → " "⟨" "[ " "]" "⟩" ")"
  " ; " dl_fml:26 " ⟹ " "⟨" "[ " "]" "⟩" ")" ")" : dl_premise

end Solidity.LoopFrames

namespace Solidity.Delab
open Lean Meta PrettyPrinter Delaborator SubExpr
open Solidity (ppOn escapeTerm fullApp isEscape)
open Solidity.LoopFrames

section
set_option hygiene false

/-- A key of a location: `none` for `[*]`. -/
def ppFKey (ns : List Expr) (k : Expr) : MetaM (Option (TSyntax `sol_expr)) := do
  let k ← whnf k
  if k.isAppOf ``FKey.at then return some (← ppExprS ns k.appArg!) else return none

/-- `bank.balances[*]`, from the location's term. -/
partial def ppFLoc (ns : List Expr) (l : Expr) : MetaM (TSyntax `dl_floc) := do
  let l ← whnf l
  let a := l.getAppArgs
  if let some n ← fvarName? l then return ← `(dl_floc| $(nameIdent n):ident)
  match l.getAppFn.constName? with
  | some ``FLoc.root =>
    let some r ← nameOf? a[3]! | failure
    `(dl_floc| $(nameIdent r):ident)
  | some ``FLoc.alias =>
    let some x ← ppVar? (← idxName ns a[3]!) | failure
    `(dl_floc| $x:ident)
  | some ``FLoc.field =>
    let some f ← nameOf? a[5]! | failure
    `(dl_floc| $(← ppFLoc ns a[4]!):dl_floc.$(nameIdent f):ident)
  | some ``FLoc.index =>
    let b ← ppFLoc ns a[6]!
    match ← ppFKey ns a[7]! with
    | some k => `(dl_floc| $b:dl_floc[$k:sol_expr])
    | none => `(dl_floc| $b:dl_floc[*])
  | _ => failure

/-- `xs[*]`, `p.balance`, from the memory location's term. -/
def ppFMem (ns : List Expr) (m : Expr) : MetaM (TSyntax `dl_floc) := do
  let m ← whnf m
  if let some n ← fvarName? m then return ← `(dl_floc| $(nameIdent n):ident)
  unless m.isAppOfArity ``FMem.mk 5 do failure
  let o ← whnf (m.getArg! 3)
  let b : TSyntax `dl_floc ← if o.isAppOf ``FObj.at then
      let some x ← ppVar? (← idxName ns o.appArg!) | failure
      `(dl_floc| $x:ident)
    else
      let R ← whnf (m.getArg! 2)
      match ← (if R.isAppOf ``RefTy.struct then nameOf? R.appArg! else pure none) with
      | some s => `(dl_floc| ‹$(mkIdent (.mkSimple (s.takeWhile (· != '{')))):ident›)
      | none => `(dl_floc| ‹$(← escapeTerm R):term›)
  let s ← whnf (m.getArg! 4)
  match s.getAppFn.constName? with
  | some ``FSlot.field =>
    let some f ← nameOf? s.appArg! | failure
    `(dl_floc| $b:dl_floc.$(nameIdent f):ident)
  | some ``FSlot.index =>
    match ← ppFKey ns s.appArg! with
    | some k => `(dl_floc| $b:dl_floc[$k:sol_expr])
    | none => `(dl_floc| $b:dl_floc[*])
  | _ => return b

/-- A frame's locations; a variable `F` by its name. -/
def ppLoopFrame (ns : List Expr) (F : Expr) : MetaM (Array (TSyntax `dl_floc)) := do
  if let some n ← fvarName? F then return #[← `(dl_floc| $(nameIdent n):ident)]
  let F ← whnf F
  unless F.isAppOfArity ``LoopFrame.mk 4 do failure
  let some st ← listElems? (F.getArg! 2) | failure
  let some me ← listElems? (F.getArg! 3) | failure
  return (← st.mapM fun l => do ppFLoc ns (← whnf l).appArg!) ++ (← me.mapM (ppFMem ns))

/-- The locals a premise anonymises. -/
def ppFrameLocals (ns : List Expr) (xs : Expr) : MetaM (Array Ident) := do
  if let some n ← fvarName? xs then return #[nameIdent n]
  let some xs ← listElems? xs | failure
  xs.mapM fun x => do
    let some x ← ppVar? (← idxName ns (← whnf x).appArg!) | failure
    return x

/-- A formula over a frame, its connectives and `{ anon(F; xs) }`. -/
partial def ppFrameFml (ns : List Expr) (e : Expr) : PrM (TSyntax `dl_fml) := do
  let e ← whnf e
  match e.getAppFn.constName? with
  | some ``FrameFml.fml => ppFmlS ns e.appArg!
  | some ``FrameFml.and =>
    `(dl_fml| $(← ppFrameFml ns e.appFn!.appArg!):dl_fml ∧ $(← ppFrameFml ns e.appArg!):dl_fml)
  | some ``FrameFml.anon =>
    let φ ← ppFmlS ns e.appArg!
    let F ← ppLoopFrame ns (e.getArg! 2)
    let xs ← ppFrameLocals ns (e.getArg! 3)
    `(dl_fml| { anon($F,*; $xs,*) } ($φ))
  | _ => failure

/-- A formula over a frame of locations: `dl{ J ∧ { anon(F; xs) } (…) }`. -/
def delabFrameFml : Delab := do
  unless ← ppOn do failure
  fullApp
  let e ← getExpr
  let φ ← withPrinter e true (ppFrameFml [] e)
  guard !(isEscape φ)
  `(dl{ $φ:dl_fml })

attribute [delab app.Solidity.LoopFrames.FrameFml.and, delab app.Solidity.LoopFrames.FrameFml.anon,
  delab app.Solidity.LoopFrames.FrameFml.fml] delabFrameFml

/-- The premise of `loopFrameBox` or `loopFrameDiamond`, by the printer of the
taclets it follows (`Premise.inv`), its frame in the anonymising update. -/
def delabFramePremise : Delab := do
  unless ← ppOn do failure
  let e ← getExpr
  let some c := e.getAppFn.constName? | failure
  -- only a full application, as `fullApp` for constructors
  guard (e.getAppNumArgs == (← getConstInfo c).type.getForallBinderNames.length)
  let some e ← delta? e | failure
  -- `.and (.fml _) (.anon F xs (turn …))`
  let anon := e.appArg!
  let F := anon.getArg! 2
  let mut t := anon.appArg!
  unless t.isAppOf ``turn do
    let some t' ← delta? t | failure
    t := t'
  let some i := (← getConstInfo ``turn).type.getForallBinderNames.idxOf? `m | failure
  let a := (t.getAppArgs.extract i t.getAppNumArgs)
  let none' ← mkAppOptM ``Option.none #[mkApp (mkConst ``List [0]) (mkConst ``Solidity.Name)]
  let p ← mkAppM ``Premise.inv #[a[1]!, a[2]!, anon.getArg! 3, none', a[3]!, a[4]!, a[5]!, a[6]!,
    a[7]!, a[8]!, a[9]!]
  let some p ← withPrinter p false (ppPremiseS [] p) | failure
  let F ← ppLoopFrame [] F
  let p ← match p with
    | `(dl_premise| $i:dl_fml ; { anon($b:sol_block) } ($h:dl_fml →
        $U:dl_upd ($c:dl_fml ⟹ ⟨[ $q:sol_block ]⟩ $post:dl_fml ; $c':dl_fml ⟹ ⟨[ ]⟩))) =>
      `(dl_premise| $i:dl_fml ; { anon($F,*; $b:sol_block) } ($h:dl_fml →
        $U:dl_upd ($c:dl_fml ⟹ ⟨[ $q:sol_block ]⟩ $post:dl_fml ; $c':dl_fml ⟹ ⟨[ ]⟩)))
    | `(dl_premise| $i:dl_fml ; { anon($b:sol_block) } ($h:dl_fml ∧ ¬$k₁:dl_fml →
        $U:dl_upd ($c:dl_fml ⟹ ⟨[ $q:sol_block ]⟩ (¬$k₂:dl_fml → $post:dl_fml) ∧
          ($k₃:dl_fml → ⟨[ ]⟩) ; $c':dl_fml ⟹ ⟨[ ]⟩))) =>
      `(dl_premise| $i:dl_fml ; { anon($F,*; $b:sol_block) } ($h:dl_fml ∧ ¬$k₁:dl_fml →
        $U:dl_upd ($c:dl_fml ⟹ ⟨[ $q:sol_block ]⟩ (¬$k₂:dl_fml → $post:dl_fml) ∧
          ($k₃:dl_fml → ⟨[ ]⟩) ; $c':dl_fml ⟹ ⟨[ ]⟩)))
    | _ => failure
  `(dl{ $p:dl_premise })

attribute [delab app.Solidity.LoopFrames.boxPremise,
  delab app.Solidity.LoopFrames.diamondPremise] delabFramePremise

end

end Solidity.Delab
