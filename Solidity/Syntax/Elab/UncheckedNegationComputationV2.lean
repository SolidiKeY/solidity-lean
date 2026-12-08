import Solidity.Syntax.Elab.Arms
import Solidity.Syntax.Elab.ValuesV2

/-! Guarded unchecked negation computation, independent of Stmt and proof modules.
Install through statementRaw; withRawHook requires the origin guards. -/
namespace Solidity.UncheckedNegationComputationV2

variable [FreshNames]

def occupied (C : Contract) (Γ : ECtx) (sc : ElabScope) (dest operand : String) :
    List String :=
  [dest, operand] ++ Γ.map Prod.fst ++ C.vars.map Prod.fst ++
    C.enums.map Prod.fst ++ C.funs.map Prod.fst ++
    sc.mutableFreshNames ++ sc.funs.map Prod.fst

def start (C : Contract) (Γ : ECtx) (sc : ElabScope) (d a : String) (k : Nat) : Nat :=
  ValuesV2.nextIndex (occupied C Γ sc d a) k

def reserved {α : Type} (C : Contract) (d a : String) (action : ElabM α) : ElabM α := do
  let (Γ, k) ← get
  let sc ← read
  set (Γ, start C Γ sc d a k)
  action

def rawFind (Γ : ECtx) (x : String) :
    Option ((t : LocalTy) × Idx Γ.toNCtx.ctx t.toLTy) :=
  match Γ with
  | [] => none
  | (y,t)::rest =>
    if x = y then some ⟨t,.here⟩
    else (rawFind rest x).map fun ⟨u,i⟩ => ⟨u,.there i⟩

def uintCaptureRaw (C : Contract) (a : String) : ElabM (SProg C × RawExpr) := do
  let Γ ← ctx
  match rawFind Γ a with
  | some ⟨.val .int _ _,ia⟩ =>
    let x ← captureAs C "se" (.val .uint 256)
    pure ([.of Γ.toNCtx (.declLocal .uint x
      (some (.unop .toUint rfl rfl (.simple (.local ia)))))],.name (toString x))
  | _ => castCapture C "uint" (.name a)

def assignRaw (C : Contract) (rc : ElabRec C) (d r : String) : ElabM (SProg C) := do
  let Γ ← ctx
  match rawFind Γ d with
  | some ⟨.val p _ _,id⟩ =>
    let post ← narrowPost C (.name d) (.name r)
    let v ← checkIn C Γ.toNCtx p (.name r)
    pure ([.of Γ.toNCtx (.assignLocal id v)] ++ post)
  | _ => elabStmt1With C rc (.assign (.name d) (.name r))

def assignCapturedRaw (C : Contract) (rc : ElabRec C) (d : String) : RawExpr → ElabM (SProg C)
  | .name r => assignRaw C rc d r
  | r => elabStmt1With C rc (.assign (.name d) r)

def produceRaw (C : Contract) (rc : ElabRec C) (n : Nat) (d a : String) : ElabM (SProg C) :=
  reserved C d a do
    let (P,u) ← uintCaptureRaw C a
    let (Q,z) ← castCapture C (tyName .int n) (.binop .subW (.num 0) u)
    let R ← assignCapturedRaw C rc d z
    pure (P ++ Q ++ R)

def generatedNeg (d a : String) (n : Nat) : RawStmt → Bool
  | .assign (.name d') (.call f [.binop .subW (.num 0) (.call "uint" [.name a'])]) =>
    d' == d && a' == a && f == tyName .int n
  | _ => false

def originalNeg (d a : String) : RawStmt → Bool
  | .assign (.name d') (.unop .neg (.name a')) => d' == d && a' == a
  | _ => false

def withRawHook (C : Contract) (rc : ElabRec C) (n : Nat) (d a : String) : ElabRec C :=
  {rc with
    hoistStmt := fun s => if generatedNeg d a n s then
      pure ([],.assign (.name d) (.unop .neg (.name a))) else rc.hoistStmt s
    elabStmt1 := fun s => if originalNeg d a s then produceRaw C rc n d a else rc.elabStmt1 s}

def statementRaw (C : Contract) (rc : ElabRec C) (origin : RawStmt) : ElabM (SProg C) := do
  let sc ← read
  let Γ ← ctx
  match origin with
  | .assign (.name d) (.unop .neg (.name a)) =>
    match Semantics.lookupBy a Γ, Semantics.lookupBy d Γ with
    | some (.val .int n _), some (.val .int _ _) =>
      if sc.unchecked then elabStmtPWith C (withRawHook C rc n d a) origin
      else elabStmtPWith C rc origin
    | _, _ => elabStmtPWith C rc origin
  | _ => elabStmtPWith C rc origin

end Solidity.UncheckedNegationComputationV2
