import Solidity.Calculus.GhostState.Types
import Solidity.Calculus.TermEval

/-!
# Programs annotated with ghost code, and their erasure

A `GProg` is a `Prog` with ghost statements between its statements, in every
body a statement has: branches, loops, blocks, callees (recursive ones too),
the clauses and the self-call body of a `try`.  `erase` deletes the ghost
statements, and leaves a plain `Prog`, in which no ghost code can be written.

A callee shares the ghost fields and starts with no ghost locals; a ghost
local ends with its block, as a runtime local does.
-/

namespace Solidity.GhostState

variable {C : Contract}

/-- What ghost code of the calculus reads of the runtime state: any term of
the logic at a primitive type (locals, storage, memory, `msg.sender`, own
balance), or at KeY's `int` (the ledger). -/
inductive Read (C : Contract) (Γ : Ctx) : GTy → Type where
  | val {p : PrimTy} (t : Tm C Γ (.val p)) : Read C Γ (.val p)
  | int (t : Tm C Γ .kint) : Read C Γ .int

/-- The value read, the default where the term is undefined. -/
def Read.eval {Γ : Ctx} (σ : State C Γ) : {T : GTy} → Read C Γ T → T.Den
  | _, .val (p := p) t => (t.eval σ).getD (PrimTy.dflt p)
  | _, .int t => (show Option Int from t.eval σ).getD 0

mutual

/-- A runtime statement, its bodies annotated: it leaves the ghost locals in
scope as they are. -/
inductive GStmt (C : Contract) (F : GCtx) : Ctx → GCtx → Ctx → Type where
  /-- A statement with no ghost code in it. -/
  | code {Γ Γ' : Ctx} {Δ : GCtx} (s : Stmt C Γ Γ') : GStmt C F Γ Δ Γ'
  | ite {Γ Γ₁ Γ₂ : Ctx} {Δ Δ₁ Δ₂ : GCtx} (c : Val C Γ .bool) (thn : GProg C F Γ Δ Γ₁ Δ₁)
      (els : GProg C F Γ Δ Γ₂ Δ₂) : GStmt C F Γ Δ Γ
  | loop {Γ Γ₁ : Ctx} {Δ Δ₁ : GCtx} (a : LoopAnn C Γ) (c : Val C Γ .bool)
      (body : GProg C F Γ Δ Γ₁ Δ₁) : GStmt C F Γ Δ Γ
  | block {Γ Γ₁ : Ctx} {Δ Δ₁ : GCtx} (body : GProg C F Γ Δ Γ₁ Δ₁) : GStmt C F Γ Δ Γ
  | call {Γ Γ' ps rs Γf : Ctx} {Δ Δf : GCtx} (f : Name) (args : Args C Γ ps)
      (ret : CallRet Γ rs Γ') (body : GProg C F (rs ++ ps) [] Γf Δf) : GStmt C F Γ Δ Γ'
  | callRec {Γ Γ' ps rs : Ctx} {Δ Δf : GCtx} (f : Name) (d : Nat) (args : Args C Γ ps)
      (ret : CallRet Γ rs Γ') (body : Unit → GProg C F (rs ++ ps) [] (rs ++ ps) Δf) :
      GStmt C F Γ Δ Γ'
  | tryCall {Γ ρ κ Γ₁ Γ₂ Γ₃ Γ₄ ps Γf : Ctx} {Δ Δ₁ Δ₂ Δ₃ Δ₄ Δf : GCtx} (call : ExtCall C Γ)
      (rets : Binders ρ) (ok : GProg C F (ρ ++ Γ) Δ Γ₁ Δ₁) (err : GProg C F Γ Δ Γ₂ Δ₂)
      (code : CodeBinder κ) (panic : GProg C F (κ ++ Γ) Δ Γ₃ Δ₃)
      (other : GProg C F Γ Δ Γ₄ Δ₄) (sargs : Args C Γ ps)
      (sbody : GProg C F (ρ ++ ps) [] Γf Δf) (self : Bool) : GStmt C F Γ Δ Γ
  | callReceiver {Γ ps Γf : Ctx} {Δ Δf : GCtx} {E : Ty} (f : Name) (args : Args C Γ ps) (r : Var)
      (body : GProg C F ([.alias (.array E)] ++ ps) [] Γf Δf) (op : ReceiverOp C Γ E) :
      GStmt C F Γ Δ Γ
  | callReceiverPush {Γ ps Γf Γv : Ctx} {Δ Δf Δv : GCtx} {E : Ty} (f : Name) (args : Args C Γ ps)
      (r : Var) (body : GProg C F ([.alias (.array E)] ++ ps) [] Γf Δf)
      (code : GProg C F Γ Δ Γv Δv) (value : Src C Γv E) : GStmt C F Γ Δ Γ
  /-- The callee `sbody` is run here only to read its revert data again, so it
  is the plain program. -/
  | catchData {Γ ρ ps Γf Γ₁ : Ctx} {Δ Δ₁ : GCtx} (call : ExtCall C Γ) (rets : Binders ρ)
      (sargs : Args C Γ ps) (sbody : Prog C (ρ ++ ps) Γf) (self : Bool) (kind : CatchKind)
      (x : Var) (body : GProg C F (.mem bytesR :: Γ) Δ Γ₁ Δ₁) : GStmt C F Γ Δ Γ

/-- An annotated sequence. -/
inductive GProg (C : Contract) (F : GCtx) : Ctx → GCtx → Ctx → GCtx → Type where
  | nil {Γ : Ctx} {Δ : GCtx} : GProg C F Γ Δ Γ Δ
  | stmt {Γ Γ₁ Γ₂ : Ctx} {Δ Δ₂ : GCtx} (s : GStmt C F Γ Δ Γ₁) (P : GProg C F Γ₁ Δ Γ₂ Δ₂) :
      GProg C F Γ Δ Γ₂ Δ₂
  | ghost {Γ Γ₂ : Ctx} {Δ Δ₁ Δ₂ : GCtx} (s : GhostStmt (Read C Γ) F Δ Δ₁)
      (P : GProg C F Γ Δ₁ Γ₂ Δ₂) : GProg C F Γ Δ Γ₂ Δ₂

end

mutual

/-- **The erasure of a statement**: the ghost code of its bodies deleted. -/
def GStmt.erase {F : GCtx} : {Γ : Ctx} → {Δ : GCtx} → {Γ' : Ctx} → GStmt C F Γ Δ Γ' → Stmt C Γ Γ'
  | _, _, _, .code s => s
  | _, _, _, .ite c thn els => .ite c thn.erase els.erase
  | _, _, _, .loop a c body => .loop a c body.erase
  | _, _, _, .block body => .block body.erase
  | _, _, _, .call f args ret body => .call f args ret body.erase
  | _, _, _, .callRec f d args ret body => .callRec f d args ret fun u => (body u).erase
  | _, _, _, .tryCall call rets ok err code panic other sargs sbody self =>
    .tryCall call rets ok.erase err.erase code panic.erase other.erase sargs sbody.erase self
  | _, _, _, .callReceiver f args r body op => .callReceiver f args r body.erase op
  | _, _, _, .callReceiverPush f args r body code value =>
    .callReceiverPush f args r body.erase code.erase value
  | _, _, _, .catchData call rets sargs sbody self kind x body =>
    .catchData call rets sargs sbody self kind x body.erase

/-- **The erasure of a program**: its ghost statements deleted. -/
def GProg.erase {F : GCtx} : {Γ : Ctx} → {Δ : GCtx} → {Γ' : Ctx} → {Δ' : GCtx} →
    GProg C F Γ Δ Γ' Δ' → Prog C Γ Γ'
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .stmt s P => .cons s.erase P.erase
  | _, _, _, _, .ghost _ P => P.erase

end

/-- The ghost locals a program declares. -/
def GProg.gext {F : GCtx} : {Γ : Ctx} → {Δ : GCtx} → {Γ' : Ctx} → {Δ' : GCtx} →
    GProg C F Γ Δ Γ' Δ' → GExt Δ Δ'
  | _, _, _, _, .nil => .refl
  | _, _, _, _, .stmt _ P => P.gext
  | _, _, _, _, .ghost s P => s.ext.trans P.gext

/-- A program with no ghost code, as an annotated one. -/
def GProg.ofProg {F : GCtx} {Δ : GCtx} : {Γ Γ' : Ctx} → Prog C Γ Γ' → GProg C F Γ Δ Γ' Δ
  | _, _, .nil => .nil
  | _, _, .cons s P => .stmt (.code s) (ofProg P)

/-- A program annotated with nothing erases to itself: `x = 1;`. -/
theorem GProg.erase_ofProg {F Δ : GCtx} : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') →
    (GProg.ofProg (F := F) (Δ := Δ) P).erase = P
  | _, _, .nil => rfl
  | _, _, .cons s P => congrArg (Prog.cons s) (erase_ofProg P)

end Solidity.GhostState
