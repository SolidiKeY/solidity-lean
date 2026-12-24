import Solidity.Calculus.Fml

/-! # Syntax carried to a contract with other functions

Toward `RetryAgreeProof.ObligationsAgree` (plan step `pg2-contract-transport`).
`withFuns C fs` is `C` with the function list `fs`. No typing premise of the syntax
reads `funs`, but `Fml C Γ` and `Fml (withFuns C fs) Γ` are different types: the maps
here rebuild a term of the first as one of the second, constructor by constructor.
They change one thing: the `LoopAnn` of every loop becomes `.auto`. -/

namespace Solidity.Site.Playground.GoalProof

open Solidity

/-- `C` with the function list `fs`. -/
abbrev withFuns (C : Contract) (fs : List (Name × FunDecl)) : Contract := { C with funs := fs }

namespace Transport

variable {C : Contract} (fs : List (Name × FunDecl)) {Γ : Ctx}

/-! ## Expressions -/

def simple {p : PrimTy} : Simple C Γ p → Simple (withFuns C fs) Γ p
  | .lit n h => .lit n h
  | .bool b => .bool b
  | .local i => .local i
  | .env k hp => .env k hp

mutual

def spath {T : Ty} : SPath C Γ T → SPath (withFuns C fs) Γ T
  | .alias i => .alias i
  | .loc l => .loc (loc l)

def loc {T : Ty} : Loc C Γ T → Loc (withFuns C fs) Γ T
  | .root r h => .root r h
  | .field b f h => .field (spath b) f h
  | .index it b i => .index it (spath b) (val i)

def mpath {T : Ty} : MPath C Γ T → MPath (withFuns C fs) Γ T
  | .var i hm => .var i hm
  | .loc l => .loc (mloc l)

def mloc {T : Ty} : MLoc C Γ T → MLoc (withFuns C fs) Γ T
  | .field b f h => .field (mpath b) f h
  | .index a b i => .index a (mpath b) (val i)

def val {p : PrimTy} : Val C Γ p → Val (withFuns C fs) Γ p
  | .simple s => .simple (simple fs s)
  | .read l => .read (loc l)
  | .binop op h hq a b => .binop op h hq (val a) (val b)
  | .unop op h hq a => .unop op h hq (val a)
  | .ternary c a b => .ternary (val c) (val a) (val b)
  | .readMem l => .readMem (mloc l)
  | .len b hp => .len (spath b) hp
  | .mlen b hp => .mlen (mpath b) hp
  | .modular op a b k => .modular op (val a) (val b) (val k)
  | .hash k b hp => .hash k (mpath b) hp

end

def src {T : Ty} : Src C Γ T → Src (withFuns C fs) Γ T
  | .val v => .val (val fs v)
  | .copy p h => .copy (spath fs p) h
  | .fixedCopy p shape h => .fixedCopy (spath fs p) shape h
  | .copyMem p => .copyMem (mpath fs p)
  | .fixedCopyMem p shape => .fixedCopyMem (mpath fs p) shape

def arhs {R : RefTy} : ARhs C Γ R → ARhs (withFuns C fs) Γ R
  | .path p => .path (spath fs p)
  | .push b hd => .push (spath fs b) hd

def mrhs {R : RefTy} : MRhs C Γ R → MRhs (withFuns C fs) Γ R
  | .alias p => .alias (mpath fs p)
  | .copy p hm => .copy (spath fs p) hm
  | .newArr n h => .newArr (simple fs n) h

def newLhs {R : RefTy} : NewLhs C Γ R → NewLhs (withFuns C fs) Γ R
  | .store l => .store (loc fs l)
  | .mem l => .mem (mloc fs l)

def msrc {T : Ty} : MSrc C Γ T → MSrc (withFuns C fs) Γ T
  | .val v => .val (val fs v)
  | .ref p => .ref (mpath fs p)

def opLoc {p : PrimTy} : OpLoc C Γ p → OpLoc (withFuns C fs) Γ p
  | .local i => .local i
  | .root r h => .root r h
  | .field b f h => .field (spath fs b) f h
  | .index it b i => .index it (spath fs b) (simple fs i)
  | .mfield b f h => .mfield (mpath fs b) f h
  | .mindex a b i => .mindex a (mpath fs b) (simple fs i)

theorem recvSimple_opLoc {p : PrimTy} (l : OpLoc C Γ p) :
    (opLoc fs l).recvSimple = l.recvSimple := by
  have hs : ∀ {T : Ty} (b : SPath C Γ T), (spath fs b).isSimple = b.isSimple := by
    intro T b; rcases b with _ | (_ | _ | _) <;> rfl
  have hm : ∀ {T : Ty} (b : MPath C Γ T), (mpath fs b).isSimple = b.isSimple := by
    intro T b; cases b <;> rfl
  cases l <;> first | rfl | exact hs _ | exact hm _

/-! ## Statements -/

def args : {ps : Ctx} → Args C Γ ps → Args (withFuns C fs) Γ ps
  | _, .nil => .nil
  | _, .snoc as p x e => .snoc (args as) p x (val fs e)
  | _, .snocStorage as R x e => .snocStorage (args as) R x (spath fs e)
  | _, .snocMemory as R x e => .snocMemory (args as) R x (mpath fs e)

def extCall (c : ExtCall C Γ) : ExtCall (withFuns C fs) Γ :=
  ⟨simple fs c.addr, c.fn, c.args.map fun a => ⟨a.1, simple fs a.2⟩, c.mode, c.invocation⟩

def revPart : RevPart C Γ → RevPart (withFuns C fs) Γ
  | .bytes bs => .bytes bs
  | .sel sig => .sel sig
  | .word v => .word (val fs v)
  | .mem kind i => .mem kind i

def receiverOp {E : Ty} : ReceiverOp C Γ E → ReceiverOp (withFuns C fs) Γ E
  | .push v hd => .push (v.map (src fs)) (by rw [Option.isSome_map]; exact hd)
  | .pop => .pop

mutual

/-- A statement carried over; a loop's annotation becomes `.auto`. -/
def stmt : {Γ Γ' : Ctx} → Stmt C Γ Γ' → Stmt (withFuns C fs) Γ Γ'
  | _, _, .assign l r => .assign (loc fs l) (src fs r)
  | _, _, .rebind i r => .rebind i (arhs fs r)
  | _, _, .assignLocal i r => .assignLocal i (val fs r)
  | _, _, .declLocal p x init => .declLocal p x (init.map (val fs))
  | _, _, .declStorage R x init => .declStorage R x (init.map (arhs fs))
  | _, _, .opAssign op hop hp l r => .opAssign op hop hp (opLoc fs l) (val fs r)
  | _, _, .incDec op hp l => .incDec op hp (opLoc fs l)
  | _, _, .assignIncDec i op hp l hs =>
    .assignIncDec i op hp (opLoc fs l) ((recvSimple_opLoc fs l).trans hs)
  | _, _, .assignLocalPush i b => .assignLocalPush i (spath fs b)
  | _, _, .push b v hd => .push (spath fs b) (v.map (src fs)) (by rw [Option.isSome_map]; exact hd)
  | _, _, .pop b => .pop (spath fs b)
  | _, _, .transfer r a => .transfer (val fs r) (val fs a)
  | _, _, .send pv r a full => .send pv (val fs r) (val fs a) full
  | _, _, .declMem R x init hd hm =>
    .declMem R x (init.map (mrhs fs)) (by rw [Option.isSome_map]; exact hd) hm
  | _, _, .rebindMem i r => .rebindMem i (mrhs fs r)
  | _, _, .assignFromMem l p => .assignFromMem (loc fs l) (mpath fs p)
  | _, _, .assignMem l r => .assignMem (mloc fs l) (msrc fs r)
  | _, _, .delete l => .delete (loc fs l)
  | _, _, .deleteMem p hd => .deleteMem (mpath fs p) hd
  | _, _, .assignNew l n h => .assignNew (newLhs fs l) (simple fs n) h
  | _, _, .ite c thn els => .ite (val fs c) (prog thn) (prog els)
  | _, _, .require c => .require (val fs c)
  | _, _, .assert c => .assert (val fs c)
  | _, _, .revert => .revert
  | _, _, .assumeFalse => .assumeFalse
  | _, _, .call f as ret body => .call f (args fs as) ret (prog body)
  | _, _, .tryCall c rets ok err code pnc other sargs sbody self =>
    .tryCall (extCall fs c) rets (prog ok) (prog err) code (prog pnc) (prog other)
      (args fs sargs) (prog sbody) self
  | _, _, .loop _ c body => .loop .auto (val fs c) (prog body)
  | _, _, .block body => .block (prog body)
  | _, _, .pushOpAssign op hop hp b r => .pushOpAssign op hop hp (spath fs b) (val fs r)
  | _, _, .pushIncDec op hp b => .pushIncDec op hp (spath fs b)
  | _, _, .callReceiver f as r body op => .callReceiver f (args fs as) r (prog body) (receiverOp fs op)
  | _, _, .callReceiverPush f as r body code value =>
    .callReceiverPush f (args fs as) r (prog body) (prog code) (src fs value)
  | _, _, .callRec f d as ret body => .callRec f d (args fs as) ret fun u => prog (body u)
  | _, _, .revertData d => .revertData (d.map (revPart fs))
  | _, _, .catchData c rets sargs sbody self kind x body =>
    .catchData (extCall fs c) rets (args fs sargs) (prog sbody) self kind x (prog body)

/-- A sequence carried over. -/
def prog : {Γ Γ' : Ctx} → Prog C Γ Γ' → Prog (withFuns C fs) Γ Γ'
  | _, _, .nil => .nil
  | _, _, .cons s P => .cons (stmt s) (prog P)

end

/-! ## Terms, updates and formulas -/

def op0 {s : Srt} : Op0 C s → Op0 (withFuns C fs) s
  | .lit v => .lit v
  | .env k => .env k
  | .root r h => .root r h
  | .storage => .storage
  | .memory => .memory
  | .mtSt => .mtSt
  | .member s f h => .member s f h
  | .zlit n => .zlit n

def op1 {a s : Srt} : Op1 C a s → Op1 (withFuns C fs) a s
  | .unop op h => .unop op h
  | .net => .net
  | .delValue => .delValue
  | .field h => .field h
  | .next => .next
  | .sval => .sval
  | .newArr h => .newArr h
  | .alloc R h => .alloc R h
  | .mfield h => .mfield h
  | .addM R h => .addM R h
  | .mval => .mval
  | .ref => .ref
  | .wt => .wt
  | .select r h => .select r h
  | .selectIn h => .selectIn h
  | .fieldIn h => .fieldIn h
  | .toInt => .toInt
  | .fixedCopy shape => .fixedCopy shape
  | .cleanTail => .cleanTail

def op2 {a b s : Srt} : Op2 C a b s → Op2 (withFuns C fs) a b s
  | .binop op h => .binop op h
  | .find => .find
  | .len => .len
  | .read => .read
  | .mlen => .mlen
  | .at it => .at it
  | .nextIn => .nextIn
  | .delAt => .delAt
  | .pushSlot => .pushSlot
  | .pop => .pop
  | .shrink => .shrink
  | .extend => .extend
  | .sfind => .sfind
  | .copyMem => .copyMem
  | .iread => .iread
  | .copy h => .copy h
  | .mat a => .mat a
  | .copySt h => .copySt h
  | .findIn => .findIn
  | .delAtIn => .delAtIn
  | .sfindIn => .sfindIn
  | .zbin op h => .zbin op h
  | .zcmp op h => .zcmp op h
  | .hash k => .hash k
  | .anon L => .anon L

def op3 {a b c s : Srt} : Op3 C a b c s → Op3 (withFuns C fs) a b c s
  | .ite => .ite
  | .save => .save
  | .push => .push
  | .atIn it => .atIn it
  | .write => .write
  | .saveIn => .saveIn
  | .modular op => .modular op

def tm : {s : Srt} → Tm C Γ s → Tm (withFuns C fs) Γ s
  | _, .pvV i => .pvV i
  | _, .pvP i => .pvP i
  | _, .pvS i => .pvS i
  | _, .pvI i => .pvI i
  | _, .netOf i a => .netOf i (tm a)
  | _, .app0 o => .app0 (op0 fs o)
  | _, .app1 o x => .app1 (op1 fs o) (tm x)
  | _, .app2 o x y => .app2 (op2 fs o) (tm x) (tm y)
  | _, .app3 o x y z => .app3 (op3 fs o) (tm x) (tm y) (tm z)
  | _, .pvZ i => .pvZ i

def rhs {t : LTy} : Rhs C Γ t → Rhs (withFuns C fs) Γ t
  | .val t => .val (tm fs t)
  | .path p => .path (tm fs p)
  | .unset => .unset
  | .mref i => .mref (tm fs i)
  | .store s => .store (tm fs s)
  | .saveNet => .saveNet
  | .saveNetMt => .saveNetMt
  | .zint t => .zint (tm fs t)

def updElem {Δ : Ctx} : UpdElem C Γ Δ → UpdElem (withFuns C fs) Γ Δ
  | .local i r => .local i (rhs fs r)
  | .storage s => .storage (tm fs s)
  | .memory m => .memory (tm fs m)
  | .selfBalance op a => .selfBalance op (tm fs a)
  | .net r op a => .net (tm fs r) op (tm fs a)
  | .pay r a => .pay (tm fs r) (tm fs a)
  | .netMt r a => .netMt (tm fs r) (tm fs a)
  | .setBalance a => .setBalance (tm fs a)

def upd : {Δ : Ctx} → Upd C Γ Δ → Upd (withFuns C fs) Γ Δ
  | _, .nil => .nil
  | _, .snoc U e => .snoc (upd U) (updElem fs e)
  | _, .decl U x r => .decl (upd U) x (rhs fs r)
  | _, .pop U h => .pop (upd U) h
  | _, .drop U h => .drop (upd U) h

def frames : {Γ Γ₀ : Ctx} → Frames C Γ Γ₀ → Frames (withFuns C fs) Γ Γ₀
  | _, _, .nil => .nil
  | _, _, .seq ω κ => .seq (prog fs ω) (frames κ)
  | _, _, .pop b h κ => .pop b h (frames κ)
  | _, _, .drop h κ => .drop h (frames κ)

/-- A formula carried over. -/
def fml : {Γ : Ctx} → Fml C Γ → Fml (withFuns C fs) Γ
  | _, .tt => .tt
  | _, .eq a b => .eq (tm fs a) (tm fs b)
  | _, .wellFormed s => .wellFormed (tm fs s)
  | _, .not φ => .not (fml φ)
  | _, .and φ ψ => .and (fml φ) (fml ψ)
  | _, .imp φ ψ => .imp (fml φ) (fml ψ)
  | _, .upd m U φ => .upd m (upd fs U) (fml φ)
  | _, .modal m P κ φ => .modal m (prog fs P) (frames fs κ) (fml φ)
  | _, .havoc φ => .havoc (fml φ)
  | _, .all x p φ => .all x p (fml φ)
  | _, .bind m x t φ => .bind m x t (fml φ)
  | _, .anon xs φ => .anon xs (fml φ)
  | _, .allocAll x R φ => .allocAll x R (fml φ)
  | _, .grow φ => .grow (fml φ)

end Transport

end Solidity.Site.Playground.GoalProof
