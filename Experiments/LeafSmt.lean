import Solidity.Tools.DirectRuntime
/-! Experiment: the direct checker's ⊢ walk, with each leaf its native closer
leaves open sent to z3. A leaf goes through the closer's own reduction
(`prepareLeaf`, `Fml.toLS`, `LFml.nfE`, `LFml.elimF`, each sound in the
direction used: a valid result makes the leaf valid) and is printed as
SMT-LIB. Operators without an exact encoding become uninterpreted functions
with an uninterpreted definedness predicate: sound, possibly incomplete. -/
open Lean Solidity.Frontend Solidity.Frontend.ExecutableAst.Shared

namespace Solidity.Experiments.LeafSmt
open Solidity.Decide

/-! ## The direct checker's walk (copied: private there) -/

private def buildObligation (C : Contract) (name : String) (specified box : Bool) :
    Except String (Fml C []) :=
  Solidity.Frontend.ExecutableAst.Shared.obligation lowerBodyLoops
    (fun C Γ => Problem.callPre C Γ false [] false [] true)
    C name specified box

private structure Stronger {C : Contract} {Γ : Ctx} (φ : Fml C Γ) where
  formula : Fml C Γ
  sound : ∀ σ, holds σ formula → holds σ φ

private def primitivePositions {Γ : Ctx} : (xs : List ((t : LTy) × Idx Γ t)) →
    Option ((ps : AnonLocalCapture.Positions Γ) ×' AnonLocalCapture.keys ps = xs)
  | [] => some ⟨[], rfl⟩
  | ⟨.val p, j⟩ :: xs => do
    let ⟨ps, h⟩ ← primitivePositions xs
    return ⟨⟨p, j⟩ :: ps, congrArg (@List.cons ((t : LTy) × Idx Γ t) ⟨.val p, j⟩) h⟩
  | _ => none

private def prepareLeaf {C : Contract} : Nat → {Γ : Ctx} → (φ : Fml C Γ) → Stronger φ
  | 0, _, φ => ⟨φ, fun _ h => h⟩
  | n+1, _, .imp a b =>
    let r := prepareLeaf n b
    let skipPremise := match a with | .wellFormed _ => true | _ => false
    if skipPremise then ⟨r.formula, fun σ h _ => r.sound σ h⟩
    else ⟨.imp a r.formula, fun σ h ha => r.sound σ (h ha)⟩
  | n+1, _, .and a b =>
    let ra := prepareLeaf n a
    let rb := prepareLeaf n b
    ⟨.and ra.formula rb.formula, fun σ h => ⟨ra.sound σ h.1, rb.sound σ h.2⟩⟩
  | n+1, _, .upd m U b =>
    let r := prepareLeaf n b
    ⟨.upd m U r.formula, fun _ h => Upd.afterT_imp h (fun τ hτ => r.sound τ hτ)⟩
  | n+1, _, .all x p b =>
    let r := prepareLeaf n b
    ⟨.all x p r.formula, fun σ h v => r.sound (σ.push v) (h v)⟩
  | n+1, _, .bind _ x (.val p) b =>
    let r := prepareLeaf n b
    ⟨.all x p r.formula, fun σ h v => r.sound (σ.push v) (h v)⟩
  | n+1, _, .bind m x t b =>
    let r := prepareLeaf n b
    ⟨.bind m x t r.formula, fun σ h => Modality.forallB_imp (fun v hv => r.sound (σ.push v) hv) h⟩
  | n+1, _, .anon xs b =>
    match primitivePositions xs with
    | none => ⟨.anon xs b, fun _ h => h⟩
    | some ⟨ps, he⟩ =>
      let r := prepareLeaf n b
      let names := Var.fresh "directAnon"
      let k := max r.formula.maxIdx C.rootMaxIdx + 1
      let plan := prepareLeaf n (AnonLocalCapture.plan .box names k ps r.formula)
      ⟨plan.formula, fun σ h =>
        Eq.mp (congrArg (fun keys => holds σ (.anon keys b)) he)
          (fun values => r.sound (σ.anon (AnonLocalCapture.keys ps) values)
            (AnonLocalCapture.sound .box names k ps r.formula σ (plan.sound σ h) values))⟩
  | _+1, _, φ => ⟨φ, fun _ h => h⟩

private def arithmeticLeaf {C : Contract} {Γ : Ctx} (H : Hyps C [] Γ) (φ : Fml C Γ) :
    Option (List (Seq.SLeaf C)) :=
  match SpecProposal.leaf H φ with
  | some [] => some []
  | result => if (H.wrap φ).modalFree && Tools.directArithmetic (prepareLeaf 512 (H.wrap φ)).formula
      then some [] else result

/-! ## SMT-LIB printing -/

structure S where
  decls : Array String := #[]
  names : List String := []
  facts : Array String := #[]
  bound : List String := []
  abstracted : List String := []

abbrev M := StateM S
instance {α} [Inhabited α] : Inhabited (M α) := ⟨pure default⟩

def uB : String := toString (2 ^ 256 : Nat)
def iB : String := toString (2 ^ 255 : Nat)

def intLit (n : Int) : String := if n < 0 then s!"(- {n.natAbs})" else toString n

def sanitize (s : String) : String :=
  s.foldl (fun acc c => if c.isAlphanum then acc.push c else acc ++ s!"_{c.toNat}_") ""

def conj (xs : List String) : String :=
  match xs.filter (· != "true") with
  | [] => "true"
  | [x] => x
  | xs => if xs.contains "false" then "false" else "(and " ++ " ".intercalate xs ++ ")"

def declare (n cmd : String) : M Unit := modify fun s =>
  if s.names.contains n then s else { s with names := n :: s.names, decls := s.decls.push cmd }

def fact (f : String) : M Unit := modify fun s => { s with facts := s.facts.push f }

def range (v : String) : PrimTy → String
  | .uint => s!"(and (<= 0 {v}) (< {v} {uB}))"
  | .int => s!"(and (<= (- {iB}) {v}) (< {v} {iB}))"
  | .bool => "true"

def primSort : PrimTy → String | .bool => "Bool" | _ => "Int"

def srtStr : Srt → String
  | .val p => "v" ++ p.toStr
  | .path T => s!"p({T})"
  | .st => "st"
  | .sv T => s!"sv({T})"
  | .ident R => s!"id({Ty.ref R})"
  | .addr T => s!"ad({T})"
  | .mem => "mem"
  | .mv T => s!"mv({T})"
  | .sts s => s!"sts({s})"
  | .spath s T => s!"sp({s},{T})"
  | .kint => "kint"

def pathDecl : String :=
  "(declare-datatypes ((Path 0)) (((proot (prid String)) (pidx (pib Path) (pik Int)) (pfld (pfb Path) (pff String)))))"

def sortOf (s : Srt) : M String := do
  match s with
  | .val .bool => return "Bool"
  | .val _ | .kint => return "Int"
  | .path _ => declare "Path" pathDecl; return "Path"
  | s =>
    let n := "U_" ++ sanitize (srtStr s)
    declare n s!"(declare-sort {n} 0)"
    return n

/-- A value of the sort, for a term that halts. -/
def junk (s : Srt) : M String := do
  let so ← sortOf s
  match so with
  | "Bool" => return "false"
  | "Int" => return "0"
  | "Path" => return "(proot \"\")"
  | so => declare s!"junk_{so}" s!"(declare-const junk_{so} {so})"; return s!"junk_{so}"

def rangeOf (v : String) : Srt → String
  | .val p => range v p
  | _ => "true"

/-- An operator read as an uninterpreted function and definedness predicate. -/
def abstractApp (name : String) (args : List (Srt × String × String)) (res : Srt) :
    M (String × String) := do
  let n := sanitize (name ++ ":" ++ ",".intercalate (args.map (srtStr ·.1)) ++ "->" ++ srtStr res)
  let sorts ← args.mapM (sortOf ·.1)
  let rs ← sortOf res
  declare ("f_" ++ n) s!"(declare-fun f_{n} ({" ".intercalate sorts}) {rs})"
  declare ("d_" ++ n) s!"(declare-fun d_{n} ({" ".intercalate sorts}) Bool)"
  modify fun s => if s.abstracted.contains name then s else { s with abstracted := name :: s.abstracted }
  let vs := args.map (·.2.2)
  let app (g : String) := if vs.isEmpty then g else s!"({g} {" ".intercalate vs})"
  let v := app ("f_" ++ n)
  let r := rangeOf v res
  if r != "true" then fact r
  return (conj (args.map (·.2.1) ++ [app ("d_" ++ n)]), v)

def varName (p : PrimTy) (k : Nat) : String := s!"x_{p.toStr}_{k}"

def keyOf (k : PrimTy) (v : String) : String := match k with
  | .bool => s!"(ite {v} 1 0)"
  | _ => v

def obsFacts (has v dflt : String) (p : PrimTy) : M Unit := do
  fact (range v p)
  fact s!"(=> (not {has}) (= {v} {dflt}))"

def declObs : M Unit := do
  declare "Path" pathDecl
  declare "oh" "(declare-fun oh (Path) Bool)"
  declare "ol" "(declare-fun ol (Path) Int)"
  declare "ow_uint" "(declare-fun ow_uint (Path) Int)"
  declare "ow_int" "(declare-fun ow_int (Path) Int)"
  declare "ow_bool" "(declare-fun ow_bool (Path) Bool)"

def dflt : PrimTy → String | .bool => "false" | _ => "0"

/-- `Int.tdiv` and `Int.tmod`, from SMT's Euclidean `div`/`mod`. -/
def tdiv (x y : String) : String :=
  s!"(ite (= (< {x} 0) (< {y} 0)) (div (abs {x}) (abs {y})) (- (div (abs {x}) (abs {y}))))"
def tmod (x y : String) : String :=
  s!"(ite (< {x} 0) (- (mod (abs {x}) (abs {y}))) (mod (abs {x}) (abs {y})))"

variable {C : Contract}

def numBinop (op : BinOp) (p : PrimTy) (x y : String) : Option (String × String) :=
  -- (extra definedness, value)
  let chk (r : String) := some (range r p, r)
  match op with
  | .add => chk s!"(+ {x} {y})"
  | .sub => chk s!"(- {x} {y})"
  | .mul => chk s!"(* {x} {y})"
  | .div => (chk (tdiv x y)).map fun (d, r) => (s!"(and (not (= {y} 0)) {d})", r)
  | .mod => (chk (tmod x y)).map fun (d, r) => (s!"(and (not (= {y} 0)) {d})", r)
  | .addW => chk s!"(mod (+ {x} {y}) {uB})"
  | .subW => chk s!"(mod (- {x} {y}) {uB})"
  | .mulW => chk s!"(mod (* {x} {y}) {uB})"
  | .lt => some ("true", s!"(< {x} {y})")
  | .gt => some ("true", s!"(> {x} {y})")
  | .le => some ("true", s!"(<= {x} {y})")
  | .ge => some ("true", s!"(>= {x} {y})")
  | .eqB => some ("true", s!"(= {x} {y})")
  | .neB => some ("true", s!"(not (= {x} {y}))")
  | _ => none

partial def tm : {s : Srt} → LTm C s → M (String × String)
  | _, @LTm.var _ p k => do
    let x := varName p k
    unless (← get).bound.contains x do
      declare x s!"(declare-const {x} {primSort p})"
      fact (range x p)
    return ("true", x)
  | _, .app0 o => match o with
    | @Op0.lit _ p v => match p, v with
      | .bool, b => pure ("true", bif b then "true" else "false")
      | .uint, n => pure ("true", intLit n.1)
      | .int, n => pure ("true", intLit n.1)
    | .env k => do
      let x := "env_" ++ sanitize k.toStr
      declare x s!"(declare-const {x} Int)"
      fact (range x .uint)
      return ("true", x)
    | .root r _ => do declare "Path" pathDecl; return ("true", s!"(proot \"{r}\")")
    | .zlit n => pure ("true", intLit n)
    | @Op0.storage _ => abstractApp "storage" [] .st
    | @Op0.memory _ => abstractApp "memory" [] .mem
    | @Op0.mtSt _ => abstractApp "mtSt" [] .st
    | @Op0.member _ s f T _ => abstractApp s!"member:{s}.{f}" [] (.spath s T)
  | _, @LTm.app1 _ a s o x => do
    let (dx, vx) ← tm x
    let ab (n : String) := abstractApp n [(a, dx, vx)] s
    match o with
    | @Op1.unop _ op p _ => match op, p with
      | .not, _ => return (dx, s!"(not {vx})")
      | .neg, .int => let r := s!"(- {vx})"; return (conj [dx, range r .int], r)
      | .bnot, .uint => return (dx, s!"(- {uB} 1 {vx})")
      | .toInt, .uint => return (dx, s!"(ite (< {vx} {iB}) {vx} (- {vx} {uB}))")
      | .toUint, .int => return (dx, s!"(mod {vx} {uB})")
      | _, _ => ab s!"unop{op.sym}"
    | .toInt => return (dx, vx)
    | @Op1.delValue _ p => return (dx, dflt p)
    | @Op1.field _ st f _ _ => return (dx, s!"(pfld {vx} \"{st}.{f}\")")
    | .next => do
      declObs
      return (conj [dx, s!"(oh {vx})"], s!"(pidx {vx} (ol {vx}))")
    | .net => ab "net"
    | .sval => ab "sval"
    | .newArr _ => ab "newArr"
    | .alloc R _ => ab s!"alloc:{Ty.ref R}"
    | @Op1.mfield _ st f _ _ => ab s!"mfield:{st}.{f}"
    | .addM R _ => ab s!"addM:{Ty.ref R}"
    | .mval => ab "mval"
    | .ref => ab "ref"
    | .wt => ab "wt"
    | .select r _ => ab s!"select:{r}"
    | @Op1.selectIn _ st st' f _ => ab s!"selectIn:{st}.{f}:{st'}"
    | @Op1.fieldIn _ st st' f _ _ => ab s!"fieldIn:{st}.{st'}.{f}"
    | .fixedCopy _ => ab "fixedCopy"
    | .cleanTail => ab "cleanTail"
  | _, @LTm.app2 _ a b s o x y => do
    let (dx, vx) ← tm x
    let (dy, vy) ← tm y
    let ab (n : String) := abstractApp n [(a, dx, vx), (b, dy, vy)] s
    match o with
    | @Op2.binop _ op p _ => match p with
      | .bool => match op with
        | .and => return (conj [dx, s!"(or (not {vx}) {dy})"], s!"(and {vx} {vy})")
        | .or => return (conj [dx, s!"(or {vx} {dy})"], s!"(or {vx} {vy})")
        | .eqB => return (conj [dx, dy], s!"(= {vx} {vy})")
        | .neB => return (conj [dx, dy], s!"(not (= {vx} {vy}))")
        | _ => ab s!"binop{op.sym}"
      | p => match numBinop op p vx vy with
        | some (d, r) => return (conj [dx, dy, d], r)
        | none => do
          -- arithmetic abstracted; its range check kept exact
          let (d, r) ← abstractApp s!"binop{op.sym}" [(a, dx, vx), (b, dy, vy)] (.val .int)
          return (conj [d, range r p], r)
    | @Op2.at _ R k V it => do
      declObs
      let bound : String := match it with
        | .map => "true"
        | .arr .dyn => s!"(< {vy} (ol {vx}))"
        | @IndexTy.arr _ _ (@ArrTy.fixed _ n) => s!"(< {vy} {n})"
      return (conj [dx, dy, s!"(oh {vx})", bound], s!"(pidx {vx} {keyOf k vy})")
    | @Op2.zbin _ op _ => match op with
      | .add => return (conj [dx, dy], s!"(+ {vx} {vy})")
      | .sub => return (conj [dx, dy], s!"(- {vx} {vy})")
      | .mul => return (conj [dx, dy], s!"(* {vx} {vy})")
      | _ => ab s!"zbin{op.sym}"
    | @Op2.zcmp _ op _ => match numBinop op .int vx vy with
      | some ("true", r) => return (conj [dx, dy], r)
      | _ => ab s!"zcmp{op.sym}"
    | .find => ab "find"
    | .len => ab "len"
    | .read => ab "read"
    | .mlen => ab "mlen"
    | .nextIn => ab "nextIn"
    | .delAt => ab "delAt"
    | .pushSlot => ab "pushSlot"
    | .pop => ab "pop"
    | .shrink => ab "shrink"
    | .extend => ab "extend"
    | .sfind => ab "sfind"
    | .copyMem => ab "copyMem"
    | .iread => ab "iread"
    | .copy _ => ab "copy"
    | .mat _ => ab "mat"
    | .copySt _ => ab "copySt"
    | .findIn => ab "findIn"
    | .delAtIn => ab "delAtIn"
    | .sfindIn => ab "sfindIn"
    | .hash k => ab s!"hash:{k.toStr}"
    | .anon L => ab s!"anon:{L}"
  | _, @LTm.app3 _ a b c s o x y z => do
    let (dx, vx) ← tm x
    let (dy, vy) ← tm y
    let (dz, vz) ← tm z
    let ab (n : String) := abstractApp n [(a, dx, vx), (b, dy, vy), (c, dz, vz)] s
    match o with
    | .ite => return (conj [dx, s!"(ite {vx} {dy} {dz})"], s!"(ite {vx} {vy} {vz})")
    | .modular op =>
      let w := match op with | .addmod => s!"(+ {vx} {vy})" | .mulmod => s!"(* {vx} {vy})"
      return (conj [dx, dy, dz, s!"(not (= {vz} 0))"], s!"(mod {w} {vz})")
    | .save => ab "save"
    | .push => ab "push"
    | .atIn _ => ab "atIn"
    | .write => ab "write"
    | .saveIn => ab "saveIn"
  | _, @LTm.index _ _ k _ _ q i => do
    let (dq, vq) ← tm q
    let (di, vi) ← tm i
    return (conj [dq, di], s!"(pidx {vq} {keyOf k vi})")
  | _, @LTm.obsW _ p q => do
    declObs
    let (dq, vq) ← tm q
    let v := s!"(ow_{p.toStr} {vq})"
    obsFacts s!"(oh {vq})" v (dflt p) p
    return (dq, v)
  | _, .obsL q => do
    declObs
    let (dq, vq) ← tm q
    let v := s!"(ol {vq})"
    obsFacts s!"(oh {vq})" v "0" .uint
    return (dq, v)
  | _, .obsH q => do
    declObs
    let (dq, vq) ← tm q
    return (dq, s!"(oh {vq})")
  | _, .seq d a => do
    let (dd, _) ← tm d
    let (da, va) ← tm a
    return (conj [dd, da], va)
  | _, .orElse a b => do
    let (da, va) ← tm a
    let (db, vb) ← tm b
    return (s!"(or {da} {db})", s!"(ite {da} {va} {vb})")
  | _, .kite a b t e => do
    let (da, va) ← tm a
    let (db, vb) ← tm b
    let (dt, vt) ← tm t
    let (de, ve) ← tm e
    let c := s!"(= {va} {vb})"
    return (conj [da, db, s!"(ite {c} {dt} {de})"], s!"(ite {c} {vt} {ve})")
  | s, .err => do return ("false", ← junk s)

partial def fml : LFml C → M String
  | .tt => pure "true"
  | .eq a b => do
    let (da, va) ← tm a
    let (db, vb) ← tm b
    return conj [da, db, s!"(= {va} {vb})"]
  | .not φ => do return s!"(not {← fml φ})"
  | .and φ ψ => do return s!"(and {← fml φ} {← fml ψ})"
  | .imp φ ψ => do return s!"(=> {← fml φ} {← fml ψ})"
  | .all k p φ => do
    let x := varName p k
    let s0 ← get
    set { s0 with bound := x :: s0.bound }
    let b ← fml φ
    let s1 ← get
    let new := (s1.facts.extract s0.facts.size s1.facts.size).toList
    set { s1 with facts := s1.facts.extract 0 s0.facts.size, bound := s0.bound }
    return s!"(forall (({x} {primSort p})) (=> {conj (range x p :: new)} {b}))"

/-- The query: unsat means the leaf's reduction, hence the leaf, is valid. -/
def query (l : LFml C) : String × List String :=
  let (g, s) := (fml l).run {}
  ("\n".intercalate s.decls.toList ++ "\n" ++
    "\n".intercalate (s.facts.toList.map (s!"(assert {·})")) ++ s!"\n(assert (not {g}))\n",
    s.abstracted)

/-! ## Leaves -/

inductive LeafKind where
  | modal | noReduction | smt (q : String) (abstracted : List String)

def leafKind {Γ : Ctx} (H : Hyps C [] Γ) (φ : Fml C Γ) : LeafKind :=
  let w := H.wrap φ
  if !w.modalFree then .modal else
  match (prepareLeaf 512 w).formula.toLS true SymS.init with
  | none => .noReduction
  | some l => let (q, ab) := query (l.nfE.elimF {}); .smt q ab

structure Outcome where
  status : String           -- native | leaves | callback | walkFailed | error
  leaves : List LeafKind := []

def analyse (request : Json) (unroll : Bool) : Except String Outcome := do
  let source ← request.getObjVal? "contract"
  let name ← request.getObjValAs? String "function"
  let base ← contract executableReader source
  let nodes ← source.getObjValAs? (Array Json) "nodes"
  let some n := nodes.find? fun n => (n.getObjValAs? String "name").toOption == some name
    | throw "no function"
  let clauses ← keyClauses (docText n)
  let specified := clauses.any (fun c => c.kind == "requires" || c.kind == "ensures")
  let box := clauses.any (·.kind == "box")
  let (_, d) ← function executableReader n source.compress
  let d := if unroll then { d with body := Tools.DirectRuntime.unrollLoops d.body } else d
  let C := { base with funs := [(name, d)] }
  let φ ← buildObligation C name specified box
  if Fml.callsBack false φ then return { status := "callback" }
  match (Seq.run .all arithmeticLeaf Seq.refuteLanded 1024 .nil φ 1024).map (·.1) with
  | none => return { status := "walkFailed" }
  | some [] => return { status := "native" }
  | some ls => return { status := "leaves", leaves := ls.map fun ⟨_, H, ψ⟩ => leafKind H ψ }

end Solidity.Experiments.LeafSmt

open Solidity.Experiments.LeafSmt

abbrev Z3 := IO.Process.Child ⟨.piped, .piped, .null⟩

partial def answer (z : Z3) (errs : String) : IO String := do
  let raw ← z.stdout.getLine
  if raw == "" then return "z3 exited"
  let l := raw.trim
  if l == "sat" || l == "unsat" || l == "unknown" then
    return if errs.isEmpty then l else s!"error {errs.take 200}"
  answer z (errs ++ l)

def solve (z : Z3) (q : String) : IO String := do
  z.stdin.putStr ("(push 1)\n" ++ q ++ "(check-sat)\n(pop 1)\n")
  z.stdin.flush
  answer z ""

@[noinline] def runAnalyse (j : Json) (unroll : Bool) : IO (Except String Outcome) :=
  pure (analyse j unroll)

def ms (a b : Nat) : Float := (b - a).toFloat / 1e6

def main (args : List String) : IO Unit := do
  let some j := (Json.parse (← IO.FS.readFile args[0]!)).toOption | throw (IO.userError "bad inputs")
  let only : Option String := (args[1]?).filter (· != "")
  let dumpDir : Option String := args[2]?
  let trials := (j.getObjValAs? (Array Json) "trials").toOption.getD #[]
  let cfg : IO.Process.SpawnArgs := { cmd := "z3", args := #["-in", "-smt2"], stdin := .piped, stdout := .piped, stderr := .null }
  let z ← IO.Process.spawn cfg
  z.stdin.putStr "(set-option :timeout 10000)\n"
  IO.println "name,variant,walk,walkMs,leaves,modal,noRed,unsat,sat,unknown,error,smtMs,verdict,abstracted"
  for t in trials do
    let name := (t.getObjValAs? String "name").toOption.getD ""
    if only.isSome && only != some name then continue
    let req := (t.getObjVal? "request").toOption.getD .null
    for unroll in [false, true] do
      let a ← IO.monoNanosNow
      let r ← runAnalyse (if a == 0 then .null else req) unroll
      let b ← IO.monoNanosNow
      match r with
      | .error e => IO.println s!"{name},{if unroll then "unrolled" else "first"},error: {(e.take 60).replace "," ";"},{ms a b},0,0,0,0,0,0,0,0,error,"
      | .ok o =>
        let mut modal := 0
        let mut noRed := 0
        let mut cnt : Std.HashMap String Nat := {}
        let mut abs : List String := []
        let mut i := 0
        for l in o.leaves do
          match l with
          | .modal => modal := modal + 1
          | .noReduction => noRed := noRed + 1
          | .smt q ab =>
            if let some dd := dumpDir then
              IO.FS.writeFile (System.FilePath.mk s!"{dd}/{sanitize name}-{if unroll then "u" else "f"}-{i}.smt2") q
            let res ← solve z q
            let key := if res.startsWith "error" then "error" else res
            cnt := cnt.insert key (cnt.getD key 0 + 1)
            abs := abs ++ ab.filter (!abs.contains ·)
          i := i + 1
        let c ← IO.monoNanosNow
        let unsat := cnt.getD "unsat" 0
        let verdict :=
          if o.status == "native" then "proved-native"
          else if o.status == "leaves" && unsat == o.leaves.length then "proved-smt"
          else "open"
        IO.println s!"{name},{if unroll then "unrolled" else "first"},{o.status},{ms a b},{o.leaves.length},{modal},{noRed},{unsat},{cnt.getD "sat" 0},{cnt.getD "unknown" 0},{cnt.getD "error" 0},{ms b c},{verdict},{" ".intercalate abs}"
      (← IO.getStdout).flush
  z.kill
