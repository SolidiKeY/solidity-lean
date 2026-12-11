import Solidity.Tools.DirectRuntime
/-! Experiment: a native Velvet-style verifier (Hoare/WP verification conditions
discharged by an SMT solver) over the same frontend as the direct dynamic-logic
checker, timed against it in one process. Not part of the trusted core. -/
open Lean Solidity Solidity.Frontend Solidity.Frontend.ExecutableAst.Shared

namespace VelvetSmt

def W : String := toString (2 ^ 256 : Nat)

structure S where
  vars : List (String × Ty × String) := []
  decls : Array String := #[]
  sorts : List String := []
  n : Nat := 0
  pc : Array String := #[]
  goals : Array String := #[]

abbrev M := StateT S (Except String)
instance {α} : Inhabited (M α) := ⟨fun _ => .error "partial"⟩

def conj (a : Array String) : String :=
  if a.isEmpty then "true" else if a.size == 1 then a[0]! else "(and " ++ " ".intercalate a.toList ++ ")"

def primSort : PrimTy → String
  | .bool => "Bool" | _ => "Int"

partial def mangle : Ty → String
  | .prim .bool => "B"
  | .prim _ => "I"
  | .ref (.mapping K V) => "M" ++ mangle (.prim K) ++ mangle V
  | .ref (.array E) => "A" ++ mangle E
  | .ref (.fixed E n) => "F" ++ toString n ++ mangle E
  | .ref (.struct s) => "S" ++ s

def wfPrim (t : String) : PrimTy → String
  | .uint => s!"(and (<= 0 {t}) (< {t} {W}))"
  | .int => s!"(and (<= (- {2 ^ 255}) {t}) (< {t} {2 ^ 255}))"
  | .bool => "true"

def wf (t : String) : Ty → String
  | .prim p => wfPrim t p
  | .ref (.array E) => wfPrim s!"(len_{"A" ++ mangle E} {t})" .uint
  | _ => "true"

partial def sortOf : Ty → M String
  | .prim p => pure (primSort p)
  | .ref (.mapping K V) => do return s!"(Array {primSort K} {← sortOf V})"
  | .ref (.array E) => do
    let es ← sortOf E
    let n := "A" ++ mangle E
    unless (← get).sorts.contains n do
      let d := s!"(declare-datatypes (({n} 0)) (((mk_{n} (len_{n} Int) (dat_{n} (Array Int {es}))))))"
      modify fun s => { s with sorts := n :: s.sorts, decls := s.decls.push d }
    return n
  | T => throw s!"unsupported type {T}"

partial def defaultOf : Ty → M String
  | .prim .bool => pure "false"
  | .prim _ => pure "0"
  | T@(.ref (.mapping _ V)) => do return s!"((as const {← sortOf T}) {← defaultOf V})"
  | .ref (.array E) => do
    let n ← sortOf (.ref (.array E))
    return s!"(mk_{n} 0 ((as const (Array Int {← sortOf E})) {← defaultOf E}))"
  | T => throw s!"unsupported default {T}"

def freshName (p : String) : M String :=
  modifyGet fun s => (s!"{p}!{s.n}", { s with n := s.n + 1 })

def declConst (p sort : String) : M String := do
  let x ← freshName p
  modify fun s => { s with decls := s.decls.push s!"(declare-const {x} {sort})" }
  return x

def isAtom (t : String) : Bool := !t.startsWith "("

def defTerm (p sort t : String) : M String := do
  if isAtom t then return t
  let x ← freshName p
  modify fun s => { s with decls := s.decls.push s!"(define-fun {x} () {sort} {t})" }
  return x

def assume (t : String) : M Unit :=
  if t == "true" then pure () else modify fun s => { s with pc := s.pc.push t }
def goal (g : String) : M Unit := modify fun s =>
  { s with goals := s.goals.push (if s.pc.isEmpty then g else s!"(=> {conj s.pc} {g})") }

def lookup (x : String) : M (String × Ty) := do
  match (← get).vars.find? (·.1 == x) with
  | some (_, T, v) => return (v, T)
  | none => throw s!"unknown name {x}"

def setVar (x v : String) : List (String × Ty × String) → List (String × Ty × String)
  | [] => []
  | (y, T, w) :: r => if y == x then (y, T, v) :: r else (y, T, w) :: setVar x v r

def bind (x : String) (T : Ty) (v : String) : M Unit :=
  modify fun s => { s with vars := (x, T, v) :: s.vars }

def inScope (act : M Unit) : M Unit := do
  let k := (← get).vars.length
  act
  modify fun s => { s with vars := s.vars.drop (s.vars.length - k) }

/-- Run `act`; its path assumptions hold only where `c` does. -/
def guarded {α} (c : String) (act : M α) : M α := do
  let k := (← get).pc.size
  let r ← act
  let s ← get
  let new := s.pc.extract k s.pc.size
  set { s with pc := s.pc.extract 0 k }
  unless new.isEmpty do assume s!"(=> {c} {conj new})"
  return r

/-- Run `act`; its path assumptions become guards of the returned formula. -/
def closed (act : M (String × Ty)) : M String := do
  let k := (← get).pc.size
  let (t, _) ← act
  let s ← get
  let new := s.pc.extract k s.pc.size
  set { s with pc := s.pc.extract 0 k }
  return if new.isEmpty then t else s!"(=> {conj new} {t})"

def readAt (t : String) (T : Ty) : M (String × Ty) := do
  assume (wf t T)
  return (t, T)

def rawTy : RawTy → M Ty
  | .named s => match PrimTy.ofName? s with
    | some p => pure (.prim p)
    | none => throw s!"unsupported local type {s}"
  | _ => throw "unsupported local reference type"

mutual
partial def eval : RawExpr → M (String × Ty)
  | .num n => pure (toString n, .prim .uint)
  | .bool b => pure (if b then "true" else "false", .prim .bool)
  | .name x => lookup x
  | .field e "length" => do
    let (t, T) ← eval e
    match T with
    | .ref (.array E) => return (s!"(len_{"A" ++ mangle E} {t})", .prim .uint)
    | _ => throw "length of a non-array"
  | .index e k => do
    let (t, T) ← eval e
    let (kt, _) ← eval k
    match T with
    | .ref (.mapping _ V) => readAt s!"(select {t} {kt})" V
    | .ref (.array E) => do
      let n := "A" ++ mangle E
      assume s!"(< {kt} (len_{n} {t}))"
      readAt s!"(select (dat_{n} {t}) {kt})" E
    | _ => throw "index of a non-container"
  | .binop op a b => binop op a b
  | .unop .not a => do let (t, _) ← eval a; return (s!"(not {t})", .prim .bool)
  | .ternary c a b => do
    let (ct, _) ← eval c
    let (x, T) ← guarded ct (eval a)
    let (y, _) ← guarded s!"(not {ct})" (eval b)
    return (s!"(ite {ct} {x} {y})", T)
  | e => throw s!"unsupported expression {(repr e).pretty.take 80}"

partial def binop (op : BinOp) (a b : RawExpr) : M (String × Ty) := do
  let bool : Ty := .prim .bool
  match op with
  | .and => do
    let (x, _) ← eval a
    let (y, _) ← guarded x (eval b)
    return (s!"(and {x} {y})", bool)
  | .or => do
    let (x, _) ← eval a
    let (y, _) ← guarded s!"(not {x})" (eval b)
    return (s!"(or {x} {y})", bool)
  | _ => do
    let (x, T) ← eval a
    let (y, _) ← eval b
    let arith : M Unit := match T with
      | .prim .uint => pure ()
      | _ => throw s!"unsupported arithmetic at {T}"
    match op with
    | .add => arith; let r := s!"(+ {x} {y})"; assume s!"(< {r} {W})"; return (r, T)
    | .sub => arith; assume s!"(<= {y} {x})"; return (s!"(- {x} {y})", T)
    | .mul => arith; let r := s!"(* {x} {y})"; assume s!"(< {r} {W})"; return (r, T)
    | .div => arith; assume s!"(not (= {y} 0))"; return (s!"(div {x} {y})", T)
    | .mod => arith; assume s!"(not (= {y} 0))"; return (s!"(mod {x} {y})", T)
    | .lt => return (s!"(< {x} {y})", bool)
    | .gt => return (s!"(> {x} {y})", bool)
    | .le => return (s!"(<= {x} {y})", bool)
    | .ge => return (s!"(>= {x} {y})", bool)
    | .eqB => return (s!"(= {x} {y})", bool)
    | .neB => return (s!"(not (= {x} {y}))", bool)
    | _ => throw s!"unsupported operator {op.sym}"
end

partial def write : RawExpr → String → M Unit
  | .name x, v => do
    let (_, T) ← lookup x
    let v' ← defTerm x (← sortOf T) v
    modify fun s => { s with vars := setVar x v' s.vars }
  | .index b k, v => do
    let (bt, T) ← eval b
    let (kt, _) ← eval k
    match T with
    | .ref (.mapping _ _) => write b s!"(store {bt} {kt} {v})"
    | .ref (.array E) => do
      let n := "A" ++ mangle E
      assume s!"(< {kt} (len_{n} {bt}))"
      write b s!"(mk_{n} (len_{n} {bt}) (store (dat_{n} {bt}) {kt} {v}))"
    | _ => throw "write into a non-container"
  | _, _ => throw "unsupported assignment target"

partial def root : RawExpr → Option String
  | .name x => some x
  | .index b _ | .field b _ => root b
  | _ => none

partial def modified : List RawStmt → List String
  | [] => []
  | s :: ss =>
    let here := match s with
      | .assign l _ | .opAssign _ l _ | .incDec _ l | .delete l => (root l).toList
      | .call (.field a _) _ => (root a).toList
      | .ite _ t e => modified t ++ modified e
      | .block b => modified b
      | .whileLoop _ _ b | .loop _ _ b => modified b
      | .forLoop _ i _ u b => modified i ++ modified u ++ modified b
      | _ => []
    here ++ modified ss

partial def clause : RawInv → M String
  | .expr e => closed (eval e)
  | .imp a c => do
    let x ← closed (eval a)
    let y ← closed (eval c)
    return s!"(=> {x} {y})"
  | .all p x body => do
    let bv ← freshName x
    let k := (← get).vars.length
    bind x (.prim p) bv
    let b ← clause body
    modify fun s => { s with vars := s.vars.drop (s.vars.length - k) }
    return s!"(forall (({bv} {primSort p})) (=> {wfPrim bv p} {b}))"

mutual
partial def exec : RawStmt → M Unit
  | .decl T x init => do
    let Ty ← rawTy T
    let t ← match init with
      | some e => do let (t, _) ← eval e; pure t
      | none => defaultOf Ty
    bind x Ty (← defTerm x (← sortOf Ty) t)
  | .assign l r => do let (t, _) ← eval r; write l t
  | .opAssign op l r => do let (t, _) ← eval (.binop op l r); write l t
  | .incDec op l => do
    let (t, _) ← eval (.binop (if op.isIncrement then .add else .sub) l (.num 1))
    write l t
  | .delete e => do let (_, T) ← eval e; write e (← defaultOf T)
  | .call (.field a "push") args => do
    let (t, T) ← eval a
    let .ref (.array E) := T | throw "push on a non-array"
    let n := "A" ++ mangle E
    let x ← match args with
      | [] => defaultOf E
      | [e] => do let (x, _) ← eval e; pure x
      | _ => throw "push arity"
    let len := s!"(len_{n} {t})"
    assume s!"(< (+ {len} 1) {W})"
    write a s!"(mk_{n} (+ {len} 1) (store (dat_{n} {t}) {len} {x}))"
  | .call (.field a "pop") [] => do
    let (t, T) ← eval a
    let .ref (.array E) := T | throw "pop on a non-array"
    let n := "A" ++ mangle E
    let len := s!"(len_{n} {t})"
    assume s!"(> {len} 0)"
    write a s!"(mk_{n} (- {len} 1) (store (dat_{n} {t}) (- {len} 1) {← defaultOf E}))"
  | .ite c thn els => do
    let (ct, _) ← eval c
    let s0 ← get
    assume ct
    inScope (thn.forM exec)
    let s1 ← get
    set { s1 with vars := s0.vars, pc := s0.pc.push s!"(not {ct})" }
    inScope (els.forM exec)
    let s2 ← get
    let pcT := s1.pc.extract s0.pc.size s1.pc.size
    let pcE := s2.pc.extract s0.pc.size s2.pc.size
    let merged ← (s1.vars.zip s2.vars).mapM fun ((x, T, v1), (_, _, v2)) => do
      if v1 == v2 then pure (x, T, v1)
      else pure (x, T, ← defTerm x (← sortOf T) s!"(ite {ct} {v1} {v2})")
    modify fun s => { s with vars := merged, pc := s0.pc.push s!"(or {conj pcT} {conj pcE})" }
  | .require c => do let (t, _) ← eval c; assume t
  | .assert c => do let (t, _) ← eval c; goal t; assume t
  | .revert => assume "false"
  | .block b => inScope (b.forM exec)
  | .whileLoop spec c body => loop spec (some c) body []
  | .loop spec c body => loop spec (some c) body []
  | .forLoop spec init c upd body => inScope do init.forM exec; loop spec c body upd
  | s => throw s!"unsupported statement {(repr s).pretty.take 80}"

partial def loop (spec : RawLoopSpec) (c : Option RawExpr) (body upd : List RawStmt) : M Unit := do
  let invs := spec.inv.map RawInv.expr ++ spec.qinv
  if invs.isEmpty then throw "loop without invariant"
  for i in invs do goal (← clause i)
  let names := (modified (body ++ upd)).eraseDups
  for x in names do
    if let some (_, T, _) := (← get).vars.find? (·.1 == x) then
      let h ← declConst x (← sortOf T)
      modify fun s => { s with vars := setVar x h s.vars }
      assume (wf h T)
  for i in invs do assume (← clause i)
  let ct ← match c with
    | some c => do let (t, _) ← eval c; pure t
    | none => pure "true"
  let s0 ← get
  assume ct
  inScope ((body ++ upd).forM exec)
  for i in invs do goal (← clause i)
  let s1 ← get
  set { s1 with vars := s0.vars, pc := s0.pc.push s!"(not {ct})" }
end

def setup (C : Contract) (d : FunDecl) : M Unit := do
  unless d.mods.isEmpty do throw "modifiers"
  unless d.spec.requires.isEmpty && d.spec.ensures.isEmpty do throw "requires/ensures"
  for (x, T) in C.vars ++ d.params do
    let h ← declConst x (← sortOf T)
    bind x T h
    assume (wf h T)
  for (x, T) in d.rets do bind x T (← defaultOf T)

/-- The verification query of one function, and its number of goals. -/
def vc (C : Contract) (d : FunDecl) : Except String (String × Nat) := do
  let ((), s) ← (do setup C d; d.body.forM exec : M Unit).run {}
  return ("\n".intercalate s.decls.toList ++ s!"\n(assert (not {conj s.goals}))\n", s.goals.size)

/-- Frontend (same as the direct checker) then VC generation. -/
def generate (request : String) : Except String (String × Nat) := do
  let req ← Json.parse request
  let src ← req.getObjVal? "contract"
  let name ← req.getObjValAs? String "function"
  let C ← contract executableReader src
  let nodes ← src.getObjValAs? (Array Json) "nodes"
  let some n := nodes.find? fun n => (n.getObjValAs? String "name").toOption == some name
    | throw "no function"
  let (_, d) ← function executableReader n src.compress
  vc C d

abbrev Z3 := IO.Process.Child ⟨.piped, .piped, .null⟩

partial def answer (z : Z3) (errs : String) : IO String := do
  let raw ← z.stdout.getLine
  if raw == "" then return "z3 exited"
  let l := raw.trim
  if l == "sat" || l == "unsat" || l == "unknown" then
    return if errs.isEmpty then l else s!"error {errs.take 300}"
  answer z (errs ++ l)

def solve (z : Z3) (query : String) : IO String := do
  z.stdin.putStr ("(push 1)\n" ++ query ++ "(check-sat)\n(pop 1)\n")
  z.stdin.flush
  answer z ""

@[noinline] def runDL (s : String) : IO String := pure (Solidity.Tools.DirectRuntime.checkString s)
@[noinline] def runGen (s : String) : IO (Except String (String × Nat)) := pure (generate s)

def ms (a b : Nat) : Float := (b - a).toFloat / 1e6

def dlStatus (out : String) : String :=
  match Json.parse out with
  | .ok j => match j.getObjValAs? (Array Json) "results" with
    | .ok rs => ((rs[0]?.bind fun r => (r.getObjValAs? String "status").toOption)).getD "?"
    | .error _ => "gap"
  | .error _ => "?"

end VelvetSmt

open VelvetSmt in
def main (args : List String) : IO Unit := do
  let rounds := (args[1]?.bind String.toNat?).getD 3
  let dumpDir : Option String := (args[2]?).filter (· != "-")
  let mode := (args[3]?).getD "both"
  let only : Option String := args[4]?
  let some j := (Json.parse (← IO.FS.readFile args[0]!)).toOption | throw (IO.userError "bad inputs")
  let trials := (j.getObjValAs? (Array Json) "trials").toOption.getD #[]
  let cfg : IO.Process.SpawnArgs := { cmd := "z3", args := #["-in", "-smt2"], stdin := .piped, stdout := .piped, stderr := .null }
  let z ← IO.Process.spawn cfg
  z.stdin.putStr "(set-option :timeout 20000)\n"
  if let some dump := dumpDir then IO.FS.createDirAll (System.FilePath.mk dump)
  IO.println "round,name,dlMs,dlStatus,genMs,smtMs,velvetStatus,goals"
  for round in [0:rounds] do
    for t in trials do
      let name := (t.getObjValAs? String "name").toOption.getD ""
      if only.isSome && only != some name then continue
      let req := ((t.getObjVal? "request").toOption.getD .null).compress
      let a ← IO.monoNanosNow
      let out ← if mode == "velvet" then pure "" else runDL (if a == 0 then "" else req)
      let st := dlStatus out
      let b ← IO.monoNanosNow
      let g ← if mode == "dl" then pure (.error "skipped") else runGen (if b == 0 then "" else req)
      let (vs, goals, gen, smt) ← match g with
        | .error e => do
          let c ← IO.monoNanosNow
          pure (s!"unsupported: {e.take 60}".replace "," ";", 0, ms b c, 0.0)
        | .ok (q, k) => do
          let c ← IO.monoNanosNow
          if let some dump := dumpDir then if round == 0 then IO.FS.writeFile (System.FilePath.mk s!"{dump}/{name}.smt2") q
          if k == 0 then pure ("proved (no goals)", 0, ms b c, 0.0) else
          let r ← solve z q
          let e ← IO.monoNanosNow
          pure ((if r == "unsat" then "proved" else r).replace "," ";", k, ms b c, ms c e)
      IO.println s!"{round},{name},{ms a b},{st},{gen},{smt},{vs},{goals}"
      (← IO.getStdout).flush
  z.kill
