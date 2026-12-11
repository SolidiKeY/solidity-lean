import Solidity.Tools.DirectRuntime

/-!
# SMT queries for the direct checker's pending leaves

Optional tooling, outside the core and the browser build: nothing here
proves anything. The direct checker's `⊢` walk (`Tools/DirectRuntime.lean`)
is replayed with the same closer; each leaf it leaves open goes through the
closer's own reduction (`prepareLeaf`, `Fml.toLS`, `LFml.nfE`, `LFml.elimF`)
and is printed as SMT-LIB (`query`). Operators without an exact encoding
become uninterpreted functions with an uninterpreted definedness predicate.

A `sat` answer is only a hint: `Tools/SmtRefute/Replay.lean` reads the
model back and replays it on the interpreter (`Fml.eval3Peel`), and only a
failing replay is reported as a refutation. An `unsat` answer is never used.
Adapted from the `exp/velvet-smt` experiment (`Experiments/LeafSmt.lean`).
-/

open Lean Solidity.Frontend Solidity.Frontend.ExecutableAst.Shared

namespace Solidity.Tools.SmtRefute
open Solidity.Decide

/-! ## The direct checker's walk (private in `Tools/DirectRuntime.lean`) -/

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

/-- The direct checker's leaf preparation (`DirectRuntime.prepareLeaf`). -/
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

/-- The direct checker's leaf closer (`DirectRuntime.arithmeticLeaf`). -/
private def arithmeticLeaf {C : Contract} {Γ : Ctx} (H : Hyps C [] Γ) (φ : Fml C Γ) :
    Option (List (Seq.SLeaf C)) :=
  match SpecProposal.leaf H φ with
  | some [] => some []
  | result => if (H.wrap φ).modalFree && Tools.directArithmetic (prepareLeaf 512 (H.wrap φ)).formula
      then some [] else result

/-- The leaves the direct checker's walk leaves open on `φ`, with the same
rule set, closer and budgets as `DirectRuntime`; `none` where the walk fails. -/
def pendingLeaves {C : Contract} (φ : Fml C []) : Option (List (Seq.SLeaf C)) :=
  (Seq.run .all arithmeticLeaf Seq.refuteLanded 1024 .nil φ 1024).map (·.1)

/-- A leaf as one closed formula, prepared as the closer prepares it. -/
def leafFormula {C : Contract} (l : Seq.SLeaf C) : Fml C [] :=
  (prepareLeaf 512 (l.2.1.wrap l.2.2)).formula

/-! ## SMT-LIB printing -/

structure S where
  decls : Array String := #[]
  names : List String := []
  facts : Array String := #[]
  bound : List String := []
  abstracted : List String := []
  /-- Root state variables of value type observed: name, type, SMT term. -/
  roots : List (String × PrimTy × String) := []
  /-- Transaction values read: key, SMT constant. -/
  envs : List (EnvKey × String) := []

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

/-- The state variable a path term names, when it is one. -/
def rootName? {s : Srt} : LTm C s → Option String
  | .app0 (.root r _) => some r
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
      modify fun s => if s.envs.any (·.2 == x) then s else { s with envs := (k, x) :: s.envs }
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
    if let some r := rootName? q then
      modify fun s => if s.roots.any (·.1 == r) then s else { s with roots := (r, p, v) :: s.roots }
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

/-- The leading quantifiers of a leaf's reduction, opened: `¬ ∀ x, φ` is
`∃ x, ¬ φ`, so each becomes a free constant the model names. Also under the
conclusion of an implication (`¬ (a → ∀ x, b)` is `a ∧ ∃ x, ¬ b`). -/
partial def openSpine : LFml C → M (List String × String)
  | .all k p φ => do
    let x := varName p k
    declare x s!"(declare-const {x} {primSort p})"
    fact (range x p)
    let (hs, g) ← openSpine φ
    return (hs, g)
  | .imp a b => do
    let ha ← fml a
    let (hs, g) ← openSpine b
    return (ha :: hs, g)
  | φ => do return ([], ← fml φ)

/-- A query and what replay needs from its model. -/
structure Query where
  /-- The SMT-LIB commands, ending at the negated goal (no `check-sat`). -/
  text : String
  /-- The operators read as uninterpreted functions. -/
  abstracted : List String
  /-- Root state variables of value type observed: name, type, SMT term. -/
  roots : List (String × PrimTy × String)
  /-- Transaction values read: key, SMT constant. -/
  envs : List (EnvKey × String)
  /-- The free constants of the opened quantifiers, by position and type. -/
  consts : List (Nat × PrimTy × String)

/-- The opened quantifier positions of a reduction, outermost first. -/
partial def spineVars : LFml C → List (Nat × PrimTy)
  | .all k p φ => (k, p) :: spineVars φ
  | .imp _ b => spineVars b
  | _ => []

/-- The query of a reduction: `sat` means the reduction has a countermodel,
which may or may not be one of the leaf (abstraction is sound only for
`unsat`). -/
def query (l : LFml C) : Query :=
  let ((hs, g), s) := (openSpine l).run {}
  let goal := s!"(assert (not (=> {conj hs} {g})))"
  { text := "\n".intercalate s.decls.toList ++ "\n" ++
      "\n".intercalate (s.facts.toList.map (s!"(assert {·})")) ++ "\n" ++ goal ++ "\n"
    abstracted := s.abstracted, roots := s.roots, envs := s.envs
    consts := (spineVars l).map fun (k, p) => (k, p, varName p k) }

/-! ## Leaves -/

/-- What a pending leaf is to the refuter. -/
inductive LeafKind (C : Contract) where
  /-- Still a modality: no first-order reduction. -/
  | modal
  /-- The reduction does not apply. -/
  | noReduction
  /-- A query, and the formula it reduces. -/
  | smt (q : Query) (leaf : Fml C [])

/-- A pending leaf, read for the solver. -/
def leafKind (l : Seq.SLeaf C) : LeafKind C :=
  let w := l.2.1.wrap l.2.2
  if !w.modalFree then .modal else
  let f := leafFormula l
  match f.toLS true SymS.init with
  | none => .noReduction
  | some r => .smt (query (r.nfE.elimF {})) f

end Solidity.Tools.SmtRefute
