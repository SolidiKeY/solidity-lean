import Solidity.Semantics.RunFuel
import Solidity.Syntax.Elab.Surface.Plain
import Solidity.Tools.Show

/-!
# The surface elaborator against production's, body by body

`compareBody` elaborates a function's body twice, in the frame of its
parameters and returns: as production does (`lowerLoops`, `lowerReturns`, then
`elabStmtsP`) and through `elabXStmts` and `XProg.lowerLoops`.  It compares the
two programs' text, then their runs from a few states, each loop entered at
most `fuel` times.  Agreement on those runs is evidence, not a proof.

Not compared: modifiers, the renaming of a callee's locals, a self-call's
frame; and loop annotations, which runs ignore.  Those do differ: production
adds `flag || !flag` to an invariant for each flag and marks a loop with a
`break` flag (`LoopAnn`'s `brk`); the surface keeps the annotation as written.
-/

namespace Solidity.Examples.SurfaceElab

open Semantics (lookupBy structDef)

/-! ### The two elaborations of a body -/

/-- The frame of `d`'s body, returns before parameters, newest first; `none`
when a reference has no data location. -/
def frame (d : FunDecl) : Option ECtx := do
  let local? (n : String) (T : Ty) (loc : Option ParamLoc) : Option (Name × LocalTy) :=
    let w := shapeUnder d.widths n
    match T, loc with
    | .prim p, _ => some (n, .val p ((lookupBy n d.widths).getD 256) w)
    | .ref R, some .storage => some (n, .alias R w)
    | .ref R, some _ => some (n, .mem R w)
    | .ref _, none => none
  let ps ← d.params.mapM fun (n, T) => local? n T (lookupBy n d.paramLocs)
  let rs ← d.rets.mapM fun (n, T) => local? n T
    (if d.retStorage then some .storage else if d.retMem then some .memory else none)
  pure (rs.reverse ++ ps.reverse)

section
variable (C : Contract) (funs : List (Name × FunDecl)) (d : FunDecl) (Γ : ECtx)

/-- `x` run in the frame `Γ`, past every fresh name of the body. -/
def inFrame {α : Type} (x : ElabM α) : Except String α :=
  let k := Γ.foldl (fun k (n, _) => max k ((Var.ofName n).idx + 1)) (RawStmt.maxIdxs d.body + 1)
  x.runFrom' { funs, top := false } (Γ, k)

def freshened (ss : List RawStmt) : Except String (List RawStmt) :=
  freshenBlocks (C.vars.map (·.1)) (Γ.map (·.1)) ss

/-- The body as production elaborates it (`calleeBody` without modifiers). -/
def production : Except String (Blk C Γ.toNCtx.ctx) := do
  let rs := d.rets.map (·.1)
  inFrame funs d Γ do
    let body ← lowerLoops (some rs) d.body
    let body ← ElabM.lift (lowerReturns rs body)
    let P ← elabStmtsP C (← ElabM.lift (freshened C Γ body))
    ElabM.lift (SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx P)

/-- The body through the surface: its typed loops lowered. -/
def surface : Except String (Stmt C Γ.toNCtx.ctx Γ.toNCtx.ctx) := do
  let ss ← freshened C Γ d.body
  let X ← inFrame funs d Γ
    (elabXStmts C (some (d.rets.map (·.1))) false false Γ.toNCtx.names Γ.toNCtx.ctx ss)
  X.prog.lowerLoops

end

/-! ### Running both, observed as text -/

/-- The number `k` at type `p`; `true` when odd. -/
def seedPrim (k : Nat) : (p : PrimTy) → p.Denote
  | .bool => (k % 2 == 1 : Bool)
  | p => (p.ofInt? k).getD (PrimTy.dflt p)

mutual

/-- A storage value whose numbers count up from `k`, its arrays three long
(`d` bounds the nesting, defaults below it). -/
def seedVal (d k : Nat) (T : Ty) : SVal T :=
  match d, T with
  | _, .prim p => .prim (seedPrim k p)
  | 0, T => SVal.dflt T
  | d + 1, .ref (.struct s) => .struct (seedFields d k (structDef s))
  | d + 1, .ref (.array E) =>
    .array (.cons (seedVal d k E) (.cons (seedVal d (k + 1) E) (.cons (seedVal d 1 E) .nil)))
      .nil (by decide)
  | d + 1, .ref (.fixed E n) => .fixed (SVec.replicate (seedVal d k E) n)
  | d + 1, .ref (.mapping K V) => .map .nil (seedVal d k V)
termination_by (d, 0)

def seedFields (d k : Nat) (fs : List (Name × Ty)) : SFields fs :=
  match fs with
  | [] => .nil
  | (_, T) :: fs => .cons (seedVal d k T) (seedFields d (k + 1) fs)
termination_by (d, fs.length + 1)

end

/-- The first state variable of the type `R`, as a storage reference. -/
def rootOf (C : Contract) (R : RefTy) : Option (SRef C (.ref R)) :=
  C.vars.findSome? fun (x, _) =>
    if h : C.rootType x = some (.ref R) then some (.ofRoot x h) else none

/-- A state of the frame: numbers count from `k`, up or down along the locals,
memory locals hold fresh objects as `seedVal` fills them, a storage pointer
the first state variable of its type, unset when there is none. -/
def seedState (C : Contract) (k : Nat) (up : Bool) : (Γ : Ctx) → State C Γ
  | [] => { State.init C with storage := seedFields 3 k C.vars }
  | t :: Γ =>
    let σ := seedState C (if up then k + 1 else k - 1) up Γ
    match t with
    | .val p => σ.push (t := .val p) (seedPrim k p)
    | .mem R =>
      if h : (Ty.ref R).mapFree = true then
        let ⟨σ', v⟩ := σ.copyStToM (seedVal 3 k (.ref R)) h
        σ'.push (t := .mem R) (some v)
      else σ.push (t := .mem R) none
    | .alias R => σ.push (t := .alias R) (rootOf C R)
    | .old => σ.push (t := .old) (Storage.init C)
    | .oldNet => σ.push (t := .oldNet) []
    | .kint => σ.push (t := .kint) k

/-- The value locals and memory references of a state; an unset one, a storage
pointer or a logical local by its kind only. -/
def showEnv {C : Contract} {H : HTy} : (Γ : Ctx) → TEnv C H Γ → List String
  | [], _ => []
  | .val _ :: Γ, (v, η) => Tools.PrimTy.fmt v :: showEnv Γ η
  | .mem _ :: Γ, (r, η) => (r.elim "unset" fun r => s!"#{r.id}") :: showEnv Γ η
  | .alias _ :: Γ, (r, η) => (if r.isSome then "alias" else "unset") :: showEnv Γ η
  | _ :: Γ, (_, η) => "logical" :: showEnv Γ η

def showMVal {H : HTy} : (T : Ty) → MVal H T → String
  | .prim _, v => Tools.PrimTy.fmt v
  | .ref _, r => s!"#{r.id}"

def showFields {H : HTy} : (fs : List (Name × Ty)) → MFields H fs → List String
  | [], _ => []
  | (f, T) :: fs, (v, x) => s!"{f}: {showMVal T v}" :: showFields fs x

def showObj {H : HTy} : (R : RefTy) → MObj H R → List String
  | .struct s, o => showFields (structDef s) o
  | .array E, o => o.1.map (showMVal E)
  | .fixed E _, o => o.1.map (showMVal E)
  | .mapping .., _ => []

def showHeap {H : HTy} : (Rs : List RefTy) → Objs H Rs → List String
  | [], _ => []
  | R :: Rs, (o, os) => s!"{showObj R o}" :: showHeap Rs os

/-- What is compared of a run: its halt, or its final storage (with the slots
past each array's end), memory, locals (`showEnv`) and ledger. -/
def observe {C : Contract} {H : HTy} {Γ : Ctx} : TRes (Out C H Γ) → String
  | .error e => reprStr e
  | .ok o => s!"{Tools.fmtStorageLine C o.st.storage true} | {showHeap _ o.st.heap} | \
      {showEnv Γ o.st.env} | {Tools.fmtTx o.st}"

/-! ### Verdicts -/

/-- How many times `w` is written in `s`. -/
def occurrences (w s : String) : Nat := (s.splitOn w).length - 1

/-- A program's size, as printed: its loops, its `if`s, its `bool` locals. -/
def tally (s : String) : String :=
  s!"{occurrences "while (" s} loops, {occurrences "if (" s} ifs, {occurrences "bool " s} bools"

/-- Two elaborations read in the context `Γ` named `ns`, compared: refusals,
printed text, then runs from `seedState`, each loop at most `fuel` turns. -/
def compare {C : Contract} {Γ : Ctx} (ns : List Var) (p : Except String (Blk C Γ))
    (s : Except String (Stmt C Γ Γ)) (fuel : Nat := 40)
    (seeds : List (Nat × Bool) := [(0, true), (1, true), (2, false), (3, true), (6, false)]) :
    String := Id.run do
  match p, s with
  | .error e, .error e' => return if e == e' then s!"both refuse: {e}" else s!"both refuse: {e} / {e'}"
  | .error e, .ok _ => return s!"only production refuses: {e}"
  | .ok _, .error e => return s!"only the surface refuses: {e}"
  | .ok b, .ok s =>
    let p : Stmt C Γ Γ := .block b.2
    -- what `XProg.lowerLoops` makes of an embedded intrinsic program
    let same : Stmt C Γ Γ := .block (.cons (.declLocal .bool (.user "ret")
      (some (.simple (.bool false)))) (b.2.wk (.drop .refl)).2.2)
    if s.toStr ns == same.toStr ns then return "same program"
    let mut normal := 0
    let mut halted := 0
    let mut out := 0
    for (k, up) in seeds do
      let σ := seedState C k up Γ
      let r := p.runF fuel σ
      let q := s.runF fuel σ
      let stuck (r : TRes (Out C σ.H Γ)) : Bool := r matches .error .diverge
      if stuck r && stuck q then out := out + 1
      -- a turn more tells a loop's last test from a loop that goes on
      else if observe (if stuck r then p.runF (fuel + 1) σ else r) !=
          observe (if stuck q then s.runF (fuel + 1) σ else q) then
        return s!"RUNS DIFFER from {k}, {up}: {observe r} / {observe q}"
      else if r.isOk then normal := normal + 1
      else halted := halted + 1
    let verdict := if normal == 0 then "no run ends" else "runs agree"
    return s!"{verdict}: {normal} end, {halted} halt, {out} out of fuel; \
      production {tally (p.toStr ns)}; surface {tally (s.toStr ns)}"

/-- The two elaborations of `d`'s body, compared. -/
def compareBody (C : Contract) (funs : List (Name × FunDecl)) (d : FunDecl) : String :=
  match frame d with
  | none => "no frame"
  | some Γ => compare Γ.toNCtx.names (production C funs d Γ) (surface C funs d Γ)

/-- Whether the function's body holds a loop, or a jump other than `return`
as its last statement. -/
def interesting (d : FunDecl) : Bool :=
  let body := match d.body.getLast? with
    | some (.ret _) => d.body.dropLast
    | _ => d.body
  body.any RawStmt.needsSurface

/-- `compareBody` on each function of `C`, or on the `interesting` ones only. -/
def compareContract (C : Contract) (every : Bool := false) : List (String × String) :=
  C.funs.zipIdx.filterMap fun ((f, d), i) =>
    -- the functions `f`'s body may call, as `elabCallRetCore` scopes them
    let more := if isRecursiveC C f then
      (C.funs.drop i).filter ((recPartnersC C f).contains ·.1) else []
    if every || interesting d then some (f, compareBody C (C.funs.take i ++ more) d) else none

/-! ### The corpus -/

/-- One function per form of loop and jump. -/
def Corpus : Contract := contract!{
  uint total;
  uint[] data;
  function callee(uint n) internal returns (uint r) {
    while (r < n) { r = r + 1; }
  }
  function plain(uint x) public returns (uint r) { total = x + 1; r = total; }
  function whileLoop(uint n) public returns (uint r) {
    while (r < n) { r = r + 1; }
    total = r;
  }
  function whileBreak(uint n) public returns (uint r) {
    while (true) { if (r >= n) { break; } r = r + 2; }
    total = r;
  }
  function forContinue(uint n) public returns (uint r) {
    for (uint i = 0; i < n; i++) { if (i % 2 == 0) { continue; } r = r + i; }
  }
  function forReturn(uint n) public returns (uint) {
    for (uint i = 0; i < data.length; i++) { if (data[i] == n) { return i; } }
    return 99;
  }
  function doWhile(uint n) public returns (uint r) {
    do { r = r + 1; if (r == 5) { continue; } total += r; } while (r < n);
  }
  function nested(uint n) public returns (uint r) {
    for (uint i = 0; i < n; i++) {
      uint j = 0;
      while (true) { if (j == i) { break; } if (j == 4) { return r; } j++; r++; }
    }
  }
  function effectful(uint n) public returns (uint r) {
    while (r++ < n) { if (r == 2) { continue; } total += r; }
  }
  function earlyReturn(uint n) public returns (uint r) {
    if (n > 2) { return n; }
    total = n;
    r = n + 1;
  }
  function wrapping(uint n) public returns (uint r) {
    unchecked { for (uint i = 0; i < n; i++) { r = r - 1; } }
  }
  function annotated(uint n) public returns (uint r) {
    /// @custom:key invariant r <= n
    /// @custom:key decreases n - r
    while (r < n) { if (r == 3) { break; } r = r + 1; }
  }
  function halts(uint n) public returns (uint r) {
    while (true) { assert(n > 1); r = r + 1; if (r == n) { revert(); } }
  }
  function calls(uint n) public returns (uint r) { r = callee(n); }
  function callsInLoop(uint n) public returns (uint r) {
    for (uint i = 0; i < n; i++) { uint t = callee(i); r = r + t; }
  }
  function guarded(uint n) public returns (uint r) {
    checked { while (r < n) { if (r == 4) { break; } r = r + 1; } }
  }
  function deadCode(uint n) public returns (uint r) {
    while (r < n) { r = r + 1; break; r = missing; }
  }
  function loopInTry(uint n) public returns (uint r) {
    try this.plain(n) returns (uint v) { while (r < v) { r = r + 1; } } catch { r = 7; }
  }
  function returnInTry(uint n) public returns (uint r) {
    try this.plain(n) returns (uint v) { return v; } catch { r = 7; }
    total = 1;
  }
  function jumpInTry(uint n) public returns (uint r) {
    while (r < n) { r++; try this.plain(n) returns (uint v) { break; } catch { r = 7; } }
  }
  function returnInUnchecked(uint n) public returns (uint r) {
    unchecked { if (n > 2) { return n - 9; } }
    r = 5;
  }
  function returnPastLocal(uint n) public returns (uint r) {
    if (n > 2) { uint t = n; return t; }
    uint t = 4;
    r = t;
  }
  function callCondition(uint n) public returns (uint r) {
    while (callee(r) < n) { r = r + 1; }
  }
  function loopWithBreakInTry(uint n) public returns (uint r) {
    try this.plain(n) returns (uint v) { while (true) { r = v; break; } } catch { r = 7; }
  }
  function returnInChecked(uint n) public returns (uint r) {
    checked { if (n > 2) { return n - 9; } }
    r = 5;
  }
  function breakAfterReturn(uint n) public returns (uint r) { return n; break; }
  function memoryArray(uint[] memory xs) public returns (uint r) {
    for (uint i = 0; i < xs.length; i++) { if (xs[i] == 4) { break; } r = r + xs[i]; }
  }
  function storagePointer(uint[] storage xs) internal returns (uint r) {
    for (uint i = 0; i < xs.length; i++) { if (xs[i] == 4) { continue; } xs[i] = 9; }
  }
  function recursive(uint n) internal returns (uint r) {
    while (r < n) { r = r + 1; if (n < 2) { r = r + recursive(n - 1); } }
  }
  function strayBreak(uint n) public returns (uint r) { if (n > 1) { break; } r = n; }
}

/--
info: callee: runs agree: 5 end, 0 halt, 0 out of fuel; production 1 loops, 0 ifs, 0 bools; surface 1 loops, 3 ifs, 4 bools
plain: same program
whileLoop: runs agree: 5 end, 0 halt, 0 out of fuel; production 1 loops, 0 ifs, 0 bools; surface 1 loops, 3 ifs, 4 bools
whileBreak: runs agree: 5 end, 0 halt, 0 out of fuel; production 1 loops, 2 ifs, 1 bools; surface 1 loops, 6 ifs, 4 bools
forContinue: runs agree: 5 end, 0 halt, 0 out of fuel; production 1 loops, 2 ifs, 1 bools; surface 1 loops, 6 ifs, 4 bools
forReturn: runs agree: 5 end, 0 halt, 0 out of fuel; production 1 loops, 3 ifs, 1 bools; surface 1 loops, 7 ifs, 4 bools
doWhile: runs agree: 5 end, 0 halt, 0 out of fuel; production 1 loops, 2 ifs, 2 bools; surface 1 loops, 5 ifs, 4 bools
nested: runs agree: 5 end, 0 halt, 0 out of fuel; production 2 loops, 6 ifs, 2 bools; surface 2 loops, 12 ifs, 7 bools
effectful: runs agree: 5 end, 0 halt, 0 out of fuel; production 1 loops, 4 ifs, 2 bools; surface 1 loops, 6 ifs, 4 bools
earlyReturn: runs agree: 5 end, 0 halt, 0 out of fuel; production 0 loops, 1 ifs, 0 bools; surface 0 loops, 3 ifs, 1 bools
wrapping: runs agree: 5 end, 0 halt, 0 out of fuel; production 1 loops, 0 ifs, 0 bools; surface 1 loops, 3 ifs, 4 bools
annotated: runs agree: 5 end, 0 halt, 0 out of fuel; production 1 loops, 2 ifs, 1 bools; surface 1 loops, 6 ifs, 4 bools
halts: no run ends: 0 end, 4 halt, 1 out of fuel; production 1 loops, 1 ifs, 0 bools; surface 1 loops, 4 ifs, 4 bools
calls: same program
callsInLoop: runs agree: 5 end, 0 halt, 0 out of fuel; production 1 loops, 0 ifs, 0 bools; surface 1 loops, 3 ifs, 4 bools
guarded: runs agree: 5 end, 0 halt, 0 out of fuel; production 1 loops, 2 ifs, 1 bools; surface 1 loops, 6 ifs, 4 bools
deadCode: runs agree: 5 end, 0 halt, 0 out of fuel; production 1 loops, 0 ifs, 1 bools; surface 1 loops, 4 ifs, 4 bools
loopInTry: same program
returnInTry: only the surface refuses: `return` inside `try` on the surface
jumpInTry: both refuse: `break`, `continue` or `return` inside `try` inside a loop
returnInUnchecked: only production refuses: `return` inside `unchecked { … }` with statements after the block
returnPastLocal: only production refuses: `return` in a branch declaring t, which the statements after it name
callCondition: runs agree: 5 end, 0 halt, 0 out of fuel; production 1 loops, 2 ifs, 1 bools; surface 1 loops, 3 ifs, 4 bools
loopWithBreakInTry: no run ends: 0 end, 5 halt, 0 out of fuel; production 1 loops, 0 ifs, 1 bools; surface 1 loops, 0 ifs, 2 bools
returnInChecked: only production refuses: `return` inside `checked { … }` with statements after the block
breakAfterReturn: only production refuses: `break` outside a loop
memoryArray: runs agree: 5 end, 0 halt, 0 out of fuel; production 1 loops, 3 ifs, 1 bools; surface 1 loops, 6 ifs, 4 bools
storagePointer: runs agree: 5 end, 0 halt, 0 out of fuel; production 1 loops, 2 ifs, 1 bools; surface 1 loops, 6 ifs, 4 bools
recursive: runs agree: 5 end, 0 halt, 0 out of fuel; production 1 loops, 1 ifs, 0 bools; surface 1 loops, 4 ifs, 4 bools
strayBreak: both refuse: `break` outside a loop
-/
#guard_msgs in
#eval (compareContract Corpus true).forM fun (f, v) => IO.println s!"{f}: {v}"

/-- A block outside a function: `elabProgS` against `elabLowered`. -/
def compareBlock (ss : List RawStmt) : String :=
  compare [] (elabProgS Corpus ss) (elabLowered Corpus ss)

/--
info: runs agree: 5 end, 0 halt, 0 out of fuel; production 1 loops, 3 ifs, 1 bools; surface 1 loops, 6 ifs, 4 bools
-/
#guard_msgs in
#eval IO.println <| compareBlock (sol_raw!{
  for (uint i = 0; i < 5; i++) { if (i == 3) { break; } total += i; }
  total = total + 1; })
/--
info: both refuse: `return` outside a function's body
-/
#guard_msgs in
#eval IO.println <| compareBlock (sol_raw!{ while (true) { return; } })
/--
info: same program
-/
#guard_msgs in
#eval IO.println <| compareBlock (sol_raw!{ total = 3; })

end Solidity.Examples.SurfaceElab
