import Solidity.Calculus.Spec

/-!
# An opt-in reading of a specification clause over KeY's unbounded `int`

`Calculus/SurfaceSpec.lean` reads a clause's arithmetic as Solidity's, checked
at its operands' type; SolKey's `SpecCompiler` (pin `8f0bb7a5`, `visitAdd`,
`visitMul`) emits KeY's `+`, `-`, `*`, `div`, `mod` on the sort `int`
(`intHeader.key`, `intDiv.key`).  `Examples/Tactics/SpecArithReading.lean`
pins where the two differ.  This module adds SolKey's reading **beside** the
checked one (user decision H10179, option C); no existing definition, notation
or statement changes.

**The marker** is per clause: `spec_int!{ f }` is `spec!{ f }` with every
declared `ensures` of `f` read over KeY `int`, `spec_int!{ f | 1 }` with only
the clauses at the listed positions (from `0`) so read.  `requires`,
invariants and the `assignable` frame keep the checked reading.

**Under the marker** (`SpecExpr.readZ`):

* a numeral is KeY's literal (`Op0.zlit`); a `uint` leaf (a parameter, a read,
  `\result`, `msg.value`) is widened (`Op1.toInt`, total); a ledger entry
  `net(a)` is a KeY `int` already;
* `+`, `-`, `*` and unary `-` are KeY's, unbounded (`Op2.zbin`); `<`, `<=`,
  `>`, `>=` compare KeY `int`s (`Op2.zcmp`), `==` is their equation
  (`NRead.eqK`) and `!=` its negation; `==`, `!=` of two conditions stay `<->`;
* `a / b` is KeY's `div(a, b)`, read as `intDiv.key`'s `div_axiom` reads it: a
  fresh `quotient` (a hidden KeY `int` binder around the clause) with, where
  `b != 0`, `0 <= a - quotient * b < |b|`, Euclidean division (`Int.ediv`), so
  `-7 / 2` is `-4`, where the checked reading truncates to `-3`;
* `a % b` is `mod(a, b)`, by `intDiv.key`'s `mod_axiom`
  `a - div(a, b) * b`, so `0 <= a % b < |b|` (`Int.emod`);
* **a zero divisor reads as KeY reads it**: `div_axiom` constrains `quotient`
  only where the divisor is not `0`, so `div(a, 0)` is an unspecified
  integer and the clause must hold for each of its values (the checked
  reading halts instead); `mod(a, 0)` is `a - div(a, 0) * 0`, `a`.  Two
  divisions of equal operands are one value (`div` is a function): the
  quotients carry that congruence.

**Limits** (each refused with an error, never read another way): an `int256`
or `bool` leaf in arithmetic (`Op1.toInt` widens a `uint` only); `/` or `%`
under `\forall`/`\exists` (its `quotient` would depend on the bound
variable); other operators; `==` of a condition and a value.  An index or address inside a leaf
(`balances[a + 1]`) is a value of its key type and stays checked, as do
`\in` memberships.  The quotients are bound around the whole clause, which is
KeY's reading only where the clause is owed, so the marker is offered for
`ensures` alone.
-/

namespace Solidity.Calculus.SpecUnbounded

open Solidity Semantics

variable {C : Contract}

/-- A `div(a, b)` of a clause: its `quotient`, its operands, and the divisor's
value where it is a numeral. -/
structure Site (C : Contract) where
  q : Var
  a : NTerm C
  b : NTerm C
  lit : Option Nat

/-- Compiling a marked clause: the divisions met so far. -/
abbrev ZM (C : Contract) := StateT (List (Site C)) (Except String)

/-- KeY's literal `n`. -/
def zlit (n : Int) : NTerm C := NTm.app0 (.zlit n) (toString n)

/-- `a ⊕ b` on KeY's `int` (`Op2.zbin`). -/
def zop (op : BinOp) (h : op.zArith = true) (a b : NTerm C) : NTerm C :=
  NTm.app2 (.zbin op h) a b s!"{a.text} {op.sym} {b.text}"

/-- `div(a, b)`: a fresh `quotient`, as `div_axiom` introduces one.  `\div`
is no Solidity identifier, so no parameter or state variable is captured. -/
def site (a b : NTerm C) (lit : Option Nat) : ZM C (NTerm C) := do
  let q : Var := .user s!"\\div{(← get).length}"
  modify (· ++ [⟨q, a, b, lit⟩])
  pure (NTm.pvV q (isK := true))

/-- `a - q * b`, KeY's `mod(a, b)` (`mod_axiom`). -/
def Site.rem (s : Site C) : NTerm C :=
  zop .sub rfl s.a (zop .mul rfl (NTm.pvV s.q (isK := true)) s.b)

/-- `div_axiom`'s fact: `b != 0 -> 0 <= a - q * b < |b|`; by a numeral `n`
it is `0 <= a - q * n < n`, and nothing by `0`. -/
def Site.fact (s : Site C) : NRead C :=
  match s.lit with
  | some 0 => .tt
  | some _ => .and (.cmp .le (zlit 0) s.rem) (.cmp .lt s.rem s.b)
  | none => .imp (.not (.eq s.b (zlit 0)))
    (.and (.cmp .le (zlit 0) s.rem)
      (.and (.imp (.cmp .lt (zlit 0) s.b) (.cmp .lt s.rem s.b))
        (.imp (.cmp .lt s.b (zlit 0)) (.cmp .lt s.rem (zop .sub rfl (zlit 0) s.b)))))

/-- `div` is a function: equal operands, equal quotients. -/
def Site.congr (s t : Site C) : NRead C :=
  .imp (.and (.eq s.a t.a) (.eq s.b t.b))
    (.eq (NTm.pvV s.q (isK := true)) (NTm.pvV t.q (isK := true)))

/-- Every pair of a list, each once. -/
def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (x, ·) ++ pairs xs

/-- A divisor that is a numeral. -/
def numeral? : SpecExpr → Option Nat
  | .num n => some n
  | _ => none

/-- A clause's arithmetic term over KeY `int` (the module docstring). -/
def termZ (ctx : SpecCtx C) : SpecExpr → ZM C (NTerm C)
  | .num n => pure (zlit n)
  | .unop .neg a => do pure (zop .sub rfl (zlit 0) (← termZ ctx a))
  | .old e => do
    unless ctx.ensures do throw "\\old is only allowed in ensures, and not nested"
    termZ ctx.old e
  | .binop op a b => do
    let ta ← termZ ctx a
    let tb ← termZ ctx b
    match op with
    | .add => pure (zop .add rfl ta tb)
    | .sub => pure (zop .sub rfl ta tb)
    | .mul => pure (zop .mul rfl ta tb)
    | .div => site ta tb (numeral? b)
    | .mod => do
      let q ← site ta tb (numeral? b)
      pure (zop .sub rfl ta (zop .mul rfl q tb))
    | op => throw s!"operator {op.sym} has no reading over KeY `int`"
  | .unop op _ => throw s!"operator {op.sym} has no reading over KeY `int`"
  | e => do
    match ← (e.term C ctx : Except String _) with
    | (.kint, t) => pure t
    | (.prim .uint, t) => pure (NTm.app1 .toInt t t.text)
    | (.prim p, t) =>
      throw s!"`{t.text}` is a {p.toStr}: only a `uint` widens to a KeY `int` (`Op1.toInt`)"

/-- Whether `e` is a condition under the checked reading (`==` of two is `<->`). -/
def isCond (ctx : SpecCtx C) (e : SpecExpr) : Bool :=
  match e.term C ctx with
  | .ok (.prim .bool, _) => true
  | _ => false

/-- A clause as a formula, its arithmetic over KeY `int`; the quotients of its
divisions are left free (`readZ` binds them). -/
def fmlZ (ctx : SpecCtx C) : SpecExpr → ZM C (NRead C)
  | .bool true => pure .tt
  | .bool false => pure .ff
  | .unop .not a => do pure (.not (← fmlZ ctx a))
  | .binop .and a b => do pure (.and (← fmlZ ctx a) (← fmlZ ctx b))
  | .binop .or a b => do pure (.not (.and (.not (← fmlZ ctx a)) (.not (← fmlZ ctx b))))
  | .imp a b => do pure (.imp (← fmlZ ctx a) (← fmlZ ctx b))
  | .iff a b => do
    let φ ← fmlZ ctx a
    let ψ ← fmlZ ctx b
    pure (.and (.imp φ ψ) (.imp ψ φ))
  | .old e => do
    unless ctx.ensures do throw "\\old is only allowed in ensures, and not nested"
    fmlZ ctx.old e
  | .all p x e => do
    if reservedSpecName x then throw s!"reserved specification binder name {x}"
    let n := (← get).length
    let φ ← fmlZ { ctx with locals := (x, p) :: ctx.locals } e
    unless (← get).length == n do throw "`/` or `%` under a quantifier has no reading here yet"
    pure (.all (.ofName x) p φ)
  | .ex p x e => do
    if reservedSpecName x then throw s!"reserved specification binder name {x}"
    let n := (← get).length
    let φ ← fmlZ { ctx with locals := (x, p) :: ctx.locals } e
    unless (← get).length == n do throw "`/` or `%` under a quantifier has no reading here yet"
    pure (.not (.all (.ofName x) p (.not φ)))
  | .binop op a b => do
    if (op = .eqB || op = .neB) && isCond ctx a && isCond ctx b then
      let φ ← fmlZ ctx a
      let ψ ← fmlZ ctx b
      let eq : NRead C := .and (.imp φ ψ) (.imp ψ φ)
      return if op = .eqB then eq else .not eq
    unless op.zCmp do throw s!"operator {op.sym} is no relation of KeY `int`s"
    let ta ← termZ ctx a
    let tb ← termZ ctx b
    pure (if op = .eqB then .eq ta tb else if op = .neB then .not (.eq ta tb) else .cmp op ta tb)
  | e => (e.fml C ctx : Except String _)

/-- **A clause read over KeY `int`**: `fmlZ`'s formula under its divisions'
facts (`div_axiom`'s, and `div`'s congruence), for every value of their
quotients.  Without a division it is `fmlZ`'s formula itself. -/
def readZ (ctx : SpecCtx C) (e : SpecExpr) : Except String (NRead C) := do
  let (φ, sites) ← (fmlZ ctx e).run []
  if sites.isEmpty then return φ
  let facts := sites.map Site.fact ++ (pairs sites).map fun (s, t) => s.congr t
  pure (sites.foldr (fun s ψ Γ => do pure (.bind .box s.q .kint (← ψ ((s.q, .kint) :: Γ))))
    (.imp (.conj facts) φ))

/-- **The obligation of `f` with marked `ensures`**: `specObligation`'s, but
the declared `ensures` clauses at the positions `pick` lists (every one for
`none`) are read by `readZ`.  The premises, the update, the call, the
invariants and the frame are `specPieces`'s, unchanged. -/
def specObligationZ [FreshNames] (C : Contract) (f : String) (pick : Option (List Nat) := none) :
    Except String (Fml C []) := do
  let pieces ← specPiecesWithContextV1 C f
  let (a, b, U, P, _) := pieces.legacy
  if let some i := (pick.getD []).find? (pieces.ensures.length ≤ ·) then
    throw s!"{f} has no `ensures` at position {i}"
  let enss ← (pieces.declaration.spec.ensures.zip pieces.ensures).zipIdx.mapM fun ((e, φ), i) =>
    if pick.all (·.contains i) then readZ pieces.postContext e else pure φ
  let posts := pieces.invariants ++ enss ++ pieces.frame
  let Γ ← specParams C f
  let pre ← NRead.conj (a ++ b) Γ
  let body ← if U.isEmpty then specModal Γ P posts else do
    let ⟨Δ, U'⟩ ← Upd.resolveN (fun _ => none) Γ Γ .nil U
    pure (.upd .box U' (← specModal Δ P posts))
  pure (Fml.closeN false Γ (.imp pre body))

end Solidity.Calculus.SpecUnbounded

namespace Solidity

/-- `spec_int[C]{ f }`: `spec[C]{ f }` with the `ensures` clauses of `f` read
over KeY's unbounded `int` (`Calculus/SpecUnbounded.lean`);
`spec_int[C]{ f | 0, 2 }` marks only the clauses at those positions. -/
syntax "spec_int[" term "]{ " ident (" | " num,*)? " }" : term

/-- `spec_int!{ f }`: `spec_int[C]{ f }` for the file's `InContract` contract. -/
syntax "spec_int!{ " ident (" | " num,*)? " }" : term

open Lean Elab Term Meta in
elab_rules : term
  | `(spec_int[ $c:term ]{ $f:ident $[| $is:num,*]? }) =>
    let pick : Option (List Nat) := is.map fun is => is.getElems.toList.map (·.getNat)
    elabAgainst c fun q =>
      `((Solidity.Calculus.SpecUnbounded.specObligationZ ($c) $(quote (f.getId.toString false))
        $(quote pick)).map (Fml.quote $q))

macro_rules
  | `(spec_int!{ $f:ident $[| $is:num,*]? }) => `(spec_int[InContract.contract]{ $f $[| $is,*]? })

end Solidity
