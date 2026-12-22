import Solidity.Semantics.Run

/-!
# Typed ghost state

What Dafny's `ghost var` and JML's `ghost` fields hold, beside the runtime
state and unknown to it.  A ghost type is a primitive type of the language, a
mathematical integer, or a sequence, map or pair of ghost types (`GTy`); a
ghost expression (`GExp`) is intrinsically typed and reads the runtime state
only through its parameter `ρ`, so one language serves the calculus
(`Syntax.lean`) and the Source evaluator (`Source.lean`).

Ghost code is an assignment to a ghost variable or a declaration of one
(`GhostStmt`).  Nothing in it is a call, a halt or a loop, and `GExp.eval`
and `GhostStmt.run` are total functions with no error result: that ghost code
cannot call, revert or diverge is its type, not a premise.  A partial runtime
read (an index out of bounds) and a partial ghost read (`at` past the end)
have the default of their type.

`F` lists the ghost fields, which a call shares with its caller; `Δ` the
ghost locals, innermost first, which end with their block.
-/

namespace Solidity.GhostState

/-! ## Types and environments -/

/-- A ghost type: `val p` a primitive value, `int` an unbounded integer. -/
inductive GTy where
  | val (p : PrimTy)
  | int
  | seq (T : GTy)
  | map (K : PrimTy) (T : GTy)
  | pair (S T : GTy)
  deriving DecidableEq, Repr

/-- The values of a ghost type; a map is total. -/
@[reducible] def GTy.Den : GTy → Type
  | .val p => p.Denote
  | .int => Int
  | .seq T => List T.Den
  | .map K T => K.Denote → T.Den
  | .pair S T => S.Den × T.Den

/-- What an uninitialized ghost variable holds. -/
def GTy.dflt : (T : GTy) → T.Den
  | .val p => PrimTy.dflt p
  | .int => (0 : Int)
  | .seq _ => []
  | .map _ T => fun _ => T.dflt
  | .pair S T => (S.dflt, T.dflt)

/-- The types of the ghost variables in scope, innermost first. -/
abbrev GCtx := List GTy

/-- A ghost variable of type `T`, by its position. -/
inductive GIdx : GCtx → GTy → Type where
  | here {T : GTy} {Δ : GCtx} : GIdx (T :: Δ) T
  | there {S T : GTy} {Δ : GCtx} (i : GIdx Δ T) : GIdx (S :: Δ) T

/-- The values of the ghost variables of `Δ`. -/
def GEnv : GCtx → Type
  | [] => Unit
  | T :: Δ => T.Den × GEnv Δ

namespace GEnv

def dflt : (Δ : GCtx) → GEnv Δ
  | [] => ()
  | T :: Δ => (T.dflt, dflt Δ)

def get : {Δ : GCtx} → {T : GTy} → GIdx Δ T → GEnv Δ → T.Den
  | _, _, .here, e => e.1
  | _, _, .there i, e => get i e.2

def set : {Δ : GCtx} → {T : GTy} → GIdx Δ T → T.Den → GEnv Δ → GEnv Δ
  | _, _, .here, v, e => (v, e.2)
  | _, _, .there i, v, e => (e.1, set i v e.2)

end GEnv

/-- `Δ'` is `Δ` with ghost locals declared on top. -/
inductive GExt (Δ : GCtx) : GCtx → Type where
  | refl : GExt Δ Δ
  | push {T : GTy} {Δ' : GCtx} (h : GExt Δ Δ') : GExt Δ (T :: Δ')

namespace GExt

def trans {Δ Δ₁ : GCtx} (a : GExt Δ Δ₁) : {Δ₂ : GCtx} → GExt Δ₁ Δ₂ → GExt Δ Δ₂
  | _, .refl => a
  | _, .push h => .push (a.trans h)

/-- The ghost locals of an ended scope popped. -/
def drop {Δ : GCtx} : {Δ' : GCtx} → GExt Δ Δ' → GEnv Δ' → GEnv Δ
  | _, .refl, e => e
  | _, .push h, e => h.drop e.2

end GExt

/-- The ghost state: the ghost fields, and the ghost locals in scope. -/
structure GSt (F Δ : GCtx) where
  fields : GEnv F
  locals : GEnv Δ

/-- A ghost scope's locals popped; what it assigned outside stays. -/
def GSt.drop {F Δ Δ' : GCtx} (h : GExt Δ Δ') (g : GSt F Δ') : GSt F Δ :=
  ⟨g.fields, h.drop g.locals⟩

/-- A ghost variable: a field or a local. -/
inductive GVar (F Δ : GCtx) (T : GTy) where
  | field (i : GIdx F T)
  | local (i : GIdx Δ T)

namespace GSt

variable {F Δ : GCtx} {T : GTy}

def get (g : GSt F Δ) : GVar F Δ T → T.Den
  | .field i => GEnv.get i g.fields
  | .local i => GEnv.get i g.locals

def set (g : GSt F Δ) (x : GVar F Δ T) (v : T.Den) : GSt F Δ :=
  match x with
  | .field i => { g with fields := GEnv.set i v g.fields }
  | .local i => { g with locals := GEnv.set i v g.locals }

/-- A ghost local declared. -/
def push (g : GSt F Δ) (v : T.Den) : GSt F (T :: Δ) := ⟨g.fields, (v, g.locals)⟩

end GSt

/-! ## Expressions -/

/-- The integer operators. -/
inductive GOp where
  | add | sub | mul
  deriving DecidableEq, Repr

def GOp.den : GOp → Int → Int → Int
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

/-- A primitive value as a mathematical integer; a `bool` is `0` or `1`. -/
def toInt : {p : PrimTy} → p.Denote → Int
  | .bool, b => if (show Bool from b) = true then 1 else 0
  | .uint, n => n.1
  | .int, n => n.1

/-- A ghost expression over the ghost fields `F` and the ghost locals `Δ`,
reading the runtime state by the reads `ρ`. -/
inductive GExp (ρ : GTy → Type) (F Δ : GCtx) : GTy → Type where
  | var {T : GTy} (x : GVar F Δ T) : GExp ρ F Δ T
  /-- A read of the runtime state. -/
  | read {T : GTy} (r : ρ T) : GExp ρ F Δ T
  | lit {p : PrimTy} (v : p.Denote) : GExp ρ F Δ (.val p)
  | num (n : Int) : GExp ρ F Δ .int
  | toInt {p : PrimTy} (a : GExp ρ F Δ (.val p)) : GExp ρ F Δ .int
  | op (o : GOp) (a b : GExp ρ F Δ .int) : GExp ρ F Δ .int
  | le (a b : GExp ρ F Δ .int) : GExp ρ F Δ (.val .bool)
  | beq {p : PrimTy} (a b : GExp ρ F Δ (.val p)) : GExp ρ F Δ (.val .bool)
  | ite {T : GTy} (c : GExp ρ F Δ (.val .bool)) (a b : GExp ρ F Δ T) : GExp ρ F Δ T
  | empty {T : GTy} : GExp ρ F Δ (.seq T)
  /-- `s + [a]`: what a history variable is assigned. -/
  | snoc {T : GTy} (s : GExp ρ F Δ (.seq T)) (a : GExp ρ F Δ T) : GExp ρ F Δ (.seq T)
  | len {T : GTy} (s : GExp ρ F Δ (.seq T)) : GExp ρ F Δ .int
  | at {T : GTy} (s : GExp ρ F Δ (.seq T)) (i : GExp ρ F Δ .int) : GExp ρ F Δ T
  | sum (s : GExp ρ F Δ (.seq .int)) : GExp ρ F Δ .int
  | const {K : PrimTy} {T : GTy} (a : GExp ρ F Δ T) : GExp ρ F Δ (.map K T)
  | select {K : PrimTy} {T : GTy} (m : GExp ρ F Δ (.map K T)) (k : GExp ρ F Δ (.val K)) :
      GExp ρ F Δ T
  | store {K : PrimTy} {T : GTy} (m : GExp ρ F Δ (.map K T)) (k : GExp ρ F Δ (.val K))
      (a : GExp ρ F Δ T) : GExp ρ F Δ (.map K T)
  | mk {S T : GTy} (a : GExp ρ F Δ S) (b : GExp ρ F Δ T) : GExp ρ F Δ (.pair S T)
  | fst {S T : GTy} (a : GExp ρ F Δ (.pair S T)) : GExp ρ F Δ S
  | snd {S T : GTy} (a : GExp ρ F Δ (.pair S T)) : GExp ρ F Δ T

/-! The map operations, out of line: compiled code that applies the result of
`GExp.eval` to a key in place crashes (Lean 4.24). -/

@[noinline] def mapGet {K V : Type} (m : K → V) (k : K) : V := m k

@[noinline] def mapConst {K V : Type} (v : V) : K → V := fun _ => v

@[noinline] def mapSet {K V : Type} [DecidableEq K] (m : K → V) (k : K) (v : V) : K → V :=
  fun j => if j = k then v else m j

/-- The value of a ghost expression, `r` answering its runtime reads. -/
def GExp.eval {ρ : GTy → Type} {F Δ : GCtx} (r : {T : GTy} → ρ T → T.Den) (g : GSt F Δ) :
    {T : GTy} → GExp ρ F Δ T → T.Den
  | _, .var x => g.get x
  | _, .read a => r a
  | _, .lit v => v
  | _, .num n => n
  | _, .toInt a => GhostState.toInt (a.eval r g)
  | _, .op o a b => o.den (a.eval r g) (b.eval r g)
  | _, .le a b => decide ((show Int from a.eval r g) ≤ b.eval r g)
  | _, .beq a b => decide (a.eval r g = b.eval r g)
  | _, .ite c a b => if (show Bool from c.eval r g) then a.eval r g else b.eval r g
  | _, .empty => []
  | _, .snoc s a => List.append (s.eval r g) [a.eval r g]
  | _, .len s => ((s.eval r g).length : Int)
  | T, .at s i =>
    let n : Int := i.eval r g
    if n < 0 then T.dflt else (s.eval r g).getD n.toNat T.dflt
  | _, .sum s => List.sum (α := Int) (s.eval r g)
  | _, .const a => mapConst (a.eval r g)
  | _, .select m k => mapGet (m.eval r g) (k.eval r g)
  | _, .store m k a => mapSet (m.eval r g) (k.eval r g) (a.eval r g)
  | _, .mk a b => (a.eval r g, b.eval r g)
  | _, .fst a => (a.eval r g).1
  | _, .snd a => (a.eval r g).2

/-! ## Ghost statements -/

/-- A ghost statement, taking the ghost locals `Δ` to `Δ'`. -/
inductive GhostStmt (ρ : GTy → Type) (F : GCtx) : GCtx → GCtx → Type where
  /-- `ghost x := e;` -/
  | set {Δ : GCtx} {T : GTy} (x : GVar F Δ T) (e : GExp ρ F Δ T) : GhostStmt ρ F Δ Δ
  /-- `ghost T x := e;`, or `ghost T x;`, the default. -/
  | decl {Δ : GCtx} (T : GTy) (x : Var) (e : Option (GExp ρ F Δ T)) : GhostStmt ρ F Δ (T :: Δ)

namespace GhostStmt

variable {ρ : GTy → Type} {F Δ Δ' : GCtx}

/-- A ghost statement run: a total function of the ghost state. -/
def run (r : {T : GTy} → ρ T → T.Den) (s : GhostStmt ρ F Δ Δ') (g : GSt F Δ) : GSt F Δ' :=
  match s with
  | .set x e => g.set x (e.eval r g)
  | .decl T _ none => g.push T.dflt
  | .decl _ _ (some e) => g.push (e.eval r g)

def ext (s : GhostStmt ρ F Δ Δ') : GExt Δ Δ' :=
  match s with
  | .set _ _ => .refl
  | .decl _ _ _ => .push .refl

end GhostStmt

/-- Ghost statements in sequence. -/
inductive GhostCode (ρ : GTy → Type) (F : GCtx) : GCtx → GCtx → Type where
  | nil {Δ : GCtx} : GhostCode ρ F Δ Δ
  | cons {Δ Δ₁ Δ₂ : GCtx} (s : GhostStmt ρ F Δ Δ₁) (c : GhostCode ρ F Δ₁ Δ₂) :
      GhostCode ρ F Δ Δ₂

namespace GhostCode

variable {ρ : GTy → Type} {F : GCtx}

def run (r : {T : GTy} → ρ T → T.Den) : {Δ Δ' : GCtx} → GhostCode ρ F Δ Δ' → GSt F Δ → GSt F Δ'
  | _, _, .nil, g => g
  | _, _, .cons s c, g => c.run r (s.run r g)

def ext : {Δ Δ' : GCtx} → GhostCode ρ F Δ Δ' → GExt Δ Δ'
  | _, _, .nil => .refl
  | _, _, .cons s c => s.ext.trans c.ext

end GhostCode

end Solidity.GhostState
