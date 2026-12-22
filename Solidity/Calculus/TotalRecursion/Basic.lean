import Solidity.Calculus.Recursion
import Solidity.Calculus.LexVariantSound

/-!
# Recursive functions with a measure (Lean only)

`RecContract` (`Calculus/Recursion.lean`) is partial: a call unrolled to its
bottom frame `Prog.recBase` is `exhausted`, which both modalities accept
(decision 15).  This module gives KeY's `measured_by` (Dafny's `decreases`)
to a group of functions, one or several mutually recursive ones.

**How exhaustion is excluded.**  A call is unrolled to `D` frames
(`recDepth` in a source program).  The components of a measure are words, so
the lexicographic order below a value is finite: `weight` numbers the tuples
in order, and a call at a value of weight below `D` strictly descends fewer
than `D` times.  The rule therefore owes `weight < D`, reaches no bottom frame,
and concludes that the run *returns* (`.ok`): no exhaustion, revert, panic or
divergence.  With no such bound a deep call is exhausted, and nothing is claimed.
-/

namespace Solidity.TotalRecursion

open Solidity (Modality Mutability)
open LoopMetrics (NatTuple)
open LoopLex (UIntTuple)

variable {C : Contract}

/-! ## Numbering the lexicographic order -/

/-- `v` is below `b` in every component. -/
def InBox : {n : Nat} → (b v : NatTuple n) → Prop
  | 0, _, _ => True
  | _ + 1, b, v => v.1 < b.1 ∧ InBox b.2 v.2

/-- How many tuples are below `b` in every component. -/
def size : {n : Nat} → NatTuple n → Nat
  | 0, _ => 1
  | _ + 1, b => b.1 * size b.2

/-- The position of `v` among them, in lexicographic order (of one
component: its value). -/
def weight : {n : Nat} → (b v : NatTuple n) → Nat
  | 0, _, _ => 0
  | _ + 1, b, v => v.1 * size b.2 + weight b.2 v.2

/-- The bound every measure has: its components are words. -/
def words : (n : Nat) → NatTuple n
  | 0 => ()
  | n + 1 => (2 ^ 256, words n)

/-! ## Groups -/

/-- **A group of mutually recursive functions** `ι` (one: `Unit`), each with
its contract and its `measured_by` tuple, all of one length.  `body i d t` is
one frame of `i`, whose calls of `j` are `callRec _ (d j) _ _ (t j)`, as the
elaborator writes them.  An index has one body, while the elaborator names a
body's captures afresh wherever it opens the function: one opened at several
places (called twice by its partner, say) needs an index for each. -/
structure RecGroup (C : Contract) (ι : Type) (n : Nat) where
  ps : ι → Ctx
  rs : ι → Ctx
  body : (i : ι) → (ι → Nat) →
    ((j : ι) → Unit → Prog C (rs j ++ ps j) (rs j ++ ps j)) → Prog C (rs i ++ ps i) (rs i ++ ps i)
  requires : (i : ι) → Fml C (ps i)
  ensures : (i : ι) → Fml C (rs i ++ (Olds ++ ps i))
  measure : (i : ι) → LoopMetrics C (ps i) n
  /-- a bound of every component where `requires` holds (`words`: none) -/
  bound : NatTuple n := words n
  funs : List ι
  complete : ∀ i, i ∈ funs

namespace RecGroup

variable {ι : Type} {n : Nat} (F : RecGroup C ι n)

/-- A body of the function `i`, in its frame. -/
abbrev Body (i : ι) : Type := Prog C (F.rs i ++ F.ps i) (F.rs i ++ F.ps i)

/-- The functions whose frame is open, each with the frames left below it
and the body of the one below. -/
abbrev Open : Type := (j : ι) → Option (Nat × (Unit → F.Body j))

variable [DecidableEq ι]

/-- `i`'s frame opened, on `below`. -/
def push (op : F.Open) (i : ι) (below : Nat × (Unit → F.Body i)) : F.Open := fun j =>
  if h : i = j then some (h ▸ below) else op j

/-- The body a call of `j` runs, as the elaborator unrolls it: the frame below
of a function that is open, otherwise a fresh unrolling to `D` frames on
`base`.  `k` bounds the functions not open yet. -/
def unroll (base : (j : ι) → F.Body j) (D : Nat) :
    Nat → F.Open → (j : ι) → Nat × (Unit → F.Body j)
  | 0, op, j => (op j).getD (0, fun _ => base j)
  | k + 1, op, j => (op j).getD (D, fun _ => recUnroll (base j) (fun n t =>
      F.body j (fun i => (unroll base D k (F.push op j (n, t)) i).1)
        (fun i => (unroll base D k (F.push op j (n, t)) i).2)) D)

/-- The body of a call of `i` from outside the group, `D` frames on `base`. -/
def bodyOn (base : (j : ι) → F.Body j) (D : Nat) (i : ι) : Unit → F.Body i :=
  (F.unroll base D F.funs.length (fun _ => none) i).2

/-- The body of a call of `i` from outside the group, unrolled to `D` frames
above the exhausted one: a source call's is `F.callBody recDepth i`. -/
abbrev callBody (D : Nat) (i : ι) : Unit → F.Body i := F.bodyOn (fun _ => Prog.recBase) D i

omit [DecidableEq ι] in
/-- The value of `i`'s measure where it is entered. -/
abbrev rank (i : ι) (σ : State C (F.ps i)) : NatTuple n := LoopMetrics.rank (F.measure i) σ

/-- **The total contract of `i` at `b`, entered at `σ`**: the body returns,
where `ensures` holds. -/
def Returns (i : ι) (b : F.Body i) (σ : State C (F.ps i)) : Prop :=
  ∀ {Γ Γ' : Ctx} (ret : CallRet Γ (F.rs i) Γ'), ∃ o, Prog.run (ret.enterT σ).st b = .ok o ∧
    holds ((o.st.drop b.ext).withOlds (F.rs i) σ.net σ.storage) (F.ensures i)

/-- Every component of the measure is defined, and within the bound, where
`requires` holds. -/
def Defined : Prop :=
  ∀ i σ, holds σ (F.requires i) →
    ∃ v, LoopMetrics.eval σ (F.measure i) = .ok v ∧ InBox F.bound v

/-- **The obligation, over runs**: a frame entered at `σ` returns with
`ensures`, where each call it makes is only known to return with the callee's
at the states where the callee's `requires` holds and its measure is strictly
smaller than the frame's own. -/
structure Decreases : Prop where
  defined : F.Defined
  frame : ∀ i d (t : (j : ι) → Unit → F.Body j) (σ : State C (F.ps i)), holds σ (F.requires i) →
    (∀ j (τ : State C (F.ps j)), holds τ (F.requires j) →
      NatTuple.Lt (F.rank j τ) (F.rank i σ) → F.Returns j (t j ()) τ) →
    F.Returns i (F.body i d t) σ

end RecGroup

/-! ## The obligation in the calculus -/

/-- `m < r`, lexicographically (`LoopLex.lexFml` with the measure's terms on
the left and the values `r` on the right). -/
def below {Γ : Ctx} : {n : Nat} → LoopMetrics C Γ n → UIntTuple n → Fml C Γ
  | 0, .nil, _ => .not .tt
  | _ + 1, .cons a as, r =>
    .not (.and
      (.not (.eq (.app2 (.binop .lt rfl) a.lower (.app0 (.lit r.1))) (.app0 (.lit true))))
      (.not (.and (.eq a.lower (.app0 (.lit r.1))) (below as r.2))))

/-- `m == r`, component by component. -/
def equals {Γ : Ctx} : {n : Nat} → LoopMetrics C Γ n → UIntTuple n → Fml C Γ
  | 0, .nil, _ => .tt
  | _ + 1, .cons a as, r => .and (.eq a.lower (.app0 (.lit r.1))) (equals as r.2)

/-- A statement that never halts by exhaustion, and contains no statement: a
push may (`Storage.full`), `assume(false);` does. -/
def quietStmt {Γ Γ' : Ctx} : Stmt C Γ Γ' → Bool
  | .assign .. | .assignLocal .. | .declLocal .. | .opAssign .. | .incDec ..
  | .assignIncDec .. | .pop .. | .delete .. | .require _ | .assert _ | .revert
  | .declStorage _ _ none | .declStorage _ _ (some (.path _)) | .rebind _ (.path _) => true
  | _ => false

/-- `while (true) { }`: a bottom frame that no diamond accepts. -/
def diverges {Γ : Ctx} : Prog C Γ Γ := .cons (.loop .auto (.simple (.bool true)) .nil) .nil

/-- **`P` is `Q` with its exhausted bottom frames replaced by divergent ones**,
and no statement of either can be exhausted otherwise: the syntactic side
condition of `Measured`.  Loops, blocks, branches and internal calls are
followed.  Every statement that `quietStmt` does not list is refused: `try`,
external and receiver calls, transfers, pushes, `revert` with data and all
memory statements.  A frame with one of these has only `Decreases`. -/
inductive Unbounded : {Γ Γ' : Ctx} → Prog C Γ Γ' → Prog C Γ Γ' → Prop where
  | nil {Γ : Ctx} : Unbounded (.nil : Prog C Γ Γ) .nil
  | bottom {Γ : Ctx} : Unbounded (diverges : Prog C Γ Γ) Prog.recBase
  | own {Γ Γ₁ Γ₂ : Ctx} {s : Stmt C Γ Γ₁} {P Q : Prog C Γ₁ Γ₂} (hs : quietStmt s = true)
      (rest : Unbounded P Q) : Unbounded (.cons s P) (.cons s Q)
  | ite {Γ Γ₁ Γ₂ Γ₃ : Ctx} {c : Val C Γ .bool} {a a' : Prog C Γ Γ₁} {b b' : Prog C Γ Γ₂}
      {P Q : Prog C Γ Γ₃} (thn : Unbounded a a') (els : Unbounded b b') (rest : Unbounded P Q) :
      Unbounded (.cons (.ite c a b) P) (.cons (.ite c a' b') Q)
  | block {Γ Γ₁ Γ₂ : Ctx} {a a' : Prog C Γ Γ₁} {P Q : Prog C Γ Γ₂} (body : Unbounded a a')
      (rest : Unbounded P Q) : Unbounded (.cons (.block a) P) (.cons (.block a') Q)
  | loop {Γ Γ₁ Γ₂ : Ctx} {l : LoopAnn C Γ} {c : Val C Γ .bool} {a a' : Prog C Γ Γ₁}
      {P Q : Prog C Γ Γ₂} (body : Unbounded a a') (rest : Unbounded P Q) :
      Unbounded (.cons (.loop l c a) P) (.cons (.loop l c a') Q)
  | call {Γ Γ' ps rs Γf Γ₂ : Ctx} {f : Name} {args : Args C Γ ps} {ret : CallRet Γ rs Γ'}
      {a a' : Prog C (rs ++ ps) Γf} {P Q : Prog C Γ' Γ₂} (body : Unbounded a a')
      (rest : Unbounded P Q) :
      Unbounded (.cons (.call f args ret a) P) (.cons (.call f args ret a') Q)
  | callRec {Γ Γ' ps rs Γ₂ : Ctx} {f : Name} {d : Nat} {args : Args C Γ ps}
      {ret : CallRet Γ rs Γ'} {a a' : Unit → Prog C (rs ++ ps) (rs ++ ps)} {P Q : Prog C Γ' Γ₂}
      (body : Unbounded (a ()) (a' ())) (rest : Unbounded P Q) :
      Unbounded (.cons (.callRec f d args ret a) P) (.cons (.callRec f d args ret a') Q)

/-- **The obligation, in the calculus** (KeY's `useOperationContract` with
`measured_by`): for each function and each value `r` of its measure, the
diamond contract of a frame entered where the measure is `r`, whose calls have
the callee's diamond contract with `measure < r` added to its `requires`.
`sol_symex_rec` (under `at_literals`, `Frames.lean`) and `rec_contract` prove it
as they prove a `RecContract`. -/
structure RecGroup.Measured {ι : Type} {n : Nat} (F : RecGroup C ι n) (μ : ι → Mutability) :
    Prop where
  defined : F.Defined
  frame : ∀ i d (t : (j : ι) → Unit → F.Body j) (r : UIntTuple n),
    (∀ j, RecContract (μ j) (t j ()) (.and (F.requires j) (below (F.measure j) r))
      (F.ensures j) .diamond) →
    RecContract (μ i) (F.body i d t) (.and (F.requires i) (equals (F.measure i) r))
      (F.ensures i) .diamond
  unbounded : ∀ i d (s t : (j : ι) → Unit → F.Body j),
    (∀ j, Unbounded (s j ()) (t j ())) → Unbounded (F.body i d s) (F.body i d t)

end Solidity.TotalRecursion
