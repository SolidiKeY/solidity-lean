import Solidity.Correctness.Lowering.Validate.Basic
import Solidity.Correctness.Lowering.Validate.Compare
import Solidity.Correctness.Lowering.Loops.Correct

/-!
# The loop-lowering validator

`loops` validates a proposed intrinsic output against a resolved Source
statement. For each normal-family `Loops.Shape` it reads candidate parameters
off the two terms (the Boolean pair from the Source condition, fresh names and
shape data from the output); reading needs no proof. It then compares, with
the proof-carrying comparators of `Validate.Compare`, the input with the
shape's Source statement and the output with the shape's lowered program at
those parameters. Both equalities make the output a family member
(`Loops.Accepts`), and `normalFamily_correct` gives the endpoint; that is the
whole soundness proof. Anything else is refused.

Coverage is the normal family: the return family (`RetShape`) has a
function-level statement without an output and is not validated here; shape
data outside the comparators' fragment (non-Boolean-literal `do` conditions,
Source tails with other statements) is refused.
-/
namespace Solidity.Correctness.Lowering.Validate

open Solidity.Lowering.V07 Loops
open Solidity.Lowering.G19.AssignmentReturnFlag (boolSlot)

/-- Fuel of the comparators; the family's terms are far shallower. -/
def fuel : Nat := 64

/-! ## Reading candidate parameters (untrusted) -/

/-- `i = a` with an implicit conversion on `a`, both Boolean locals. -/
def assignPair? {E : Source.Env} {Γ : Source.RCtx} :
    {τ : Source.STy} → Source.RExpr E Γ τ → Option (Source.Idx Γ .bool × Source.Idx Γ .bool)
  | τ, .assign (.local i) (.conv (σ := σ) (.local a) _) =>
    if h : τ = .bool then if h' : σ = .bool then some (h ▸ i, h' ▸ a) else none else none
  | _, _ => none

/-- The condition assignment of a loop statement, the `do` condition, the
items after a first-statement `continue` and the `for` update. -/
def sourceParts? {E : Source.Env} {R : List Source.STy} {M l u : Bool} {Γ Δ : Source.RCtx} :
    Source.RStmt E R M ⟨l, u⟩ Γ Δ →
      Option ((Source.Idx Γ .bool × Source.Idx Γ .bool) ×
        Option (Source.RExpr E Γ .bool) × Option ((Δ : Source.RCtx) × Source.RItems E R M ⟨true, u⟩ Γ Δ) ×
        Source.ROptExpr E Γ)
  | .whileLoop c (.block (.stmt (.expr _) (.stmt .cont tail))) =>
    (assignPair? c).map fun p => (p, none, some ⟨_, tail⟩, .none)
  | .whileLoop c _ => (assignPair? c).map fun p => (p, none, none, .none)
  | .forLoop (.expr c) _ post _ => (assignPair? c).map fun p => (p, none, none, post)
  | .doWhile (.block (.stmt (.expr c) (.stmt .cont tail))) d =>
    (assignPair? c).map fun p => (p, some d, some ⟨_, tail⟩, .none)
  | .doWhile (.block (.stmt (.expr c) _)) d => (assignPair? c).map fun p => (p, some d, none, .none)
  | _ => none

mutual
/-- Declared names in order, loop and branch bodies included. -/
def stmtNames {C : Contract} : Nat → {Γ Δ : Ctx} → Stmt C Γ Δ → List Var
  | 0, _, _, _ => []
  | _ + 1, _, _, .declLocal _ x _ => [x]
  | n + 1, _, _, .loop _ _ body => progNames n body
  | n + 1, _, _, .ite _ t e => progNames n t ++ progNames n e
  | _ + 1, _, _, _ => []
def progNames {C : Contract} : Nat → {Γ Δ : Ctx} → Prog C Γ Δ → List Var
  | 0, _, _, _ => []
  | n + 1, _, _, .cons s P => stmtNames n s ++ progNames n P
  | _ + 1, _, _, .nil => []
end

/-- The first top-level loop: its condition and its body. -/
def loop? {C : Contract} : {Γ Δ : Ctx} → Prog C Γ Δ →
    Option ((Γ' : Ctx) × Val C Γ' .bool × Blk C Γ')
  | _, _, .cons (.loop _ c body) _ => some ⟨_, c, ⟨_, body⟩⟩
  | _, _, .cons _ P => loop? P
  | _, _, .nil => none

/-- A loop body's guarded update (`forBreakBody`), in the context it needs. -/
def update? {C : Contract} {Γ : Ctx} (o : Blk C Γ) :
    Option (Option ((Δ : Ctx) × Prog C (.val .bool :: Γ) Δ)) :=
  (loop? o.2).map fun
    | ⟨Γ', _, ⟨_, .cons (.assignLocal _ _) (.cons (.ite _ t _) _)⟩⟩ =>
      if h : Γ' = .val .bool :: Γ then some ⟨_, h ▸ t⟩ else none
    | _ => none

/-- `c` in a `do` loop condition `!brk && (first || c)`. -/
def doCond? {C : Contract} {Γ : Ctx} (o : Blk C Γ) :
    Option (Val C (.val .bool :: .val .bool :: Γ) .bool) :=
  (loop? o.2).bind fun
    | ⟨Γ', .binop .and _ _ _ (.binop (p := q) .or _ _ _ c), _⟩ =>
      if h : Γ' = .val .bool :: .val .bool :: Γ then
        if hq : q = .bool then some (h ▸ hq ▸ c) else none else none
    | _ => none

/-! ## Checking a candidate (trusted, proof-carrying) -/

theorem slot_eq {srcΓ : Source.RCtx} {Γ : Ctx} (m : ContextMap srcΓ Γ) (i : Source.Idx srcΓ .bool)
    (hi : (m.slot i).1 = .val .bool) : m.slot i = ⟨.val .bool, boolSlot m i hi⟩ := by
  have key : ∀ (s : (u : LTy) × Idx Γ u) (h : s.1 = .val .bool),
      s = ⟨.val .bool, Eq.mp (congrArg (fun u => Idx Γ u) h) s.2⟩ := by
    intro s h; rcases s with ⟨_, _⟩; cases h; rfl
  exact key _ hi

def pair? {srcΓ : Source.RCtx} {Γ : Ctx} (m : ContextMap srcΓ Γ)
    (ia : Source.Idx srcΓ .bool × Source.Idx srcΓ .bool) : Option (Pair m) :=
  if hi : (m.slot ia.1).1 = .val .bool then if ha : (m.slot ia.2).1 = .val .bool then
    some ⟨ia.1, ia.2, hi, ha, slot_eq m ia.1 hi, slot_eq m ia.2 ha⟩ else none else none

/-- Accept when the input is the shape's Source statement and the output its
lowered program at the candidate parameters. -/
def checkShape {E : Source.Env} {returns : List Source.STy} {M l u : Bool} {srcΓ : Source.RCtx}
    {C : Contract} {Γ : Ctx} (input : Input E returns M l u srcΓ C Γ) (output : Blk C Γ)
    (k : Loops.Shape) (p : Pair input.map) (x : k.Extra E returns M u srcΓ C Γ) (names : Fresh) :
    Chk (Refines input output) :=
  (rstmtChk fuel input.stmt (k.source p x)).bind fun ⟨hs⟩ =>
    (progChk fuel output.2 (k.lowered p x names).2).map fun ⟨ho⟩ => ⟨by
      obtain ⟨embedding, h⟩ :=
        normalFamily_correct k (l := l) input.map p x names output (by exact ho)
      exact ⟨k.offset, embedding, (eq_of_heq (Sigma.mk.inj hs).2) ▸ h⟩⟩

/-- Try every normal-family shape. -/
def check {E : Source.Env} {returns : List Source.STy} {M l u : Bool} {srcΓ : Source.RCtx}
    {C : Contract} {Γ : Ctx} (input : Input E returns M l u srcΓ C Γ) (output : Blk C Γ) :
    Chk (Refines input output) := do
  let (ia, cond, tail, post) ← sourceParts? input.stmt
  let p ← pair? input.map ia
  let ns := progNames fuel output.2
  let n₀ := ns.headD (.user "")
  let n₁ := (ns.drop 1).headD n₀
  let n₂ := (ns.drop 2).headD n₀
  let tail := tail.getD ⟨_, .nil⟩
  let upd := (update? output).join
  checkShape input output .whileBreak p () ⟨n₀, n₁⟩ <|>
  checkShape input output .forBreak p (post, upd) ⟨n₀, n₀⟩ <|>
  checkShape input output .whileContinue p (n₁, tail) ⟨n₀, n₂⟩ <|>
  (match cond, doCond? output with
   | some d, some c => checkShape input output .doBreak p (n₀, d, c) ⟨n₁, n₁⟩
   | _, _ => none) <|>
  checkShape input output .whileReset p () ⟨n₀, n₁⟩ <|>
  checkShape input output .doContinue p (n₁, tail) ⟨n₀, n₀⟩

/-- **The loop-lowering validator.** -/
def loops : Validator where
  validate input output := (check input output).isSome
  sound input output accepted := by
    revert accepted
    cases check input output with
    | none => intro h; cases h
    | some h => intro _; exact h.down

end Solidity.Correctness.Lowering.Validate
