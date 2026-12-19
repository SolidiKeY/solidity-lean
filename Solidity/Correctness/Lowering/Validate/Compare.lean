import Solidity.Correctness.Lowering.Loops.Family

/-!
# Proof-carrying comparison of lowered syntax

Partial decision procedures for equality on the fragments the loop validator
inspects: intrinsic `Prog`/`Stmt`/`Val`/`Simple` (declarations, local
assignments, `if`, `.auto` loops, Boolean literals, locals, unary and binary
operators) and resolved Source `RStmt`/`RItems`/`RExpr` (expressions, blocks,
the three loops, `break`, `continue`, assignment, identity-style conversion,
locals and Boolean literals). Each returns the equality it found as data
(`Option (PLift _)`), so no separate soundness lemma is needed; outside the
fragment, or when the terms differ, it returns `none` (refusal). Recursion is
on a fuel bound, so a closed comparison reduces in the kernel (`decide`).
Context indices that a constructor hides are compared too: results state
equality of the sigma pair (output context, term).
-/
namespace Solidity.Correctness.Lowering.Validate

/-- Checked equality: `some` carries the proof, `none` refuses. -/
abbrev Chk (P : Prop) := Option (PLift P)

def Chk.dec (P : Prop) [Decidable P] : Chk P := if h : P then some ⟨h⟩ else none

/-! ## Intrinsic fragment -/

def simpleChk {C : Contract} {Γ : Ctx} {p : PrimTy} : (a b : Simple C Γ p) → Chk (a = b)
  | .bool x, .bool y => (Chk.dec (x = y)).map fun ⟨h⟩ => ⟨h ▸ rfl⟩
  | .local i, .local j => (Chk.dec (i = j)).map fun ⟨h⟩ => ⟨h ▸ rfl⟩
  | _, _ => none

def valChk {C : Contract} {Γ : Ctx} : Nat → {p : PrimTy} → (a b : Val C Γ p) → Chk (a = b)
  | 0, _, _, _ => none
  | _ + 1, _, .simple a, .simple b => (simpleChk a b).map fun ⟨h⟩ => ⟨h ▸ rfl⟩
  | n + 1, _, .unop (p := p) o _ _ a, .unop (p := p') o' _ _ a' =>
    if hp : p = p' then if ho : o = o' then by
      subst hp ho
      exact (valChk n a a').map fun ⟨h⟩ => ⟨by subst h; rfl⟩
    else none else none
  | n + 1, _, .binop (p := p) o _ _ a b, .binop (p := p') o' _ _ a' b' =>
    if hp : p = p' then if ho : o = o' then by
      subst hp ho
      exact (valChk n a a').bind fun ⟨h⟩ => (valChk n b b').map fun ⟨h'⟩ =>
        ⟨by subst h h'; rfl⟩
    else none else none
  | _, _, _, _ => none

def optValChk {C : Contract} {Γ : Ctx} {p : PrimTy} (n : Nat) :
    (a b : Option (Val C Γ p)) → Chk (a = b)
  | none, none => some ⟨rfl⟩
  | some a, some b => (valChk n a b).map fun ⟨h⟩ => ⟨h ▸ rfl⟩
  | _, _ => none

mutual

/-- Statements with possibly different output contexts. -/
def stmtChk {C : Contract} : Nat → {Γ Δ Δ' : Ctx} → (a : Stmt C Γ Δ) → (b : Stmt C Γ Δ') →
    Chk ((⟨Δ, a⟩ : (Δ : Ctx) × Stmt C Γ Δ) = ⟨Δ', b⟩)
  | 0, _, _, _, _, _ => none
  | n + 1, _, _, _, .assignLocal (p := p) i v, .assignLocal (p := p') i' v' =>
    if hp : p = p' then by
      subst hp
      exact (Chk.dec (i = i')).bind fun ⟨hi⟩ => (valChk n v v').map fun ⟨hv⟩ =>
        ⟨by subst hi hv; rfl⟩
    else none
  | n + 1, _, _, _, .declLocal p x v, .declLocal p' x' v' =>
    if hp : p = p' then if hx : x = x' then by
      subst hp hx
      exact (optValChk n v v').map fun ⟨h⟩ => ⟨by subst h; rfl⟩
    else none else none
  | n + 1, _, _, _, .ite c t e, .ite c' t' e' =>
    (valChk n c c').bind fun ⟨hc⟩ => (progChk n t t').bind fun ⟨ht⟩ =>
      (progChk n e e').map fun ⟨he⟩ => ⟨by subst hc; cases ht; cases he; rfl⟩
  | n + 1, _, _, _, .loop .auto c body, .loop .auto c' body' =>
    (valChk n c c').bind fun ⟨hc⟩ => (progChk n body body').map fun ⟨hb⟩ =>
      ⟨by subst hc; cases hb; rfl⟩
  | _ + 1, _, _, _, _, _ => none

/-- Programs with possibly different output contexts. -/
def progChk {C : Contract} : Nat → {Γ Δ Δ' : Ctx} → (a : Prog C Γ Δ) → (b : Prog C Γ Δ') →
    Chk ((⟨Δ, a⟩ : Blk C Γ) = ⟨Δ', b⟩)
  | 0, _, _, _, _, _ => none
  | _ + 1, _, _, _, .nil, .nil => some ⟨rfl⟩
  | n + 1, _, _, _, .cons s P, .cons s' P' =>
    (stmtChk n s s').bind fun ⟨hs⟩ => by
      cases hs
      exact (progChk n P P').map fun ⟨hp⟩ => ⟨by cases hp; rfl⟩
  | _ + 1, _, _, _, _, _ => none

end

/-! ## Source fragment -/

def sidxChk : {Γ : Source.RCtx} → {τ : Source.STy} → (i j : Source.Idx Γ τ) → Chk (i = j)
  | _, _, .here, .here => some ⟨rfl⟩
  | _, _, .there i, .there j => (sidxChk i j).map fun ⟨h⟩ => ⟨h ▸ rfl⟩
  | _, _, _, _ => none

/-- Expressions with possibly different types (the type index is compared too). -/
def rexprChk {E : Source.Env} {Γ : Source.RCtx} : Nat → {τ τ' : Source.STy} →
    (a : Source.RExpr E Γ τ) → (b : Source.RExpr E Γ τ') →
    Chk ((⟨τ, a⟩ : (τ : Source.STy) × Source.RExpr E Γ τ) = ⟨τ', b⟩)
  | 0, _, _, _, _ => none
  | _ + 1, _, _, .bool x, .bool y => (Chk.dec (x = y)).map fun ⟨h⟩ => ⟨h ▸ rfl⟩
  | _ + 1, _, _, .local (τ := τ) i, .local (τ := τ') j =>
    if hτ : τ = τ' then by
      subst hτ
      exact (sidxChk i j).map fun ⟨h⟩ => ⟨h ▸ rfl⟩
    else none
  | n + 1, τ, τ', .conv e _, .conv e' _ =>
    if hτ : τ = τ' then by
      subst hτ
      exact (rexprChk n e e').map fun ⟨h⟩ => ⟨by cases h; rfl⟩
    else none
  | n + 1, _, _, .assign (.local i) e, .assign (.local i') e' =>
    (rexprChk n e e').bind fun ⟨he⟩ => by
      cases he
      exact (sidxChk i i').map fun ⟨hi⟩ => ⟨by subst hi; rfl⟩
  | _ + 1, _, _, _, _ => none

/-- Same-type comparison. -/
def rexprEq {E : Source.Env} {Γ : Source.RCtx} {τ : Source.STy} (n : Nat)
    (a b : Source.RExpr E Γ τ) : Chk (a = b) :=
  (rexprChk n a b).map fun ⟨h⟩ => ⟨eq_of_heq (Sigma.mk.inj h).2⟩

def roptExprChk {E : Source.Env} {Γ : Source.RCtx} (n : Nat) :
    (a b : Source.ROptExpr E Γ) → Chk (a = b)
  | .none, .none => some ⟨rfl⟩
  | .some e, .some e' => (rexprChk n e e').map fun ⟨h⟩ => ⟨by cases h; rfl⟩
  | _, _ => none

def roptBoolChk {E : Source.Env} {Γ : Source.RCtx} (n : Nat) :
    (a b : Source.ROptBool E Γ) → Chk (a = b)
  | .none, .none => some ⟨rfl⟩
  | .some c, .some c' => (rexprEq n c c').map fun ⟨h⟩ => ⟨h ▸ rfl⟩
  | _, _ => none

mutual

def rstmtChk {E : Source.Env} {R : List Source.STy} {M : Bool} : Nat → {k : Source.SCtx} →
    {Γ Δ Δ' : Source.RCtx} → (a : Source.RStmt E R M k Γ Δ) → (b : Source.RStmt E R M k Γ Δ') →
    Chk ((⟨Δ, a⟩ : (Δ : Source.RCtx) × Source.RStmt E R M k Γ Δ) = ⟨Δ', b⟩)
  | 0, _, _, _, _, _, _ => none
  | n + 1, _, _, _, _, .expr e, .expr e' =>
    (rexprChk n e e').map fun ⟨h⟩ => ⟨by cases h; rfl⟩
  | n + 1, _, _, _, _, .block b, .block b' =>
    (ritemsChk n b b').map fun ⟨h⟩ => ⟨by cases h; rfl⟩
  | n + 1, _, _, _, _, .whileLoop c s, .whileLoop c' s' =>
    (rexprEq n c c').bind fun ⟨hc⟩ => (rstmtChk n s s').map fun ⟨hs⟩ =>
      ⟨by subst hc; cases hs; rfl⟩
  | n + 1, _, _, _, _, .doWhile s c, .doWhile s' c' =>
    (rexprEq n c c').bind fun ⟨hc⟩ => (rstmtChk n s s').map fun ⟨hs⟩ =>
      ⟨by subst hc; cases hs; rfl⟩
  | n + 1, _, _, _, _, .forLoop i c p s, .forLoop i' c' p' s' =>
    (rstmtChk n i i').bind fun ⟨hi⟩ => by
      cases hi
      exact (roptBoolChk n c c').bind fun ⟨hc⟩ => (roptExprChk n p p').bind fun ⟨hp⟩ =>
        (rstmtChk n s s').map fun ⟨hs⟩ => ⟨by subst hc hp; cases hs; rfl⟩
  | _ + 1, _, _, _, _, .brk, .brk => some ⟨rfl⟩
  | _ + 1, _, _, _, _, .cont, .cont => some ⟨rfl⟩
  | _ + 1, _, _, _, _, _, _ => none

def ritemsChk {E : Source.Env} {R : List Source.STy} {M : Bool} : Nat → {k : Source.SCtx} →
    {Γ Δ Δ' : Source.RCtx} → (a : Source.RItems E R M k Γ Δ) → (b : Source.RItems E R M k Γ Δ') →
    Chk ((⟨Δ, a⟩ : (Δ : Source.RCtx) × Source.RItems E R M k Γ Δ) = ⟨Δ', b⟩)
  | 0, _, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, .nil, .nil => some ⟨rfl⟩
  | n + 1, _, _, _, _, .stmt s P, .stmt s' P' =>
    (rstmtChk n s s').bind fun ⟨hs⟩ => by
      cases hs
      exact (ritemsChk n P P').map fun ⟨hp⟩ => ⟨by cases hp; rfl⟩
  | _ + 1, _, _, _, _, _, _ => none

end

end Solidity.Correctness.Lowering.Validate
