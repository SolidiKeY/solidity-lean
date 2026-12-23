import Solidity.Syntax.Elab.MeasureV3.StructLiterals

/-! The inequalities a syntax potential needs at the generic call tail.

Everything here is raw syntax: the shapes the tail's arms request and the
structure `CallTailBounds` of inequalities between a potential at such a shape
and at the call. No knot, reached state or `CallTailBelow` is mentioned.

`R e e'` relates an expression to what hoisting may return for it; a request
that repeats a returned expression is bounded only for related ones. Taking
`R := fun _ _ => True` asks the inequalities for every output. -/
namespace Solidity.ElabAgree.HoistCallTailDecreases
open Semantics ElabV2 ElabV3.StructLiterals

/-- What a capture of a hoisted `a` holds: a name, or the hoisted value. -/
abbrev Output (R : RawExpr → RawExpr → Prop) (a b : RawExpr) : Prop := (∃ x, b = .name x) ∨ R a b

/-- Call arguments after preparation: each is a source argument, or the
capture of one. Preparing no argument returns none. -/
def Prepared (R : RawExpr → RawExpr → Prop) (args args' : List RawExpr) : Prop :=
  ∀ b ∈ args', b ∈ args ∨ ∃ a ∈ args, Output R a b

/-- The operands structural hoisting enters; calls and compound assignments enter none. -/
def operands : RawExpr → List RawExpr
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a | .assign _ a => [a]
  | .index a b | .binop _ a b => [a, b]
  | .ternary a b c | .modular _ a b c => [a, b, c]
  | _ => []

/-- The multiplication loop written for a checked power whose failure data is kept. -/
def powerBlock (T : RawTy) (r i : String) (a b : RawExpr) : List RawStmt :=
  [.decl T r (some (.num 1)),
   .ite (.binop .le a (.num 1))
     [.assign (.name r) (.ternary (.binop .eqB b (.num 0)) (.num 1) a)]
     [.ite (.binop .lt b (.num 256)) []
        [.revertRaw (.bytesLit ((encodePanic 0x11).map UInt8.toNat))],
      .decl (.named "uint") i (some (.num 0)),
      .whileLoop {} (.binop .lt (.name i) b)
        [.assign (.name r) (.binop .mul (.name r) a),
         .assign (.name i) (.binop .add (.name i) (.num 1))]]]

/-- The statements the arm of a structural node writes itself. -/
inductive Generated (R : RawExpr → RawExpr → Prop) : RawExpr → RawStmt → Prop
  | power {a b a' b' s} (T : RawTy) (r i : String) : Output R a a' → Output R b b' →
      s ∈ powerBlock T r i a' b' → Generated R (.binop .pow a b) s
  | shortCircuit {op a b a' s} (x : String) : op.shortCircuits = true → R a a' →
      s ∈ [.decl (.named "bool") x (some a'),
        .ite (if op == .and then .name x else .unop .not (.name x)) [.assign (.name x) b] []] →
      Generated R (.binop op a b) s
  | ternary {c a b c' s} (T : RawTy) (x : String) : R c c' →
      s ∈ [.declMemory T x none, .decl T x none,
        .ite c' [.assign (.name x) a] [.assign (.name x) b]] → Generated R (.ternary c a b) s
  | assign {l r r'} : Output R r r' → Generated R (.assign l r) (.assign l r')
  | opAssign (op l r) : Generated R (.opAssign op l r) (.opAssign op l r)

/-- The recursive entries that hoisting an expression may request: its
outermost calls, a named construction's reordered call, and the statements of
its structural nodes. -/
inductive Requests (C : Contract) (R : RawExpr → RawExpr → Prop) : RawExpr → Call → Prop
  | call (f args) : Requests C R (.call f args) (.hoist (.call f args))
  | named (f ns args) : Requests C R (.named f ns args) (.hoist (.call f
      (((C.structFields f).map (·.1)).map fun g => (lookupBy g (ns.zip args)).getD (.num 0))))
  | operand {e a i} : a ∈ operands e → Requests C R a i → Requests C R e i
  | generated {e s} : Generated R e s → Requests C R e (.stmt s)

/-- `f(args…)` calls the function value `h` on `rest`: through the reserved
name, or through a local `f` no declared function shadows. -/
def Callee (sc : ElabScope) (f : String) (args : List RawExpr) (h : RawExpr)
    (rest : List RawExpr) : Prop :=
  (f = callValueName ∧ args = h :: rest) ∨
    (sc.funs.all (·.1 != f) = true ∧ h = .name f ∧ rest = args)

/-- The dispatch of a memory-returning function value over its candidates. -/
def dispatchTree (tag : RawExpr) (as : List RawExpr) (dst : String) (fail : RawStmt)
    (cands : List (String × Nat)) : RawStmt :=
  cands.foldr (fun (g, t) rest => .ite (.binop .eqB tag (.num t))
    [.assign (.name dst) (.call g as)] [rest]) fail

/-- **The inequalities of the call tail** for a potential `p`, one field per
kind of request, always against the requesting call at the same scope.
`argument`, `callRet`, `lateCopy` and the struct fields quantify over every
callee name, not only those whose route makes the request, so a rank that
separates the routes is asked slightly more than needed. -/
structure CallTailBounds (C : Contract) (R : RawExpr → RawExpr → Prop)
    (p : Call → ElabScope → Nat) : Prop where
  /-- Hoisting an argument: conversions, declared calls, a `.push` receiver. -/
  argument : ∀ sc f args a i, a ∈ args → Requests C R a i →
    p i sc < p (.hoist (.call f args)) sc
  /-- A scalar or reference call result. This is the one place where the tail
  requests a `.callRet`: at the source arguments through a function value, at
  the prepared ones for a declared function. -/
  callRet : ∀ sc f args args' res w resNew, Prepared R args args' →
    p (.callRet f args' res w false false resNew false) sc < p (.hoist (.call f args)) sc
  /-- The copy of a reference argument that the source-order schedule runs last. -/
  lateCopy : ∀ sc f args T y x,
    p (.stmt (.declMemory T y (some (.name x)))) sc < p (.hoist (.call f args)) sc
  structCapture : ∀ sc f args a n m y, a ∈ args →
    p (.stmt (capture n (m, a) y)) sc < p (.hoist (.call f args)) sc
  structWrite : ∀ sc f args values x s,
    (values = args ∨ ∃ ys : List String, values = ys.map .name) → s ∈ writes C f values x →
    p (.stmt s) sc < p (.hoist (.call f args)) sc
  /-- The storage alias a `.push()` receiver leaves, at its hoisted base. -/
  push : ∀ sc b b' T x, R b b' → p (.stmt (.declStoragePush T x b')) sc <
    p (.hoist (.call callValueName [.field b "push"])) sc
  redirect : ∀ sc g rest, sc.funs.any (·.1 == g) = true →
    p (.hoist (.call g rest)) sc < p (.hoist (.call callValueName (.name g :: rest))) sc
  dispatchCapture : ∀ sc f args h rest, Callee sc f args h rest → ∀ T y e s,
    (e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) →
    s ∈ [.decl T y (some e), .declMemory T y (some e), .declStorage T y (some e),
      .declMemory T y none] → p (.stmt s) sc < p (.hoist (.call f args)) sc
  dispatchTree : ∀ sc f args h rest, Callee sc f args h rest →
    ∀ tag dst fail (ys : List String) cands, (tag = h ∨ ∃ t, tag = .name t) →
    ys.length = rest.length → cands.length ≤ C.funs.length →
    (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) →
    fail ∈ [.revert, .revertRaw (.bytesLit ((encodePanic 0x51).map UInt8.toNat))] →
    p (.stmt (dispatchTree tag (ys.map .name) dst fail cands)) sc <
      p (.hoist (.call f args)) sc

end Solidity.ElabAgree.HoistCallTailDecreases
