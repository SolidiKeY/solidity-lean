import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.CalleeInference
import Solidity.Correctness.Lowering.Total.ArithmeticInference.Steps

/-! Kernel-checked scalar initializers rooted in an unregistered call: alias-selected `f(true)`
and builtin `keccak256(x)` accepted and refused by kind; several returns, unknown, ambiguous and
arity-mismatched callees, a refused child; capture runs and annotated children. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.Call

open Solidity.Correctness.Lowering.Total Solidity.Correctness.Lowering.Total.Decode
open Solidity.Correctness.Lowering.Total.Decode.Callee
open Solidity.Correctness.Lowering.Total.CalleeSelection
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference.Call
open Source (STy Syn Typed)

def u256 : STy := .int Source.IntTy.u256
def tru : RawExpr × Syn .expr := (.bool true, .lit (.bool true))
def x : RawExpr × Syn .expr := (.name "x", .ident "x")
/-- `function f(bool p) internal returns (uint r) {}`. -/
def fn : FunDecl :=
  { sourceDecl := some { name := "f", callable := .local .internalFn },
    params := [("p", .prim .bool)], rets := [("r", .prim .uint)], body := [] }
/-- The production context of contract `C` over an assembled unit. -/
def ctx (u : Syn .unit) : Source.Ctx := { env := u.env, scope := some "C", locals := [] }
/-- An empty unit, and the locals `bytes memory x`. -/
def local1 : Source.Ctx := { env := (Syn.unit .nil).env, scope := none, locals := [] }
def locals : List (String × STy) := [("x", .bytes .memory)]

/-- One argument: its single named equation, at the predecessor fuel of `Typed.infer`. -/
theorem one {Γ : Source.Ctx} {p : RawExpr × Syn .expr} {σ : STy}
    (child : ∃ d, Typed.inferN ((spelled [p]).nodes.length + 2) Γ p.2 = some ⟨σ, d⟩) :
    Children Γ (listFuel [p]) [p] [σ] :=
  Children.atInfer rfl fun i a τ hi hτ => by
    rcases i with _ | i
    · simp at hi hτ; subst hi hτ; exact child
    · simp at hi

/-- The unregistered root has the producer carrier at its canonical spelling. -/
example (C : Contract) : Nonempty (Input tablesS [] C (.call "f" [.bool true]) (root "f" [tru])) :=
  root_input C "f" [tru] rfl fun i => by
    obtain ⟨i, hi⟩ := i
    have : i = 0 := by simpa [tru] using hi
    subst this; exact .existing (.bool true)

/-- Alias resolution of `f(true)` in the assembled scope, for any declared kind `k`. -/
theorem f_true (k : ScalarKind) (z : String) {u}
    (hu : Callee.withFunctions tablesS [] "C" .nil [("f_0", fn)] = some u) :
    (∃ d, Typed.infer (ctx u) (root "f" [tru]) = some ⟨u256, d⟩) ∧
    ScalarDeclResult k (ctx u) [] z (root "f" [tru]) (u256.implicit (ctx u).isBase (ctx u).mapFree k.ty) := by
  obtain ⟨rs, slots, inferred, result⟩ :=
    alias_initializer k (ctx u) [] z (a := "f_0") (index := 0) (σs := [.bool]) (args := [tru])
      (source := { name := "f", callable := .local .internalFn }) hu rfl rfl rfl rfl rfl
      (by decide) rfl rfl (.cons ⟨.bool, .bool, rfl, rfl, rfl, .bool⟩ .nil) rfl
      (fun j e s hj hne hs hn => by
        rcases j with _ | j
        · exact absurd rfl hne
        · simp at hj)
      (fun p hp => by cases hp) (one ⟨_, rfl⟩)
  cases slots_unique slots (.cons ⟨.uint, .int false 256 (by decide), rfl, rfl, rfl, .uint _ rfl⟩ .nil)
  exact ⟨inferred, result⟩

/-- Success: `uint256 z = f(true)` is accepted with head `z : uint256`. -/
example {u} (hu : Callee.withFunctions tablesS [] "C" .nil [("f_0", fn)] = some u) :
    ∃ sd, Source.StmtD.inferSimple (ctx u) (k := .body) []
      (.declVar (.varDecl (.elem (ScalarKind.integer Source.IntTy.u256).elem) none "z")
        (.some (root "f" [tru]))) = some ⟨[("z", u256)], sd⟩ :=
  ScalarDeclResult.accepted (f_true (.integer Source.IntTy.u256) "z" hu).2

/-- Refusal: the same inferred call does not convert to `bool`. -/
example {u} (hu : Callee.withFunctions tablesS [] "C" .nil [("f_0", fn)] = some u) :
    Source.StmtD.inferSimple (ctx u) (k := .body) []
      (.declVar (.varDecl (.elem ScalarKind.boolean.elem) none "z") (.some (root "f" [tru]))) = none :=
  ScalarDeclResult.refused (f_true .boolean "z" hu).2

variable {Γ : Source.Ctx} {d d' : Source.Decl} {ps : List STy} (S : Source.Ctx)

/-- A single scalar return is the root's type: `STy.ret [bool] = bool`. -/
example (hsel : (Γ.functions "g").filter (fits Γ [.bool]) = [d])
    (hsig : d.fnSig Γ.env = some (ps, [.bool])) :
    ∃ dt, Typed.infer Γ (root "g" [tru]) = some ⟨.bool, dt⟩ :=
  let ⟨_, _, h⟩ := inferN_internal (one (p := tru) ⟨_, rfl⟩) hsel hsig
  ⟨_, (infer_root Γ "g" [tru]).trans h⟩

/-- The annotated root keeps the annotated child, with its own mode, at slot 0 of its list. -/
example {a : Syn .expr} (dx : Typed Γ a .bool)
    (hsel : (Γ.functions "g").filter (fits Γ [.bool]) = [d])
    (hsig : d.fnSig Γ.env = some (ps, [.bool])) (c : AnnotatedExpr.Expr Γ.env Γ.tys .bool)
    (term : c.term = dx.toR) : ∃ e : AnnotatedExpr.Expr Γ.env Γ.tys .bool,
      e.term = (typedCall (.cons dx .nil) hsel hsig).toR ∧ e.at [0, 0] = some ⟨.bool, c⟩ :=
  let ⟨t, _, at0⟩ := internal_annotation (.cons dx .nil) hsel hsig true (.cons c .nil)
    (by cases c; cases term; rfl)
  ⟨_, t, (at0 [0]).trans (AnnotatedExpr.Args.cons_head c .nil)⟩

/-- Refusal: two returns at a scalar declaration, although the call itself infers. -/
example (hsel : ((S.at []).functions "g").filter (fits (S.at []) [.bool]) = [d])
    (hsig : d.fnSig (S.at []).env = some (ps, [.bool, u256])) :
    Source.StmtD.inferSimple S (k := .body) []
      (.declVar (.varDecl (.elem ScalarKind.boolean.elem) none "z") (.some (root "g" [tru]))) = none :=
  internal_returns_refused .boolean S [] "z" (one ⟨_, rfl⟩) hsel hsig (by decide)

/-- Refusals: two accepting overloads; candidates of two parameters for one argument. -/
example (several : (Γ.functions "g").filter (fits Γ [.bool]) = [d, d'])
    (other : CalleeInference.NotOther Γ "h")
    (two : ∀ o ∈ Γ.functions "h", ∀ ps rs, o.fnSig Γ.env = some (ps, rs) → ps.length = 2) :
    Typed.infer Γ (root "g" [tru]) = none ∧ Typed.infer Γ (root "h" [tru]) = none :=
  ⟨(infer_root Γ "g" [tru]).trans (ambiguous_refused (one ⟨_, rfl⟩) several),
    (infer_root Γ "h" [tru]).trans (arity_refused (one ⟨_, rfl⟩) other
      fun o ho ps rs sig h => by rw [two o ho ps rs sig] at h; cases h)⟩

/-- Refusals: an unknown function and the declaration reading it; an unresolved child `x`. -/
example : Typed.infer local1 (root "nope" [tru]) = none ∧
    Source.StmtD.inferSimple local1 (k := .body) []
      (.declVar (.varDecl (.elem ScalarKind.boolean.elem) none "z") (.some (root "nope" [tru]))) = none ∧
    Typed.infer local1 (root "g" [x]) = none :=
  have h := (infer_root local1 "nope" [tru]).trans (unknown_refused rfl)
  ⟨h, Decode.SuccessfulExpr.ScalarInitializerChildInference.Tuple.decl_child_refused
      .boolean local1 [] "z" h,
    (infer_root local1 "g" [x]).trans (child_refused (i := 0) (a := .ident "x") rfl rfl)⟩

/-- The builtin root: `keccak256(x)` over `bytes memory x`, argument converted implicitly. -/
theorem keccak (k : ScalarKind) (z : String) :
    (∃ d, Typed.infer (local1.at locals) (root "keccak256" [x]) = some ⟨.bytes32, d⟩) ∧
    ScalarDeclResult k local1 locals z (root "keccak256" [x])
      (STy.bytes32.implicit local1.isBase local1.mapFree k.ty) := by
  obtain ⟨⟨da, h⟩, result⟩ := builtin_initializer k local1 locals z (f := "keccak256") (b := .keccak256)
    (σs := [.bytes .memory]) (one (p := x) ⟨_, rfl⟩) rfl rfl rfl
  exact ⟨⟨_, h⟩, result⟩

/-- Success: `bytes32 z = keccak256(x)`; refusal: `bool z = keccak256(x)`. -/
example : (∃ sd, Source.StmtD.inferSimple local1 (k := .body) locals
      (.declVar (.varDecl (.elem (ScalarKind.bytes 32 (by decide)).elem) none "z")
        (.some (root "keccak256" [x]))) = some ⟨("z", .bytes32) :: locals, sd⟩) ∧
    Source.StmtD.inferSimple local1 (k := .body) locals
      (.declVar (.varDecl (.elem ScalarKind.boolean.elem) none "z")
        (.some (root "keccak256" [x]))) = none :=
  ⟨ScalarDeclResult.accepted (keccak (.bytes 32 (by decide)) "z").2,
    ScalarDeclResult.refused (keccak .boolean "z").2⟩

/-- Refusal: `keccak256(true)` has no builtin result type. -/
example : Typed.infer local1 (root "keccak256" [tru]) = none :=
  (infer_root local1 "keccak256" [tru]).trans
    (builtin_refused (b := .keccak256) (σs := [.bool]) (one ⟨_, rfl⟩) rfl rfl)

/-- Actual capture runs of the unchanged builtin and internal initializers. -/
example [FreshNames] (C : Contract) {sc ec next memo out ec1 next1 memo1 out' ec2 next2 memo2}
    (hsel : ((S.at []).functions "g").filter (fits (S.at []) [.bool]) = [d])
    (hsig : d.fnSig (S.at []).env = some (ps, [.bool]))
    (run : captureExpr C (.call "keccak256" [.name "x"]) sc (ec, next) memo =
      .ok ((out, (ec1, next1)), memo1))
    (run' : captureExpr C (.call "g" [.bool true]) sc (ec, next) memo =
      .ok ((out', (ec2, next2)), memo2)) :
    (memo1 = memo ∧ CaptureResult (.bytes 32 (by decide)) local1 locals "z" C
      (.call "keccak256" [.name "x"]) (root "keccak256" [x]) .bytes32 ec next out ec1 next1) ∧
    (memo2 = memo ∧ CaptureResult .boolean S [] "z" C (.call "g" [.bool true]) (root "g" [tru])
      .bool ec next out' ec2 next2) :=
  ⟨capture_builtin (.bytes 32 (by decide)) local1 locals "z" C (b := .keccak256)
      (σs := [.bytes .memory]) (one (p := x) ⟨_, rfl⟩) rfl rfl rfl run,
    capture_internal .boolean S [] "z" C (one (p := tru) ⟨_, rfl⟩) hsel hsig run'⟩

/-- The annotated builtin root leaves its argument container's modes untouched. -/
example {f ts σs b τ feature} (da : Source.TypedArgs Γ ts σs) (hr : Γ.resolve f = some (.builtin b))
    (hst : b.status = .admitted feature) (hτ : b.callTy Γ.isBase Γ.mapFree σs = some τ)
    (c : AnnotatedExpr.Args Γ.env Γ.tys σs) (term : c.term = da.toR) :
    (AnnotatedExpr.Expr.builtin false b c hτ).mode.child 0 = c.mode :=
  (builtin_annotation da hr hst hτ false c term).2.2

end Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.Call
