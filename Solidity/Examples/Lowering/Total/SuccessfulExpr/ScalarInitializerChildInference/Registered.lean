import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.ArithmeticInference.Steps
import Solidity.Correctness.Lowering.Total.CalleeInference

/-! Scalar initializers rooted in a registered call or a named struct construction:
kernel-checked Source successes and refusals at the production context and fuel. The toy
registry spells name arguments positionally; producer runs are hypotheses. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.Registered
open Source
open Solidity.Correctness.Lowering.Total
open Decode Decode.SuccessfulExpr CallSpellExt
open Decode.SuccessfulExpr.ScalarInitializerChildInference.Registered
open Decode.SuccessfulExpr.Capture (Outcome ScalarKind ScalarDeclResult)
open Decode.SuccessfulExpr.ScalarInitializerChildInference.Modular (initializer_refused)

private def u8 : STy := .int IntTy.u8
/-- `struct P { bool a; uint8 b; }` at file level. -/
private def S : Source.Ctx :=
  { env := (Syn.unit (.cons (.topPart (.struct "P" (.structMember (.elem .bool) "a")
      (.cons (.structMember (.elem (.int false 8 (by decide))) "b") .nil))) .nil)).env
    scope := none, locals := [] }
/-- Locals `x : bytes memory`, `p : bool`, `q : uint8`. -/
private def L : List (String × STy) := [("x", .bytes .memory), ("p", .bool), ("q", u8)]
private def P : STy := .struct .memory ⟨none, "P"⟩

private def names : List String → Syn (.list .expr)
  | [] => .nil
  | x :: xs => .cons (.ident x) (names xs)
/-- A registry entry spelling `#f(x, …)` on raw names as the Source call `g(x, …)`. -/
private def entry (f g : String) : CallSpelling :=
  ⟨f, fun raw => (raw.mapM fun e => match e with | RawExpr.name x => some x | _ => none).map fun xs => root g (names xs)⟩
/-- `#hash` is `keccak256`, `#mk` is the constructor of `P`. -/
private def R : Registry := [entry "#hash" "keccak256", entry "#mk" "P"]
private def T : Tables := tablesS

/-- Each listed name infers its local type at the fuel the root passes its position. -/
private theorem children (xs : List String) (σs : List STy)
    (each : (xs.zip σs).zipIdx.all (fun ((x, σ), i) =>
      (Typed.inferN ((names xs).nodes.length + 2 - i) (S.at L) (.ident x)).any (·.1 == σ)) = true)
    (arity : σs.length = xs.length) : Children (S.at L) (names xs) σs := by
  have args : ∀ ys, CalleeInference.argExprs (names ys) = ys.map Syn.ident := fun ys => by
    induction ys with
    | nil => simp [names, CalleeInference.argExprs]
    | cons y ys ih => simp [names, CalleeInference.argExprs, ih]
  refine ⟨by rw [args, List.length_map]; exact arity, fun i a σ ha hσ => ?_⟩
  rw [args, List.getElem?_map] at ha
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
  have member : ((x, σ), i) ∈ (xs.zip σs).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_zip_eq_some.mpr ⟨hx, hσ⟩)
  have h := List.all_eq_true.mp each _ member
  cases r : Typed.inferN ((names xs).nodes.length + 2 - i) (S.at L) (.ident x) with
  | none => simp [r] at h
  | some out =>
    obtain ⟨ρ, d⟩ := out
    simp only [r, Option.any_some, beq_iff_eq] at h
    subst h; exact ⟨d, rfl⟩

private def hashRoot : Syn .expr := root "keccak256" (names ["x"])
private def mkRoot : Syn .expr := root "P" (names ["p", "q"])
private def decl (k : ScalarKind) (a : Syn .expr) :=
  Source.StmtD.inferSimple S (k := .body) L (.declVar (.varDecl (.elem k.elem) none "z") (.some a))

/-- `bytes32 z = #hash(x)`: spelled `keccak256(x)`, inferred `bytes32`, declared. -/
example (C : Contract) [FreshNames] {sc locals next memo out locals1 next1 memo1}
    (run : captureExpr C (.call "#hash" [.name "x"]) sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    (memo1 = memo ∧ Outcome C (.call "#hash" [.name "x"]) locals next out locals1 next1) ∧
    Nonempty (Input T R C (.call "#hash" [.name "x"]) hashRoot) ∧
    (∃ d, Typed.infer (S.at L) hashRoot = some ⟨.bytes32, d⟩) ∧
    ∃ sd, decl (.bytes 32 (by decide)) hashRoot = some ⟨("z", .bytes32) :: L, sd⟩ := by
  obtain ⟨da, captured, ⟨carrier, inferred, verdict⟩, _⟩ :=
    scalarInit_builtin (T := T) (R := R) (b := .keccak256) (.bytes 32 (by decide)) S L "z" C run
      (c := entry "#hash" "keccak256") rfl rfl (children ["x"] [.bytes .memory] (by rfl) rfl)
      rfl rfl rfl false (fun _ => true) (fun _ => false)
  exact ⟨captured, carrier, ⟨_, inferred⟩, ScalarDeclResult.accepted verdict⟩

/-- The same root at `uint8 z`: the call infers, the declaration is refused. -/
example (C : Contract) [FreshNames] {sc locals next memo out locals1 next1 memo1}
    (run : captureExpr C (.call "#hash" [.name "x"]) sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1)) : decl (.integer IntTy.u8) hashRoot = none := by
  obtain ⟨_, _, ⟨_, _, verdict⟩, _⟩ :=
    scalarInit_builtin (T := T) (R := R) (b := .keccak256) (.integer IntTy.u8) S L "z" C run
      (c := entry "#hash" "keccak256") rfl rfl (children ["x"] [.bytes .memory] (by rfl) rfl)
      rfl rfl rfl false (fun _ => true) (fun _ => false)
  exact ScalarDeclResult.refused verdict

/-- The registry's spelling is the only one: no ordinary-call spelling of `#hash(x)` exists. -/
example (C : Contract) (t : Syn .expr) (h : ExprX T R (.call "#hash" [.name "x"]) t) :
    t = hashRoot :=
  (claimed_root (T := T) C (c := entry "#hash" "keccak256") rfl rfl).2.2 t h

/-- A claimed name whose entry refuses the raw arguments has no spelling at all. -/
example : Calls.expr T R (.call "#hash" [.num 1]) = none ∧
    ¬ ∃ t, ExprX T R (.call "#hash" [.num 1]) t :=
  RegisteredCalls.claimed_refused (c := entry "#hash" "keccak256") rfl rfl

/-- Wrong arity `#hash(x, x)`: the builtin rejects two arguments; so does the declaration. -/
example (k : ScalarKind) : Typed.infer (S.at L) (root "keccak256" (names ["x", "x"])) = none ∧
    decl k (root "keccak256" (names ["x", "x"])) = none :=
  have h := builtin_refused (b := .keccak256)
    (children ["x", "x"] [.bytes .memory, .bytes .memory] (by rfl) rfl) rfl rfl
  ⟨h, initializer_refused S L "z" (.elem k.elem) none h⟩

/-- A refused child `#hash(missing)` refuses the root at the child's own fuel. -/
example : Typed.infer (S.at L) (root "keccak256" (names ["missing"])) = none :=
  child_refused (i := 0) (a := .ident "missing") (by simp [names, CalleeInference.argExprs]) (by rfl)

/-- Internal callee, over any registry and context: the selected overload's return type decides `T z`. -/
example (C : Contract) [FreshNames] (S : Source.Ctx) (L : List (String × STy)) (k : ScalarKind)
    {R : Registry} {c raw ts σs d ps rs sc locals next memo out locals1 next1 memo1}
    (run : captureExpr C (.call "#f" raw) sc (locals, next) memo = .ok ((out, (locals1, next1)), memo1))
    (selected : R.lookup "#f" = some c) (spelled : c.spell raw = some (root "f" ts))
    (ch : Children (S.at L) ts σs)
    (hsel : ((S.at L).functions "f").filter (CalleeSelection.fits (S.at L) σs) = [d])
    (hsig : d.fnSig (S.at L).env = some (ps, rs)) :
    ScalarDeclResult k S L "z" (root "f" ts) ((STy.ret rs).implicit S.isBase S.mapFree k.ty) :=
  let ⟨_, _, ⟨_, _, verdict⟩, _⟩ := scalarInit_internal (T := T) k S L "z" C run selected spelled
    ch hsel hsig (fun _ => true) (fun _ => false)
  verdict

/-- Internal wrong arity or ambiguity: no singleton overload, so Source refuses the root. -/
example (Γ : Source.Ctx) {ts σs} (ch : Children Γ ts σs) (other : CalleeInference.NotOther Γ "f")
    (unselected : ∀ o, (Γ.functions "f").filter (CalleeSelection.fits Γ σs) ≠ [o]) :
    Typed.infer Γ (root "f" ts) = none := internal_refused ch other unselected

/-! ## Struct result at a scalar declaration -/

/-- `bool z = #mk(p, q)`: Source infers `P memory` and refuses the declaration. -/
example (C : Contract) (k : ScalarKind) :
    Nonempty (Input T R C (.call "#mk" [.name "p", .name "q"]) mkRoot) ∧
    (∃ d, Typed.infer (S.at L) mkRoot = some ⟨P, d⟩) ∧ decl k mkRoot = none :=
  let ⟨carrier, _, inferred, refused⟩ := scalarInit_struct_refused (T := T) (R := R) k S L "z" C
    (c := entry "#mk" "P") (raw := [.name "p", .name "q"]) rfl rfl
    (children ["p", "q"] [.bool, u8] (by rfl) rfl) rfl rfl rfl rfl
  ⟨carrier, ⟨_, inferred⟩, refused⟩

/-- Wrong arity `#mk(p)`: one argument for two members is refused before any declaration. -/
example (k : ScalarKind) : Typed.infer (S.at L) (root "P" (names ["p"])) = none ∧
    decl k (root "P" (names ["p"])) = none :=
  have h := struct_arity_refused (dn := ⟨none, "P"⟩) (children ["p"] [.bool] (by rfl) rfl) rfl rfl
    (fun fs hf => by cases hf; simp [names, CalleeInference.argExprs]; decide)
  ⟨h, initializer_refused S L "z" (.elem k.elem) none h⟩

/-- Member order matters: `#mk(q, p)` does not fit `(bool, uint8)`. -/
example : Typed.infer (S.at L) (root "P" (names ["q", "p"])) = none :=
  struct_refused (dn := ⟨none, "P"⟩) (children ["q", "p"] [u8, .bool] (by rfl) rfl) rfl rfl
    (fun fs hf => by cases hf; rfl)

/-- The producer reorders `P({b: q, a: p})` to declaration order `(p, q)`. -/
private theorem reordered (C : Contract)
    (fields : C.structFields "P" = [("a", .prim .bool), ("b", .prim .uint)]) :
    ordered C "P" ["b", "a"] [.name "q", .name "p"] = [.name "p", .name "q"] := by
  unfold ordered; rw [fields]; rfl

/-- `bool z = P({b: q, a: p})`: the hoist runs its callback on `P(p, q)`, the carrier is
`Input.named`, Source infers `P memory` from the reordered children and refuses `T z`. -/
example (C : Contract) [FreshNames] (rc : ElabRec C) (k : ScalarKind)
    (fields : C.structFields "P" = [("a", .prim .bool), ("b", .prim .uint)])
    {sc st st' m m' out}
    (run : hoistWith C rc (.named "P" ["b", "a"] [.name "q", .name "p"]) sc st m =
      .ok ((out, st'), m')) :
    rc.hoist (.call "P" [.name "p", .name "q"]) sc st m = .ok ((out, st'), m') ∧
    Nonempty (Input T R C (.named "P" ["b", "a"] [.name "q", .name "p"]) mkRoot) ∧
    (∃ d, Typed.infer (S.at L) mkRoot = some ⟨P, d⟩) ∧ decl k mkRoot = none := by
  obtain ⟨callback, carrier, _, inferred, refused⟩ :=
    scalarInit_named_refused (T := T) (R := R) (ts := names ["p", "q"]) k S L "z" C run rfl
      (by rw [reordered C fields]; exact .cons (.name "p") (.cons (.name "q") .nil))
      (children ["p", "q"] [.bool, u8] (by rfl) rfl) rfl rfl rfl rfl
  rw [reordered C fields] at callback
  exact ⟨callback, carrier, ⟨_, inferred⟩, refused⟩

/-- Under a claimed name the ordered arguments reach the registry: `#mk({b: q, a: p})` is
spelled `P(p, q)` and refused at a scalar declaration like the positional form. -/
example (C : Contract) [FreshNames] (rc : ElabRec C) (k : ScalarKind)
    (fields : C.structFields "#mk" = [("a", .prim .bool), ("b", .prim .uint)])
    {sc st st' m m' out}
    (run : hoistWith C rc (.named "#mk" ["b", "a"] [.name "q", .name "p"]) sc st m =
      .ok ((out, st'), m')) :
    Nonempty (Input T R C (.named "#mk" ["b", "a"] [.name "q", .name "p"]) mkRoot) ∧
      decl k mkRoot = none := by
  have order : ordered C "#mk" ["b", "a"] [.name "q", .name "p"] = [.name "p", .name "q"] := by
    unfold ordered; rw [fields]; rfl
  obtain ⟨_, _, refused⟩ := struct_decl_refused (g := "P") (dn := ⟨none, "P"⟩) S L k "z"
    (children ["p", "q"] [.bool, u8] (by rfl) rfl) rfl rfl rfl rfl
  exact ⟨(named_claimed (T := T) (R := R) C run (c := entry "#mk" "P") rfl
    (by rw [order]; rfl)).2, refused⟩

/-- A declared function's named call is reordered by the real normalizer before it reaches
the registry: `#mk({b: q, a: p})` becomes the claimed positional `#mk(p, q)`. -/
example : (RawExpr.named "#mk" ["b", "a"] [.name "q", .name "p"]).orderNamed
    [("#mk", { params := [("a", .prim .bool), ("b", .prim .uint)], body := [] })] =
      .ok (.call "#mk" [.name "p", .name "q"]) :=
  RegisteredAnnotation.orderNamed_selected _ "#mk" "#mk" _ _ _ _ rfl rfl
    (by simp [RawExpr.hasIncDec, RawExpr.any]) rfl

end Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.Registered
