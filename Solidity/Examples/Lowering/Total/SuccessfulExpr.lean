import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Source.Value

/-! Concrete Source inference checks for effects and arrays. These are model
checks, not producer completeness or external EVM validation. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr
open Source

private def Γ : Source.Ctx :=
  { env := (Syn.unit .nil).env, scope := none, locals := [("x", .int IntTy.u256), ("b", .bool)] }
private def ty (e : Syn .expr) : Option STy := (Typed.infer Γ e).map (·.1)
/-- The exact successful inference equation used by the positive checks. -/
private abbrev InfersAs (n : Nat) (Γ : Source.Ctx) (e : Syn .expr) (τ : STy) :=
  ∃ d, Typed.inferN n Γ e = some ⟨τ, d⟩
private def one : Syn .expr := .lit (.num (.dec 1 0 0))
private abbrev indexOne (x : String) : Syn .expr := .index (.ident x) (.some one)
-- Numeric locals accept prefix and suffix forms; booleans and rvalues are refused.
#guard ty (.unaryPrefix .inc (.ident "x")) = some (.int IntTy.u256)
#guard ty (.unarySuffix .dec (.ident "x")) = some (.int IntTy.u256)
#guard ty (.unarySuffix .inc (.ident "b")) = none
#guard ty (.unaryPrefix .inc one) = none
#guard ty (.unaryPrefix .delete (.ident "x")) = some (.tuple [])
-- Allocation accepts an integer size and refuses a boolean size.
private abbrev newUintArray (n : Syn .expr) : Syn .expr := .call (.new (.array (.elem (.int false 256 (by decide))) .none)) (.positional (.cons n .nil))
#guard ty (newUintArray one) = some (.array .memory (.int IntTy.u256) none)
#guard ty (newUintArray (.lit (.bool true))) = none
#guard ty (.cond (.lit (.bool true)) (.ident "x") (.lit (.bool false))) = none
-- Inline arrays require a common one-word element type.
#guard ty (.inlineArray (.ident "x") (.cons one .nil)) =
  some (.array .memory (.int IntTy.u256) (some 2))
#guard ty (.inlineArray (.ident "x") (.cons (.lit (.bool true)) .nil)) = none

open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
-- Apply each exported family to a concrete Source inference problem.
example : InfersAs 3 Γ (.unaryPrefix .inc (.ident "x")) (.int IntTy.u256) := ⟨_, inferN_preInc rfl rfl⟩
example : InfersAs 3 Γ (.unaryPrefix .dec (.ident "x")) (.int IntTy.u256) := ⟨_, inferN_preDec rfl rfl⟩
example : InfersAs 3 Γ (.unarySuffix .inc (.ident "x")) (.int IntTy.u256) := ⟨_, inferN_suffix .inc rfl rfl⟩
example : Typed.inferN 3 Γ (.unarySuffix .inc (.ident "b")) = none :=
  inferN_suffix_refused .inc rfl rfl
example : InfersAs 3 Γ (.unaryPrefix .delete (.ident "x")) (.tuple []) := ⟨_, inferN_delete rfl rfl rfl⟩
example : InfersAs 3 Γ (.inlineArray (.ident "x") (.cons one .nil)) (.array .memory (.int IntTy.u256) (some 2)) :=
  ⟨_, inferN_inlineArray (τs := [.rational (NumLit.dec 1 0 0).value]) rfl rfl rfl rfl rfl⟩
example : InfersAs 3 Γ (newUintArray one) (.array .memory (.int IntTy.u256) none) := ⟨_, inferN_newArray rfl rfl rfl rfl⟩
-- Assignment effects use real local lvalues and preserve refusal boundaries.
example : InfersAs 3 Γ (.assign .assign (.ident "x") one) (.int IntTy.u256) := ⟨_, inferN_assign rfl rfl rfl rfl⟩
example : InfersAs 3 Γ (.assign .add (.ident "x") one) (.int IntTy.u256) := ⟨_, inferN_compound .add (by decide) rfl rfl rfl⟩
#guard ty (.assign .assign (.ident "x") (.lit (.bool true))) = none
#guard ty (.assign .assign one one) = none
-- Compound typing admits zero; this is not a claim of runtime success.
#guard ty (.assign .div (.ident "x") (.lit (.num (.dec 0 0 0)))) = some (.int IntTy.u256)
private def copyΓ : Source.Ctx := {Γ with locals :=
  [("xs", .array .storage (.array .storage (.int IntTy.u256) none) none),
   ("ys", .array .memory (.int IntTy.u256) none)]}
example : InfersAs 4 copyΓ (.assign .assign (indexOne "xs") (.ident "ys")) (.array .storage (.int IntTy.u256) none) := ⟨_, inferN_assignCopy rfl rfl rfl rfl rfl⟩
example : InfersAs 3 copyΓ (indexOne "ys") (.int IntTy.u256) := ⟨_, inferN_indexArray rfl rfl rfl rfl⟩
#guard (Typed.infer copyΓ (.index (.ident "ys") (.some (.lit (.bool true))))).isNone
#guard ty (.index (.inlineArray (.ident "x") .nil) (.some one)) = none

example : InfersAs 4 copyΓ (.index (.ident "ys") (.some (.addSub .add one one))) (.int IntTy.u256) :=
  ⟨_, inferN_indexArray rfl rfl rfl rfl⟩
private def mapΓ : Source.Ctx := {Γ with locals := [("m", .mapping (.int IntTy.u256) .bool)]}
example : InfersAs 3 mapΓ (indexOne "m") (.bool) := ⟨_, inferN_indexMapping rfl rfl rfl⟩
#guard (Typed.infer mapΓ (.index (.ident "m") (.some (.lit (.bool true))))).isNone
example : InfersAs 3 {mapΓ with locals := [("m", .mapping .bool .bool)]}
    (.index (.ident "m") (.some (.lit (.bool true)))) (.bool) :=
  ⟨_, inferN_indexMapping rfl rfl rfl⟩

private def bytesΓ : Source.Ctx := {Γ with locals :=
  [("bs", .bytes .memory), ("b2", .fixedBytes 2 (by decide)), ("b1", .fixedBytes 1 (by decide))]}
example : InfersAs 3 bytesΓ (indexOne "bs") (.fixedBytes 1 (by decide)) := ⟨_, inferN_indexBytes rfl rfl rfl rfl rfl⟩
example : InfersAs 3 bytesΓ (indexOne "b2") (.fixedBytes 1 (by decide)) := ⟨_, inferN_indexBytes rfl rfl rfl rfl rfl⟩
#guard (Typed.infer bytesΓ (indexOne "b1")).isNone
#guard (Typed.infer bytesΓ (.index (.ident "bs") (.some (.lit (.bool true))))).isNone
-- Tuple mobility, environment admission, shadowing, and refusal boundaries.
example : InfersAs 3 Γ (.tuple (.some (.ident "x")) (.cons (.some (.ident "b")) .nil)) (.tuple [.int IntTy.u256, .bool]) :=
  ⟨_, inferN_tuple (τ := .int IntTy.u256) (σ := .bool) (σs := []) rfl rfl⟩
example : InfersAs 3 Γ (.member (.ident "msg") "sender") (.address false) := ⟨_, inferN_magic rfl rfl rfl rfl⟩
#guard ty (.member (.ident "msg") "value") = some (.int IntTy.u256)
#guard ty (.member (.ident "block") "timestamp") = some (.int IntTy.u256)
#guard (Typed.infer {Γ with msgValue := false} (.member (.ident "msg") "value")).isNone
#guard (Typed.infer {Γ with locals := [("msg", .bool)]}
  (.member (.ident "msg") "sender")).isNone
#guard ty (.tuple (.some (.ident "x")) (.cons .none .nil)) = none

open Solidity.Correctness.Lowering.Total.Decode
open Solidity.Correctness.Lowering.Total.CallSpellExt
example (T : Tables) (bs : List Nat) :
    Calls.expr T registry1 (.bytesLit bs) = some (BytesLiteral.spelling bs) := bytes_call rfl bs
example (bs : List Nat) : InfersAs 1 Γ (BytesLiteral.spelling bs) (.stringLit (BytesLiteral.bytes bs)) := ⟨_, inferN_bytes bs⟩
#guard (Calls.expr tables1 registry1 (.call bytesLitName [.bool true])).isNone

private def Γself : Source.Ctx :=
  {Γ with scope := some "C", env := (Syn.unit (.cons (.contract false "C" .none .nil .nil) .nil)).env}
example : InfersAs 2 Γself thisAddress (.address false) :=
  ⟨_, inferN_thisAddress rfl rfl⟩
example : InfersAs 3 Γself thisBalance (.int IntTy.u256) :=
  ⟨_, inferN_thisBalance rfl rfl⟩
#guard (Typed.infer {Γself with scope := none} thisAddress).isNone
#guard ty (.member (.ident "msg") "data") = none
-- Real producer helpers, with arbitrary contracts and concrete callback results.
-- The named-input callback example tests interface generality, not named lowering.
variable (C : Contract) [FreshNames] (T : Tables) (R : Registry)
example : ElabControlProof.Obs (captureExpr C (.num 7))
      (fun out => ∃ t, ExprX T R out.2 t) := capture_spells C (.num 7)
example : ElabControlProof.Obs (captureBefore C (.name "x") [.incDec .preInc (.name "x")])
      (fun out => ∃ t, ExprX T R out.2 t) := captureBefore_spells C _ (.name "x")
example : ElabControlProof.Obs (hoistArgsWith C (fun _ => pure ([], .bool true))
      [.named "S" ["x"] [.num 1]])
      (fun out => ∃ ts, ExprsX T R out.2 ts ∧ Calls.exprs T R out.2 = some ts) :=
  hoistArgs_spells C _ _ (fun _ _ => ElabControlProof.obs_pure ⟨_, .bool true⟩)
example : ElabControlProof.Obs (hoistCallArgsWith C (fun _ => pure ([], .num 2))
      (fun _ => pure []) "f" [.bool true])
      (fun out => ∃ ts, ExprsX T R out.2 ts ∧ Calls.exprs T R out.2 = some ts) := hoistCallArgs_spells C _ _ _ _ (fun _ he => (List.mem_singleton.mp he).symm ▸ ⟨_, .bool true⟩) (fun _ _ => ElabControlProof.obs_pure ⟨_, .num 2⟩)
-- Named-constructor guard failures cannot be hidden by an arbitrary callback.
variable (rc : ElabRec C) (f : String)
  (ns : List String) (args : List RawExpr) (sc : ElabScope)
  (st st' : ECtx × Nat) (m m' : CallMemo) (out : SProg C × RawExpr)
example (empty : C.structFields f = []) :
    hoistWith C rc (.named f ns args) sc st m ≠ .ok ((out, st'), m') := by simp [named_run, empty]
example (order : (ns != (C.structFields f).map (·.1)) = true)
    (effect : args.any (·.hasIncDec) = true) :
    hoistWith C rc (.named f ns args) sc st m ≠ .ok ((out, st'), m') := by simp [named_run, order, effect]
example (fields : C.structFields f = [("x", .prim .uint)]) :
    hoistWith C {rc with hoist := fun _ => pure ([], .bool true)}
      (.named f ["x"] [.num 1]) sc st m = .ok ((([], .bool true), st), m) := (named_run C _ f ["x"] [.num 1] sc st st m m ([], .bool true)).mpr ⟨by simp [fields], by simp [fields], by simp [fields], rfl⟩
example {e t} (h : Input T R C e t) : ElabControlProof.Obs (captureExpr C e) (fun out => ∃ s, Nonempty (Input T R C out.2 s)) := Input.capture C h
example {T R C a b a' b'} (ha : Input T R C a a') (hb : Input T R C b b') : Input T R C (.assign a b) (.assign .assign a' b') := .assign ha hb
example {T R C op f a b a' b'} (h : assignOp op = some f) (ha : Input T R C a a') (hb : Input T R C b b') : Input T R C (.opAssign op a b) (.assign f a' b') := .opAssign h ha hb
example {T R C} {args : List (RawExpr × Syn .expr)} (f : String) (hr : R.claims f = false) (h : ∀ i : Fin args.length, Input T R C (args[i]).1 (args[i]).2) :
    Input T R C (.call f (args.map Prod.fst)) (.call (.ident f) (.positional (args.foldr (fun p ts => .cons p.2 ts) .nil))) := .call f hr h
example {T R C a a'} (h : Input T R C a a') : Input T R C (.tuple [a, a]) (.tuple (.some a') (.cons (.some a') .nil)) := .tuple (args := []) h h (fun i => Fin.elim0 i)
example {T R C a a'} (h : Input T R C a a') : Input T R C (.modular .addmod a a a) (.call (.ident "addmod") (.positional (.cons a' (.cons a' (.cons a' .nil))))) := .modular .addmod h h h
example {T R C a a'} (h : Input T R C a a') : Input T R C (.unop .toUint a) (.call (.elemType uintElem (by decide)) (.positional (.cons a' .nil))) := .cast false h
example {T R C a a'} (h : Input T R C a a') : Input T R C (.unop .neg a) (.unaryPrefix .neg a') := .neg h
example {T R C a a'} (h : Input T R C a a') : Input T R C (.incDec .preInc a) (.unaryPrefix .inc a') := .preInc h
example {T R C a a'} (h : Input T R C a a') : Input T R C (.incDec .postDec a) (.unarySuffix .dec a') := .postDec h
-- The carrier keeps an ordinary child inside a wrapping parent (and conversely).
example {T R C a b c a' b' c'} (ha : Input T R C a a') (hb : Input T R C b b')
    (hc : Input T R C c c') : Input T R C (.binop .addW (.binop .mul a b) c)
      (.addSub .add (.mulDivMod .mul a' b') c') := .wrapping .add (.binary rfl ha hb) hc
example {T R C a b c a' b' c'} (ha : Input T R C a a') (hb : Input T R C b b')
    (hc : Input T R C c c') : Input T R C (.binop .mul (.binop .addW a b) c)
      (.mulDivMod .mul (.addSub .add a' b') c') := .binary rfl (.wrapping .add ha hb) hc
private abbrev word {D : Source.Layout} (v : Int) : Source.Val D (.int IntTy.u256) := intWrap IntTy.u256 v
example {D} : WrapOp.apply (D := D) .add (word (-1)) (.val (word 1)) = .ok (word 0) := by rfl
example {D} : binVal (D := D) true .add (word (-1)) (word 1) ≠ .ok (word 0) := by intro h; cases h

example {D} : WrapOp.apply (D := D) .pow (word 2) (.const (NumLit.dec 3 0 0).value) = .ok (word 8) := by rfl
-- Producer folding cancels a large intermediate that plain Source inference refuses.
private def cancelled (k : Nat) : RawExpr := .binop .sub (.binop .add (.num k) (.num 0)) (.num k)
#guard ty (.addSub .sub (.addSub .add (num (2 ^ 4097)) (num 0)) (num (2 ^ 4097))) = none
example (k : Nat) : hoistWith C rc (cancelled k) sc st m = .ok ((([], .num 0), st), m) := by
  have hf : (cancelled k).foldConst = .ok (.num 0) := by simp [cancelled, RawExpr.foldConst, RawExpr.constRat?]; rfl
  change ((liftM (cancelled k).foldConst : ElabM RawExpr) >>= _) sc st m = _; rw [hf]; rfl
end Solidity.Examples.Lowering.Total.SuccessfulExpr
