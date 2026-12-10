import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
import Solidity.Syntax.Elab.CallMeasure
import Solidity.Correctness.Elab.KnotStable.HoistBytesPrefixConditional
import Solidity.Correctness.Elab.KnotStable.HoistConversionConditional
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings

/-! # Builtin-call allocation floors

Helpers toward `Solidity.Goals.lowerLoopsCorrect`. The imported `Above`
framework is the immutable joint-integration input. The parent must discharge
all explicitly listed callback floors by its whole-run induction; these facts
neither assert that induction nor alter the statements emitted by elaboration.
-/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

open Semantics

-- Compose only the existing state equations and the named local callbacks.
set_option hygiene false in
local macro "builtin_step" : tactic => `(tactic| first
  | with_reducible exact above_pure _ _
  | with_reducible exact above_throw _ _
  | with_reducible exact above_of_keeps (keeps_freshCapture _) _
  | with_reducible exact above_of_keeps (keeps_lift _) _
  | with_reducible exact above_liftM _ _
  | with_reducible exact ctx_above _
  | with_reducible apply k1 | with_reducible apply k2
  | with_reducible apply k3 | with_reducible apply k4
  | with_reducible apply k5 | with_reducible apply k6
  | with_reducible apply k7 | with_reducible apply k8
  | with_reducible apply k9 | with_reducible apply k10
  | with_reducible apply k11 | with_reducible apply k12
  | with_reducible apply k13
  | with_reducible apply above_bind
  | (with_reducible intro _; try dsimp only)
  | split)
local macro "builtin_auto" : tactic => `(tactic| repeat (any_goals builtin_step))

variable [FreshNames] (C : Contract)

/-- Reading ABI marks allocates nothing and preserves every floor. -/
theorem abiMarks_above (n : Nat) (args : List RawExpr) :
    Above n (abiMarks C args) := by
  unfold abiMarks
  builtin_auto

/-- ERC-7201's sole callback is the generated wrapping/hash expression's
`hoist`; literal namespaces return without invoking it. -/
theorem hoistERC7201With_above (n : Nat)
    (h : RawExpr → ElabM (SProg C × RawExpr))
    (k1 : ∀ e, Above n (h e)) (args : List RawExpr) :
    Above n (hoistERC7201With C h args) := by
  unfold hoistERC7201With
  builtin_auto

/-- Hashing invokes `hoist`, then `abiMemBytes`, then `elabStmtsP` on the
fresh result declaration. `ecrecover` first hoists its ABI encoding. -/
theorem hoistHashWith_above (n : Nat)
    (h : RawExpr → ElabM (SProg C × RawExpr))
    (mem : RawExpr → ElabM (SProg C × String))
    (stmts : List RawStmt → ElabM (SProg C))
    (k1 : ∀ e, Above n (h e)) (k2 : ∀ e, Above n (mem e))
    (k3 : ∀ ss, Above n (stmts ss)) (f : String) (args : List RawExpr) :
    Above n (hoistHashWith C h mem stmts f args) := by
  unfold hoistHashWith
  builtin_auto

/-- Ordinary `abi.decode` checks its two arguments and delegates to `hoist`
on the generated `#abiDecode` expression. Its other callbacks are not run. -/
theorem abiDecodeWith_ordinary_above (n : Nat)
    (h : RawExpr → ElabM (SProg C × RawExpr))
    (mem : RawExpr → ElabM (SProg C × String))
    (stmts : List RawStmt → ElabM (SProg C))
    (decode : String → ByteSrc → Nat → Nat → ElabM (SProg C × String))
    (k1 : ∀ e, Above n (h e)) (args : List RawExpr) :
    Above n (abiDecodeWith C h mem stmts decode "abi.decode" args) := by
  rcases args with _ | ⟨b, _ | ⟨T, tail⟩⟩
  · exact above_throw n "abi.decode(b, (T)) takes a byte string and a type"
  · exact above_throw n "abi.decode(b, (T)) takes a byte string and a type"
  cases tail with
  | nil =>
    rw [ElabControlProof.decode_front_eq]
    split
    · exact above_throw _ _
    · exact k1 _
  | cons a rest =>
    exact above_throw n "abi.decode(b, (T)) takes a byte string and a type"

/-- The actual byte-literal arm allocates its memory name before asking the
statement callback to declare and fill the array. Only that callback needs
an induction hypothesis; the emitted statements are the production ones. -/
theorem hoistWith_bytesLiteral_above (n : Nat) (rc : ElabRec C)
    (k1 : ∀ ss, Above n (rc.elabStmtsP ss))
    (e : RawExpr) (f : String) (args : List RawExpr) (bs : List Nat)
    (he : e.foldConst = .ok (.call f args))
    (hb : (RawExpr.call f args).bytesLit? = some bs) :
    Above n (hoistWith C rc e) := by
  have hname : f = bytesLitName := by
    simp only [RawExpr.bytesLit?] at hb
    split at hb
    · simpa only [beq_iff_eq] using ‹(f == bytesLitName) = true›
    · cases hb
  subst f
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure (.call bytesLitName args) := by
    rw [he]; rfl
  unfold hoistWith
  rw [hfold]
  simp -zeta only [pure_bind]
  dsimp +zetaDelta only [bytesLitName]
  split <;> try (exfalso; simp_all [RawExpr.call.injEq, bytesLitName]; done)
  rename_i heq
  obtain ⟨rfl, rfl⟩ := RawExpr.call.inj heq
  change (RawExpr.call "#bytes" args).bytesLit? = some bs at hb
  rw [hb]
  simp -zeta only
  builtin_auto


/-- The actual ERC-7201 arm, after folding and builtin shadowing. -/
theorem hoistWith_erc7201_above (n : Nat) (rc : ElabRec C)
    (kh : ∀ a, Above n (rc.hoist a)) (sc : ElabScope) (e : RawExpr) (args : List RawExpr)
    (he : e.foldConst = .ok (.call "erc7201" args))
    (hb : sc.funs.all (·.1 != "erc7201") = true) :
    Above n (withReader (fun _ => sc) (hoistWith C rc e)) := by
  intro _ st m out st' m' hn hr
  change hoistWith C rc e sc st m = .ok ((out, st'), m') at hr
  have hf : (liftM e.foldConst : ElabM RawExpr) = pure (.call "erc7201" args) := by rw [he]; rfl
  have hp : "erc7201".startsWith "#bytesPrefix" = false := by decide
  have hname : ("erc7201" == "erc7201") = true := rfl
  unfold hoistWith at hr
  rw [hf] at hr
  simp -zeta only [pure_bind] at hr
  change run ((read >>= _) : ElabM (SProg C × RawExpr)) sc st m = _ at hr
  rw [read_bind_run] at hr
  simp -zeta only [hb, hp, hname, Bool.true_and, Bool.false_eq_true, if_false, if_true, bind_pure] at hr
  exact hoistERC7201With_above C n rc.hoist kh args sc st m out st' m' hn hr

/-- All four actual hash arms, with their three callback floors. -/
theorem hoistWith_hash_above (n : Nat) (rc : ElabRec C)
    (kh : ∀ a, Above n (rc.hoist a)) (km : ∀ a, Above n (rc.abiMemBytes a))
    (ks : ∀ ss, Above n (rc.elabStmtsP ss)) (kind : HashKind)
    (sc : ElabScope) (e : RawExpr) (args : List RawExpr)
    (he : e.foldConst = .ok (.call kind.toStr args))
    (hb : sc.funs.all (·.1 != kind.toStr) = true) :
    Above n (withReader (fun _ => sc) (hoistWith C rc e)) := by
  intro _ st m out st' m' hn hr
  change hoistWith C rc e sc st m = .ok ((out, st'), m') at hr
  have hf : (liftM e.foldConst : ElabM RawExpr) = pure (.call kind.toStr args) := by rw [he]; rfl
  have hp : kind.toStr.startsWith "#bytesPrefix" = false := by cases kind <;> decide
  have hx : (kind.toStr == "erc7201") = false := by cases kind <;> decide
  have hh : isHashName kind.toStr = true := by cases kind <;> rfl
  have finish := hoistHashWith_above C n rc.hoist rc.abiMemBytes rc.elabStmtsP kh km ks kind.toStr args
  unfold hoistWith at hr
  rw [hf] at hr
  simp -zeta only [pure_bind] at hr
  cases kind <;> change run ((read >>= _) : ElabM (SProg C × RawExpr)) sc st m = _ at hr
  all_goals
    rw [read_bind_run] at hr
    simp -zeta only [HashKind.toStr] at hb hp hx hh hr
    simp -zeta only [hb, hp, hx, hh, Bool.true_and, Bool.false_eq_true, if_false, if_true, bind_pure] at hr
    exact finish sc st m out st' m' hn hr

/-- Ordinary public decoding delegates to its generated `hoist` request;
the generated internal decoding call remains a parent callback obligation. -/
theorem hoistWith_decode_above (n : Nat) (rc : ElabRec C)
    (kh : ∀ a, Above n (rc.hoist a)) (sc : ElabScope) (e : RawExpr) (args : List RawExpr)
    (he : e.foldConst = .ok (.call "abi.decode" args))
    (hb : sc.funs.all (·.1 != "abi.decode") = true) :
    Above n (withReader (fun _ => sc) (hoistWith C rc e)) := by
  intro _ st m out st' m' hn hr
  change hoistWith C rc e sc st m = .ok ((out, st'), m') at hr
  have hf : (liftM e.foldConst : ElabM RawExpr) = pure (.call "abi.decode" args) := by rw [he]; rfl
  have hp : "abi.decode".startsWith "#bytesPrefix" = false := by decide
  have hx : ("abi.decode" == "erc7201") = false := by decide
  have hh : isHashName "abi.decode" = false := rfl
  have hs : ("abi.decode" == "abi.encodeWithSelector" || "abi.decode" == "abi.encodeWithSignature" ||
    "abi.decode" == "abi.encodeCall") = false := by decide
  have ha : ("abi.decode" == "abi.encode" || "abi.decode" == "abi.encodePacked" ||
    "abi.decode" == "string.concat" || "abi.decode" == "bytes.concat") = false := by decide
  have hd : ("abi.decode" == "abi.decode" || "abi.decode" == abiDecodeName) = true := by decide
  unfold hoistWith at hr
  rw [hf] at hr
  simp -zeta only [pure_bind] at hr
  change run ((read >>= _) : ElabM (SProg C × RawExpr)) sc st m = _ at hr
  rw [read_bind_run] at hr
  simp -zeta only [hb, hp, hx, hh, hs, ha, hd, Bool.true_and, Bool.false_eq_true,
    if_false, if_true, bind_pure] at hr
  exact abiDecodeWith_ordinary_above C n rc.hoist rc.abiMemBytes rc.elabStmtsP rc.abiDecodeBytes kh args
    sc st m out st' m' hn hr

private def encodingBody (rc : ElabRec C) (f : String) (args : List RawExpr) : ElabM (SProg C × RawExpr) := do
  let marks ← abiMarks C args
  let args := args.map fun a => match a with
    | .call g [x] => if (abiBytesMark? g).isSome then x else a
    | _ => a
  let (P, args') ← rc.hoistArgs (args.map fun a => if a.bytesLit?.isSome then .num 0 else a)
  let args := (args.zip args').map fun (a, a') => if a.bytesLit?.isSome then a else a'
  let (Q, e) ← rc.abiEncode (f == "abi.encode") (f == "string.concat") args marks none
  pure (P ++ Q, e)

/-- Encoding and concatenation retain marks before argument hoisting and
restore literal bytes in place. The two callback floors belong to the parent. -/
theorem hoistWith_encoding_above (n : Nat) (rc : ElabRec C)
    (k2 : ∀ es, Above n (rc.hoistArgs es))
    (k3 : ∀ a b c d e, Above n (rc.abiEncode a b c d e))
    (sc : ElabScope) (e : RawExpr) (f : String) (args : List RawExpr)
    (route : f = "abi.encode" ∨ f = "abi.encodePacked" ∨ f = "string.concat" ∨ f = "bytes.concat")
    (he : e.foldConst = .ok (.call f args)) (hb : sc.funs.all (·.1 != f) = true) :
    Above n (withReader (fun _ => sc) (hoistWith C rc e)) := by
  have finish : Above n (encodingBody C rc f args) := by
    have k1 := abiMarks_above C n
    unfold encodingBody; builtin_auto
  intro _ st m out st' m' hn hr
  change hoistWith C rc e sc st m = .ok ((out, st'), m') at hr
  have hf : (liftM e.foldConst : ElabM RawExpr) = pure (.call f args) := by rw [he]; rfl
  have hp : f.startsWith "#bytesPrefix" = false := by
    apply (FunctionTypeParserLaws.Str.startsWith_mk f.data "#bytesPrefix".data).trans
    rcases route with rfl | rfl | rfl | rfl <;> decide
  have hx : (f == "erc7201") = false := by rcases route with rfl | rfl | rfl | rfl <;> decide
  have hh : isHashName f = false := by rcases route with rfl | rfl | rfl | rfl <;> decide
  have hs : (f == "abi.encodeWithSelector" || f == "abi.encodeWithSignature" || f == "abi.encodeCall") = false := by
    rcases route with rfl | rfl | rfl | rfl <;> decide
  have ha : (f == "abi.encode" || f == "abi.encodePacked" || f == "string.concat" || f == "bytes.concat") = true := by
    rcases route with rfl | rfl | rfl | rfl <;> decide
  unfold hoistWith at hr
  rw [hf] at hr
  simp -zeta only [pure_bind] at hr
  rcases route with rfl | rfl | rfl | rfl
  all_goals
    change run ((read >>= _) : ElabM (SProg C × RawExpr)) sc st m = _ at hr
    rw [read_bind_run] at hr
    simp -zeta only [hb, hp, hx, hh, hs, ha, Bool.true_and, Bool.false_eq_true, if_false, if_true] at hr
    exact finish sc st m out st' m' hn hr

private def selectorBody (rc : ElabRec C) (f : String) (args : List RawExpr) : ElabM (SProg C × RawExpr) := do
  let some (sel, rest) ← ElabM.lift (encodeSelector? C (← ctx) f args)
    | throw s!"{f}: its selector or signature first"
  let H ← match f, args with
    | "abi.encodeCall", [.field r _, _] => do
      if r.isPure then pure [] else
        let (P, r) ← rc.hoist r
        let (Q, _) ← captureExpr C r
        pure (P ++ Q)
    | _, _ => pure []
  let sel := match sel with
    | .call g [x] => if (abiBytesMark? g).isSome then x else sel
    | _ => sel
  let (P, sel) ← rc.hoist sel
  let marks ← abiMarks C rest
  let rest := rest.map fun a => match a with
    | .call g [x] => if (abiBytesMark? g).isSome then x else a
    | _ => a
  let (Q, rest') ← rc.hoistArgs (rest.map fun a => if a.bytesLit?.isSome then .num 0 else a)
  let rest := (rest.zip rest').map fun (a, a') => if a.bytesLit?.isSome then a else a'
  let (R, e) ← rc.abiEncode true false rest marks (some sel)
  pure (H ++ P ++ Q ++ R, e)

/-- Selector/signature/encodeCall dispatch keeps the computed receiver's
hoist and capture before the selector and arguments. These three callback
families, at the actual generated inputs, are the parent's induction duties. -/
theorem hoistWith_selector_above (n : Nat) (rc : ElabRec C)
    (k1 : ∀ e, Above n (rc.hoist e)) (k2 : ∀ es, Above n (rc.hoistArgs es))
    (k3 : ∀ a b c d e, Above n (rc.abiEncode a b c d e))
    (sc : ElabScope) (e : RawExpr) (f : String) (args : List RawExpr)
    (route : f = "abi.encodeWithSelector" ∨ f = "abi.encodeWithSignature" ∨ f = "abi.encodeCall")
    (he : e.foldConst = .ok (.call f args)) (hb : sc.funs.all (·.1 != f) = true) :
    Above n (withReader (fun _ => sc) (hoistWith C rc e)) := by
  have finish : Above n (selectorBody C rc f args) := by
    have k4 := abiMarks_above C n; have k5 := captureExpr_above C n
    unfold selectorBody; builtin_auto
  intro _ st m out st' m' hn hr
  change hoistWith C rc e sc st m = .ok ((out, st'), m') at hr
  have hf : (liftM e.foldConst : ElabM RawExpr) = pure (.call f args) := by rw [he]; rfl
  have hp : f.startsWith "#bytesPrefix" = false := by
    apply (FunctionTypeParserLaws.Str.startsWith_mk f.data "#bytesPrefix".data).trans
    rcases route with rfl | rfl | rfl <;> decide
  have hx : (f == "erc7201") = false := by rcases route with rfl | rfl | rfl <;> decide
  have hh : isHashName f = false := by rcases route with rfl | rfl | rfl <;> decide
  have hs : (f == "abi.encodeWithSelector" || f == "abi.encodeWithSignature" || f == "abi.encodeCall") = true := by
    rcases route with rfl | rfl | rfl <;> decide
  unfold hoistWith at hr
  rw [hf] at hr
  simp -zeta only [pure_bind] at hr
  rcases route with rfl | rfl | rfl
  all_goals
    change run ((read >>= _) : ElabM (SProg C × RawExpr)) sc st m = _ at hr
    rw [read_bind_run] at hr
    simp -zeta only [hb, hp, hx, hh, hs, Bool.true_and, Bool.false_eq_true, if_false, if_true] at hr
    exact finish sc st m out st' m' hn hr

/-- Prefix extraction preserves the floor through both hoists, memory
materialization and generated statements. These are precisely its callbacks. -/
theorem hoistWith_bytesPrefix_above (n : Nat) (rc : ElabRec C)
    (k1 : ∀ e, Above n (rc.hoist e)) (k2 : ∀ e, Above n (rc.abiMemBytes e))
    (k3 : ∀ ss, Above n (rc.elabStmtsP ss))
    (sc : ElabScope) (e : RawExpr) (f : String) (args : List RawExpr)
    (he : e.foldConst = .ok (.call f args))
    (hp : f.startsWith "#bytesPrefix" = true) (hb : sc.funs.all (·.1 != f) = true) :
    Above n (withReader (fun _ => sc) (hoistWith C rc e)) := by
  have finish : Above n (ElabAgree.HoistBytesPrefix.armRun C rc.hoist
      rc.abiMemBytes rc.elabStmtsP f args) := by
    unfold ElabAgree.HoistBytesPrefix.armRun
    builtin_auto
  intro _ st m out st' m' hn hr
  change hoistWith C rc e sc st m = .ok ((out, st'), m') at hr
  rw [ElabAgree.hoistWith_fold_congr C rc e (.call f args) he] at hr
  change (hoistWith C rc (.call f args)).run sc st m = _ at hr
  rw [ElabAgree.HoistBytesPrefix.hoistWith_bytesPrefix C rc f args sc hp hb] at hr
  exact finish sc st m out st' m' hn hr

/-- Address, enum and type-cast dispatch uses the existing exact selector,
including shadowing and earlier-arm priority. Only the argument hoist is
recursive; production captures retain their state and statement behavior. -/
theorem hoistWith_conversion_above (n : Nat) (rc : ElabRec C)
    (k1 : ∀ e, Above n (rc.hoist e))
    (sc : ElabScope) (e : RawExpr) (f : String) (args : List RawExpr)
    (arm : ElabAgree.Conversion.Arm) (he : e.foldConst = .ok (.call f args))
    (hs : ElabAgree.Conversion.select C sc f args = some arm) :
    Above n (withReader (fun _ => sc) (hoistWith C rc e)) := by
  have finish : Above n (arm.run C rc.hoist f args) := by
    have k2 := addressCapture_above C n
    have k3 := enumCapture_above C n
    have k4 := castCapture_above C n
    cases arm <;> unfold ElabAgree.Conversion.Arm.run <;>
      simp only [ElabAgree.Conversion.Arm.capture] <;> builtin_auto
  intro _ st m out st' m' hn hr
  change hoistWith C rc e sc st m = .ok ((out, st'), m') at hr
  rw [ElabAgree.hoistWith_fold_congr C rc e (.call f args) he,
    ElabAgree.Conversion.hoistWith_conversion C rc sc f args arm hs st m] at hr
  exact finish sc st m out st' m' hn hr

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
