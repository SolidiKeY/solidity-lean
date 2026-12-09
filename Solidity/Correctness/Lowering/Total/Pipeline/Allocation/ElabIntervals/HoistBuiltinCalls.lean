import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
import Solidity.Syntax.Elab.CallMeasure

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
this is the actual dispatch, not the excluded internal decoder arms. -/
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

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
