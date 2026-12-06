import Solidity.Correctness.Elab.CallBodyCut
import Solidity.Correctness.Elab.HashCongruence
import Solidity.Correctness.Elab.KnotStable.HoistHashConditional
import Solidity.Correctness.Elab.KnotStable.HoistDecodeConditional
import Solidity.Correctness.Elab.KnotStable.HoistEncodePackedConditional
import Solidity.Correctness.Elab.KnotStable.HoistArgumentTrace
import Solidity.Correctness.Elab.KnotStable.HoistFunctionValueConditional
import Solidity.Correctness.Elab.KnotStable.CallDispatchConditional
import Solidity.Correctness.Elab.KnotStable.HoistERC7201Conditional
import Solidity.Correctness.Elab.KnotStable.HoistEncodeConditional
import Solidity.Correctness.Elab.KnotStable.HoistCallResultConditional
import Solidity.Correctness.Elab.KnotStable.StmtTraceExistence.Hoist
import Solidity.Correctness.Elab.KnotStable.HoistConversionConditional
import Solidity.Correctness.Elab.KnotStable.HoistBytesPrefixConditional
import Solidity.Correctness.Elab.KnotStable.HoistSliceConditional
import Solidity.Correctness.Elab.KnotStable.HoistStructConditional

/-! Conditional cut agreement for Hoist leaves, hashes, byte capture, decoding and non-call entries. -/
namespace Solidity.ElabAgree.HoistConditional

open Semantics

attribute [local irreducible] hoistWith

variable {C : Contract} [FreshNames]
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- A bind comparison at one complete state. Unlike `Out`, the continuation
premise retains the successful prefix's exact input and output states. -/
theorem bind_run {β γ : Type} (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (x y : ElabM β) (f g : β → ElabM γ)
    (first_run : x sc st memo = y sc st memo)
    (next : ∀ b st' memo', y sc st memo = .ok ((b, st'), memo') →
      f b sc st' memo' = g b sc st' memo') :
    (x >>= f) sc st memo = (y >>= g) sc st memo := by
  change (do let ((b, st'), memo') ← x sc st memo; f b sc st' memo') =
    (do let ((b, st'), memo') ← y sc st memo; g b sc st' memo')
  rw [first_run]
  cases hr : y sc st memo with
  | error err => rfl
  | ok out =>
    rcases out with ⟨⟨b, st'⟩, memo'⟩
    exact next b st' memo' hr

/-- Constant-folding refusal reaches no callback and needs no decrease. -/
theorem foldError_cut_run (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (e : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (err : String) (refused : e.foldConst = .error err) :
    knotF C (ElabV2.cut μ a k) (.hoist e) sc st memo =
      knotF C k (.hoist e) sc st memo := by
  change hoistWith C (callBodyRec C _) e sc st memo =
    hoistWith C (callBodyRec C k) e sc st memo
  unfold hoistWith
  rw [refused]
  rfl

/-- Folded literals, names, environment reads and tuple refusal have no
recursive callback, even when folding changed the original constructor. -/
theorem leaf_cut_run (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (e folded : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (folded_to : e.foldConst = .ok folded)
    (leaf : match folded with
      | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
      | _ => False) :
    knotF C (ElabV2.cut μ a k) (.hoist e) sc st memo =
      knotF C k (.hoist e) sc st memo := by
  change hoistWith C (callBodyRec C _) e sc st memo =
    hoistWith C (callBodyRec C k) e sc st memo
  unfold hoistWith
  rw [folded_to]
  cases folded <;> first | contradiction | rfl

/-- A malformed hash argument list refuses before any callback. This is the
production helper entry, retaining its exact arity test and complete state. -/
theorem hashBadArity_cut_run (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (f : String) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (bad : if f = "ecrecover" then args.length ≠ 4 else args.length ≠ 1) :
    let rc := callBodyRec C (ElabV2.cut μ a k)
    let rd := callBodyRec C k
    hoistHashWith C rc.hoist rc.abiMemBytes rc.elabStmtsP f args sc st memo =
      hoistHashWith C rd.hoist rd.abiMemBytes rd.elabStmtsP f args sc st memo := by
  exact hoistHashWith_bad_arity_agree C _ _ _ _ _ _ sc f args bad st memo

/-- The production bytes helper allocates unless a named expression already
synthesizes to a memory path in the actual initial context. -/
def BytesCaptureNeeded (C : Contract) (e : RawExpr) (Γ : ECtx) : Prop :=
  hashBytesNeedsCapture C e (Γ, 0)

/-- Only the allocation branch needs a decrease, at its actual fresh name,
reader scope and reached context/counter and memo. -/
theorem abiMemBytes_cut_run (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (e : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (below : BytesCaptureNeeded C e st.1 → ∀ fresh st' memo',
      freshCapture "mv" sc st memo = .ok ((fresh, st'), memo') →
      WellFoundedRelation.rel
        (μ (.stmt (.declMemory (.named "bytes") (toString fresh) (some e))) sc) a) :
    (callBodyRec C (ElabV2.cut μ a k)).abiMemBytes e sc st memo =
      (callBodyRec C k).abiMemBytes e sc st memo := by
  change abiMemBytesWith C (fun s => ElabV2.cut μ a k (.stmt s)) e sc st memo =
    abiMemBytesWith C (fun s => k (.stmt s)) e sc st memo
  apply hashBytes_cut_run
  intro needed
  have capture : BytesCaptureNeeded C e st.1 := by
    cases e with
    | name x =>
      cases hs : synth C st.1.toNCtx (.name x) with
      | error _ => simp only [BytesCaptureNeeded, hashBytesNeedsCapture, hs]
      | ok t => cases t <;> simpa only [BytesCaptureNeeded, hashBytesNeedsCapture, hs] using needed
    | _ => trivial
  exact below capture (Var.fresh "mv" st.2) (st.1, st.2 + 1) memo rfl

/-- The builtin hash arity refusal survives the outer Hoist dispatch. A user
function with the same name is deliberately excluded by the actual scope guard. -/
theorem keccakBadArity_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (builtin : sc.funs.all (·.1 != "keccak256") = true) (bad : args.length ≠ 1) :
    knotF C (ElabV2.cut μ a k) (.hoist (.call "keccak256" args)) sc st memo =
      knotF C k (.hoist (.call "keccak256" args)) sc st memo := by
  change hoistWith C (callBodyRec C _) (.call "keccak256" args) sc st memo =
    hoistWith C (callBodyRec C k) (.call "keccak256" args) sc st memo
  have hh := hashBadArity_cut_run μ a k "keccak256" args sc st memo (by simpa using bad)
  generalize callBodyRec C (ElabV2.cut μ a k) = rc at hh ⊢
  generalize callBodyRec C k = rd at hh ⊢
  have read_at (F : ElabScope → ElabM (SProg C × RawExpr)) :
      (read >>= F) sc st memo = F sc sc st memo := rfl
  have hfold : (liftM (RawExpr.call "keccak256" args).foldConst : ElabM RawExpr) =
      pure (.call "keccak256" args) := rfl
  unfold hoistWith
  rw [hfold]
  simp -zeta only [pure_bind]
  change ((read >>= _) : ElabM (SProg C × RawExpr)) sc st memo =
    ((read >>= _) : ElabM (SProg C × RawExpr)) sc st memo
  rw [read_at, read_at]
  have hp : "keccak256".startsWith "#bytesPrefix" = false := by decide
  have he : ("keccak256" == "erc7201") = false := by decide
  have hn : isHashName "keccak256" = true := rfl
  simp -zeta only [builtin, hp, he, hn, Bool.true_and, Bool.false_eq_true,
    if_false, if_true, bind_pure]
  exact hh

/-- The outer entry selects the unchanged hash producer for every builtin
hash name, at the exact scope and complete incoming state. -/
theorem hash_entry_run (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (kind : HashKind) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo)
    (builtin : sc.funs.all (·.1 != kind.toStr) = true) :
    knotF C k (.hoist (.call kind.toStr args)) sc st memo =
      hoistHashWith C (callBodyRec C k).hoist (callBodyRec C k).abiMemBytes
        (callBodyRec C k).elabStmtsP kind.toStr args sc st memo := by
  change hoistWith C (callBodyRec C k) (.call kind.toStr args) sc st memo = _
  generalize callBodyRec C k = rc
  have read_at (F : ElabScope → ElabM (SProg C × RawExpr)) :
      (read >>= F) sc st memo = F sc sc st memo := rfl
  have hfold : (liftM (RawExpr.call kind.toStr args).foldConst : ElabM RawExpr) =
      pure (.call kind.toStr args) := rfl
  have hp : kind.toStr.startsWith "#bytesPrefix" = false := by cases kind <;> decide
  have he : (kind.toStr == "erc7201") = false := by cases kind <;> decide
  have hn : isHashName kind.toStr = true := by cases kind <;> rfl
  unfold hoistWith
  rw [hfold]
  simp -zeta only [pure_bind]
  cases kind <;> change ((read >>= _) : ElabM (SProg C × RawExpr)) sc st memo = _
  all_goals
    rw [read_at]
    simp -zeta only [HashKind.toStr] at builtin hp he hn ⊢
    simp -zeta only [builtin, hp, he, hn, Bool.true_and, Bool.false_eq_true,
      if_false, if_true, bind_pure]
    rfl

/-- Every builtin hash's malformed arity refuses at its selected helper,
so the complete outer entry agrees without any recursive decrease. -/
theorem hashBadArity_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (kind : HashKind) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo)
    (builtin : sc.funs.all (·.1 != kind.toStr) = true)
    (bad : if kind.toStr = "ecrecover" then args.length ≠ 4 else args.length ≠ 1) :
    knotF C (ElabV2.cut μ a k) (.hoist (.call kind.toStr args)) sc st memo =
      knotF C k (.hoist (.call kind.toStr args)) sc st memo := by
  rw [hash_entry_run _ kind args sc st memo builtin,
    hash_entry_run _ kind args sc st memo builtin]
  exact hashBadArity_cut_run μ a k kind.toStr args sc st memo bad

/-- The selected ecrecover entry agrees from its three actual reached-site
obligations: transformed ABI request, byte capture, and result declaration. -/
theorem ecrecover_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (a b c d : RawExpr)
    (builtin : sc.funs.all (·.1 != "ecrecover") = true)
    (encode_lt : WellFoundedRelation.rel
      (μ (.hoist (.call "abi.encode" [a,b,c,d])) sc) cutoff)
    (bytes_lt : ∀ out stH memoH,
      k (.hoist (.call "abi.encode" [a,b,c,d])) sc st memo = .ok ((out, stH), memoH) →
      hashBytesNeedsCapture C out.2 stH →
      WellFoundedRelation.rel (μ (.stmt (.declMemory (.named "bytes")
        (toString (Var.fresh "mv" stH.2)) (some out.2))) sc) cutoff)
    (result_lt : ∀ out stH memoH,
      k (.hoist (.call "abi.encode" [a,b,c,d])) sc st memo = .ok ((out, stH), memoH) →
      ∀ bytes stB memoB,
      abiMemBytesWith C (fun s => k (.stmt s)) out.2 sc stH memoH =
        .ok ((bytes, stB), memoB) →
      WellFoundedRelation.rel (μ (.stmt (.decl (.named "address")
        (toString (Var.fresh "se" stB.2))
        (some (.field (.name bytes.2) (hashMember .ecrecover))))) sc) cutoff) :
    knotF C (ElabV2.cut μ cutoff k) (.hoist (.call "ecrecover" [a,b,c,d])) sc st memo =
      knotF C k (.hoist (.call "ecrecover" [a,b,c,d])) sc st memo := by
  exact (hash_entry_run (C := C) (ElabV2.cut μ cutoff k) .ecrecover
    [a,b,c,d] sc st memo builtin).trans
    ((hashEcrecover_cut_run C μ cutoff k sc st memo a b c d encode_lt bytes_lt result_lt).trans
      (hash_entry_run (C := C) k .ecrecover [a,b,c,d] sc st memo builtin).symm)

/-- Both decoder names reach the unchanged decoder helper after the exact
builtin-shadowing test, with no change to the incoming state or memo. -/
theorem decode_entry_run (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (f : String) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (decoder : f = "abi.decode" ∨ f = abiDecodeName)
    (builtin : sc.funs.all (·.1 != f) = true) :
    knotF C k (.hoist (.call f args)) sc st memo = hoistDecode C k f args sc st memo := by
  change hoistWith C (callBodyRec C k) (.call f args) sc st memo =
    abiDecodeWith C (callBodyRec C k).hoist (callBodyRec C k).abiMemBytes
      (callBodyRec C k).elabStmtsP (callBodyRec C k).abiDecodeBytes f args sc st memo
  generalize callBodyRec C k = rc
  have read_at (F : ElabScope → ElabM (SProg C × RawExpr)) :
      (read >>= F) sc st memo = F sc sc st memo := rfl
  have hfold : (liftM (RawExpr.call f args).foldConst : ElabM RawExpr) = pure (.call f args) := rfl
  have hp : f.startsWith "#bytesPrefix" = false := by rcases decoder with rfl | rfl <;> decide
  have he : (f == "erc7201") = false := by rcases decoder with rfl | rfl <;> decide
  have hh : isHashName f = false := by rcases decoder with rfl | rfl <;> decide
  have hs : (f == "abi.encodeWithSelector" || f == "abi.encodeWithSignature" ||
      f == "abi.encodeCall") = false := by rcases decoder with rfl | rfl <;> decide
  have ha : (f == "abi.encode" || f == "abi.encodePacked" || f == "string.concat" ||
      f == "bytes.concat") = false := by rcases decoder with rfl | rfl <;> decide
  have hd : (f == "abi.decode" || f == abiDecodeName) = true := by
    rcases decoder with rfl | rfl <;> decide
  unfold hoistWith
  rw [hfold]
  simp -zeta only [pure_bind]
  rcases decoder with rfl | rfl
  all_goals
    change ((read >>= _) : ElabM (SProg C × RawExpr)) sc st memo = _
    rw [read_at]
    simp -zeta only [builtin, hp, he, hh, hs, ha, hd, Bool.true_and,
      Bool.false_eq_true, if_false, if_true, bind_pure]
    rfl

/-- Public decoding uses only its actual generated ordinary call decrease;
the tuple-type refusal reaches no callback. -/
theorem publicDecode_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (b ty : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (builtin : sc.funs.all (·.1 != "abi.decode") = true)
    (generated_lt : (ty matches .tuple _) = false → WellFoundedRelation.rel
      (μ (.hoist (.call abiDecodeName [b, ty, .num 0, .num (decodeHeadWords C ty)])) sc) cutoff) :
    knotF C (ElabV2.cut μ cutoff k) (.hoist (.call "abi.decode" [b, ty])) sc st memo =
      knotF C k (.hoist (.call "abi.decode" [b, ty])) sc st memo := by
  exact (decode_entry_run (C := C) (ElabV2.cut μ cutoff k) "abi.decode" [b, ty]
    sc st memo (Or.inl rfl) builtin).trans
    ((hoistDecode_public_cut_agree C μ cutoff k sc b ty generated_lt st memo).symm.trans
      (decode_entry_run (C := C) k "abi.decode" [b, ty] sc st memo (Or.inl rfl) builtin).symm)

/-- Malformed public/internal decoder calls refuse before any callback. -/
theorem decodeBadArity_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (f : String) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (decoder : f = "abi.decode" ∨ f = abiDecodeName)
    (builtin : sc.funs.all (·.1 != f) = true)
    (public_shape : f = "abi.decode" → ∀ b ty, args ≠ [b, ty])
    (internal_shape : f ≠ "abi.decode" → ∀ b ty i n, args ≠ [b, ty, .num i, .num n]) :
    knotF C (ElabV2.cut μ cutoff k) (.hoist (.call f args)) sc st memo =
      knotF C k (.hoist (.call f args)) sc st memo := by
  exact (decode_entry_run (C := C) (ElabV2.cut μ cutoff k) f args sc st memo decoder builtin).trans
    ((hoistDecode_refusal_cut_agree C μ cutoff k sc f args public_shape internal_shape st memo).symm.trans
      (decode_entry_run (C := C) k f args sc st memo decoder builtin).symm)


/-- The production structural closure re-enters the knot only for ordinary
calls. Its other cases execute the Hoist body with the same callbacks. -/
theorem structural_entry (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (e : RawExpr) :
    (callBodyRec C k).hoist e = match e with
      | .call .. => k (.hoist e)
      | _ => knotF C k (.hoist e) := by
  change hoistWithCallbacks C _ _ _ e = _
  unfold hoistWithCallbacks
  rw [ElabHoist.namedStructural_eq]
  let rc := callBodyRec C k
  have ha : rc.hoistArgs = hoistArgsWith C rc.hoist := rfl
  have hb : rc.hoistBinop = hoistBinopWith C rc.hoist := rfl
  have hs : rc.elabStmtsP = elabStmtsPWith C (fun s => k (.stmt s)) := rfl
  have record_eq : ({rc with
      hoist := rc.hoist,
      hoistArgs := hoistArgsWith C rc.hoist,
      hoistBinop := hoistBinopWith C rc.hoist,
      elabStmtsP := elabStmtsPWith C (fun s => k (.stmt s))} : ElabRec C) = rc := by
    rw [← ha, ← hb, ← hs]
  change (match e with
    | .call .. => k (.hoist e)
    | _ => hoistWith C {rc with
        hoist := rc.hoist,
        hoistArgs := hoistArgsWith C rc.hoist,
        hoistBinop := hoistBinopWith C rc.hoist,
        elabStmtsP := elabStmtsPWith C (fun s => k (.stmt s))} e) = _
  rw [record_eq]
  cases e <;> rfl

/-- Public and internal decoder entries agree from their actual reached sites. -/
theorem decode_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (f : String) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (decoder : f = "abi.decode" ∨ f = abiDecodeName)
    (builtin : sc.funs.all (·.1 != f) = true)
    (decoder_lt : ∀ site, DecodeReached k (fun K => hoistDecode C K f args) sc st memo site →
      WellFoundedRelation.rel (μ site.entry site.scope) cutoff) :
    knotF C (ElabV2.cut μ cutoff k) (.hoist (.call f args)) sc st memo =
      knotF C k (.hoist (.call f args)) sc st memo := by
  rw [decode_entry_run _ _ _ _ _ _ decoder builtin, decode_entry_run _ _ _ _ _ _ decoder builtin]
  exact (hoistDecode_cut_run C μ cutoff k f args sc st memo decoder_lt).symm

/-- Every non-call Hoist entry uses the actual structural producer trace. -/
theorem structural_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (noncall : ∀ f args, e ≠ .call f args)
    (site_lt : ∀ site, DecodeReached k (fun K => (callBodyRec C K).hoist e) sc st memo site →
      WellFoundedRelation.rel (μ site.entry site.scope) cutoff) :
    knotF C (ElabV2.cut μ cutoff k) (.hoist e) sc st memo =
      knotF C k (.hoist e) sc st memo := by
  have h := (decodeActualHoist_cut_run C μ cutoff k e sc st memo site_lt).symm
  rw [structural_entry, structural_entry] at h
  cases e <;> first | exact h | exact (noncall _ _ rfl).elim

/-- A literal ERC-7201 namespace folds before every recursive request, so even
an empty cut preserves its complete entry result and both state layers. -/
theorem erc7201Literal_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (bs : List Nat)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (builtin : sc.funs.all (·.1 != "erc7201") = true) (literal : e.bytesLit? = some bs) :
    knotF C (ElabV2.cut μ cutoff k) (.hoist (.call "erc7201" [e])) sc st memo =
      knotF C k (.hoist (.call "erc7201" [e])) sc st memo := by
  change hoistWith C (callBodyRec C (ElabV2.cut μ cutoff k)) (.call "erc7201" [e]) sc st memo =
    hoistWith C (callBodyRec C k) (.call "erc7201" [e]) sc st memo
  have read_at (F : ElabScope → ElabM (SProg C × RawExpr)) :
      (read >>= F) sc st memo = F sc sc st memo := rfl
  have fold : (liftM (RawExpr.call "erc7201" [e]).foldConst : ElabM RawExpr) =
      pure (.call "erc7201" [e]) := rfl
  unfold hoistWith
  rw [fold]
  simp -zeta only [pure_bind]
  change ((read >>= _) : ElabM (SProg C × RawExpr)) sc st memo =
    ((read >>= _) : ElabM (SProg C × RawExpr)) sc st memo
  rw [read_at, read_at]
  have hprefix : "erc7201".startsWith "#bytesPrefix" = false := by decide
  have name : ("erc7201" == "erc7201") = true := rfl
  simp -zeta only [builtin, hprefix, name, Bool.true_and, Bool.false_eq_true,
    if_false, if_true, bind_pure, hoistERC7201With, literal]

/-- The production bytes-mark stripping before encoder argument traversal. -/
def encodeInputs (args : List RawExpr) : List RawExpr :=
  args.map fun a => match a with
    | .call g [x] => if (abiBytesMark? g).isSome then x else a
    | _ => a

/-- Literal bytes bypass traversal and are restored at their original positions. -/
def encodeRestored (args args' : List RawExpr) : List RawExpr :=
  (args.zip args').map fun (a, a') => if a.bytesLit?.isSome then a else a'

/-- The exact packed/string continuation, including marks and transformed arguments. -/
def packedEntry (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (f : String) (args : List RawExpr) : ElabM (SProg C × RawExpr) := do
  let marks ← abiMarks C args
  let inputs := encodeInputs args
  let (P, args') ← (callBodyRec C k).hoistArgs
    (inputs.map fun (a : RawExpr) => if a.bytesLit?.isSome then .num 0 else a)
  let (Q, e) ← abiEncodeWith C (callBodyRec C k) false (f == "string.concat")
    (encodeRestored inputs args') marks none
  return (P ++ Q, e)

private theorem prefix_first_ne (s p : String)
    (hp : 0 < p.endPos.byteIdx) (hne : s.get 0 ≠ p.get 0) :
    s.startsWith p = false := by
  simp only [String.startsWith, Substring.hasBeq, Substring.beq, String.substrEq]
  run_tac
    let info ← Lean.getConstInfo ``String.substrEq
    let some body := info.value? | throwError "substring body unavailable"
    let some loop := body.find? (fun e => match e with
      | .const (.str _ "loop") _ => true
      | _ => false) | throwError "substring loop unavailable"
    Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent loop.constName!)))
  simp [Substring.take, String.toSubstring, Substring.bsize]
  intro h _ _
  exact ⟨h.symm ▸ hp, fun he => False.elim (hne he)⟩

/-- Outer packed, string and byte concatenation select precisely this continuation. -/
theorem packed_entry_run (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (f : String) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (route : f = "abi.encodePacked" ∨ f = "string.concat" ∨ f = "bytes.concat")
    (builtin : sc.funs.all (·.1 != f) = true) :
    knotF C k (.hoist (.call f args)) sc st memo = packedEntry k f args sc st memo := by
  change hoistWith C (callBodyRec C k) (.call f args) sc st memo = _
  unfold packedEntry
  change hoistWith C (callBodyRec C k) (.call f args) sc st memo =
    (do let marks ← abiMarks C args
        let (P, args') ← (callBodyRec C k).hoistArgs
          ((encodeInputs args).map fun (a : RawExpr) => if a.bytesLit?.isSome then .num 0 else a)
        let (Q, e) ← (callBodyRec C k).abiEncode false (f == "string.concat")
          (encodeRestored (encodeInputs args) args') marks none
        return (P ++ Q, e)) sc st memo
  generalize callBodyRec C k = rc
  have read_at (F : ElabScope → ElabM (SProg C × RawExpr)) :
      (read >>= F) sc st memo = F sc sc st memo := rfl
  have hfold : (liftM (RawExpr.call f args).foldConst : ElabM RawExpr) = pure (.call f args) := rfl
  have hp : f.startsWith "#bytesPrefix" = false := by
    apply prefix_first_ne _ _ (by decide)
    rcases route with rfl | rfl | rfl <;> decide
  have he : (f == "erc7201") = false := by rcases route with rfl | rfl | rfl <;> decide
  have hh : isHashName f = false := by rcases route with rfl | rfl | rfl <;> decide
  have hs : (f == "abi.encodeWithSelector" || f == "abi.encodeWithSignature" ||
      f == "abi.encodeCall") = false := by rcases route with rfl | rfl | rfl <;> decide
  have ha : (f == "abi.encode" || f == "abi.encodePacked" || f == "string.concat" ||
      f == "bytes.concat") = true := by rcases route with rfl | rfl | rfl <;> decide
  have hn : (f == "abi.encode") = false := by rcases route with rfl | rfl | rfl <;> decide
  unfold hoistWith
  rw [hfold]
  simp -zeta only [pure_bind]
  rcases route with rfl | rfl | rfl
  all_goals
    change ((read >>= _) : ElabM (SProg C × RawExpr)) sc st memo = _
    rw [read_at]
    simp -zeta only [builtin, hp, he, hh, hs, ha, hn, Bool.true_and,
      Bool.false_eq_true, if_false, if_true]
    rfl

/-- Packed/string entry agreement from traced argument requests and reached
encoding statement decreases. The reached-site wrapper below constructs the production trace;
this lower-level interface also accepts an explicit trace witness. -/
theorem packed_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (f : String) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (route : f = "abi.encodePacked" ∨ f = "string.concat" ∨ f = "bytes.concat")
    (builtin : sc.funs.all (·.1 != f) = true)
    (argument_sites : ∀ marks s m, abiMarks C args sc st memo = .ok ((marks, s), m) →
      ∃ sites, DecodeTrace C k
        (fun K => (callBodyRec C K).hoistArgs
          ((encodeInputs args).map fun (a : RawExpr) => if a.bytesLit?.isSome then .num 0 else a)) sc s m sites ∧
        ∀ site ∈ sites, WellFoundedRelation.rel (μ site.entry site.scope) cutoff)
    (encoding_sites : ∀ marks s m, abiMarks C args sc st memo = .ok ((marks, s), m) →
      ∀ P args' s' m', (callBodyRec C k).hoistArgs
        ((encodeInputs args).map fun (a : RawExpr) => if a.bytesLit?.isSome then .num 0 else a) sc s m =
          .ok (((P, args'), s'), m') →
      Packed.Below μ cutoff k (Packed.encode C (f == "string.concat")
        (encodeRestored (encodeInputs args) args') marks none) sc s' m') :
    knotF C (ElabV2.cut μ cutoff k) (.hoist (.call f args)) sc st memo =
      knotF C k (.hoist (.call f args)) sc st memo := by
  rw [packed_entry_run _ _ _ _ _ _ route builtin, packed_entry_run _ _ _ _ _ _ route builtin]
  unfold packedEntry
  apply bind_run sc st memo _ _ _ _ rfl
  intro marks s m hm
  obtain ⟨sites, trace, below⟩ := argument_sites marks s m hm
  apply bind_run sc s m _ _ _ _ (trace.cut_run μ cutoff below).symm
  intro ⟨P, args'⟩ s' m' ha
  apply bind_run sc s' m' _ _ _ _
    (Packed.abiEncodePacked_cut_run C μ cutoff k _ _ _ _ _ _ _
      (encoding_sites marks s m hm P args' s' m' ha))
  intros
  rfl


/-- The production argument evaluator supplies its trace. Only strict decreases
at reached argument callbacks and reached encoder statements remain premises. -/
theorem packed_entry_reached_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (f : String) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (route : f = "abi.encodePacked" ∨ f = "string.concat" ∨ f = "bytes.concat")
    (builtin : sc.funs.all (·.1 != f) = true)
    (argument_lt : ∀ marks s m, abiMarks C args sc st memo = .ok ((marks, s), m) →
      ∀ site, DecodeReached k
        (fun K => (callBodyRec C K).hoistArgs
          ((encodeInputs args).map fun (a : RawExpr) => if a.bytesLit?.isSome then .num 0 else a))
        sc s m site → WellFoundedRelation.rel (μ site.entry site.scope) cutoff)
    (encoding_sites : ∀ marks s m, abiMarks C args sc st memo = .ok ((marks, s), m) →
      ∀ P args' s' m', (callBodyRec C k).hoistArgs
        ((encodeInputs args).map fun (a : RawExpr) => if a.bytesLit?.isSome then .num 0 else a) sc s m =
          .ok (((P, args'), s'), m') →
      Packed.Below μ cutoff k (Packed.encode C (f == "string.concat")
        (encodeRestored (encodeInputs args) args') marks none) sc s' m') :
    knotF C (ElabV2.cut μ cutoff k) (.hoist (.call f args)) sc st memo =
      knotF C k (.hoist (.call f args)) sc st memo := by
  apply packed_entry_cut_run μ cutoff k f args sc st memo route builtin _ encoding_sites
  intro marks s m hm
  obtain ⟨sites, trace⟩ := HoistArgumentTrace.callBodyHoistArgs_trace C k
    ((encodeInputs args).map fun (a : RawExpr) => if a.bytesLit?.isSome then .num 0 else a) sc s m
  exact ⟨sites, trace, fun site hs => argument_lt marks s m hm site ⟨sites, trace, hs⟩⟩

section FunctionValue
open HoistFunctionValue
variable (μ : ElabV2.Call → ElabScope → α) (a : α) (k : DecodeKnot C)
  (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)

/-- Function-value calls compose reached structural, scalar and memory-dispatch
strict decreases, including the optional storage-push prelude. -/
theorem functionValue_entry_cut_run (args : List RawExpr) (entry : Entry C sc callValueName args)
    (base_lt : ∀ b, args = [.field b "push"] → ∀ site,
      DecodeReached k (fun K => (callBodyRec C K).hoist b) sc st memo site →
      WellFoundedRelation.rel (μ site.entry site.scope) a)
    (push_lt : ∀ b out st1 memo1 R p, args = [.field b "push"] →
      (callBodyRec C k).hoist b sc st memo = .ok ((out, st1), memo1) →
      synth C st1.1.toNCtx out.2 = .ok (.path (.ref (.array (.ref R))) p) →
      WellFoundedRelation.rel (μ (.stmt (.declStoragePush
        (rawTyW (placeShape C st1.1 (.index out.2 (.num 0))) (.ref R) "")
        (toString (Var.fresh "sp" st1.2)) out.2)) sc) a)
    (redirect_lt : ∀ g rest, args = .name g :: rest → sc.funs.any (·.1 == g) = true →
      WellFoundedRelation.rel (μ (.hoist (.call g rest)) sc) a)
    (memory_lt : ∀ h rest st1 memo1 ty ps r ext, args = h :: rest →
      Reached C (callBodyRec C k).hoist sc st memo h rest st1 memo1 →
      fnTyOfExpr C st1.1 h = some ty → fnParts? ty = some (ps, [r], ext) → fnMemRet C r = true →
      CallDispatchConditional.MemoryDecrease C μ a k sc h ty rest st1 memo1)
    (call_lt : ∀ h rest st1 memo1 ty ps r ext p n, args = h :: rest →
      Reached C (callBodyRec C k).hoist sc st memo h rest st1 memo1 →
      fnTyOfExpr C st1.1 h = some ty → fnParts? ty = some (ps, [r], ext) →
      fnMemRet C r = false → fnCompTy? C r = some (p, n) →
      WellFoundedRelation.rel (μ (.callRet callValueName (h :: rest)
        (some (.fresh "se" st1.2, p)) n false false true false) sc) a) :
    knotF C k (.hoist (.call callValueName args)) sc st memo =
      knotF C (ElabV2.cut μ a k) (.hoist (.call callValueName args)) sc st memo := by
  apply HoistFunctionValue.callValue_cut_run C μ a k sc st memo args entry
    base_lt push_lt redirect_lt _ call_lt
  intro h rest st1 memo1 ty ps r ext hargs reached typed parts mem
  exact CallDispatchConditional.memory_cut C μ a k sc h ty rest st1 memo1
    (memory_lt h rest st1 memo1 ty ps r ext hargs reached typed parts mem)

/-- Named function values use memory-dispatch decreases only after their actual
function-type and memory-return guards, with the original complete entry state. -/
theorem namedFunctionValue_entry_cut_run (f : String) (args : List RawExpr) (ty : String)
    (entry : Entry C sc f args) (not_callValue : (f == callValueName) = false)
    (undeclared : sc.funs.all (·.1 != f) = true) (typed : fnTyOf? C st.1 f = some ty)
    (memory_lt : ∀ ps r ext, fnParts? ty = some (ps, [r], ext) → fnMemRet C r = true →
      CallDispatchConditional.MemoryDecrease C μ a k sc (.name f) ty args st memo)
    (call_lt : ∀ ps r ext p n, fnParts? ty = some (ps, [r], ext) → fnMemRet C r = false →
      fnCompTy? C r = some (p, n) →
      WellFoundedRelation.rel (μ (.callRet f args
        (some (.fresh "se" st.2, p)) n false false true false) sc) a) :
    knotF C k (.hoist (.call f args)) sc st memo =
      knotF C (ElabV2.cut μ a k) (.hoist (.call f args)) sc st memo := by
  apply HoistFunctionValue.named_cut_run C μ a k sc st memo f args ty entry
    not_callValue undeclared typed _ call_lt
  intro ps r ext parts mem
  exact CallDispatchConditional.memory_cut C μ a k sc (.name f) ty args st memo
    (memory_lt ps r ext parts mem)
end FunctionValue

/-- The selected ERC-7201 entry uses decreases only for the actual synthesized
nonliteral traversal; other arities and literals impose no callback obligation. -/
theorem erc7201_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo)
    (builtin : sc.funs.all (·.1 != "erc7201") = true)
    (synth_lt : ∀ a, args = [a] → a.bytesLit? = none → ∀ site,
      DecodeReached k (fun K => (callBodyRec C K).hoist (erc7201Synth a)) sc st memo site →
      WellFoundedRelation.rel (μ site.entry site.scope) cutoff) :
    knotF C (ElabV2.cut μ cutoff k) (.hoist (.call "erc7201" args)) sc st memo =
      knotF C k (.hoist (.call "erc7201" args)) sc st memo := by
  change hoistWith C (callBodyRec C (ElabV2.cut μ cutoff k)) (.call "erc7201" args) sc st memo =
    hoistWith C (callBodyRec C k) (.call "erc7201" args) sc st memo
  have read_at (F : ElabScope → ElabM (SProg C × RawExpr)) :
      (read >>= F) sc st memo = F sc sc st memo := rfl
  have fold : (liftM (RawExpr.call "erc7201" args).foldConst : ElabM RawExpr) =
      pure (.call "erc7201" args) := rfl
  unfold hoistWith
  rw [fold]
  simp -zeta only [pure_bind]
  change ((read >>= _) : ElabM (SProg C × RawExpr)) sc st memo =
    ((read >>= _) : ElabM (SProg C × RawExpr)) sc st memo
  rw [read_at, read_at]
  have hprefix : "erc7201".startsWith "#bytesPrefix" = false := by decide
  have name : ("erc7201" == "erc7201") = true := rfl
  simp -zeta only [builtin, hprefix, name, Bool.true_and, Bool.false_eq_true,
    if_false, if_true, bind_pure]
  exact hoistERC7201_cut_run C μ cutoff k sc st memo args synth_lt

/-- Plain ABI encoding uses the actual transformed argument trace and the
standard encoder's reached statement categories at its returned complete state. -/
theorem standardEncode_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo)
    (builtin : sc.funs.all (·.1 != "abi.encode") = true)
    (argument_lt : ∀ marks s m, abiMarks C args sc st memo = .ok ((marks, s), m) →
      ∀ site, DecodeReached k
        (fun K => (callBodyRec C K).hoistArgs
          ((encodeInputs args).map fun (a : RawExpr) => if a.bytesLit?.isSome then .num 0 else a))
        sc s m site → WellFoundedRelation.rel (μ site.entry site.scope) cutoff)
    (encoding_sites : ∀ marks s m, abiMarks C args sc st memo = .ok ((marks, s), m) →
      ∀ P args' s' m', (callBodyRec C k).hoistArgs
        ((encodeInputs args).map fun (a : RawExpr) => if a.bytesLit?.isSome then .num 0 else a) sc s m =
          .ok (((P, args'), s'), m') →
      ∀ site, HoistEncodeConditional.EncodingM.StandardBelow μ cutoff k false
        (encodeRestored (encodeInputs args) args') marks none sc s' m' site) :
    knotF C (ElabV2.cut μ cutoff k) (.hoist (.call "abi.encode" args)) sc st memo =
      knotF C k (.hoist (.call "abi.encode" args)) sc st memo := by
  have entry (K : DecodeKnot C) : knotF C K (.hoist (.call "abi.encode" args)) sc st memo =
      (do let marks ← abiMarks C args
          let (P, args') ← (callBodyRec C K).hoistArgs
            ((encodeInputs args).map fun (a : RawExpr) => if a.bytesLit?.isSome then .num 0 else a)
          let (Q, e) ← abiEncodeWith C (callBodyRec C K) true false
            (encodeRestored (encodeInputs args) args') marks none
          pure (P ++ Q, e)) sc st memo := by
    change hoistWith C (callBodyRec C K) (.call "abi.encode" args) sc st memo = _
    have read_at (F : ElabScope → ElabM (SProg C × RawExpr)) :
        (read >>= F) sc st memo = F sc sc st memo := rfl
    have fold : (liftM (RawExpr.call "abi.encode" args).foldConst : ElabM RawExpr) =
        pure (.call "abi.encode" args) := rfl
    have hp : "abi.encode".startsWith "#bytesPrefix" = false := by
      apply prefix_first_ne _ _ <;> decide
    have he : ("abi.encode" == "erc7201") = false := by decide
    have hh : isHashName "abi.encode" = false := rfl
    have hs : ("abi.encode" == "abi.encodeWithSelector" || "abi.encode" == "abi.encodeWithSignature" ||
        "abi.encode" == "abi.encodeCall") = false := by decide
    have ha : ("abi.encode" == "abi.encode" || "abi.encode" == "abi.encodePacked" ||
        "abi.encode" == "string.concat" || "abi.encode" == "bytes.concat") = true := by decide
    have hn : ("abi.encode" == "abi.encode") = true := rfl
    have ht : ("abi.encode" == "string.concat") = false := by decide
    unfold hoistWith
    rw [fold]
    simp -zeta only [pure_bind]
    change ((read >>= _) : ElabM (SProg C × RawExpr)) sc st memo = _
    rw [read_at]
    simp -zeta only [builtin, hp, he, hh, hs, ha, hn, ht, Bool.true_and,
      Bool.false_eq_true, if_false, if_true]
    rfl
  rw [entry, entry]
  apply bind_run sc st memo _ _ _ _ rfl
  intro marks s m hm
  obtain ⟨sites, trace⟩ := HoistArgumentTrace.callBodyHoistArgs_trace C k
    ((encodeInputs args).map fun (a : RawExpr) => if a.bytesLit?.isSome then .num 0 else a) sc s m
  apply bind_run sc s m _ _ _ _
    (trace.cut_run μ cutoff (fun site hs => argument_lt marks s m hm site ⟨sites, trace, hs⟩)).symm
  intro ⟨P, args'⟩ s' m' ha
  apply bind_run sc s' m' _ _ _ _
  · apply HoistEncodeConditional.EncodingM.standard_cut_run
    all_goals exact encoding_sites marks s m hm P args' s' m' ha _
  · intros; rfl

/-- The receiver effect prefix selected by the original encodeCall arguments. -/
def selectorReceiver (k : DecodeKnot C) (f : String) (args : List RawExpr) : ElabM (SProg C) :=
  match f, args with
  | "abi.encodeCall", [.field r _, _] => do
    if r.isPure then pure [] else
      let (P, r') ← (callBodyRec C k).hoist r
      let (Q, _) ← captureExpr C r'
      pure (P ++ Q)
  | _, _ => pure []

/-- The optional receiver prefix has a production trace; a pure receiver or a
failed hoist introduces no capture-suffix obligation. -/
theorem selectorReceiver_trace (k : DecodeKnot C) (f : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C k (fun K => selectorReceiver K f args) sc st memo sites := by
  unfold selectorReceiver
  split
  · split
    · exact ⟨[], .constant _ _ _ _⟩
    · apply DecodeTrace.bind_exists
      · exact HoistArgumentTrace.callBodyHoist_trace C k _ sc st memo
      rintro ⟨P, r⟩ next nextMemo _
      exact ⟨[], .constant _ _ _ _⟩
  · exact ⟨[], .constant _ _ _ _⟩

/-- The selector's bytes marker is stripped exactly once before hoisting. -/
def stripEncodeSelector (sel : RawExpr) : RawExpr :=
  match sel with
  | .call g [x] => if (abiBytesMark? g).isSome then x else sel
  | _ => sel

/-- Preparation preserves selection refusals, receiver effects, selector hoist,
marks and transformed arguments in their production order. -/
def selectorPreparation (k : DecodeKnot C) (f : String) (args : List RawExpr) :
    ElabM (SProg C × RawExpr × List RawExpr × List (Option AbiKind)) := do
  let some (sel, rest) ← ElabM.lift (encodeSelector? C (← ctx) f args)
    | throw s!"{f}: its selector or signature first"
  let H ← selectorReceiver k f args
  let (P, sel') ← (callBodyRec C k).hoist (stripEncodeSelector sel)
  let marks ← abiMarks C rest
  let (Q, rest') ← (callBodyRec C k).hoistArgs
    ((encodeInputs rest).map fun (a : RawExpr) => if a.bytesLit?.isSome then .num 0 else a)
  pure (H ++ P ++ Q, sel', encodeRestored (encodeInputs rest) rest', marks)

/-- Every preparation trace is built from the actual successful prefixes,
including the post-capture context, counter and memo. No trace is assumed. -/
theorem selectorPreparation_trace (k : DecodeKnot C) (f : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C k (fun K => selectorPreparation K f args) sc st memo sites := by
  unfold selectorPreparation
  apply DecodeTrace.bind_exists
  · exact ⟨[], .constant ctx sc st memo⟩
  intro Γ s m _
  apply DecodeTrace.bind_exists
  · exact ⟨[], .constant _ sc s m⟩
  intro selected s1 m1 _
  cases selected with
  | none => exact ⟨[], .constant _ _ _ _⟩
  | some selected =>
    rcases selected with ⟨sel, rest⟩
    apply DecodeTrace.bind_exists
    · exact selectorReceiver_trace k f args sc s1 m1
    intro H s2 m2 _
    apply DecodeTrace.bind_exists
    · exact HoistArgumentTrace.callBodyHoist_trace C k _ sc s2 m2
    rintro ⟨P, sel'⟩ s3 m3 _
    apply DecodeTrace.bind_exists
    · exact ⟨[], .constant _ sc s3 m3⟩
    intro marks s4 m4 _
    apply DecodeTrace.bind_exists
    · exact HoistArgumentTrace.callBodyHoistArgs_trace C k _ sc s4 m4
    rintro ⟨Q, rest'⟩ s5 m5 _
    exact ⟨[], .constant _ sc s5 m5⟩

/-- The outer selector/signature/encodeCall route is precisely its preparation
followed by standard encoding with the actual hoisted selector. -/
theorem selector_entry_run (k : DecodeKnot C) (f : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (route : f = "abi.encodeWithSelector" ∨ f = "abi.encodeWithSignature" ∨ f = "abi.encodeCall")
    (builtin : sc.funs.all (·.1 != f) = true) :
    knotF C k (.hoist (.call f args)) sc st memo =
      (do let (P, sel, rest, marks) ← selectorPreparation k f args
          let (Q, e) ← abiEncodeWith C (callBodyRec C k) true false rest marks (some sel)
          pure (P ++ Q, e)) sc st memo := by
  change hoistWith C (callBodyRec C k) (.call f args) sc st memo =
    (do let (P, sel, rest, marks) ← selectorPreparation k f args
        let (Q, e) ← (callBodyRec C k).abiEncode true false rest marks (some sel)
        pure (P ++ Q, e)) sc st memo
  unfold selectorPreparation selectorReceiver
  generalize callBodyRec C k = rc
  have read_at (F : ElabScope → ElabM (SProg C × RawExpr)) :
      (read >>= F) sc st memo = F sc sc st memo := rfl
  have fold : (liftM (RawExpr.call f args).foldConst : ElabM RawExpr) = pure (.call f args) := rfl
  have hp : f.startsWith "#bytesPrefix" = false := by
    apply prefix_first_ne _ _ (by decide)
    rcases route with rfl | rfl | rfl <;> decide
  have he : (f == "erc7201") = false := by rcases route with rfl | rfl | rfl <;> decide
  have hh : isHashName f = false := by rcases route with rfl | rfl | rfl <;> decide
  have hs : (f == "abi.encodeWithSelector" || f == "abi.encodeWithSignature" ||
      f == "abi.encodeCall") = true := by rcases route with rfl | rfl | rfl <;> decide
  unfold hoistWith
  rw [fold]
  simp -zeta only [pure_bind]
  rcases route with rfl | rfl | rfl
  all_goals
    change ((read >>= _) : ElabM (SProg C × RawExpr)) sc st memo = _
    rw [read_at]
    simp -zeta only [builtin, hp, he, hh, hs, Bool.true_and, Bool.false_eq_true, if_false, if_true]
    simp -zeta only [stripEncodeSelector, encodeInputs, encodeRestored, bind_assoc, pure_bind]
    apply bind_run sc st memo _ _ _ _ rfl
    intro Γ s m _
    apply bind_run sc s m _ _ _ _ rfl
    intro selected s' m' _
    cases selected with
    | none => rfl
    | some selected =>
      rcases selected with ⟨sel, rest⟩
      split <;> simp only [bind_assoc, pure_bind]
      all_goals try { exfalso; exact (by decide : "abi.encodeWithSelector" ≠ "abi.encodeCall") ‹_› }
      all_goals try { exfalso; exact (by decide : "abi.encodeWithSignature" ≠ "abi.encodeCall") ‹_› }
      all_goals first | rfl | (split <;> (try simp only [bind_assoc, pure_bind]) <;> rfl)

/-- Selector-route agreement follows only from reached preparation callbacks
and reached encoder statements after that exact successful preparation. -/
theorem selector_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (route : f = "abi.encodeWithSelector" ∨ f = "abi.encodeWithSignature" ∨ f = "abi.encodeCall")
    (builtin : sc.funs.all (·.1 != f) = true)
    (preparation_lt : ∀ site,
      DecodeReached k (fun K => selectorPreparation K f args) sc st memo site →
      WellFoundedRelation.rel (μ site.entry site.scope) cutoff)
    (encoding_lt : ∀ P sel rest marks s m,
      selectorPreparation k f args sc st memo = .ok (((P, sel, rest, marks), s), m) →
      ∀ site, HoistEncodeConditional.EncodingM.StandardBelow μ cutoff k false
        rest marks (some sel) sc s m site) :
    knotF C (ElabV2.cut μ cutoff k) (.hoist (.call f args)) sc st memo =
      knotF C k (.hoist (.call f args)) sc st memo := by
  rw [selector_entry_run _ _ _ _ _ _ route builtin, selector_entry_run _ _ _ _ _ _ route builtin]
  obtain ⟨sites, trace⟩ := selectorPreparation_trace k f args sc st memo
  apply bind_run sc st memo _ _ _ _
    (trace.cut_run μ cutoff (fun site hs => preparation_lt site ⟨sites, trace, hs⟩)).symm
  rintro ⟨P, sel, rest, marks⟩ s m returned
  apply bind_run sc s m _ _ _ _
  · apply HoistEncodeConditional.EncodingM.standard_cut_run
    all_goals exact encoding_lt P sel rest marks s m returned _
  · intros; rfl

open HoistFunctionValue in
/-- The selected ordinary-call arm agrees at the complete initial state when
only its reached argument and result callbacks strictly decrease. -/
theorem declared_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (entry : Entry C sc f args) (ordinary : (f == callValueName) = false)
    (untyped : sc.funs.all (·.1 != f) = true → fnTyOf? C st.1 f = none)
    (ordinary_sites_lt : ∀ site,
      DecodeReached k (fun K => HoistCallResult.declaredCall C K f args) sc st memo site →
      WellFoundedRelation.rel (μ site.entry site.scope) cutoff) :
    knotF C k (.hoist (.call f args)) sc st memo =
      knotF C (ElabV2.cut μ cutoff k) (.hoist (.call f args)) sc st memo := by
  have arguments := StmtTraceExistence.hoistCallArgs_trace C k f args sc st memo
  obtain ⟨sites, traced⟩ := HoistCallResult.declaredCall_trace C k f args sc st memo ordinary arguments
  have tail := traced.cut_run μ cutoff (fun site member => ordinary_sites_lt site ⟨sites, traced, member⟩)
  change RunEq sc st memo (hoistWith C (callBodyRec C k) (.call f args))
    (hoistWith C (callBodyRec C (ElabV2.cut μ cutoff k)) (.call f args))
  unfold hoistWith
  extract_lets
  refine RunEq.fold_bind rfl ?_
  revert entry
  split
  all_goals try (rename_i heq; injection heq; done)
  all_goals try
    (rename_i heq; injection heq with hf ha; subst f args
     exact fun entry => (entry.generic (by first
       | exact .bytesIndex _ _ _ rfl | exact .sliceIndex _ _ _ _ rfl
       | exact .sliceAt _ _ rfl | exact .sliceLength _ rfl
       | exact .sliceDecode _ _ rfl | exact .sliceCopy _ rfl
       | exact .array _ rfl)).elim)
  all_goals try exact fun _ => rfl
  rename_i g as _ _ _ _ _ _ _ heq
  injection heq with hf ha
  subst f args
  intro entry
  have hb := entry.builtins
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hb
  have hcast : (castTy? g).isSome = false := congrArg Option.isSome entry.cast
  iterate 14
    try extract_lets -underBinder
    try with_reducible_and_instances apply RunEq.pure_bind
    try (with_reducible_and_instances apply RunEq.read_bind; extract_lets -underBinder)
    first
    | with_reducible refine RunEq.cond_false (by first
        | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
        | exact entry.struct | exact hcast | exact ordinary) ?_
    | simp -zeta only [entry.bytes, entry.enums]
    | skip
    try dsimp +zetaDelta -zeta only
  apply RunEq.cond
  · intro hfuns
    with_reducible_and_instances apply RunEq.ctx_bind
    simp -zeta only [untyped hfuns]
    exact tail
  · intro _
    exact tail

/-- The actual callbacks of the indirect function-value arm, including its
optional storage-push prelude and named-function redirect. -/
structure CallValueBelow (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) : Prop where
  base : ∀ b, args = [.field b "push"] → ∀ site,
    DecodeReached k (fun K => (callBodyRec C K).hoist b) sc st memo site →
    WellFoundedRelation.rel (μ site.entry site.scope) cutoff
  push : ∀ b out s m R p, args = [.field b "push"] →
    (callBodyRec C k).hoist b sc st memo = .ok ((out, s), m) →
    synth C s.1.toNCtx out.2 = .ok (.path (.ref (.array (.ref R))) p) →
    WellFoundedRelation.rel (μ (.stmt (.declStoragePush
      (rawTyW (placeShape C s.1 (.index out.2 (.num 0))) (.ref R) "")
      (toString (Var.fresh "sp" s.2)) out.2)) sc) cutoff
  redirect : ∀ g rest, args = .name g :: rest → sc.funs.any (·.1 == g) = true →
    WellFoundedRelation.rel (μ (.hoist (.call g rest)) sc) cutoff
  memory : ∀ h rest s m ty ps r ext, args = h :: rest →
    HoistFunctionValue.Reached C (callBodyRec C k).hoist sc st memo h rest s m →
    fnTyOfExpr C s.1 h = some ty → fnParts? ty = some (ps, [r], ext) → fnMemRet C r = true →
    CallDispatchConditional.MemoryDecrease C μ cutoff k sc h ty rest s m
  scalar : ∀ h rest s m ty ps r ext p n, args = h :: rest →
    HoistFunctionValue.Reached C (callBodyRec C k).hoist sc st memo h rest s m →
    fnTyOfExpr C s.1 h = some ty → fnParts? ty = some (ps, [r], ext) →
    fnMemRet C r = false → fnCompTy? C r = some (p, n) →
    WellFoundedRelation.rel (μ (.callRet callValueName (h :: rest)
      (some (.fresh "se" s.2, p)) n false false true false) sc) cutoff

/-- A named function value demands only the result route selected by its
actual parsed type. A rejected type contributes no callback inequality. -/
structure NamedValueBelow (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (f ty : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) : Prop where
  memory : ∀ ps r ext, fnParts? ty = some (ps, [r], ext) → fnMemRet C r = true →
    CallDispatchConditional.MemoryDecrease C μ cutoff k sc (.name f) ty args st memo
  scalar : ∀ ps r ext p n, fnParts? ty = some (ps, [r], ext) → fnMemRet C r = false →
    fnCompTy? C r = some (p, n) → WellFoundedRelation.rel
      (μ (.callRet f args (some (.fresh "se" st.2, p)) n false false true false) sc) cutoff

/-- Decreases for precisely the function-call route selected by production.
Declared functions shadow local function-value typing; no unused route is
required to decrease. Earlier conversion/struct/builtin guards belong to Entry. -/
def DispatchBelow (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  if f == callValueName then CallValueBelow μ cutoff k args sc st memo
  else if sc.funs.all (·.1 != f) then
    match fnTyOf? C st.1 f with
    | some ty => NamedValueBelow μ cutoff k f ty args sc st memo
    | none => ∀ site, DecodeReached k
        (fun K => HoistCallResult.declaredCall C K f args) sc st memo site →
        WellFoundedRelation.rel (μ site.entry site.scope) cutoff
  else ∀ site, DecodeReached k
      (fun K => HoistCallResult.declaredCall C K f args) sc st memo site →
      WellFoundedRelation.rel (μ site.entry site.scope) cutoff

/-- Complete function-dispatch agreement after the earlier production arms
have fallen through, with arbitrary knots, measures, scope and both state layers. -/
theorem dispatch_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (entry : HoistFunctionValue.Entry C sc f args)
    (below : DispatchBelow μ cutoff k f args sc st memo) :
    knotF C k (.hoist (.call f args)) sc st memo =
      knotF C (ElabV2.cut μ cutoff k) (.hoist (.call f args)) sc st memo := by
  by_cases indirect : (f == callValueName) = true
  · have name : f = callValueName := by simpa only [beq_iff_eq] using indirect
    subst f
    have h : CallValueBelow μ cutoff k args sc st memo := by
      simpa only [DispatchBelow, indirect, if_true] using below
    exact functionValue_entry_cut_run μ cutoff k sc st memo args entry
      h.base h.push h.redirect h.memory h.scalar
  · have ordinary : (f == callValueName) = false := Bool.eq_false_iff.mpr indirect
    by_cases undeclared : sc.funs.all (·.1 != f) = true
    · cases typed : fnTyOf? C st.1 f with
      | none =>
        apply declared_entry_cut_run μ cutoff k f args sc st memo entry ordinary (fun _ => typed)
        simpa only [DispatchBelow, ordinary, Bool.false_eq_true, if_false, undeclared, if_true, typed]
          using below
      | some ty =>
        have h : NamedValueBelow μ cutoff k f ty args sc st memo := by
          simpa only [DispatchBelow, ordinary, Bool.false_eq_true, if_false, undeclared, if_true, typed]
            using below
        exact namedFunctionValue_entry_cut_run μ cutoff k sc st memo f args ty entry ordinary
          undeclared typed h.memory h.scalar
    · apply declared_entry_cut_run μ cutoff k f args sc st memo entry ordinary
        (fun h => (undeclared h).elim)
      simpa only [DispatchBelow, ordinary, Bool.false_eq_true, if_false, undeclared] using below

/-- Exact conversion fallthrough supplies the remaining function-dispatch
entry guards; dedicated shapes and earlier builtins retain their priority. -/
theorem conversion_fallthrough_entry (sc : ElabScope) (f : String) (args : List RawExpr)
    (generic : Conversion.dedicated f args = false)
    (bytes : (RawExpr.call f args).bytesLit? = none)
    (earlier : (sc.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false)
    (selected : Conversion.select C sc f args = none)
    (noStruct : (sc.funs.all (·.1 != f) && !(C.structFields f).isEmpty) = false) :
    HoistFunctionValue.Entry C sc f args := by
  have address : (sc.funs.all (·.1 != f) && f == "address") = false := by
    cases ht : (sc.funs.all (·.1 != f) && f == "address") with
    | false => rfl
    | true => simp [Conversion.select, generic, bytes, earlier, ht] at selected
  have enums : lookupBy f C.enums = none := by
    cases he : lookupBy f C.enums with
    | none => rfl
    | some ms => simp [Conversion.select, generic, bytes, earlier, address, he] at selected
  have cast : castTy? f = none := by
    cases hc : castTy? f with
    | none => rfl
    | some t => simp [Conversion.select, generic, bytes, earlier, address, enums, hc] at selected
  refine ⟨?_, bytes, ?_, enums, cast, noStruct⟩
  · intro special
    cases special <;> subst f <;> simp [Conversion.dedicated] at generic
  · intro X hX
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hX
    rcases hX with hX | hX | hX | hX | hX | hX | hX <;> subst X
    all_goals
      cases hb : sc.funs.all (·.1 != f) <;> simp_all [Conversion.earlierBuiltin]

/-- Only the selected conversion or function-dispatch route contributes
actual-site decreases. Non-singleton conversions require no argument decrease. -/
def ConversionDispatchBelow (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  match Conversion.select C sc f args with
  | some _ => ∀ a, args = [a] → ∀ site,
      DecodeReached k (fun K => (callBodyRec C K).hoist a) sc st memo site →
      WellFoundedRelation.rel (μ site.entry site.scope) cutoff
  | none => DispatchBelow μ cutoff k f args sc st memo

/-- Conversion and function dispatch agree at arbitrary complete entry states.
Struct fallthrough is needed only if no conversion was selected. -/
theorem conversionDispatch_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo)
    (generic : Conversion.dedicated f args = false)
    (bytes : (RawExpr.call f args).bytesLit? = none)
    (earlier : (sc.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false)
    (noStruct : Conversion.select C sc f args = none →
      (sc.funs.all (·.1 != f) && !(C.structFields f).isEmpty) = false)
    (below : ConversionDispatchBelow μ cutoff k f args sc st memo) :
    knotF C k (.hoist (.call f args)) sc st memo =
      knotF C (ElabV2.cut μ cutoff k) (.hoist (.call f args)) sc st memo := by
  cases selected : Conversion.select C sc f args with
  | some arm =>
    exact (Conversion.conversion_cut_run C μ cutoff k sc st memo f args arm selected
      (by simpa only [ConversionDispatchBelow, selected] using below)).symm
  | none =>
    exact dispatch_entry_cut_run μ cutoff k f args sc st memo
      (conversion_fallthrough_entry sc f args generic bytes earlier selected (noStruct selected))
      (by simpa only [ConversionDispatchBelow, selected] using below)

/-- Exact-shape routing to the existing struct implementation. Reserved
internal names are allowed when their dedicated argument shape does not match. -/
theorem struct_entry_run (rc : ElabRec C) (sc : ElabScope) (f : String) (args : List RawExpr)
    (generic : Conversion.dedicated f args = false)
    (bytes : (RawExpr.call f args).bytesLit? = none)
    (earlier : (sc.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false)
    (selected : Conversion.select C sc f args = none)
    (hstruct : (sc.funs.all (·.1 != f) && !(C.structFields f).isEmpty) = true) :
    hoistWith C rc (.call f args) sc =
      HoistStructConditional.structLiteral C rc.elabStmtsP f args sc := by
  have hs := hstruct
  simp only [Bool.and_eq_true, Bool.not_eq_true] at hs
  obtain ⟨hfun, hfields⟩ := hs
  have address : (sc.funs.all (·.1 != f) && f == "address") = false := by
    cases ht : (sc.funs.all (·.1 != f) && f == "address") with
    | false => rfl
    | true => simp [Conversion.select, generic, bytes, earlier, ht] at selected
  have enums : lookupBy f C.enums = none := by
    cases he : lookupBy f C.enums with
    | none => rfl
    | some ms => simp [Conversion.select, generic, bytes, earlier, address, he] at selected
  have cast : castTy? f = none := by
    cases hc : castTy? f with
    | none => rfl
    | some t => simp [Conversion.select, generic, bytes, earlier, address, enums, hc] at selected
  have prior : f.startsWith "#bytesPrefix" = false ∧ (f == "erc7201") = false ∧
      isHashName f = false ∧
      (f == "abi.encodeWithSelector" || f == "abi.encodeWithSignature" || f == "abi.encodeCall") = false ∧
      (f == "abi.encode" || f == "abi.encodePacked" || f == "string.concat" || f == "bytes.concat") = false ∧
      (f == "abi.decode" || f == abiDecodeName) = false ∧ (f == "address") = false := by
    simp_all [Conversion.earlierBuiltin, Bool.or_eq_false_iff]
    exact address hfun
  obtain ⟨hprefix, herc, hhash, hsel, henc, hdec, haddr⟩ := prior
  have hfold : (liftM (RawExpr.call f args).foldConst : ElabM RawExpr) =
      pure (.call f args) := rfl
  funext st memo
  change HoistFunctionValue.RunEq sc st memo (hoistWith C rc (.call f args))
    (HoistStructConditional.structLiteral C rc.elabStmtsP f args)
  unfold hoistWith
  rw [hfold, pure_bind]
  dsimp +zetaDelta only
  split
  all_goals try (rename_i heq; cases heq; first | done | (simp [Conversion.dedicated] at generic; done))
  all_goals try (exfalso; rename_i h _ _ _; exact h f args rfl)
  rename_i heq
  cases heq
  rw [bytes]
  dsimp only
  simp -zeta only [hprefix, herc, hhash, hsel, henc, hdec, haddr, enums, cast, hfields,
    Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.and_true,
    Bool.not_false, pure_bind]
  change ((read : ElabM ElabScope) >>= _) sc st memo = _
  have readLeft (F : ElabScope → ElabM (SProg C × RawExpr)) :
      ((read : ElabM ElabScope) >>= F) sc st memo = F sc sc st memo := rfl
  simp -zeta only [readLeft, hfun, ↓reduceIte]
  rfl

/-- Struct agreement uses only the existing reached generated-statement
inequalities, with exact production routing and complete initial state. -/
theorem struct_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo)
    (generic : Conversion.dedicated f args = false)
    (bytes : (RawExpr.call f args).bytesLit? = none)
    (earlier : (sc.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false)
    (selected : Conversion.select C sc f args = none)
    (hstruct : (sc.funs.all (·.1 != f) && !(C.structFields f).isEmpty) = true)
    (below : HoistStructConditional.Below C μ cutoff k sc f args st memo) :
    knotF C k (.hoist (.call f args)) sc st memo =
      knotF C (ElabV2.cut μ cutoff k) (.hoist (.call f args)) sc st memo := by
  change hoistWith C (callBodyRec C k) (.call f args) sc st memo =
    hoistWith C (callBodyRec C (ElabV2.cut μ cutoff k)) (.call f args) sc st memo
  rw [struct_entry_run _ _ _ _ generic bytes earlier selected hstruct,
    struct_entry_run _ _ _ _ generic bytes earlier selected hstruct]
  exact (HoistStructConditional.structLiteral_cut_run C μ cutoff k sc st memo f args below).symm

/-- The selected tail of a generic call: conversion, then struct construction,
then function dispatch. Each branch retains its own actual reached decreases. -/
def CallTailBelow (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  match Conversion.select C sc f args with
  | some _ => ConversionDispatchBelow μ cutoff k f args sc st memo
  | none => if sc.funs.all (·.1 != f) && !(C.structFields f).isEmpty then
      HoistStructConditional.Below C μ cutoff k sc f args st memo
    else DispatchBelow μ cutoff k f args sc st memo

/-- The entire conversion/struct/function tail agrees after the earlier
production shapes, byte literal and builtin routes have fallen through. -/
theorem callTail_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo)
    (generic : Conversion.dedicated f args = false)
    (bytes : (RawExpr.call f args).bytesLit? = none)
    (earlier : (sc.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false)
    (below : CallTailBelow μ cutoff k f args sc st memo) :
    knotF C k (.hoist (.call f args)) sc st memo =
      knotF C (ElabV2.cut μ cutoff k) (.hoist (.call f args)) sc st memo := by
  cases selected : Conversion.select C sc f args with
  | some arm =>
    apply conversionDispatch_entry_cut_run μ cutoff k f args sc st memo generic bytes earlier
    · intro impossible; rw [selected] at impossible; cases impossible
    · simpa only [CallTailBelow, selected] using below
  | none =>
    cases hs : (sc.funs.all (·.1 != f) && !(C.structFields f).isEmpty) with
    | true =>
      exact struct_entry_cut_run μ cutoff k f args sc st memo generic bytes earlier selected hs
        (by simpa only [CallTailBelow, selected, hs, if_true] using below)
    | false =>
      apply conversionDispatch_entry_cut_run μ cutoff k f args sc st memo generic bytes earlier
        (fun _ => hs)
      simpa only [CallTailBelow, ConversionDispatchBelow, selected, hs,
        Bool.false_eq_true, if_false] using below


/-- Only statements actually reached while opening this slice must decrease. -/
def SlicePreludeBelow (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (view : RawExpr) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) : Prop :=
  ∀ opened st1 memo1, sliceDecodeOpen view sc st memo = .ok ((opened, st1), memo1) →
    ∀ s st2 memo2, DecodeStmtReached C k sc opened.2 st1 memo1 s st2 memo2 →
      WellFoundedRelation.rel (μ (.stmt s) sc) cutoff

/-- The transformed child is inspected only after the actual opening and
prelude succeed, with their returned context, counter and memo. -/
def SliceResumeBelow (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (view : RawExpr) (next : SliceView → RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  ∀ out st1 memo1,
    sliceDecodePrefix C (callBodyRec C k) view sc st memo = .ok ((out, st1), memo1) →
    ∀ site, DecodeReached k (fun K => (callBodyRec C K).hoist (next out.1))
      sc st1 memo1 site → WellFoundedRelation.rel (μ site.entry site.scope) cutoff

/-- Slice length agreement uses the opened length, not the original view,
and preserves failures and the complete returned state. -/
theorem sliceLength_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (view : RawExpr) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (prelude : SlicePreludeBelow μ cutoff k view sc st memo)
    (length : SliceResumeBelow μ cutoff k view SliceView.len sc st memo) :
    knotF C k (.hoist (.call "#sliceLength" [view])) sc st memo =
      knotF C (ElabV2.cut μ cutoff k) (.hoist (.call "#sliceLength" [view])) sc st memo := by
  exact (HoistSlice.sliceLength_covered C k sc st memo view
    (fun site => WellFoundedRelation.rel (μ site.entry site.scope) cutoff) prelude
    (fun out st1 memo1 run _ =>
      HoistSlice.Covered.hoist _ (length out st1 memo1 run))).cut_run μ cutoff

/-- Slice element access resumes at the exact generated subscript after its
prelude; only recursive sites reached by that subscript need decrease. -/
theorem sliceAt_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (view ix : RawExpr) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (prelude : SlicePreludeBelow μ cutoff k view sc st memo)
    (subscript : SliceResumeBelow μ cutoff k view (fun v => .index (.name v.base)
      (.call "#sliceIndex" [v.off, v.len, ix, .field (.name v.base) "length"])) sc st memo) :
    knotF C k (.hoist (.call "#sliceAt" [view, ix])) sc st memo =
      knotF C (ElabV2.cut μ cutoff k) (.hoist (.call "#sliceAt" [view, ix])) sc st memo := by
  exact (HoistSlice.sliceAt_covered C k sc st memo view ix
    (fun site => WellFoundedRelation.rel (μ site.entry site.scope) cutoff) prelude
    (fun out st1 memo1 run _ =>
      HoistSlice.Covered.hoist _ (subscript out st1 memo1 run))).cut_run μ cutoff

/-- Slice decoding retains the original trailing arguments while passing the
opened view to the decoder at the successful prelude's complete state. -/
theorem sliceDecode_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (view : RawExpr) (rest : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo)
    (prelude : SlicePreludeBelow μ cutoff k view sc st memo)
    (decode : SliceResumeBelow μ cutoff k view (fun v => .call "abi.decode"
      (.call sliceViewName [.name v.base, v.off, v.len] :: rest)) sc st memo) :
    knotF C k (.hoist (.call "#sliceDecode" (view :: rest))) sc st memo =
      knotF C (ElabV2.cut μ cutoff k) (.hoist (.call "#sliceDecode" (view :: rest))) sc st memo := by
  exact (HoistSlice.sliceDecode_covered C k sc st memo view rest
    (fun site => WellFoundedRelation.rel (μ site.entry site.scope) cutoff) prelude
    (fun out st1 memo1 run _ =>
      HoistSlice.Covered.hoist _ (decode out st1 memo1 run))).cut_run μ cutoff


/-- A slice copy's body is constrained only after the actual opening, type
checks, fresh-name allocation and element-copy generation have succeeded. -/
def SliceCopyBodyBelow (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (view : RawExpr) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) : Prop :=
  ∀ out Γ q memo1,
    sliceDecodePrefix C (callBodyRec C k) view sc st memo = .ok ((out, (Γ, q)), memo1) →
    ∀ E (p : MPath C Γ.toNCtx.ctx (.ref (.array E))),
    synth C Γ.toNCtx (.name out.1.base) = .ok (.mpath (.ref (.array E)) p) →
    let ws := exprShape C Γ (.name out.1.base)
    (ws.any fun (n, _) => n.endsWith "#enum" || (n.splitOn "#function").length > 1) ≠ true →
    let L := toString (Var.fresh "se" q)
    let j := toString (Var.fresh "se" (q + 1))
    let r := toString (Var.fresh "mv" (q + 2))
    ∀ copy st2 memo2, sliceElementCopy E ws
      (.index (.name out.1.base) (sliceAdd out.1.off (.name j)))
      (.index (.name r) (.name j)) sc (Γ, q + 3) memo1 = .ok ((copy, st2), memo2) →
    let T := if abiTyName ws "" (.ref (.array E)) == some "bytes" then RawTy.named "bytes"
      else rawTyW ws (.ref (.array E)) ""
    ∀ s st3 memo3, DecodeStmtReached C k sc (sliceCopyBody out.1 T L j r copy)
      st2 memo2 s st3 memo3 → WellFoundedRelation.rel (μ (.stmt s) sc) cutoff

/-- Copy entry agreement uses only reached prelude and generated-body
statements, preserving all type/shape refusals and fresh names. -/
theorem sliceCopy_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (view : RawExpr) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (prelude : SlicePreludeBelow μ cutoff k view sc st memo)
    (body : SliceCopyBodyBelow μ cutoff k view sc st memo) :
    knotF C k (.hoist (.call "#sliceCopy" [view])) sc st memo =
      knotF C (ElabV2.cut μ cutoff k) (.hoist (.call "#sliceCopy" [view])) sc st memo := by
  exact (HoistSlice.sliceCopy_covered C k sc st memo view
    (fun site => WellFoundedRelation.rel (μ site.entry site.scope) cutoff) prelude
    (fun out Γ q m hr E p ht allowed copy s n hc _ =>
      body out Γ q m hr E p ht allowed copy s n hc)).cut_run μ cutoff

/-- Index decreases follow the actual index result, optional fresh capture,
held-index state, length result and successful bounds-expression elaboration. -/
structure SliceIndexBelow (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (off len ix : RawExpr) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) : Prop where
  index : ∀ site, DecodeReached k (fun K => (callBodyRec C K).hoist ix) sc st memo site →
    WellFoundedRelation.rel (μ site.entry site.scope) cutoff
  hold : ∀ kh Γ q memo1,
    (callBodyRec C k).hoist ix sc st memo = .ok ((kh, (Γ, q)), memo1) →
    sliceIndexDirect C Γ kh.2 ≠ true →
    WellFoundedRelation.rel
      (μ (.stmt (.decl (.named "uint") (toString (Var.fresh "se" q)) (some kh.2))) sc) cutoff
  rest : ∀ kh Γ q memo1,
    (callBodyRec C k).hoist ix sc st memo = .ok ((kh, (Γ, q)), memo1) →
    ∀ xv st2 memo2, HoistSlice.IndexHeld C k sc kh.2 Γ q memo1 xv st2 memo2 →
    (∀ site, DecodeReached k (fun K => (callBodyRec C K).hoist len) sc st2 memo2 site →
      WellFoundedRelation.rel (μ site.entry site.scope) cutoff) ∧
    ∀ lh st3 memo3, (callBodyRec C k).hoist len sc st2 memo2 = .ok ((lh, st3), memo3) →
    ∀ guard st4 memo4, checkIn C st3.1.toNCtx .bool (.binop .lt xv lh.2) sc st3 memo3 =
      .ok ((guard, st4), memo4) →
    ∀ site, DecodeReached k (fun K => (callBodyRec C K).hoist (sliceAdd off xv))
      sc st4 memo4 site → WellFoundedRelation.rel (μ site.entry site.scope) cutoff

/-- Slice indexing compares only its reached structural children and capture
statement. The unused `past` expression contributes no decrease obligation. -/
theorem sliceIndex_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (off len ix past : RawExpr) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (below : SliceIndexBelow μ cutoff k off len ix sc st memo) :
    knotF C k (.hoist (.call "#sliceIndex" [off, len, ix, past])) sc st memo =
      knotF C (ElabV2.cut μ cutoff k) (.hoist (.call "#sliceIndex" [off, len, ix, past])) sc st memo := by
  refine (HoistSlice.sliceIndex_covered C k sc st memo off len ix past
    (fun site => WellFoundedRelation.rel (μ site.entry site.scope) cutoff)
    (HoistSlice.Covered.hoist ix below.index) below.hold ?_).cut_run μ cutoff
  intro kh Γ q memo1 hr xv st2 memo2 held
  obtain ⟨length, sum⟩ := below.rest kh Γ q memo1 hr xv st2 memo2 held
  exact ⟨HoistSlice.Covered.hoist len length,
    fun lh st3 memo3 hl guard st4 memo4 hg =>
      HoistSlice.Covered.hoist _ (sum lh st3 memo3 hl guard st4 memo4 hg)⟩

/-- Byte indexing uses the captured base and index at their actual returned
states; shifted-byte callbacks follow successful bounds-expression elaboration. -/
structure BytesIndexBelow (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (b i : RawExpr) (n : Nat) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) : Prop where
  base : ∀ site, DecodeReached k (fun K => (callBodyRec C K).hoist b) sc st memo site →
    WellFoundedRelation.rel (μ site.entry site.scope) cutoff
  rest : ∀ bh st1 memo1, (callBodyRec C k).hoist b sc st memo = .ok ((bh, st1), memo1) →
    ∀ bc st2 memo2, captureExpr C bh.2 sc st1 memo1 = .ok ((bc, st2), memo2) →
    (∀ site, DecodeReached k (fun K => (callBodyRec C K).hoist i) sc st2 memo2 site →
      WellFoundedRelation.rel (μ site.entry site.scope) cutoff) ∧
    ∀ ih st3 memo3, (callBodyRec C k).hoist i sc st2 memo2 = .ok ((ih, st3), memo3) →
    ∀ ic st4 memo4, captureExpr C ih.2 sc st3 memo3 = .ok ((ic, st4), memo4) →
    ∀ guard st5 memo5, checkIn C st4.1.toNCtx .bool (.binop .lt ic.2 (.num n)) sc st4 memo4 =
      .ok ((guard, st5), memo5) →
    ∀ site, DecodeReached k (fun K => (callBodyRec C K).hoist
      (.binop .mod (.binop .shr bc.2
        (.binop .mulW (.num 8) (.binop .subW (.num (n - 1)) ic.2))) (.num 256)))
      sc st5 memo5 site → WellFoundedRelation.rel (μ site.entry site.scope) cutoff

/-- Fixed-byte indexing retains both captures, the emitted guard, the exact
shifted-byte expression and complete result, including any earlier failure. -/
theorem bytesIndex_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (b i : RawExpr) (n : Nat) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (below : BytesIndexBelow μ cutoff k b i n sc st memo) :
    knotF C k (.hoist (.call "#bytesIndex" [b, i, .num n])) sc st memo =
      knotF C (ElabV2.cut μ cutoff k) (.hoist (.call "#bytesIndex" [b, i, .num n])) sc st memo := by
  refine (HoistSlice.bytesIndex_covered C k sc st memo b i n
    (fun site => WellFoundedRelation.rel (μ site.entry site.scope) cutoff)
    (HoistSlice.Covered.hoist b below.base) ?_).cut_run μ cutoff
  intro bh st1 memo1 hb bc st2 memo2 hc
  obtain ⟨index, shifted⟩ := below.rest bh st1 memo1 hb bc st2 memo2 hc
  exact ⟨HoistSlice.Covered.hoist i index,
    fun ih st3 memo3 hi ic st4 memo4 hcap guard st5 memo5 hg =>
      HoistSlice.Covered.hoist _ (shifted ih st3 memo3 hi ic st4 memo4 hcap guard st5 memo5 hg)⟩


/-- The six dedicated slice/index shapes select only their own reached-site
premises. Other shapes are deliberately unselected and retain call fallthrough. -/
def SliceEntryBelow (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  match f, args with
  | "#bytesIndex", [b, i, .num n] => BytesIndexBelow μ cutoff k b i n sc st memo
  | "#sliceIndex", [off, len, ix, past] => SliceIndexBelow μ cutoff k off len ix sc st memo
  | "#sliceAt", [view, ix] => SlicePreludeBelow μ cutoff k view sc st memo ∧
      SliceResumeBelow μ cutoff k view (fun v => .index (.name v.base)
        (.call "#sliceIndex" [v.off, v.len, ix, .field (.name v.base) "length"])) sc st memo
  | "#sliceLength", [view] => SlicePreludeBelow μ cutoff k view sc st memo ∧
      SliceResumeBelow μ cutoff k view SliceView.len sc st memo
  | "#sliceDecode", view :: rest => SlicePreludeBelow μ cutoff k view sc st memo ∧
      SliceResumeBelow μ cutoff k view (fun v => .call "abi.decode"
        (.call sliceViewName [.name v.base, v.off, v.len] :: rest)) sc st memo
  | "#sliceCopy", [view] => SlicePreludeBelow μ cutoff k view sc st memo ∧
      SliceCopyBodyBelow μ cutoff k view sc st memo
  | _, _ => False

/-- Dedicated slice/index dispatch preserves its exact arities and numeric
width shape. No decrease for another route is required by the selected arm. -/
theorem slice_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo)
    (below : SliceEntryBelow μ cutoff k f args sc st memo) :
    knotF C k (.hoist (.call f args)) sc st memo =
      knotF C (ElabV2.cut μ cutoff k) (.hoist (.call f args)) sc st memo := by
  unfold SliceEntryBelow at below
  split at below
  · exact bytesIndex_entry_cut_run μ cutoff k _ _ _ sc st memo below
  · exact sliceIndex_entry_cut_run μ cutoff k _ _ _ _ sc st memo below
  · exact sliceAt_entry_cut_run μ cutoff k _ _ sc st memo below.1 below.2
  · exact sliceLength_entry_cut_run μ cutoff k _ sc st memo below.1 below.2
  · exact sliceDecode_entry_cut_run μ cutoff k _ _ sc st memo below.1 below.2
  · exact sliceCopy_entry_cut_run μ cutoff k _ sc st memo below.1 below.2
  · exact below.elim


/-- Byte-prefix decreases use the actually unwrapped operand and the landed
capture/body/conversion obligations, each guarded by its successful prefix. -/
structure BytesPrefixBelow (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) : Prop where
  operand : ∀ n a, HoistBytesPrefix.Accepted C f args st.1 n a → ∀ site,
    DecodeReached k (fun K => (callBodyRec C K).hoist (HoistBytesPrefix.operand a))
      sc st memo site → WellFoundedRelation.rel (μ site.entry site.scope) cutoff
  stages : HoistBytesPrefix.StagesBelow C μ cutoff k sc st memo f args

/-- The selected byte-prefix entry preserves every refusal and the complete
run; callback agreement follows from the actual-site strict inequalities. -/
theorem bytesPrefix_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo)
    (hprefix : f.startsWith "#bytesPrefix" = true)
    (builtin : sc.funs.all (·.1 != f) = true)
    (below : BytesPrefixBelow μ cutoff k f args sc st memo) :
    knotF C k (.hoist (.call f args)) sc st memo =
      knotF C (ElabV2.cut μ cutoff k) (.hoist (.call f args)) sc st memo :=
  (HoistBytesPrefix.bytesPrefixHoist_cut_run C μ cutoff k sc st memo f args
    hprefix builtin below.operand below.stages).symm

/-- The first two generic builtin routes select only their own obligations.
Shadowed names and later routes are unselected, retaining ordinary dispatch. -/
def EarlyBuiltinBelow (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  if sc.funs.all (·.1 != f) && f.startsWith "#bytesPrefix" then
    BytesPrefixBelow μ cutoff k f args sc st memo
  else if sc.funs.all (·.1 != f) && (f == "erc7201") then
    ∀ a, args = [a] → a.bytesLit? = none → ∀ site,
      DecodeReached k (fun K => (callBodyRec C K).hoist (erc7201Synth a))
        sc st memo site → WellFoundedRelation.rel (μ site.entry site.scope) cutoff
  else False

/-- Compose bytes-prefix and ERC-7201 in production order, without imposing
any callback condition belonging to an unselected or shadowed builtin. -/
theorem earlyBuiltin_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo)
    (below : EarlyBuiltinBelow μ cutoff k f args sc st memo) :
    knotF C k (.hoist (.call f args)) sc st memo =
      knotF C (ElabV2.cut μ cutoff k) (.hoist (.call f args)) sc st memo := by
  unfold EarlyBuiltinBelow at below
  split at below
  · rename_i selected
    simp only [Bool.and_eq_true] at selected
    exact bytesPrefix_entry_cut_run μ cutoff k f args sc st memo selected.2 selected.1 below
  · split at below
    · rename_i selected
      simp only [Bool.and_eq_true] at selected
      have name : f = "erc7201" := beq_iff_eq.mp selected.2
      subst f
      exact (erc7201_entry_cut_run μ cutoff k args sc st memo selected.1 below).symm
    · exact below.elim

/-- Shared argument-prefix decreases for plain and packed encoders. The
encoder obligation is selected only at the actual successful returned state. -/
structure PlainEncodingBelow (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) : Prop where
  arguments : ∀ marks s m, abiMarks C args sc st memo = .ok ((marks, s), m) →
    ∀ site, DecodeReached k (fun K => (callBodyRec C K).hoistArgs
      ((encodeInputs args).map fun (a : RawExpr) => if a.bytesLit?.isSome then .num 0 else a))
      sc s m site → WellFoundedRelation.rel (μ site.entry site.scope) cutoff
  encoding : ∀ marks s m, abiMarks C args sc st memo = .ok ((marks, s), m) →
    ∀ P args' s' m', (callBodyRec C k).hoistArgs
      ((encodeInputs args).map fun (a : RawExpr) => if a.bytesLit?.isSome then .num 0 else a)
      sc s m = .ok (((P, args'), s'), m') →
    if f == "abi.encode" then
      ∀ site, HoistEncodeConditional.EncodingM.StandardBelow μ cutoff k false
        (encodeRestored (encodeInputs args) args') marks none sc s' m' site
    else Packed.Below μ cutoff k (Packed.encode C (f == "string.concat")
      (encodeRestored (encodeInputs args) args') marks none) sc s' m'

/-- Encoding dispatch selects precisely one family's reached decreases.
Shadowed names and non-encoding routes remain outside this partial dispatcher. -/
def EncodingEntryBelow (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  if sc.funs.all (·.1 != f) then
    if f == "abi.encodeWithSelector" || f == "abi.encodeWithSignature" || f == "abi.encodeCall" then
      (∀ site, DecodeReached k (fun K => selectorPreparation K f args) sc st memo site →
        WellFoundedRelation.rel (μ site.entry site.scope) cutoff) ∧
      (∀ P sel rest marks s m,
        selectorPreparation k f args sc st memo = .ok (((P, sel, rest, marks), s), m) →
        ∀ site, HoistEncodeConditional.EncodingM.StandardBelow μ cutoff k false
          rest marks (some sel) sc s m site)
    else if f == "abi.encode" || f == "abi.encodePacked" || f == "string.concat" || f == "bytes.concat" then
      PlainEncodingBelow μ cutoff k f args sc st memo
    else False
  else False

/-- All seven ABI/string encoding entry routes agree under only their own
reached-site decreases, including selector preparation and transformed inputs. -/
theorem encoding_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo)
    (below : EncodingEntryBelow μ cutoff k f args sc st memo) :
    knotF C (ElabV2.cut μ cutoff k) (.hoist (.call f args)) sc st memo =
      knotF C k (.hoist (.call f args)) sc st memo := by
  unfold EncodingEntryBelow at below
  split at below
  · rename_i builtin
    split at below
    · rename_i selected
      have route : f = "abi.encodeWithSelector" ∨ f = "abi.encodeWithSignature" ∨
          f = "abi.encodeCall" := by
        simpa only [Bool.or_eq_true, beq_iff_eq, or_assoc] using selected
      exact selector_entry_cut_run μ cutoff k f args sc st memo route builtin below.1 below.2
    · split at below
      · rename_i selected
        have route : f = "abi.encode" ∨ f = "abi.encodePacked" ∨
            f = "string.concat" ∨ f = "bytes.concat" := by
          simpa only [Bool.or_eq_true, beq_iff_eq, or_assoc] using selected
        rcases route with plain | packed
        · subst f
          apply standardEncode_entry_cut_run μ cutoff k args sc st memo builtin below.arguments
          intro marks s m hm P args' s' m' ha
          simpa only [beq_self_eq_true, if_true] using below.encoding marks s m hm P args' s' m' ha
        · have notPlain : (f == "abi.encode") = false := by
            rcases packed with rfl | rfl | rfl <;> decide
          apply packed_entry_reached_cut_run μ cutoff k f args sc st memo packed builtin below.arguments
          intro marks s m hm P args' s' m' ha
          simpa only [notPlain, Bool.false_eq_true, if_false] using
            below.encoding marks s m hm P args' s' m' ha
      · exact below.elim
  · exact below.elim

/-- The two hash suffix requests are guarded by the actual successful input
and bytes runs. Their fresh names use the returned counters, not the entry counter. -/
structure HashContinuationBelow (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (input : ElabM (SProg C × RawExpr)) (ty member : String)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) : Prop where
  bytes : ∀ out stH memoH, input sc st memo = .ok ((out, stH), memoH) →
    hashBytesNeedsCapture C out.2 stH →
    WellFoundedRelation.rel (μ (.stmt (.declMemory (.named "bytes")
      (toString (Var.fresh "mv" stH.2)) (some out.2))) sc) cutoff
  result : ∀ out stH memoH, input sc st memo = .ok ((out, stH), memoH) →
    ∀ bytes stB memoB, abiMemBytesWith C (fun s => k (.stmt s)) out.2 sc stH memoH =
      .ok ((bytes, stB), memoB) →
    WellFoundedRelation.rel (μ (.stmt (.decl (.named ty)
      (toString (Var.fresh "se" stB.2)) (some (.field (.name bytes.2) member)))) sc) cutoff

/-- Hash arity chooses either the actual unary operand traversal or the single
transformed ecrecover ABI callback. Wrong arities impose no callback decreases. -/
def HashEntryBelow (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (kind : HashKind) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  if kind = .ecrecover then
    ∀ a b c d, args = [a,b,c,d] →
      WellFoundedRelation.rel (μ (.hoist (.call "abi.encode" [a,b,c,d])) sc) cutoff ∧
      HashContinuationBelow μ cutoff k (k (.hoist (.call "abi.encode" [a,b,c,d])))
        "address" (hashMember .ecrecover) sc st memo
  else ∀ a, args = [a] →
    (∀ site, DecodeReached k (fun K => (callBodyRec C K).hoist a) sc st memo site →
      WellFoundedRelation.rel (μ site.entry site.scope) cutoff) ∧
    HashContinuationBelow μ cutoff k ((callBodyRec C k).hoist a)
      (if kind.toStr == "ripemd160" then "bytes20" else "bytes32")
      (hashMember ((HashKind.ofName? kind.toStr).getD .keccak)) sc st memo

/-- Every selected hash entry agrees at arbitrary complete state, including
all malformed arities, using only the actual reached callback decreases. -/
theorem hash_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (kind : HashKind) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo)
    (builtin : sc.funs.all (·.1 != kind.toStr) = true)
    (below : HashEntryBelow μ cutoff k kind args sc st memo) :
    knotF C (ElabV2.cut μ cutoff k) (.hoist (.call kind.toStr args)) sc st memo =
      knotF C k (.hoist (.call kind.toStr args)) sc st memo := by
  by_cases recover : kind = .ecrecover
  · subst kind
    by_cases arity : args.length = 4
    · rcases List.exists_cons_of_length_eq_add_one arity with ⟨a, rest, rfl⟩
      simp only [List.length_cons, Nat.succ.injEq] at arity
      rcases List.exists_cons_of_length_eq_add_one arity with ⟨b, rest, rfl⟩
      simp only [List.length_cons, Nat.succ.injEq] at arity
      rcases List.exists_cons_of_length_eq_add_one arity with ⟨c, rest, rfl⟩
      simp only [List.length_cons, Nat.succ.injEq] at arity
      rcases List.length_eq_one_iff.mp arity with ⟨d, rfl⟩
      have reached := (show _ from below : HashEntryBelow μ cutoff k .ecrecover [a,b,c,d] sc st memo)
      simp only [HashEntryBelow, if_pos rfl] at reached
      exact ecrecover_entry_cut_run μ cutoff k sc st memo a b c d builtin
        (reached a b c d rfl).1 (reached a b c d rfl).2.bytes (reached a b c d rfl).2.result
    · exact hashBadArity_entry_cut_run μ cutoff k .ecrecover args sc st memo builtin
        (by simpa only [HashKind.toStr, if_pos rfl] using arity)
  · have name : kind.toStr ≠ "ecrecover" := by cases kind <;> simp_all [HashKind.toStr]
    by_cases arity : args.length = 1
    · rcases List.length_eq_one_iff.mp arity with ⟨a, rfl⟩
      simp only [HashEntryBelow, if_neg recover] at below
      rw [hash_entry_run _ kind [a] sc st memo builtin,
        hash_entry_run _ kind [a] sc st memo builtin]
      exact hashUnary_cut_run C μ cutoff k sc st memo kind.toStr a name
        (below a rfl).1 (below a rfl).2.bytes (below a rfl).2.result
    · exact hashBadArity_entry_cut_run μ cutoff k kind args sc st memo builtin
        (by simpa only [if_neg name] using arity)

/-- The generic-call dispatcher keeps production priority and shadowing.
Dedicated calls and byte literals are handled before this predicate is used. -/
def GenericCallBelow (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  if sc.funs.all (·.1 != f) then
    if f.startsWith "#bytesPrefix" || f == "erc7201" then
      EarlyBuiltinBelow μ cutoff k f args sc st memo
    else match HashKind.ofName? f with
    | some kind => HashEntryBelow μ cutoff k kind args sc st memo
    | none =>
      if f == "abi.encodeWithSelector" || f == "abi.encodeWithSignature" || f == "abi.encodeCall" ||
          f == "abi.encode" || f == "abi.encodePacked" || f == "string.concat" || f == "bytes.concat" then
        EncodingEntryBelow μ cutoff k f args sc st memo
      else if f == "abi.decode" || f == abiDecodeName then
        ∀ site, DecodeReached k (fun K => hoistDecode C K f args) sc st memo site →
          WellFoundedRelation.rel (μ site.entry site.scope) cutoff
      else CallTailBelow μ cutoff k f args sc st memo
  else CallTailBelow μ cutoff k f args sc st memo

/-- After dedicated patterns and literal materialization, every generic call
route agrees from its selected actual-site decreases, including shadowed names. -/
theorem genericCall_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo)
    (generic : Conversion.dedicated f args = false)
    (bytes : (RawExpr.call f args).bytesLit? = none)
    (below : GenericCallBelow μ cutoff k f args sc st memo) :
    knotF C (ElabV2.cut μ cutoff k) (.hoist (.call f args)) sc st memo =
      knotF C k (.hoist (.call f args)) sc st memo := by
  unfold GenericCallBelow at below
  split at below
  · rename_i builtin
    split at below
    · exact (earlyBuiltin_entry_cut_run μ cutoff k f args sc st memo below).symm
    · rename_i earlyOff
      cases hashName : HashKind.ofName? f with
      | some kind =>
        have name : f = kind.toStr := by
          unfold HashKind.ofName? at hashName
          split at hashName <;> cases hashName <;> rfl
        subst f
        simp only [hashName] at below
        exact hash_entry_cut_run μ cutoff k kind args sc st memo builtin below
      | none =>
        simp only [hashName] at below
        split at below
        · exact encoding_entry_cut_run μ cutoff k f args sc st memo below
        · rename_i encodingOff
          split at below
          · rename_i decoder
            have route : f = "abi.decode" ∨ f = abiDecodeName := by
              simpa only [Bool.or_eq_true, beq_iff_eq] using decoder
            exact decode_entry_cut_run μ cutoff k f args sc st memo route builtin below
          · rename_i decodeOff
            have earlier : (sc.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false := by
              simp_all only [Conversion.earlierBuiltin, isHashName, Option.isSome_none,
                Bool.or_eq_true, Bool.and_eq_true, Bool.eq_false_iff, not_or, or_assoc,
                Bool.false_or, Bool.true_and, Bool.false_eq_true, not_false_eq_true]
            exact (callTail_entry_cut_run μ cutoff k f args sc st memo generic bytes earlier below).symm
  · rename_i shadowed
    have earlier : (sc.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false := by
      simp only [Bool.and_eq_true, Bool.eq_false_iff, shadowed, false_and, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
    exact (callTail_entry_cut_run μ cutoff k f args sc st memo generic bytes earlier below).symm

/-- Known encoding names discharge the earlier generic dispatch guards;
only their original reached encoding footprint is required. -/
theorem encodingBelow_generic (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo)
    (route : f = "abi.encodeWithSelector" ∨ f = "abi.encodeWithSignature" ∨
      f = "abi.encodeCall" ∨ f = "abi.encode" ∨ f = "abi.encodePacked" ∨
      f = "string.concat" ∨ f = "bytes.concat")
    (builtin : sc.funs.all (·.1 != f) = true)
    (below : EncodingEntryBelow μ cutoff k f args sc st memo) :
    GenericCallBelow μ cutoff k f args sc st memo := by
  have hp : f.startsWith "#bytesPrefix" = false := by
    apply prefix_first_ne _ _ (by decide)
    rcases route with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold GenericCallBelow
  rw [builtin, if_pos rfl, hp]
  rcases route with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact below

end Solidity.ElabAgree.HoistConditional
