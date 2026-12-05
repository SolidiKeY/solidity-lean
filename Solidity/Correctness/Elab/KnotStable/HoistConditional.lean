import Solidity.Correctness.Elab.CallBodyCut
import Solidity.Correctness.Elab.HashCongruence
import Solidity.Correctness.Elab.KnotStable.HoistHashConditional
import Solidity.Correctness.Elab.KnotStable.HoistDecodeConditional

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
  match e with
  | .name _ => match synth C Γ.toNCtx e with
    | .ok (.mpath ..) => False
    | _ => True
  | _ => True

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
  let alloc (stmt : RawStmt → ElabM (SProg C)) : ElabM (SProg C × String) := do
    let x := toString (← freshCapture "mv")
    pure (← elabStmtsPWith C stmt [.declMemory (.named "bytes") x (some e)], x)
  have allocate (needed : BytesCaptureNeeded C e st.1) :
      alloc (fun s => ElabV2.cut μ a k (.stmt s)) sc st memo =
        alloc (fun s => k (.stmt s)) sc st memo := by
    dsimp only [alloc]
    apply bind_run _ _ _ _ _ _ _ rfl
    intro fresh st' memo' hf
    have hc : ElabV2.cut μ a k
        (.stmt (.declMemory (.named "bytes") (toString fresh) (some e))) sc st' memo' =
        k (.stmt (.declMemory (.named "bytes") (toString fresh) (some e))) sc st' memo' := by
      simp only [ElabV2.cut, if_pos (below needed fresh st' memo' hf), ReaderT.run]
    simp only [elabStmtsPWith, bind_assoc, pure_bind]
    apply bind_run _ _ _ _ _ _ _ hc
    intros
    rfl
  change abiMemBytesWith C (fun s => ElabV2.cut μ a k (.stmt s)) e sc st memo =
    abiMemBytesWith C (fun s => k (.stmt s)) e sc st memo
  cases e with
  | name x =>
    unfold abiMemBytesWith
    simp only [pure_bind]
    have read_at (F : NCtx → ElabM (SProg C × String)) :
        (nctx >>= F) sc st memo = F st.1.toNCtx sc st memo := rfl
    rw [read_at, read_at]
    cases hs : synth C st.1.toNCtx (.name x) with
    | error err => exact allocate (by simp [BytesCaptureNeeded, hs])
    | ok t => cases t <;> first | rfl | exact allocate (by simp [BytesCaptureNeeded, hs])
  | _ => exact allocate (by trivial)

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

end Solidity.ElabAgree.HoistConditional
