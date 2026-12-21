import Solidity.Correctness.Elab.KnotStable.HoistConditional
import Solidity.Correctness.Elab.KnotStable.HoistArrayConditional

/-! Conditional assembly of the selected Hoist call families. -/
namespace Solidity.ElabAgree.HoistConditional
open Semantics
attribute [local irreducible] hoistWith
variable {C : Contract} [FreshNames]
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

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
    apply prefix_first_ne_export _ _ (by decide)
    rcases route with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold GenericCallBelow
  rw [builtin, if_pos rfl, hp]
  rcases route with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact below

/-- Actual call-entry routing: array type refusals require no callback descent;
recognized literals and dedicated shapes select only their reached production body. -/
def CallEntryBelow (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  if f = "#array" then
    ∀ T, inlineArrayTy C st.1 args = .ok T → ∀ s next store,
      HoistArrayStmtReached C k sc
        (inlineArrayBody T args (toString (Var.fresh "mv" st.2)))
        (st.1, st.2 + 1) memo s next store →
      WellFoundedRelation.rel (μ (.stmt s) sc) cutoff
  else if Conversion.dedicated f args then SliceEntryBelow μ cutoff k f args sc st memo
  else match (RawExpr.call f args).bytesLit? with
    | some bs => ∀ s next store,
        HoistArrayStmtReached C k sc (bytesLiteralBody bs (toString (Var.fresh "mv" st.2)))
          (st.1, st.2 + 1) memo s next store →
        WellFoundedRelation.rel (μ (.stmt s) sc) cutoff
    | none => GenericCallBelow μ cutoff k f args sc st memo

/-- Every call shape preserves its complete entry run. Malformed dedicated
names fall through by argument shape, rather than imposing another arm's decreases. -/
theorem call_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo)
    (below : CallEntryBelow μ cutoff k f args sc st memo) :
    knotF C (ElabV2.cut μ cutoff k) (.hoist (.call f args)) sc st memo =
      knotF C k (.hoist (.call f args)) sc st memo := by
  unfold CallEntryBelow at below
  split at below
  · rename_i array
    subst f
    exact hoistArray_cut_run C μ cutoff k args sc st.1 st.2 memo below
  · split at below
    · exact (slice_entry_cut_run μ cutoff k f args sc st memo below).symm
    · rename_i generic
      have hg : Conversion.dedicated f args = false := Bool.eq_false_iff.mpr generic
      cases bytes : (RawExpr.call f args).bytesLit? with
      | some bs =>
        simp only [bytes] at below
        exact hoistBytesLiteral_cut_run C μ cutoff k f args bs bytes sc st.1 st.2 memo below
      | none =>
        simp only [bytes] at below
        exact genericCall_entry_cut_run μ cutoff k f args sc st memo hg bytes below

/-- Strict decreases for exactly the selected Hoist entry's reached callback
sites. Structural traversal supplies its trace internally; calls use their
production route and successful-prefix states. -/
def HoistEntryBelow (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (e : RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  match e with
  | .call f args => CallEntryBelow μ cutoff k f args sc st memo
  | _ => ∀ site, DecodeReached k (fun K => (callBodyRec C K).hoist e) sc st memo site →
      WellFoundedRelation.rel (μ site.entry site.scope) cutoff

/-- Conditional Hoist agreement for every expression, reader and complete
initial state under an arbitrary supported well-founded measure. All recursive
comparisons follow from the cut and actual-site strict inequalities; concrete
rank discharge and whole-knot stability remain separate obligations. -/
theorem hoist_entry_cut_run (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : DecodeKnot C) (e : RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo)
    (below : HoistEntryBelow μ cutoff k e sc st memo) :
    knotF C (ElabV2.cut μ cutoff k) (.hoist e) sc st memo =
      knotF C k (.hoist e) sc st memo := by
  cases e <;> first
    | exact call_entry_cut_run μ cutoff k _ _ sc st memo below
    | exact structural_entry_cut_run μ cutoff k _ sc st memo
        (by intro f args h; cases h) below

/-- Hoist's own measure cutoff, ready for a stability consumer to discharge
with its concrete rank. This theorem does not assume whole-entry stability. -/
theorem hoist_cut_agreement (μ : ElabV2.Call → ElabScope → α)
    (k : DecodeKnot C) (e : RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo)
    (actual_site_decreases : HoistEntryBelow μ (μ (.hoist e) sc) k e sc st memo) :
    knotF C (ElabV2.cut μ (μ (.hoist e) sc) k) (.hoist e) sc st memo =
      knotF C k (.hoist e) sc st memo :=
  hoist_entry_cut_run μ (μ (.hoist e) sc) k e sc st memo actual_site_decreases

end Solidity.ElabAgree.HoistConditional
