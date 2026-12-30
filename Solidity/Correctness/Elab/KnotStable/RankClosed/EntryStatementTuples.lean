import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.ReceiverPush
import Solidity.Correctness.Elab.KnotStable.RankClosed.ReservedOutputCharges
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLiteralTuples
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleDispatch
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleEntry
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleFallback
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleTail
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailLexLift

/-!
# Tuple statements at the entry rank

The comparisons of `tupleDecl` and `tupleAssign`, with a right side that does not decode, at the rank
`(leading count, payment, refined C)` whose head charges equal the call charges, as in `RaisedEntry.entry`
of `et3r-rank-closed-raised-entry`. The decoding right sides are not treated.

* **What is requested.** `Reached` lists the requests, and drops some guards: declarations placed first,
  literal tuples, conditionals, dispatches, operands and results of calls, writes. `selected` shows that
  comparisons with these give the selected decrease. The refusing last arm requests nothing.
* **The first two components.** `reached_le`, at any scope-dependent scheme with the conditions `Weighs`
  and `Covers`, the second only for dispatches with a candidate. `entry_le` is the instance, for any set
  `K` of raised names off `Written`, with the leading charge `DecodeDeclaredSlice.leadV2`, which is
  `LeadingCount.lead` where no function is named `#sliceDecode` (`DecodeDeclaredSlice.leadV2_outside`).
  A raised name pays for every candidate. A name off `K`, which `dispatched_name` places in `Written` or
  at `#sliceV`, pays nothing for certain, so there the candidates are asked to be free; they are in a
  scope of source names (`source_calm`).
* **The last component.** `request_lt`: it drops at every request but a chain with a candidate, given
  `Room`. `write_misses`, `ternary_misses` and `chain_misses` say for which costs it does not drop.
* **The rank.** `entry_falls` and `entry_selected` assemble them, where dispatched names with candidates
  are in `K`. The premises on outputs hold (`kept_within`).

**Left open.** The rank does not fall everywhere: `deep_stays` refutes it at `(a[0][1], b) = (1, 2);`, by
a costly target, and `byte_stays` at `(b, y) = (x[y], 1);`, by what the passes write. Both are requests
of the literal arm of `elabTupleWith`. A chain (`fnTupleDispatchWith`) from a name off `K` with a
candidate is not shown to fall either. So this does not prove `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryStatementTuples
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional CallArm DispatchReserve
open ElabAgree.StmtDecreases
open ElabAgree.StmtArmConditional (StmtSelectedDecreasesAt)
open ElabAgree.HoistCallTailDecreases (Requests)
open StatementTupleTail (FallThrough CallComparisons resultRequest Low)
open StatementTupleDispatch (Signature tree)
open AnyHoistV2 (WithinV2)
open LoopCodings (peak peak_le)
open ElabLoopMeasure (stmtCount)
open LoopPayment (hoistWeights)
open OutputCodings (count)
open SlicePayment (sliced)
open StatementLexLift (rel_iff Falls)
open TryPushCodings (Written)
open RankPotential (potential stmtCost hoistCost charges weight weights unit Within)
open FreshCallValue (refined)

/-! ## What a tuple statement requests -/

/-- `s` hands `elabTuple` the targets `ts` and the right side `r`; `direct` marks a declaration. -/
inductive Assigns : RawStmt → Bool → List (Option RawExpr) → RawExpr → Prop
  | assign (ts r) : Assigns (.tupleAssign ts r) false ts r
  | decl (vs r) : Assigns (.tupleDecl vs r) true (vs.map fun v => v.map fun (_, x) => .name x) r

section Requests
variable [FreshNames]

/-- `f(args)` runs the function value named `h`, of type `ty`, on `rest`: the captured callee of
`#callValue`, or `f` itself where the scope does not declare it. -/
inductive Runs (C : Contract) (sc : ElabScope) :
    String → List RawExpr → String → String → List RawExpr → Prop
  | value {Γ h rest ty} (n : Nat) : fnTyOfExpr C Γ h = some ty →
      Runs C sc callValueName (h :: rest) (seName n) ty rest
  | named {Γ f args ty} : sc.funs.all (·.1 != f) = true → fnTyOf? C Γ f = some ty →
      Runs C sc f args f ty args

/-- `f(args)` is entered as a call: `f` is no cast, and both dispatch probes miss. -/
def Plain (C : Contract) (sc : ElabScope) (f : String) (args : List RawExpr) : Prop :=
  castTy? f = none ∧ ∃ Γ, FallThrough C sc Γ f args

/-- **What `elabTupleWith` may request**, by the shape of the right side: at least its requests
(`elabTuple_below`). Some guards are dropped: the checks of the targets and of the number of components,
the typing context of a function value and the counter of its capture, the probe of `#callValue` before a
named function value, the scan before a capture, and which names `write` and `lateCopy` read. -/
inductive Request (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope) (direct : Bool)
    (ts : List (Option RawExpr)) : RawExpr → Call → Prop
  | ternary (c a b) : Request C R sc direct ts (.ternary c a b)
      (.stmt (.ite c [.tupleAssign ts a] [.tupleAssign ts b]))
  | component {es s} : Component direct ts es s → Request C R sc direct ts (.tuple es) (.stmt s)
  | callee {Γ h rest ty} (n : Nat) : fnTyOfExpr C Γ h = some ty →
      Request C R sc direct ts (.call callValueName (h :: rest))
        (.stmt (.decl (.named ty) (seName n) (some h)))
  | capture {f args h ty rest ps rs pre tag as s} : Runs C sc f args h ty rest →
      Signature C ty ts rest ps rs →
      ElabAgree.Out sc (dispatchCaptures C (.name h) ty ps rest) (pre, tag, as) → s ∈ pre →
      Request C R sc direct ts (.call f args) (.stmt s)
  | chain {f args h ty rest ps rs cands pre tag as} : Runs C sc f args h ty rest →
      Signature C ty ts rest ps rs → ElabAgree.Out sc (internalDispatchCandidates C sc h ty) cands →
      ElabAgree.Out sc (dispatchCaptures C (.name h) ty ps rest) (pre, tag, as) →
      Request C R sc direct ts (.call f args) (.stmt (tree ts tag as cands (StatementTupleDispatch.failure sc)))
  | operand {f args a i} : Plain C sc f args → a ∈ args → Requests C R a i →
      Request C R sc direct ts (.call f args) i
  | lateCopy {f args} (T y x) : Plain C sc f args → C.evalOrder.binaryLeftToRight = true →
      f = "constructor" ∨ sc.funs.any (·.1 == f) = true →
      Request C R sc direct ts (.call f args) (.stmt (.declMemory T y (some (.name x))))
  | result {f args as} : Plain C sc f args → HoistCallTailDecreases.Prepared R args as →
      as.length = args.length → Request C R sc direct ts (.call f args) (resultRequest f as)
  | write {f args t} (x : String) : Plain C sc f args → some t ∈ ts →
      Request C R sc direct ts (.call f args) (.stmt (.assign t (.name x)))

/-- The list is monotone in the relation of outputs. -/
theorem Request.mono {C : Contract} {R R' : RawExpr → RawExpr → Prop} {sc direct ts r i}
    (q : Request C R sc direct ts r i) (sub : ∀ e e', R e e' → R' e e') :
    Request C R' sc direct ts r i := by
  cases q with
  | operand p m q => exact .operand p m (TailLexLift.requests_mono sub q)
  | result p h len => exact .result p (fun b hb => (h b hb).imp_right fun ⟨a, m, o⟩ =>
      ⟨a, m, o.imp_right (sub _ _)⟩) len
  | ternary => constructor
  | component c => exact .component c
  | callee n t => exact .callee n t
  | capture a b c d => exact .capture a b c d
  | chain a b c d => exact .chain a b c d
  | lateCopy T y x a b c => exact .lateCopy T y x a b c
  | write x a b => exact .write x a b

/-- **What the tuple statement `s` may request** at the typing context `Γ`: the declarations of a tuple
declaration, then the requests at the right side that the passes leave. -/
inductive Reached (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope) (Γ : ECtx)
    (s : RawStmt) : Call → Prop
  | declare {vs r T x} : s = .tupleDecl vs r → some (T, x) ∈ vs →
      Reached C R sc Γ s (.stmt (.decl T x none))
  | request {s' direct ts r i} : Prepared C sc Γ s s' → Assigns s' direct ts r →
      Request C R sc direct ts r i → Reached C R sc Γ s i

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope} {Γ : ECtx}
  {ts : List (Option RawExpr)} {r : RawExpr} {direct : Bool}

/-! ## Production requests nothing else -/

section Complete
variable {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α} {bound : α} {k : DecodeKnot C}

attribute [local irreducible] fnParts? fnRefElem? fnRefStruct? fnCompTy? fnMemRet fnInternal
  FunDecl.sigTy? fnReachable fnTaken dispatchCaptures fnTyOfExpr fnTyOf?

/-- The dispatch block alone, at any state. `StatementTupleDispatch.named` certifies it only within a
whole `elabTuple`, while `StatementTupleTail.call` asks for it alone. -/
private theorem dispatch_below {f h ty : String} {args rest : List RawExpr} (runs : Runs C sc f args h ty rest)
    (low : ∀ i, Request C R sc direct ts (.call f args) i → WellFoundedRelation.rel (p i sc) bound)
    (st memo) : Below C k (Low p bound)
      (fun K => fnTupleDispatchWith C (ElabRefine.prodOf K) ts h ty rest) sc st memo := by
  unfold fnTupleDispatchWith
  cases parts : fnParts? ty with
  | none => exact .const _ _ _ _
  | some sig =>
  obtain ⟨ps, rs, _ | _⟩ := sig
  case true => exact .const _ _ _ _
  dsimp only
  refine .ite (fun arguments => .known rfl ?_) fun _ => .refused _ _ _ _ _
  refine .ite (fun returns => .known rfl ?_) fun _ => .refused _ _ _ _ _
  split
  · exact .refused _ _ _ _ _
  simp only [pure_bind]
  split
  · exact .refused _ _ _ _ _
  have sig : Signature C ty ts rest ps rs :=
    ⟨parts, eq_of_beq arguments, eq_of_beq returns, Option.eq_none_iff_forall_ne_some.mpr ‹_›,
      Option.eq_none_iff_forall_ne_some.mpr ‹_›⟩
  refine .known (v := sc) rfl (.bind (.const _ _ _ _) fun cands st' memo' scanned => ?_)
  have scan : ElabAgree.Out sc (internalDispatchCandidates C sc h ty) cands := by
    refine ⟨st, memo, st', memo', ?_⟩
    unfold internalDispatchCandidates
    simp only [pure_bind]
    change Except.bind _ _ = _
    rw [scanned]; rfl
  refine .bind (.const (dispatchCaptures C (.name h) ty ps rest) _ _ _) fun ⟨pre, tag, as⟩ _ _ run => ?_
  refine .known (v := sc) rfl (.known (v := sc) rfl ?_)
  refine stmts_below (pre ++ [tree ts tag as cands (StatementTupleDispatch.failure sc)]) sc _ _ fun s hs _ _ => ?_
  rcases List.mem_append.mp hs with hs | hs
  · exact low _ (.capture runs sig ⟨_, _, _, _, run⟩ hs)
  · cases List.mem_singleton.mp hs
    exact low _ (.chain runs sig scan ⟨_, _, _, _, run⟩)

/-- The last arm of `elabTupleWith` refuses. -/
private theorem refused (ts : List (Option RawExpr)) (r : RawExpr) (direct : Bool) (sc st memo)
    (other : StatementTupleFallback.IsFallback r) :
    Below C k (Low p bound) (fun K => (callBodyRec C K).elabTuple ts r direct) sc st memo := by
  change Below C k _ (fun K => elabTupleWith C (callBodyRec C K) (ElabRefine.prodOf K) ts r direct) sc st memo
  unfold elabTupleWith
  tuple_checks
  cases r <;> first | exact other.elim | exact .const _ _ _ _

/-- **`elabTuple` requests only what `Request` lists**, at every state. -/
theorem elabTuple_below (outputs : ∀ e, ElabControlProof.Obs ((callBodyRec C k).hoist e) (fun out => R e out.2))
    (low : ∀ i, Request C R sc direct ts r i → WellFoundedRelation.rel (p i sc) bound) (st memo) :
    Below C k (Low p bound) (fun K => (callBodyRec C K).elabTuple ts r direct) sc st memo := by
  cases r with
  | ternary c a b => exact StatementTupleTail.ternary ts c a b direct sc st memo (low _ (.ternary c a b))
  | tuple es => exact tuple_literal ts es direct sc st memo fun s h _ _ => low _ (.component h)
  | call f args =>
    refine StatementTupleTail.call ts f args direct sc st memo (fun Γ fall cast => ?_) ?_
      fun ty st memo free typed => dispatch_below (.named free typed) low st memo
    · have plain : Plain C sc f args := ⟨Option.isNone_iff_eq_none.mp cast, Γ, fall⟩
      exact ⟨fun st memo => StatementTupleTail.preparation_of_requests f args sc st memo outputs
          (fun a ha i q => low i (.operand plain ha q)) fun order known T y x =>
            low _ (.lateCopy T y x plain order known),
        fun _ _ _ _ _ _ run => low _ (.result plain
          (HoistCallTailDecreases.prepared_of_outputs outputs _ f args _ _ _ _ _ _ run)
          (ReceiverPushDecreases.callArgs_count _ _ f args _ _ _ _ _ _ run)),
        fun _ _ _ _ _ _ _ _ _ _ t r _ m => low _ (.write (toString r) plain (List.of_mem_zip m).1)⟩
    · rintro h rest ty rfl rfl st memo typed
      refine .known rfl (.bind (stmts_below _ sc _ _ fun s hs _ _ => ?_) fun _ _ _ _ =>
        .bind (dispatch_below (.value st.2 typed) low _ _) fun _ _ _ _ => .const _ _ _ _)
      cases List.mem_singleton.mp hs
      exact low _ (.callee st.2 typed)
  | _ => exact refused ts _ direct sc st memo trivial
end Complete

section Selected
variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  {p : Call → ElabScope → α} {s : RawStmt} {st : ECtx × Nat}

omit [DecidableRel (WellFoundedRelation.rel (α := α))] in
/-- No listed request enters a constructor, so the scope part of the weighted rank is the statement's. -/
private theorem under {i : Call} (q : Request C R sc direct ts r i)
    (h : WellFoundedRelation.rel (p i sc) (p (.stmt s) sc)) :
    WellFoundedRelation.rel (ElabV3.weightedRank C p i sc) (ElabV3.weightedRank C p (.stmt s) sc) := by
  cases q with
  | operand _ mem q =>
    clear mem
    induction q with
    | operand _ _ ih => exact ih h
    | _ => exact Prod.Lex.right _ h
  | _ => exact Prod.Lex.right _ h

omit [FreshNames] in
private theorem rhs_mapped {s s' : RawStmt} {F : RawExpr → Except String RawExpr}
    (form : Assigns s direct ts r) (run : s.mapExprsM F = .ok s') :
    ∃ direct' ts' r', Assigns s' direct' ts' r' ∧ F r = .ok r' := by
  cases form with
  | assign =>
    obtain ⟨_, _, run⟩ := bind_ok run
    obtain ⟨_, own, eq⟩ := bind_ok run
    cases eq; exact ⟨_, _, _, .assign _ _, own⟩
  | decl => obtain ⟨_, own, eq⟩ := bind_ok run; cases eq; exact ⟨_, _, _, .decl _ _, own⟩

private theorem after {s s' : RawStmt} (h : StatementTupleEntry.AfterAbi C sc Γ s s') :
    Prepared C sc Γ s s' := by
  obtain ⟨_, _, _, ⟨_, one, two⟩, _, three, four⟩ := h
  exact ⟨_, _, _, one, two, three, four⟩

/-- **The selected decrease of a tuple statement whose right side does not decode**, in any order, from
the comparisons with the listed requests. -/
theorem selected (tuple : Assigns s direct ts r)
    (slice : ∀ view rest, r ≠ .call "#sliceDecode" (view :: rest))
    (decode : StatementTupleFallback.Undecoded C sc st.1 r) (out : WithinV2 C R p) (memo : CallMemo)
    (low : ∀ i, Reached C R sc st.1 s i → WellFoundedRelation.rel (p i sc) (p (.stmt s) sc)) :
    StmtSelectedDecreasesAt C p s sc st memo := by
  have outputs (e) : ElabControlProof.Obs ((callBodyRec C (knotWith (ElabV3.weightedRank C p) C)).hoist e)
      (fun out => R e out.2) := fun sc st m v _ _ run => out e sc v ⟨_, _, _, _, run⟩
  have tail {s'} {direct ts r} (prep : Prepared C sc st.1 s s') (form : Assigns s' direct ts r) (st' memo') :
      Below C _ (Under C p s sc)
        (fun K => (callBodyRec C K).elabTuple ts r direct) sc st' memo' :=
    elabTuple_below (p := ElabV3.weightedRank C p) outputs
      (fun i q => under q (low i (.request prep form q))) st' memo'
  have abi : WithinV2 C R p → StatementTupleEntry.AbiCertificate C p s sc st memo := by
    intro _ targets rhs d tys ⟨_, one, two⟩ hit free
    obtain ⟨_, _, _, form₁, eq₁⟩ := rhs_mapped tuple one
    obtain ⟨_, _, _, form₂, eq₂⟩ := rhs_mapped form₁ two
    refine absurd ?_ (decode free _ _ eq₁ eq₂ d tys)
    unfold StatementTupleEntry.abiSelector at hit
    split at hit <;> cases hit <;> rename_i h <;> rw [h] at form₂ <;> cases form₂ <;> rfl
  cases tuple with
  | assign ts r =>
    by_cases literal : ∃ es, r = .tuple es
    · obtain ⟨es, rfl⟩ := literal
      exact StatementLiteralTuples.tupleAssign ts es sc st memo out fun _ _ prep _ _ c =>
        low _ (.request prep (.assign _ _) (.component c))
    · exact StatementTupleEntry.tupleAssign ts r sc st memo (fun es h => literal ⟨es, h⟩) slice out abi
        fun _ _ _ h => tail (after h) (.assign _ _) _ _
  | decl vs r =>
    have declare : ∀ t ∈ vs.filterMap (fun v => v.map fun (T, x) => RawStmt.decl T x none),
        WellFoundedRelation.rel (p (.stmt t) sc) (p (.stmt (.tupleDecl vs r)) sc) := fun t mem => by
      obtain ⟨v, m, eq⟩ := List.mem_filterMap.mp mem
      obtain ⟨⟨T, x⟩, rfl, rfl⟩ := Option.map_eq_some_iff.mp eq
      exact low _ (.declare rfl m)
    by_cases literal : ∃ es, r = .tuple es
    · obtain ⟨es, rfl⟩ := literal
      exact StatementLiteralTuples.tupleDecl vs es sc st memo out (fun _ _ _ => declare)
        fun _ prep _ _ _ _ c => low _ (.request prep (.decl _ _) (.component c))
    · exact StatementTupleEntry.tupleDecl vs r sc st memo (fun es h => literal ⟨es, h⟩) slice out
        (fun _ _ => declare) abi fun _ _ h _ _ _ _ _ _ _ => tail (after h) (.decl _ _) _ _
end Selected

/-! ## The leading count and the payment -/

section Compare
variable {S : ElabScope → Scheme} {s : RawStmt} {i : Call} {f : String} {args : List RawExpr} {n : Nat}

/-- **What the comparisons use of a scheme**, at the scope of the statement. No name has to pay for the
functions in scope, as `DispatchReserve.Pays` asks; `Covers` asks it of the dispatched names. -/
structure Weighs (C : Contract) (R : RawExpr → RawExpr → Prop) (S : ElabScope → Scheme)
    (sc : ElabScope) : Prop where
  light : Light (S sc)
  enter : ∀ f, (S sc).head f ≤ (S sc).w.call f
  literal : (S sc).w.call bytesLitName = 0
  passes : ∀ {Γ s s'}, Prepared C sc Γ s s' →
    peak (exprPotential (S sc).w) s' ≤ peak (exprPotential (S sc).w) s
  asks : ∀ {a i}, Requests C R a i → value S i sc ≤ exprPotential (S sc).w a
  keeps : ∀ e a, R e a → exprPotential (S sc).w a ≤ exprPotential (S sc).w e

/-- `f(args)`, which the passes leave on the right of `s`, is dispatched over `cands`. -/
def Dispatched (C : Contract) (sc : ElabScope) (Γ : ECtx) (s : RawStmt) (ts : List (Option RawExpr))
    (f : String) (args : List RawExpr) (cands : List (String × Nat)) : Prop :=
  ∃ s' direct h ty rest, Prepared C sc Γ s s' ∧ Assigns s' direct ts (.call f args) ∧
    Runs C sc f args h ty rest ∧ ElabAgree.Out sc (internalDispatchCandidates C sc h ty) cands

/-- **The condition on a dispatch**: no candidate costs more than the statement. -/
def Covers (C : Contract) (S : ElabScope → Scheme) (sc : ElabScope) (Γ : ECtx) (s : RawStmt) : Prop :=
  ∀ ts f args cands, Dispatched C sc Γ s ts f args cands →
    ∀ c ∈ cands, (S sc).w.call c.1 ≤ value S (.stmt s) sc

omit [FreshNames] in
private theorem leaf_le {s : RawStmt} (loops : stmtCount s = 0) (none : roots s = [])
    (blocks : s.blocks = []) (all : ∀ e ∈ s.exprs, exprPotential (S sc).w e ≤ n) :
    value S (.stmt s) sc ≤ n :=
  Fits.value ⟨loops, weight_le.mpr ⟨all, none ▸ Nat.zero_le _, blocks ▸ nofun⟩⟩

omit [FreshNames] in
/-- A bound on the expressions of a tuple statement is one on its right side and its targets. -/
private theorem sides {s : RawStmt} (form : Assigns s direct ts r) {g : RawExpr → Nat}
    (names : ∀ x, g (.name x) ≤ n) (own : ∀ e ∈ s.exprs, g e ≤ n) :
    g r ≤ n ∧ ∀ t, some t ∈ ts → g t ≤ n := by
  cases form with
  | assign => exact ⟨own _ (by simp [RawStmt.exprs]),
      fun t m => own t (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, rfl⟩))⟩
  | decl =>
    refine ⟨own _ (by simp [RawStmt.exprs]), fun t m => ?_⟩
    obtain ⟨v, _, eq⟩ := List.mem_map.mp m
    cases v <;> cases eq; exact names _

private theorem runs_rest {h ty : String} {rest : List RawExpr} (runs : Runs C sc f args h ty rest) :
    ∀ a ∈ rest, a ∈ args := by
  cases runs with
  | value => exact fun a => .tail _
  | named => exact fun _ => id

/-- What a run of the captures gives: each reads an argument or a name, and so does the tag. -/
private theorem captures_out {h ty : String} {rest as pre ps tag}
    (run : ElabAgree.Out sc (dispatchCaptures C (.name h) ty ps rest) (pre, tag, as)) :
    (∀ s ∈ pre, Capture (Operand rest) s) ∧ Operand rest tag ∧ DispatchNames as :=
  have shape := dispatchCaptures_shape C sc _ ty ps rest _ run
  have both := shape_captures shape (Operand rest) (.inr ⟨h, rfl⟩) (fun _ => .inl) fun z => .inr ⟨z, rfl⟩
  ⟨both.1, both.2, shape.bounds.1⟩

omit [FreshNames] in
private theorem failure_shape (sc : ElabScope) : StatementTupleDispatch.failure sc = .revert ∨
    StatementTupleDispatch.failure sc = panicRevert := by
  unfold StatementTupleDispatch.failure; split <;> simp

section
variable (W : Weighs C R S sc)
include W

/-- **The chain costs no more than** the arguments, the targets and the candidate calls: the bound `n`
may be below the statement, which gives a drop. -/
theorem chain_below {h ty : String} {rest as pre ps tag cands}
    (run : ElabAgree.Out sc (dispatchCaptures C (.name h) ty ps rest) (pre, tag, as))
    (arguments : exprPotentials (S sc).w rest ≤ n)
    (targets : ∀ t, some t ∈ ts → exprPotential (S sc).w t ≤ n)
    (calls : ∀ c ∈ cands, (S sc).w.call c.1 ≤ n) :
    value S (.stmt (tree ts tag as cands (StatementTupleDispatch.failure sc))) sc ≤ n := by
  have L := W.light
  obtain ⟨_, htag, names⟩ := captures_out run
  have free : exprPotentials (S sc).w as = 0 := Nat.le_zero.mp <| potentials_le _ _ _ fun e he => by
    obtain ⟨_, rfl⟩ := names e he; exact Nat.le_of_eq L.atom
  refine chain_le L (body := fun g => .tupleAssign ts (.call g as)) ?_ cands (fun c hc => ⟨rfl,
    weight_le.mpr ⟨fun e he => ?_, Nat.zero_le _, nofun⟩⟩)
    (fail_le L (W.literal ▸ Nat.zero_le _) (failure_shape sc))
  · rcases htag with m | ⟨z, rfl⟩
    · exact Nat.le_trans (argument_le _ m) arguments
    · exact Nat.le_trans (Nat.le_of_eq L.atom) (Nat.zero_le _)
  · rcases List.mem_append.mp he with m | m
    · obtain ⟨_, m, rfl⟩ := List.mem_filterMap.mp m; exact targets e m
    · cases List.mem_singleton.mp m; simpa only [exprPotential, free] using calls c hc

private theorem prepared_own {s s' : RawStmt} (prep : Prepared C sc Γ s s') (form : Assigns s' direct ts r) :
    exprPotential (S sc).w r ≤ value S (.stmt s) sc ∧
      ∀ t, some t ∈ ts → exprPotential (S sc).w t ≤ value S (.stmt s) sc :=
  sides form (fun _ => Nat.le_trans (Nat.le_of_eq W.light.atom) (Nat.zero_le _)) fun e he =>
    Nat.le_trans ((peak_le.mp (W.passes prep)).1 e he)
      (Nat.le_trans (Nat.le_add_right _ _) (statement_le_iff.mp (Nat.le_refl _)).1)

/-- **From a tuple statement to each of its requests**, at any scheme with these conditions. -/
theorem reached_le (covers : Covers C S sc Γ s) (q : Reached C R sc Γ s i) :
    value S i sc ≤ value S (.stmt s) sc := by
  rcases q with _ | @⟨s', direct, ts, r, _, prep, form, q⟩
  · exact leaf_le rfl rfl rfl nofun
  obtain ⟨rhs, targets⟩ := prepared_own W prep form
  unfold Covers at covers
  generalize value S (.stmt s) sc = n at rhs targets covers ⊢
  have L := W.light
  have name (x) : exprPotential (S sc).w (.name x) ≤ n :=
    Nat.le_trans (Nat.le_of_eq L.atom) (Nat.zero_le _)
  cases q with
  | ternary c a b =>
    have part (e) (h : e ∈ (RawExpr.ternary c a b).parts) :=
      Nat.le_trans (part_potential_le (S sc).w _ e h) rhs
    have branch (e) (h) : (S sc).weight (.tupleAssign ts e) ≤ n := weight_le.mpr
      ⟨fun x hx => (List.mem_append.mp hx).elim
          (fun m => by obtain ⟨_, m, rfl⟩ := List.mem_filterMap.mp m; exact targets x m)
          fun hx => List.mem_singleton.mp hx ▸ part e h, Nat.zero_le _, nofun⟩
    refine Fits.value ⟨rfl, weight_le.mpr ⟨fun e he => part e ?_, Nat.zero_le _, ?_⟩⟩
    · cases List.mem_singleton.mp he; exact .head _
    · simpa [RawStmt.blocks] using ⟨branch a (.tail _ (.head _)), branch b (.tail _ (.tail _ (.head _)))⟩
  | @component es s c =>
    have value {t e} (m : (t, e) ∈ ts.zip es) : exprPotential (S sc).w e ≤ n :=
      Nat.le_trans (part_potential_le (S sc).w (.tuple es) e (List.of_mem_zip m).2) rhs
    have target {t e} (m : (some t, e) ∈ ts.zip es) := targets t (List.of_mem_zip m).1
    cases c with
    | direct m => exact leaf_le rfl rfl rfl (by simpa [RawStmt.exprs] using ⟨target m, value m⟩)
    | write x m => exact leaf_le rfl rfl rfl (by simpa [RawStmt.exprs] using ⟨target m, name x⟩)
    | value _ _ m | memory _ _ m | storage _ _ m | drop m =>
      exact leaf_le rfl rfl rfl (by simpa [RawStmt.exprs] using value m)
  | lateCopy T y x => exact leaf_le rfl rfl rfl (by simpa [RawStmt.exprs] using name x)
  | write x _ m => exact leaf_le rfl rfl rfl (by simpa [RawStmt.exprs] using ⟨targets _ m, name x⟩)
  | operand _ m q => exact Nat.le_trans (W.asks q) (Nat.le_trans (argument_le _ m)
      (Nat.le_trans (Nat.le_add_left _ _) rhs))
  | @result f args as _ prepared =>
    refine Nat.le_trans (Nat.add_le_add (W.enter f) (potentials_le _ _ _ fun b hb => ?_)) rhs
    rcases prepared b hb with hb | ⟨a, ha, ⟨x, rfl⟩ | h⟩
    · exact argument_le _ hb
    · exact Nat.le_trans (Nat.le_of_eq L.atom) (Nat.zero_le _)
    · exact Nat.le_trans (W.keeps _ _ h) (argument_le _ ha)
  | @callee _ h rest ty k _ =>
    exact Nat.le_trans (capture_le (args := h :: rest) L ⟨_, _, _, .inl (.head _), .inl rfl⟩) (Nat.le_trans
      (Nat.le_add_left _ _) rhs)
  | capture runs _ run m =>
    exact Nat.le_trans (capture_le L ((captures_out run).1 _ m)) (Nat.le_trans (potentials_le _ _ _
      fun a ha => argument_le _ (runs_rest runs a ha)) (Nat.le_trans (Nat.le_add_left _ _) rhs))
  | chain runs _ scan run =>
    exact chain_below W run (Nat.le_trans (potentials_le _ _ _ fun a ha =>
        argument_le _ (runs_rest runs a ha)) (Nat.le_trans (Nat.le_add_left _ _) rhs)) targets
      fun c hc => covers _ _ _ _ ⟨_, _, _, _, _, prep, form, runs, scan⟩ c hc
end

omit [FreshNames] in
/-- **A chain that costs at most `n` has only candidates that do**, so wherever the chain is requested
the bound of `Covers` is necessary. -/
theorem chain_calls {tag : RawExpr} {as : List RawExpr} {fail : RawStmt} {cands : List (String × Nat)}
    (low : value S (.stmt (tree ts tag as cands fail)) sc ≤ n) :
    ∀ c ∈ cands, exprPotential (S sc).w (.call c.1 as) ≤ n := by
  replace low := Nat.le_trans (Nat.le_add_right _ _) low
  induction cands with
  | nil => nofun
  | cons c cs ih =>
    have blocks := (weight_le.mp low).2.2
    exact List.forall_mem_cons.mpr ⟨(weight_le.mp (blocks _ (.head _) _ (.head _))).1
      (.call c.1 as) (List.mem_append_right _ (.head _)), ih (blocks _ (.tail _ (.head _)) _ (.head _))⟩
end Compare

/-! ## The last component -/

section Last
variable {s : RawStmt} {i : Call} {n : Nat}

omit [FreshNames] in
private theorem charge_le_hoist (d : Bool) (e : RawExpr) : RankPotential.charge C sc d e ≤ hoistCost C e := by
  unfold RankPotential.charge
  split
  · rename_i f args
    have low := RankPotential.weights_lt_hoistCost (C := C) f args
    split
    · exact low
    · rename_i other
      have : (RawExpr.call f args).bytesLit?.isSome = false := by
        unfold RawExpr.bytesLit?; split <;> simp_all
      have : hoistCost C (.call f args) = weight C (.call f args) := by
        rw [hoistCost, if_neg (by simp_all)]
      rw [this]; exact RankPotential.root_le _
  · exact Nat.le_refl _

omit [FreshNames] in
private theorem leaf_lt {s : RawStmt} (flat : RankPotential.nested C sc s = 0) (pos : 1 < n)
    (all : ∀ e ∈ ElabV3.statementCallExprs s, hoistCost C e + 1 < n) : stmtCost C sc s < n := by
  have : RankPotential.own C sc s ≤ n - 2 := RankPotential.charges_le.mpr fun e he => by
    have := all e he; have := charge_le_hoist (C := C) (sc := sc) (RankPotential.direct s) e; omega
  unfold stmtCost; omega

/-- **The room that the last component needs**: `n` is above the prepared right side, which is no
`address(…)` and no byte literal, and each target costs less than it, two less if it is a conditional.
A tuple declaration has only names as targets. -/
def Room (C : Contract) (direct : Bool) (ts : List (Option RawExpr)) (r : RawExpr) (n : Nat) : Prop :=
  hoistCost C r < n ∧ hoistCost C r = weight C r ∧
    (direct = false → ∀ t, some t ∈ ts → hoistCost C t < hoistCost C r ∧
      ∀ c a b, r = .ternary c a b → hoistCost C t + 1 < hoistCost C r)

/-- `i` is the chain of a dispatch of `r` with a candidate. -/
def Chained (C : Contract) (sc : ElabScope) (ts : List (Option RawExpr)) (r : RawExpr) (i : Call) : Prop :=
  ∃ f args h ty rest ps pre tag as c cs, r = .call f args ∧ Runs C sc f args h ty rest ∧
    ElabAgree.Out sc (internalDispatchCandidates C sc h ty) (c :: cs) ∧
    ElabAgree.Out sc (dispatchCaptures C (.name h) ty ps rest) (pre, tag, as) ∧
    i = .stmt (tree ts tag as (c :: cs) (StatementTupleDispatch.failure sc))

/-- **Every request but a chain with a candidate costs less than `n`** in the landed potential. -/
theorem request_lt {s' : RawStmt} (form : Assigns s' direct ts r) (room : Room C direct ts r n)
    (q : Request C (Within C) sc direct ts r i) : potential C i sc < n ∨ Chained C sc ts r i := by
  obtain ⟨high, proper, light⟩ := room
  have sixteen : 16 ≤ unit C := by unfold unit; omega
  have hoist (e) : hoistCost C e ≤ weight C e := RankPotential.hoistCost_le e
  have name (x) : hoistCost C (.name x) = 1 := rfl
  have targets (big : 2 < hoistCost C r) (t) (m : some t ∈ ts) : hoistCost C t < hoistCost C r ∧
      ∀ c a b, r = .ternary c a b → hoistCost C t + 1 < hoistCost C r := by
    cases form with
    | assign => exact light rfl t m
    | decl vs =>
      obtain ⟨v, _, eq⟩ := List.mem_map.mp m
      cases v <;> cases eq; exact ⟨Nat.lt_of_succ_lt big, fun _ _ _ _ => big⟩
  have call {f args} (eq : r = .call f args) : 8 + weights C args ≤ hoistCost C r ∧
      ∀ a ∈ args, weight C a ≤ weights C args := by
    subst eq; exact ⟨RankPotential.weights_lt_hoistCost f args, fun _ => RankPotential.weight_le_weights⟩
  cases q with
  | ternary c a b =>
    have eq : hoistCost C (.ternary c a b) =
      unit C + 8 + max (weight C c) (max (weight C a) (weight C b)) := by simp only [hoistCost, weight]
    have := hoist a; have := hoist b; have := hoist c
    have branch (e) (low : hoistCost C e + 24 ≤ hoistCost C (.ternary c a b)) :
        stmtCost C sc (.tupleAssign ts e) < n - 1 := leaf_lt rfl (by omega) fun x hx => by
      rcases List.mem_append.mp hx with m | m
      · obtain ⟨_, m, rfl⟩ := List.mem_filterMap.mp m
        have := (targets (by omega) x m).2 _ _ _ rfl; omega
      · cases List.mem_singleton.mp m; omega
    have one := branch a (by omega); have two := branch b (by omega)
    refine .inl ?_
    simp only [stmtCost] at one two
    simp only [potential, stmtCost, RankPotential.nested, RankPotential.nestedList]
    have : RankPotential.own C sc (.ite c [.tupleAssign ts a] [.tupleAssign ts b]) = max (hoistCost C c) 0 := rfl
    omega
  | @component es s c =>
    have eq : hoistCost C (.tuple es) = 2 + weights C es := by simp only [hoistCost, weight]
    have value {t e} (m : (t, e) ∈ ts.zip es) : 0 < weight C e ∧ hoistCost C e + 2 ≤ hoistCost C (.tuple es) := by
      have := RankPotential.weight_le_weights (C := C) (List.of_mem_zip m).2
      have := hoist e; have := RankPotential.weight_pos (C := C) e; omega
    refine .inl ?_
    cases c with
    | direct m on =>
      have := value m; have := RankPotential.weight_le_weights (C := C) (List.of_mem_zip m).2
      have := (targets (by omega) _ (List.of_mem_zip m).1).1
      exact leaf_lt rfl (by omega) (by
        simp only [ElabV3.statementCallExprs, RawStmt.exprs, List.mem_cons, List.not_mem_nil, or_false]
        rintro e (rfl | rfl) <;> omega)
    | write x m =>
      have := value m; have := RankPotential.weight_le_weights (C := C) (List.of_mem_zip m).2
      have := (targets (by omega) _ (List.of_mem_zip m).1).1; have := name x
      exact leaf_lt rfl (by omega) (by
        simp only [ElabV3.statementCallExprs, RawStmt.exprs, List.mem_cons, List.not_mem_nil, or_false]
        rintro e (rfl | rfl) <;> omega)
    | value _ _ m | memory _ _ m | storage _ _ m | drop m =>
      have := value m
      exact leaf_lt rfl (by omega) (by
        simp only [ElabV3.statementCallExprs, RawStmt.exprs, Option.toList, List.mem_cons, List.not_mem_nil, or_false]
        rintro e rfl; omega)
  | @operand f args a i _ m q =>
    have := call rfl; have := this.2 a m; have := hoist a
    have := Try.request_le (sc := sc) q
    simp only [potential] at this ⊢
    exact .inl (by omega)
  | lateCopy T y x =>
    have := call rfl; have := name x
    exact .inl (leaf_lt rfl (by omega) (by simp [ElabV3.statementCallExprs, RawStmt.exprs]; omega))
  | write x _ m =>
    have := call rfl; have := name x; have := (targets (by omega) _ m).1
    exact .inl (leaf_lt rfl (by omega) (by
      simp only [ElabV3.statementCallExprs, RawStmt.exprs, List.mem_cons, List.not_mem_nil, or_false]
      rintro e (rfl | rfl) <;> omega))
  | @callee _ h rest ty k _ =>
    have := call rfl; have := this.2 h (.head _); have := hoist h
    exact .inl (leaf_lt rfl (by omega) (by simp [ElabV3.statementCallExprs, RawStmt.exprs]; omega))
  | @capture f args _ _ _ _ _ _ _ _ s runs _ run m =>
    have low := call rfl
    obtain ⟨e, _, _, he, rfl | rfl | rfl⟩ := (captures_out run).1 _ m
    all_goals
      have : hoistCost C e + 7 ≤ hoistCost C (.call f args) := by
        rcases he with he | ⟨z, rfl⟩
        · have := low.2 e (runs_rest runs e he); have := hoist e; exact Nat.le_trans (by omega) low.1
        · exact Nat.le_trans (by rw [name]; omega) low.1
      exact .inl (leaf_lt rfl (by omega) (by simp [ElabV3.statementCallExprs, RawStmt.exprs]; omega))
  | @chain f args _ _ _ _ _ cands _ _ _ runs _ scan run =>
    have := call rfl
    cases cands with
    | cons c cs => exact .inr ⟨_, _, _, _, _, _, _, _, _, c, cs, rfl, runs, scan, run, rfl⟩
    | nil =>
      have := RankPotential.unit_le_reserve (C := C) f args.length
      have := RankPotential.bytes_cost (C := C) ((encodePanic 0x51).map UInt8.toNat)
      rw [RankPotential.call_weight] at proper
      refine .inl ?_
      rcases failure_shape sc with eq | eq <;> simp only [tree, List.foldr_nil, eq] <;>
        refine leaf_lt rfl (by omega) fun e he => ?_
      · cases he
      · cases List.mem_singleton.mp he; omega
  | @result f args as _ prepared len =>
    have := RankPotential.ReceiverPush.callCost_lt_weight (C := C) (sc := sc) f args
    have := RankPotential.ReceiverPush.callCost_le (C := C) (sc := sc) (g := f) len
      (RankPotential.ReceiverPush.prepared_weights prepared)
    simp only [potential] at this ⊢
    exact .inl (by omega)

/-! ### Where the last component does not drop -/

omit [FreshNames] in
/-- `refined C` does not drop where the landed potential does not, from a statement that makes no
call of `#callValue` to another. -/
private theorem refined_misses {s t : RawStmt} (hs : FreshCallValue.selfCall? s = none)
    (ht : FreshCallValue.selfCall? t = none) (high : stmtCost C sc s ≤ stmtCost C sc t) :
    ¬ refined C (.stmt t) sc < refined C (.stmt s) sc := fun low => by
  have := (RefinedPotential.stmt_iff hs).mp low
  simp only [RefinedPotential.slack, ht, potential] at this
  simp at this; omega

omit [FreshNames] in
/-- **When the write misses**: `t = x;` does not cost less than a tuple statement whose costliest expression
is the target `t`, unless `t` is a call. -/
theorem write_misses {s : RawStmt} {t : RawExpr} (tuple : Assigns s direct ts r)
    (value : ∀ f args, t ≠ .call f args) (heavy : ∀ e ∈ s.exprs, hoistCost C e ≤ hoistCost C t) (x : String) :
    ¬ refined C (.stmt (.assign t (.name x))) sc < refined C (.stmt s) sc := by
  refine refined_misses (by cases tuple <;> rfl) (by unfold FreshCallValue.selfCall?; split <;> simp_all) ?_
  have : stmtCost C sc s ≤ 1 + hoistCost C t := by
    have : RankPotential.own C sc s ≤ hoistCost C t := RankPotential.charges_le.mpr fun e he =>
      Nat.le_trans (charge_le_hoist _ e) (heavy e (by cases tuple <;> exact he))
    have : RankPotential.nested C sc s = 0 := by cases tuple <;> rfl
    unfold stmtCost; omega
  have := RankPotential.charge_lt_stmtCost (C := C) (sc := sc) (s := .assign t (.name x)) (e := t) (.head _)
  have : RankPotential.charge C sc true t = hoistCost C t := by
    cases t <;> first | rfl | exact absurd rfl (value _ _)
  simp only [RankPotential.direct] at *; omega

omit [FreshNames] in
/-- A tuple assignment in a block of `t` costs one less than `t`, and more than its own expressions. -/
private theorem nested_high {t : RawStmt} {b : List RawStmt} {e : RawExpr} (hb : b ∈ t.blocks)
    (m : .tupleAssign ts e ∈ b) : ∀ x ∈ ts.filterMap id ++ [e], hoistCost C x + 2 ≤ stmtCost C sc t :=
  fun x hx => by
    have := RankPotential.stmtCost_child (C := C) (sc := sc) hb m
    have : hoistCost C x < stmtCost C sc (.tupleAssign ts e) :=
      RankPotential.charge_lt_stmtCost (C := C) (sc := sc) (s := .tupleAssign ts e) hx
    omega

omit [FreshNames] in
/-- **When the conditional misses**: where a target `t` costs what the other expressions of the statement do,
less one. -/
theorem ternary_misses {t c a b : RawExpr} (m : some t ∈ ts)
    (heavy : ∀ e ∈ (RawStmt.tupleAssign ts (.ternary c a b)).exprs, hoistCost C e ≤ hoistCost C t + 1) :
    ¬ refined C (.stmt (.ite c [.tupleAssign ts a] [.tupleAssign ts b])) sc <
      refined C (.stmt (.tupleAssign ts (.ternary c a b))) sc := by
  refine refined_misses rfl rfl ?_
  have := nested_high (C := C) (sc := sc) (t := .ite c [.tupleAssign ts a] [.tupleAssign ts b])
    (.head _) (.head _) t (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, rfl⟩))
  have : RankPotential.own C sc (.tupleAssign ts (.ternary c a b)) ≤ hoistCost C t + 1 :=
    RankPotential.charges_le.mpr fun e he => Nat.le_trans (charge_le_hoist _ e) (heavy e he)
  unfold stmtCost at *; simp only [RankPotential.nested] at *; omega

omit [FreshNames] in
/-- **When the chain misses**: where its first candidate call costs what the expressions of the statement do,
less one. That the chain is requested is not part of the statement. -/
theorem chain_misses {f : String} {args as : List RawExpr} {tag : RawExpr} {c : String × Nat}
    {cs : List (String × Nat)} (heavy : ∀ e ∈ (RawStmt.tupleAssign ts (.call f args)).exprs,
      hoistCost C e ≤ hoistCost C (.call c.1 as) + 1) :
    ¬ refined C (.stmt (tree ts tag as (c :: cs) (StatementTupleDispatch.failure sc))) sc <
      refined C (.stmt (.tupleAssign ts (.call f args))) sc := by
  refine refined_misses rfl rfl ?_
  have := nested_high (C := C) (sc := sc) (t := tree ts tag as (c :: cs) (StatementTupleDispatch.failure sc))
    (.head _) (.head _) (.call c.1 as) (List.mem_append_right _ (.head _))
  have : RankPotential.own C sc (.tupleAssign ts (.call f args)) ≤ hoistCost C (.call c.1 as) + 1 :=
    RankPotential.charges_le.mpr fun e he => Nat.le_trans (charge_le_hoist _ e) (heavy e he)
  unfold stmtCost at *; simp only [RankPotential.nested] at *; omega
end Last

/-! ## The rank -/

/-- The rank: two schemes, then `refined C`. -/
noncomputable abbrev rank (C : Contract) (A B : ElabScope → Scheme) :=
  StatementLexLift.pair (StatementLexLift.pair (value A) (value B)) (refined C)

section Rank
variable {A B S : ElabScope → Scheme} {s : RawStmt} {i : Call}

/-- **A dispatch pays by itself** at a scheme: the call that is replaced costs more than the targets and
the candidates. -/
def Drops (S : ElabScope → Scheme) (sc : ElabScope) (ts : List (Option RawExpr)) (f : String)
    (args : List RawExpr) (cands : List (String × Nat)) : Prop :=
  0 < (S sc).w.call f ∧
    (∀ t, some t ∈ ts → exprPotential (S sc).w t < exprPotential (S sc).w (.call f args)) ∧
    ∀ c ∈ cands, (S sc).w.call c.1 < exprPotential (S sc).w (.call f args)

private theorem chain_drops (W : Weighs C R S sc) {s' : RawStmt} {f h ty args rest ps pre tag as cands}
    (prep : Prepared C sc Γ s s') (form : Assigns s' direct ts (.call f args))
    (runs : Runs C sc f args h ty rest)
    (run : ElabAgree.Out sc (dispatchCaptures C (.name h) ty ps rest) (pre, tag, as))
    (drops : Drops S sc ts f args cands) :
    value S (.stmt (tree ts tag as cands (StatementTupleDispatch.failure sc))) sc < value S (.stmt s) sc := by
  obtain ⟨pos, targets, calls⟩ := drops
  have rhs := (prepared_own W prep form).1
  simp only [exprPotential] at rhs targets calls
  refine Nat.lt_of_le_of_lt (chain_below W run (n := (S sc).w.call f + exprPotentials (S sc).w args - 1)
    (potentials_le _ _ _ fun a ha => ?_) (fun t m => ?_) fun c m => ?_) (by omega)
  · have := argument_le (S sc).w (runs_rest runs a ha); omega
  · have := targets t m; omega
  · have := calls c m; omega

/-- **What is left to supply for the last component**: room at the right side that the passes leave, and
that each dispatch with a candidate pays by itself at one of the two components. -/
structure Pays (C : Contract) (A B : ElabScope → Scheme) (sc : ElabScope) (Γ : ECtx) (s : RawStmt) :
    Prop where
  room : ∀ s' direct ts r, Prepared C sc Γ s s' → Assigns s' direct ts r →
    Room C direct ts r (stmtCost C sc s)
  dispatch : ∀ ts f args c cs, Dispatched C sc Γ s ts f args (c :: cs) →
    Drops A sc ts f args (c :: cs) ∨ Drops B sc ts f args (c :: cs)

/-- **The rank falls at every request**: two schemes that meet the conditions, then `refined C`. -/
theorem reached_falls (a : Weighs C R A sc) (b : Weighs C R B sc) (coverA : Covers C A sc Γ s)
    (coverB : Covers C B sc Γ s) (within : ∀ e e', R e e' → Within C e e') (pays : Pays C A B sc Γ s)
    (tuple : Assigns s direct ts r) (q : Reached C R sc Γ s i) :
    WellFoundedRelation.rel (rank C A B i sc)
      (rank C A B (.stmt s) sc) := by
  have one := reached_le a coverA q
  have two := reached_le b coverB q
  have last (low : potential C i sc < potential C (.stmt s) sc) :
      WellFoundedRelation.rel (rank C A B i sc)
        (rank C A B (.stmt s) sc) :=
    rel_iff.mpr (.of_stays (NestedOrdinaryOutside.stays_pair_iff.mpr (.inr ⟨one, two⟩))
      (RefinedPotential.transfer_stmt (by cases tuple <;> rfl) low))
  rcases q with @⟨vs, r', _, _, rfl, _⟩ | ⟨prep, form, q⟩
  · refine last ?_
    have := RankPotential.hoistCost_pos (C := C) r'
    have : hoistCost C r' < stmtCost C sc (.tupleDecl vs r') :=
      RankPotential.charge_lt_stmtCost (C := C) (sc := sc) (s := .tupleDecl vs r') (.head _)
    change 1 < stmtCost C sc (.tupleDecl vs r'); omega
  have room := pays.room _ _ _ _ prep form
  rcases request_lt (sc := sc) form room (q.mono within) with
    low | ⟨f, args, h, ty, rest, ps, pre, tag, as, c, cs, rfl, runs, scan, run, rfl⟩
  · exact last low
  have drops := pays.dispatch _ _ _ _ _ ⟨_, _, _, _, _, prep, form, runs, scan⟩
  exact rel_iff.mpr (.first (rel_iff.mpr (StatementLexLift.falls_nat_iff.mpr
    (drops.imp (chain_drops a prep form runs run) fun h => ⟨one, chain_drops b prep form runs run h⟩))))

/-- **The selected decrease at the rank** of a tuple statement whose right side does not decode. -/
theorem rank_selected {st : ECtx × Nat} (a : Weighs C R A sc) (b : Weighs C R B sc)
    (coverA : Covers C A sc st.1 s) (coverB : Covers C B sc st.1 s)
    (within : ∀ e e', R e e' → Within C e e') (pays : Pays C A B sc st.1 s) (tuple : Assigns s direct ts r)
    (slice : ∀ view rest, r ≠ .call "#sliceDecode" (view :: rest))
    (decode : StatementTupleFallback.Undecoded C sc st.1 r)
    (out : WithinV2 C R (rank C A B)) (memo : CallMemo) :
    StmtSelectedDecreasesAt C (rank C A B) s sc st memo :=
  selected tuple slice decode out memo fun _ => reached_falls a b coverA coverB within pays tuple
end Rank

/-! ## The entry rank -/

section Entry
variable {K : ElabScope → String → Prop} {u : ElabScope → String → Nat} {s : RawStmt} {i : Call}

/-- The scheme of `et3r-rank-closed-raised-entry` for a set `K` of raised names: a head costs what the
call costs. -/
noncomputable abbrev reserved (K : ElabScope → String → Prop) (q : Nat) (u : ElabScope → String → Nat)
    (p : Part) (sc : ElabScope) : Scheme := scheme (charge (K sc) q (u sc)) (charge (K sc) q (u sc)) p

/-- The leading scheme, with the charge `DecodeDeclaredSlice.leadV2` and reserve one. -/
noncomputable abbrev leadingE (K : ElabScope → String → Prop) := reserved K 1 DecodeDeclaredSlice.leadV2 .leading
/-- The payment scheme, with the charge of `SlicePayment.sliced` and reserve three. -/
noncomputable abbrev paymentE (K : ElabScope → String → Prop) :=
  reserved K 3 (fun _ => sliced hoistWeights.call) .payment

/-- **What is asked of the raised names**: none is in `Written`, which the passes write. -/
def Unwritten (K : ElabScope → String → Prop) (sc : ElabScope) : Prop := ∀ f, Written f → ¬ K sc f

/-- **The input on outputs**: hoisting raises neither charge. -/
structure Outputs (K : ElabScope → String → Prop) (R : RawExpr → RawExpr → Prop) (sc : ElabScope) : Prop where
  leading : ∀ e a, R e a → count (charge (K sc) 1 (DecodeDeclaredSlice.leadV2 sc)) a ≤
    count (charge (K sc) 1 (DecodeDeclaredSlice.leadV2 sc)) e
  payment : LoopPaymentCharges.OutputsKeep (charge (K sc) 3 (sliced hoistWeights.call)) R

omit [FreshNames] in
private theorem lead_free {f : String} (h : Written f) : DecodeDeclaredSlice.leadV2 sc f = 0 := by
  have no := PassCodings.coding_unwritten h
  rw [DecodeDeclaredSlice.leadV2_other fun m => no ((by decide : ∀ g ∈ ["abi.decode", abiDecodeName, "#sliceDecode"],
    g ∈ CallCodings.coders) f m), LeadingCount.lead_other no]

omit [FreshNames] in
/-- No request of a hoist makes a call of its own, so the charge of heads is not read there. -/
private theorem asks_free {c h : ElabScope → String → Nat} {p : Part} {a : RawExpr} {i : Call}
    (q : Requests C R a i) : value (fun sc => scheme (c sc) (h sc) p) i sc =
      value (fun sc => scheme (c sc) (fun _ => 0) p) i sc := by
  have flat {s : RawStmt} (none : s.flatMapDeep roots = []) :
      value (fun sc => scheme (c sc) (h sc) p) (.stmt s) sc =
        value (fun sc => scheme (c sc) (fun _ => 0) p) (.stmt s) sc := by
    cases p <;> simp only [value, Scheme.weight, none, LoopCodings.most, scheme]
  induction q with
  | call | named => cases p <;> rfl
  | operand _ _ ih => exact ih
  | generated g =>
    refine flat ?_
    cases g with
    | power T r i _ _ m | shortCircuit x _ _ m | ternary T x _ m =>
      simp only [HoistCallTailDecreases.powerBlock, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots]
    | assign | opAssign => rw [RawStmt.flatMapDeep_eq]; rfl

omit [FreshNames] in
private theorem head_call {q : Nat} {p : Part} (f : String) :
    (reserved K q u p sc).head f = (reserved K q u p sc).w.call f := by simp only [reserved, scheme_call]

theorem weighs_leading (written : Unwritten K sc) (O : Outputs K R sc) : Weighs C R (leadingE K) sc :=
  have cond := TryPushCodings.count_conditions (c := charge (K sc) 1 (DecodeDeclaredSlice.leadV2 sc))
    fun f h => (if_neg (written f h)).trans (lead_free h)
  { light := scheme_light ..
    enter := fun f => Nat.le_of_eq (head_call f)
    literal := (if_neg (written _ (.fixed (by decide)))).trans (lead_free (.fixed (by decide)))
    passes := PassCodings.prepared_peak cond
    asks := fun q => Nat.le_trans (Nat.le_of_eq ((asks_free q).trans (value_count
      (fun sc => charge (K sc) 1 (DecodeDeclaredSlice.leadV2 sc)) _ sc))) (TryPushCodings.requests_le cond O.leading q)
    keeps := O.leading }

theorem weighs_payment (written : Unwritten K sc) (O : Outputs K R sc) : Weighs C R (paymentE K) sc where
  light := scheme_light ..
  enter f := Nat.le_of_eq (head_call f)
  literal := (if_neg (written _ (.fixed (by decide)))).trans (by decide)
  passes := PassPaymentCharges.prepared_peak
    ⟨fun f h ne => (if_neg (written f h)).trans (PassPaymentCharges.sliced_free.free f h ne)⟩
  asks {a i} q := by
    have same : value (paymentE K) i sc = value (fun _ => scheme (charge (K sc) 3 (sliced hoistWeights.call))
        (fun _ => 0) .payment) i sc := (asks_free q).trans (by cases i <;> rfl)
    rw [same, value_payment]
    exact StatementLexLift.stays_nat_iff.mp (LoopPaymentCharges.requests_stays (sc := sc)
      ((if_neg (written _ (.fixed (by decide)))).trans (by decide)) O.payment q)
  keeps := O.payment

/-- **A dispatched name is raised, or one of the exceptions of the entry rank**: a name of `Written`
or `#sliceV`. -/
theorem dispatched_name (callValue : K sc callValueName)
    (undeclared : ∀ f, sc.funs.all (·.1 != f) = true → K sc f ∨ Written f ∨ f = sliceViewName)
    {f args cands} (d : Dispatched C sc Γ s ts f args cands) : K sc f ∨ Written f ∨ f = sliceViewName := by
  obtain ⟨_, _, _, _, _, _, _, runs, _⟩ := d
  cases runs with
  | value => exact .inl callValue
  | named free => exact undeclared _ free

/-- **`Covers` at the entry rank**: a raised name pays the reserve, which bounds every charge. At any
other name the candidates have to be free. -/
theorem covers_reserved {q : Nat} {p : Part} (W : Weighs C R (reserved K q u p) sc) (low : ∀ g, u sc g ≤ q)
    (calm : ∀ ts f args cands, Dispatched C sc Γ s ts f args cands → ¬ K sc f →
      ∀ c ∈ cands, ¬ K sc c.1 ∧ u sc c.1 = 0) : Covers C (reserved K q u p) sc Γ s := by
  intro ts f args cands d c m
  obtain ⟨_, _, _, _, _, prep, form, _⟩ := id d
  refine Nat.le_trans (Nat.le_trans ?_ (Nat.le_add_right _ _)) (prepared_own W prep form).1
  simp only [reserved, scheme_call]
  by_cases h : K sc f
  · have := (charge_le (K := K sc) (r := q) (u sc) c.1).2; have := low c.1
    rw [show charge (K sc) q (u sc) f = max (u sc f) q from if_pos h]; omega
  · have ⟨no, zero⟩ := calm ts f args cands d h c m
    rw [show charge (K sc) q (u sc) c.1 = u sc c.1 from if_neg no, zero]; exact Nat.zero_le _

omit [FreshNames] in
/-- **A raised name pays by itself** where the targets and the candidates cost less than the reserve. -/
theorem reserved_drops {q : Nat} {p : Part} {f args cands} (raised : K sc f)
    (targets : ∀ t, some t ∈ ts → exprPotential (reserved K q u p sc).w t < q) (pos : 0 < q)
    (free : ∀ c ∈ cands, ¬ K sc c.1 ∧ u sc c.1 < q) : Drops (reserved K q u p) sc ts f args cands := by
  have pays : q ≤ (reserved K q u p sc).w.call f := by
    simp only [reserved, scheme_call, charge, if_pos raised]; omega
  refine ⟨by omega, fun t m => ?_, fun c m => ?_⟩ <;> simp only [exprPotential]
  · have := targets t m; omega
  · have ⟨no, low⟩ := free c m
    have : (reserved K q u p sc).w.call c.1 = u sc c.1 := by
      simp only [reserved, scheme_call]; exact if_neg no
    omega

/-- **In a scope of source names every candidate is free**: no function in scope is raised, or named
`#sliceDecode`, `#slice` or `#sliceCopy`. This is the condition of `entry_le` on names off `K`. -/
theorem source_calm (raised : ∀ g, sc.funs.any (·.1 == g) = true → ¬ K sc g)
    (names : ∀ g, sc.funs.any (·.1 == g) = true → g ∉ ["#sliceDecode", "#slice", "#sliceCopy"])
    {f args cands} (d : Dispatched C sc Γ s ts f args cands) : ∀ c ∈ cands,
      ¬ K sc c.1 ∧ DecodeDeclaredSlice.leadV2 sc c.1 = 0 ∧ sliced hoistWeights.call c.1 = 0 := fun c m => by
  obtain ⟨_, _, _, _, _, _, _, _, scan⟩ := d
  have own := (CallArm.internalCandidates_out C scan).2 c m
  have ne := names _ own
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ne
  refine ⟨raised _ own, ?_, by simp [sliced, hoistWeights, ne]⟩
  rw [DecodeDeclaredSlice.leadV2_outside fun h => names _ h (.head _)]
  exact LeadingCount.lead_declared own

/-- **Neither component rises** at the entry rank, from a tuple statement to any of its requests, where
the names that are dispatched without being raised have free candidates. -/
theorem entry_le (written : Unwritten K sc) (O : Outputs K R sc)
    (calm : ∀ ts f args cands, Dispatched C sc Γ s ts f args cands → ¬ K sc f → ∀ c ∈ cands,
      ¬ K sc c.1 ∧ DecodeDeclaredSlice.leadV2 sc c.1 = 0 ∧ sliced hoistWeights.call c.1 = 0)
    (q : Reached C R sc Γ s i) : value (leadingE K) i sc ≤ value (leadingE K) (.stmt s) sc ∧
      value (paymentE K) i sc ≤ value (paymentE K) (.stmt s) sc :=
  ⟨reached_le (weighs_leading written O) (covers_reserved (weighs_leading written O) (DecodeDeclaredSlice.leadV2_le_one sc)
      fun ts f args cands d h c m => (calm ts f args cands d h c m).imp_right And.left) q,
    reached_le (weighs_payment written O) (covers_reserved (weighs_payment written O) (fun g => (charges_low (sc := sc) g).2)
      fun ts f args cands d h c m => (calm ts f args cands d h c m).imp_right And.right) q⟩

/-- **The entry rank falls at every request**, with room for the last component, and where each dispatch
with a candidate is of a raised name, over candidates and targets that the leading count leaves free. -/
theorem entry_falls (written : Unwritten K sc) (O : Outputs K R sc)
    (within : ∀ e e', R e e' → Within C e e')
    (room : ∀ s' direct ts r, Prepared C sc Γ s s' → Assigns s' direct ts r →
      Room C direct ts r (stmtCost C sc s))
    (dispatch : ∀ ts f args c cs, Dispatched C sc Γ s ts f args (c :: cs) → K sc f ∧
      (∀ t, some t ∈ ts → exprPotential (leadingE K sc).w t = 0) ∧
      ∀ d ∈ c :: cs, ¬ K sc d.1 ∧ DecodeDeclaredSlice.leadV2 sc d.1 = 0)
    (tuple : Assigns s direct ts r) (q : Reached C R sc Γ s i) :
    WellFoundedRelation.rel (rank C (leadingE K) (paymentE K) i sc)
      (rank C (leadingE K) (paymentE K) (.stmt s) sc) := by
  have covers {q u p} (W : Weighs C R (reserved K q u p) sc) (low : ∀ g, u sc g ≤ q) : Covers C (reserved K q u p) sc Γ s :=
    covers_reserved W low fun ts f args cands d h c m => by
      cases cands with
      | nil => cases m
      | cons c cs => exact absurd (dispatch ts f args c cs d).1 h
  refine reached_falls (weighs_leading written O) (weighs_payment written O)
    (covers (weighs_leading written O) (DecodeDeclaredSlice.leadV2_le_one sc))
    (covers (weighs_payment written O) fun g => (charges_low (sc := sc) g).2) within
    ⟨room, fun ts f args c cs d => .inl ?_⟩ tuple q
  obtain ⟨raised, targets, free⟩ := dispatch ts f args c cs d
  exact reserved_drops raised (fun t m => by rw [targets t m]; decide) (by decide)
    fun d m => ⟨(free d m).1, by rw [(free d m).2]; decide⟩

/-! ### The premises on outputs hold -/

/-- What the two charges and `refined C` ask of an output, in every scope. -/
def Kept (K : ElabScope → String → Prop) (C : Contract) (e a : RawExpr) : Prop := Within C e a ∧ ∀ sc,
  count (charge (K sc) 1 (DecodeDeclaredSlice.leadV2 sc)) a ≤
      count (charge (K sc) 1 (DecodeDeclaredSlice.leadV2 sc)) e ∧
    SlicePayment.cost (charge (K sc) 3 (sliced hoistWeights.call)) a ≤
      SlicePayment.cost (charge (K sc) 3 (sliced hoistWeights.call)) e

omit [FreshNames] in
theorem kept_outputs : Outputs K (Kept K C) sc :=
  ⟨fun _ _ h => (h.2 sc).1, fun _ _ h => (h.2 sc).2⟩

/-- **Hoisting keeps both charges and the weight**, on the knot measured by any rank, where no scope
raises a name of `Written`. -/
theorem kept_within {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
    (p : Call → ElabScope → α) (written : ∀ sc, Unwritten K sc) : WithinV2 C (Kept K C) p := by
  have silent {f} (h : OutputCodings.Silent f) : Written f := by
    rcases h with cast | rfl | bytes
    · exact .primitive (.inr (.inl cast))
    · exact .fixed (by decide)
    · exact .primitive (.inl bytes)
  have pay (sc) := ReservedOutputCharges.charge_transfer (K sc) 3 (sliced hoistWeights.call) hoistWeights.call
    (fun f h => written sc f (silent h)) (fun f h => Nat.le_antisymm
      (OutputsPaymentCharges.sliced_silent f h ▸ Nat.zero_le _) (OutputsPaymentCharges.sliced_landed f)) OutputsPaymentCharges.sliced_landed
  exact OutputRelation.outputsWithin_scoped _ C (fun sc => charge (K sc) 1 (DecodeDeclaredSlice.leadV2 sc))
    (fun sc => charge (K sc) 3 (sliced hoistWeights.call))
    (fun sc f h => (if_neg (written sc f (silent h))).trans (lead_free (silent h)))
    (fun sc => (pay sc).1) fun sc => (pay sc).2

/-- **The selected decrease at the entry rank** of a tuple statement whose right side does not decode,
with nothing asked of outputs. -/
theorem entry_selected {st : ECtx × Nat} (written : ∀ sc, Unwritten K sc)
    (room : ∀ s' direct ts r, Prepared C sc st.1 s s' → Assigns s' direct ts r →
      Room C direct ts r (stmtCost C sc s))
    (dispatch : ∀ ts f args c cs, Dispatched C sc st.1 s ts f args (c :: cs) → K sc f ∧
      (∀ t, some t ∈ ts → exprPotential (leadingE K sc).w t = 0) ∧
      ∀ d ∈ c :: cs, ¬ K sc d.1 ∧ DecodeDeclaredSlice.leadV2 sc d.1 = 0)
    (tuple : Assigns s direct ts r) (slice : ∀ view rest, r ≠ .call "#sliceDecode" (view :: rest))
    (decode : StatementTupleFallback.Undecoded C sc st.1 r) (memo : CallMemo) :
    StmtSelectedDecreasesAt C (rank C (leadingE K) (paymentE K)) s sc st memo :=
  selected tuple slice decode (kept_within _ written) memo fun _ =>
    entry_falls (written sc) kept_outputs (fun _ _ h => h.1) room dispatch tuple

/-! ### Two ordinary statements at which the rank does not fall -/

omit [FreshNames] in
/-- Where both charges are zero at a tuple statement and the last component does not drop, the rank
does not fall. -/
private theorem stuck (zero : ∀ q u p, value (reserved K q u p) (.stmt s) sc = 0)
    (high : ¬ refined C i sc < refined C (.stmt s) sc) :
    ¬ WellFoundedRelation.rel (rank C (leadingE K) (paymentE K) i sc)
      (rank C (leadingE K) (paymentE K) (.stmt s) sc) := fun low => by
  rcases rel_iff.mp low with h | h
  · rcases StatementLexLift.falls_nat_iff.mp (rel_iff.mp h) with h | ⟨_, h⟩ <;> rw [zero] at h <;> omega
  · exact high h.2

/-- `a[0][1]`. -/
def deep : RawExpr := .index (.index (.name "a") (.num 0)) (.num 1)
/-- `(a[0][1], b) = (1, 2);` -/
def deepPair : RawStmt := .tupleAssign [some deep, some (.name "b")] (.tuple [.num 1, .num 2])
/-- `a` is a `uint[][] memory` and `b` a `uint`. -/
def deepCtx : ECtx := [("a", .mem (.array (.ref (.array (.prim .uint))))), ("b", .val .uint)]

private theorem deep_prepared (C : Contract) (sc : ElabScope) : Prepared C sc deepCtx deepPair deepPair := by
  have typed : widthPath? C deepCtx (.name "a") =
      some ([], "", .ref (.array (.ref (.array (.prim .uint))))) := rfl
  have inner : widthPath? C deepCtx (.index (.name "a") (.num 0)) =
      some ([], "[]", .ref (.array (.prim .uint))) := rfl
  have none : bytesOf? C deepCtx (.name "a") = none ∧
      bytesOf? C deepCtx (.index (.name "a") (.num 0)) = none := ⟨rfl, rfl⟩
  refine ⟨deepPair, deepPair, deepPair, ?_, ?_, ?_, ?_⟩
  · have a : deep.orderNamed sc.funs = pure deep := rfl
    have e : (RawExpr.tuple [.num 1, .num 2]).orderNamed sc.funs = pure (.tuple [.num 1, .num 2]) := rfl
    simp only [deepPair, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, Option.mapM, a, e,
      (orderNamed_leaves _).2.1]; rfl
  · simp only [deepPair, deep, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, Option.mapM, fnPure_index,
      fnPure_tuple, (fnPure_other C _).1, (fnPure_other C _).2.1]; rfl
  · simp only [deepPair, deep, bytesStmt, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, Option.mapM,
      bytesPure_index, bytesPure_tuple, (bytesPure_other C _).1, (bytesPure_other C _).2.1, none, typed, inner,
      toBytesAt?]; rfl
  · simp only [deepPair, deep, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, Option.mapM, narrowPure_index,
      (narrowPure_other C _ _).1, (narrowPure_other C _ _).2.1, (narrowPure_other C _ _).2.2.2.2.1, typed, inner]; rfl

/-- **The rank does not fall from `(a[0][1], b) = (1, 2);` to the write `a[0][1] = x;`** of the captured
value: both charges are zero at the statement, and the last component does not drop. The arm is the
literal arm of `elabTupleWith`. So some bound on the targets is needed. -/
theorem deep_stays (C : Contract) (x : String) (sc : ElabScope) :
    Reached C R sc deepCtx deepPair (.stmt (.assign deep (.name x))) ∧
      ¬ WellFoundedRelation.rel
        (rank C (leadingE K) (paymentE K) (.stmt (.assign deep (.name x))) sc)
        (rank C (leadingE K) (paymentE K) (.stmt deepPair) sc) := by
  refine ⟨.request (deep_prepared C sc) (.assign _ _) (.component (.write x (.head _) rfl)),
    stuck (fun q u p => Nat.le_zero.mp (leaf_le rfl rfl rfl ?_)) (write_misses (.assign _ _) (by simp [deep]) ?_ x)⟩
  · simp [deepPair, deep, RawStmt.exprs, exprPotential, exprPotentials, (scheme_light _ _ p).atom]
    cases p <;> exact ⟨rfl, rfl⟩
  · simp [deep, RawStmt.exprs, hoistCost, weight, weights]

/-- `(b, y) = (x[y], 1);` -/
def bytePair : RawStmt :=
  .tupleAssign [some (.name "b"), some (.name "y")] (.tuple [.index (.name "x") (.name "y"), .num 1])
/-- What the passes leave of it: `(b, y) = (uint8(#bytesIndex(x, y, 32)), 1);` -/
def byteWritten : RawStmt :=
  .tupleAssign [some (.name "b"), some (.name "y")] (.tuple [RankPotential.byteAt (.name "y"), .num 1])

private theorem byte_prepared (C : Contract) (sc : ElabScope) :
    Prepared C sc RankPotential.byteCtx bytePair byteWritten := by
  have word : bytesOf? C RankPotential.byteCtx (.name "x") = some 32 := by
    rw [bytesOf?_name]; simp [localBytes?, RankPotential.byteCtx, lookupBy, LocalTy.shape]
  have element : bytesPure C RankPotential.byteCtx (.index (.name "x") (.name "y")) =
      pure (RankPotential.byteAt (.name "y")) := by
    rw [bytesPure_index]
    simp only [(bytesPure_other C _).2.1, word, RawExpr.hasIncDec, RawExpr.any, pure_bind]; rfl
  refine ⟨bytePair, bytePair, byteWritten, ?_, ?_, ?_, ?_⟩
  · have e : (RawExpr.tuple [.index (.name "x") (.name "y"), .num 1]).orderNamed sc.funs =
      pure (.tuple [.index (.name "x") (.name "y"), .num 1]) := rfl
    simp only [bytePair, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, Option.mapM, e,
      (orderNamed_leaves _).2.1]; rfl
  · simp only [bytePair, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, Option.mapM, fnPure_index,
      fnPure_tuple, (fnPure_other C _).1, (fnPure_other C _).2.1]; rfl
  · simp only [bytePair, bytesStmt, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, Option.mapM, element,
      bytesPure_tuple, (bytesPure_other C _).1, (bytesPure_other C _).2.1]; rfl
  · simp only [byteWritten, RankPotential.byteAt, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil,
      Option.mapM, (narrowPure_other C _ _).2.1,
      (narrowPure_other C _ _).2.2.2.2.1, pure_bind]; rfl

/-- **The rank does not fall from `(b, y) = (x[y], 1);` to the capture `bytes1 z = x[y];`**, for a
`bytes32` `x`: the passes make `x[y]` a cast of an internal call, both in `Written`, and the capture
costs more than the statement. The targets are names, so `Room` fails here through the passes alone. -/
theorem byte_stays (C : Contract) (sc : ElabScope) (z : String) :
    let i := Call.stmt (.decl (.named "bytes1") z (some (RankPotential.byteAt (.name "y"))))
    Reached C R sc RankPotential.byteCtx bytePair i ∧
      ¬ WellFoundedRelation.rel (rank C (leadingE K) (paymentE K) i sc)
        (rank C (leadingE K) (paymentE K) (.stmt bytePair) sc) := by
  intro i
  refine ⟨.request (byte_prepared C sc) (.assign _ _) (.component (.value _ z (.head _) rfl)),
    stuck (fun q u p => Nat.le_zero.mp (leaf_le rfl rfl rfl ?_)) (refined_misses rfl rfl ?_)⟩
  · simp [bytePair, RawStmt.exprs, exprPotential, exprPotentials, (scheme_light _ _ p).atom]
    cases p <;> exact ⟨rfl, rfl⟩
  · have low : stmtCost C sc bytePair = 5 := by
      show 1 + max _ 0 = 5
      simp [RankPotential.own, RankPotential.charges, RankPotential.charge, bytePair, RankPotential.direct,
        ElabV3.statementCallExprs, RawStmt.exprs, hoistCost, weight, weights]
    have high := RankPotential.charge_lt_stmtCost (C := C) (sc := sc)
      (s := .decl (.named "bytes1") z (some (RankPotential.byteAt (.name "y")))) (.head _)
    have : 8 + weights C _ ≤ hoistCost C (RankPotential.byteAt (.name "y")) :=
      RankPotential.weights_lt_hoistCost _ _
    change hoistCost C (RankPotential.byteAt (.name "y")) < _ at high
    omega

-- `elabTupleWith` hands the block with that write to the knot, at `deepCtx`.
#guard
  let C : Contract := { vars := [], funs := [] }
  let stop {α : Type} (m : String) : ElabM α := throw m
  let pr : PanicProducerRec C := ⟨fun _ _ _ _ _ _ _ _ => stop "", fun
    | [.decl _ _ (some (.num 1)), .decl _ _ (some (.num 2)),
        .assign (.index (.index (.name "a") (.num 0)) (.num 1)) (.name _), .assign (.name "b") (.name _)] =>
      stop "write"
    | _ => stop "", fun _ _ => stop "", fun _ _ _ _ _ _ _ _ => stop ""⟩
  match elabTupleWith C default pr [some deep, some (.name "b")] (.tuple [.num 1, .num 2]) false
      { funs := [] } (deepCtx, 0) {} with
  | .error e => e == "write" | .ok _ => false

-- The same arm hands over the block with that capture, at `byteCtx`.
#guard
  let C : Contract := { vars := [], funs := [] }
  let stop {α : Type} (m : String) : ElabM α := throw m
  let pr : PanicProducerRec C := ⟨fun _ _ _ _ _ _ _ _ => stop "", fun
    | .decl (.named "bytes1") _ (some (.call "uint8" [.call "#bytesIndex" _])) :: _ => stop "capture"
    | _ => stop "", fun _ _ => stop "", fun _ _ _ _ _ _ _ _ => stop ""⟩
  match elabTupleWith C default pr [some (.name "b"), some (.name "y")]
      (.tuple [RankPotential.byteAt (.name "y"), .num 1]) false { funs := [] } (RankPotential.byteCtx, 0) {} with
  | .error e => e == "capture" | .ok _ => false
end Entry
end Requests

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementTuples.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms selected
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementTuples.entry_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementTuples.entry_falls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_falls
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementTuples.rank_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rank_selected
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementTuples.deep_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deep_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementTuples.entry_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_selected
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementTuples.byte_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms byte_stays

end Solidity.ElabKnotLaws.RankClosed.EntryStatementTuples
