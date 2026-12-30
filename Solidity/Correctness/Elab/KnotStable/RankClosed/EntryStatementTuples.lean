import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.ReceiverPushDecreases
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLiteralTuples
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleDispatch
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleEntry
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleFallback
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleTail

/-!
# Tuple statements at the first two components of the entry rank

The comparisons of `tupleDecl` and `tupleAssign`, with a right side that does not decode, at the leading
count and the payment, with head charges equal to the call charges, as in `RaisedEntry.entry` of
`et3r-rank-closed-raised-entry`.

* `Reached` lists the requests, and drops some guards. `selected`: comparisons with these give the
  selected decrease, at any rank.
* `reached_le`: no request costs more than the statement, at any scope-dependent scheme with the
  conditions `Weighs` and `Covers`, the second only for dispatches with a candidate.
* `entry_le`: the instance, for any set `K` of raised names off `Written`, with the leading charge
  `DecodeDeclaredSlice.leadV2`. A raised name pays for every candidate; at any other name the candidates
  are asked to be free. That hoisting raises neither charge is a premise (`Outputs`).

**Left open**: the last component `refined C`, so the strict drop where both components tie. This does
not prove `Solidity.Goals.elabKernelTotal`.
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
open LoopPayment (hoistWeights)
open OutputCodings (count)
open SlicePayment (sliced)
open TryPushCodings (Written)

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
    simp only [internalDispatchCandidates, pure_bind]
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
  have after {s'} : StatementTupleEntry.AfterAbi C sc st.1 s s' → Prepared C sc st.1 s s' :=
    fun ⟨_, _, _, ⟨_, one, two⟩, _, three, four⟩ => ⟨_, _, _, one, two, three, four⟩
  have abi : WithinV2 C R p → StatementTupleEntry.AbiCertificate C p s sc st memo := by
    intro _ targets rhs d tys ⟨_, one, two⟩ hit free
    obtain ⟨_, _, _, form₁, eq₁⟩ := rhs_mapped tuple one
    obtain ⟨_, _, _, form₂, eq₂⟩ := rhs_mapped form₁ two
    refine absurd ?_ (decode free _ _ eq₁ eq₂ d tys)
    unfold StatementTupleEntry.abiSelector at hit
    split at hit <;> cases hit <;> rename_i h <;> rw [h] at form₂ <;> cases form₂ <;> rfl
  cases tuple with
  | assign ts r =>
    rcases Classical.em (∃ es, r = .tuple es) with ⟨es, rfl⟩ | literal
    · exact StatementLiteralTuples.tupleAssign ts es sc st memo out fun _ _ prep _ _ c =>
        low _ (.request prep (.assign _ _) (.component c))
    · exact StatementTupleEntry.tupleAssign ts r sc st memo (fun es h => literal ⟨es, h⟩) slice out abi
        fun _ _ _ h => tail (after h) (.assign _ _) _ _
  | decl vs r =>
    have declare : ∀ t ∈ vs.filterMap (fun v => v.map fun (T, x) => RawStmt.decl T x none),
        WellFoundedRelation.rel (p (.stmt t) sc) (p (.stmt (.tupleDecl vs r)) sc) := fun t mem => by
      obtain ⟨v, m, eq⟩ := List.mem_filterMap.mp mem
      obtain ⟨⟨T, x⟩, rfl, rfl⟩ := Option.map_eq_some_iff.mp eq
      exact low _ (.declare rfl m)
    rcases Classical.em (∃ es, r = .tuple es) with ⟨es, rfl⟩ | literal
    · exact StatementLiteralTuples.tupleDecl vs es sc st memo out (fun _ _ _ => declare)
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
private theorem leaf_le {s : RawStmt} (loops : ElabLoopMeasure.stmtCount s = 0) (none : roots s = [])
    (blocks : s.blocks = []) (all : ∀ e ∈ s.exprs, exprPotential (S sc).w e ≤ n) :
    value S (.stmt s) sc ≤ n :=
  Fits.value ⟨loops, weight_le.mpr ⟨all, none ▸ Nat.zero_le _, blocks ▸ nofun⟩⟩

private theorem runs_rest {h ty : String} {rest : List RawExpr} (runs : Runs C sc f args h ty rest) :
    ∀ a ∈ rest, a ∈ args := fun a m => by cases runs <;> first | exact m | exact .tail _ m

/-- What a run of the captures gives: each reads an argument or a name, and so does the tag. -/
private theorem captures_out {h ty : String} {rest as pre ps tag}
    (run : ElabAgree.Out sc (dispatchCaptures C (.name h) ty ps rest) (pre, tag, as)) :
    (∀ s ∈ pre, Capture (Operand rest) s) ∧ Operand rest tag ∧ DispatchNames as :=
  have shape := dispatchCaptures_shape C sc _ ty ps rest _ run
  have both := shape_captures shape (Operand rest) (.inr ⟨h, rfl⟩) (fun _ => .inl) fun z => .inr ⟨z, rfl⟩
  ⟨both.1, both.2, shape.bounds.1⟩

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
    (fail_le L (W.literal ▸ Nat.zero_le _) (by unfold StatementTupleDispatch.failure; split <;> simp))
  · rcases htag with m | ⟨z, rfl⟩
    · exact Nat.le_trans (argument_le _ m) arguments
    · exact Nat.le_trans (Nat.le_of_eq L.atom) (Nat.zero_le _)
  · rcases List.mem_append.mp he with m | m
    · obtain ⟨_, m, rfl⟩ := List.mem_filterMap.mp m; exact targets e m
    · cases List.mem_singleton.mp m; simpa only [exprPotential, free] using calls c hc

/-- What the passes leave costs no more than the statement: the right side and the targets. -/
private theorem prepared_own {s s' : RawStmt} (prep : Prepared C sc Γ s s') (form : Assigns s' direct ts r) :
    exprPotential (S sc).w r ≤ value S (.stmt s) sc ∧
      ∀ t, some t ∈ ts → exprPotential (S sc).w t ≤ value S (.stmt s) sc := by
  have own (e) (he : e ∈ s'.exprs) := Nat.le_trans ((peak_le.mp (W.passes prep)).1 e he)
    (Nat.le_trans (Nat.le_add_right _ _) (statement_le_iff.mp (Nat.le_refl _)).1)
  refine ⟨own r (by cases form <;> simp [RawStmt.exprs]), fun t m => ?_⟩
  cases form with
  | assign => exact own t (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, rfl⟩))
  | decl =>
    obtain ⟨v, _, eq⟩ := List.mem_map.mp m
    cases v <;> cases eq; exact Nat.le_trans (Nat.le_of_eq W.light.atom) (Nat.zero_le _)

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
end Compare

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
  induction q with
  | call | named => cases p <;> rfl
  | operand _ _ ih => exact ih
  | @generated _ s g =>
    have none : s.flatMapDeep roots = [] := by
      cases g with
      | power T r i _ _ m | shortCircuit x _ _ m | ternary T x _ m =>
        simp only [HoistCallTailDecreases.powerBlock, List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots]
      | assign | opAssign => rw [RawStmt.flatMapDeep_eq]; rfl
    cases p <;> simp only [value, Scheme.weight, none, LoopCodings.most, scheme]

theorem weighs_leading (written : Unwritten K sc) (O : Outputs K R sc) : Weighs C R (leadingE K) sc :=
  have cond := TryPushCodings.count_conditions (c := charge (K sc) 1 (DecodeDeclaredSlice.leadV2 sc))
    fun f h => (if_neg (written f h)).trans (lead_free h)
  { light := scheme_light ..
    enter := fun f => Nat.le_of_eq (by simp only [scheme_call])
    literal := (if_neg (written _ (.fixed (by decide)))).trans (lead_free (.fixed (by decide)))
    passes := PassCodings.prepared_peak cond
    asks := fun q => Nat.le_trans (Nat.le_of_eq ((asks_free q).trans (value_count
      (fun sc => charge (K sc) 1 (DecodeDeclaredSlice.leadV2 sc)) _ sc))) (TryPushCodings.requests_le cond O.leading q)
    keeps := O.leading }

theorem weighs_payment (written : Unwritten K sc) (O : Outputs K R sc) : Weighs C R (paymentE K) sc where
  light := scheme_light ..
  enter f := Nat.le_of_eq (by simp only [scheme_call])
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
end Entry
end Requests

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementTuples.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms selected
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementTuples.entry_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_le

end Solidity.ElabKnotLaws.RankClosed.EntryStatementTuples
