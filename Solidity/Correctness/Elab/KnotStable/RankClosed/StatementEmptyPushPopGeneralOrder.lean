import Solidity.Correctness.Elab.KnotStable.RankClosed.AnyHoistV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailCodings
import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreasesV2.Preparation

/-! # Empty push and pop in a general well-founded order

`pushEmpty` and `pop` supply the corresponding statement families from `WithinV2`
and the comparisons in `Bounds`. Preparation follows the receiver's shape after
preprocessing. A call receiver prepares its own arguments. An ordinary receiver
is hoisted before the statement arguments, even when `pop` later refuses them.
The final getter runs only with an empty statement argument list. -/
namespace Solidity.ElabKnotLaws.RankClosed.StatementEmptyPushPopGeneralOrder

open Semantics ElabV2 ElabAgree StmtDecreases
open ElabControlProof (Obs)
open ReceiverPushDecreases (getterCall obs_run)
open HoistCallTailDecreases (Requests)
open AnyHoistV2 (WithinV2 low_hoistsV2)
open StatementCasesV2 (Always)

variable {C : Contract} [FreshNames] {R : RawExpr → RawExpr → Prop}
  {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}

private abbrev memberCall (e : RawExpr) (m : String) (args : List RawExpr) : RawStmt :=
  .call (.field e m) args

private abbrev BelowEntry (p : Call → ElabScope → α) (s : RawStmt) (sc : ElabScope) (i : Call) : Prop :=
  WellFoundedRelation.rel (p i sc) (p (.stmt s) sc)

/-- Comparisons at the original statement reader, guarded by the prepared receiver shape.
The late-copy comparison uses the schedule and declaration guards of `arguments_coveredV2`.
Only an empty outer argument list reaches an `elabCallReceiver` getter. -/
structure Bounds (C : Contract) (R : RawExpr → RawExpr → Prop) (p : Call → ElabScope → α)
    (s : RawStmt) (m : String) : Prop where
  callArgument : ∀ sc Γ f args outer, Prepared C sc Γ s (memberCall (.call f args) m outer) →
    ∀ a ∈ args, ∀ i, Requests C R a i → BelowEntry p s sc i
  lateCopy : ∀ sc Γ f args outer, Prepared C sc Γ s (memberCall (.call f args) m outer) →
    C.evalOrder.binaryLeftToRight = true → (f = "constructor" ∨ sc.funs.any (·.1 == f) = true) →
    ∀ T y x, BelowEntry p s sc (.stmt (.declMemory T y (some (.name x))))
  callGetter : ∀ sc Γ f args args', Prepared C sc Γ s (memberCall (.call f args) m []) →
    TailCodings.Aligned R args args' → BelowEntry p s sc (getterCall f args')
  ordinary : ∀ sc Γ r outer, Prepared C sc Γ s (memberCall r m outer) →
    (∀ f args, r ≠ .call f args) → ∀ i,
    (Requests C R r i ∨ ∃ a ∈ outer, Requests C R a i) → BelowEntry p s sc i
  ordinaryGetter : ∀ sc Γ r f args, Prepared C sc Γ s (memberCall r m []) →
    (∀ g xs, r ≠ .call g xs) → R r (.call f args) → BelowEntry p s sc (getterCall f args)

private abbrev Shape (m : String) (args : List RawExpr) : Prop :=
  (m = "push" ∧ args = []) ∨ m = "pop"

section Certificate
variable {k : DecodeKnot C} {B : DecodeSite → Prop}

private theorem receiver_below (f : String) (args : List RawExpr)
    (op : (Γ : NCtx) → (E : Ty) → ElabM (ReceiverOp C Γ.ctx E)) (sc st memo)
    (getter : B ⟨getterCall f args, sc, st, memo⟩) :
    Below C k B (fun K => (callBodyRec C K).elabCallReceiver f args op) sc st memo := by
  change Below C k B (fun K => elabCallReceiverWith C
    (panicProducerWithCallbacks C (fun s => K (.stmt s))
      (fun f args res w targets ctor resNew selfFrame => K (.callRet f args res w targets ctor resNew selfFrame)))
    f args op) sc st memo
  unfold elabCallReceiverWith
  exact .bind (.call (getterCall f args) sc st memo getter) fun _ _ _ _ => .const _ _ _ _

private theorem final_below (r : RawExpr) (m : String) (args : List RawExpr) (sc st memo)
    (form : Shape m args)
    (getter : ∀ f xs, r = .call f xs → args = [] → B ⟨getterCall f xs, sc, st, memo⟩) :
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (memberCall r m args)) sc st memo := by
  refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
  rcases form with ⟨rfl, rfl⟩ | rfl
  · cases r <;> first | exact receiver_below _ _ _ _ _ _ (getter _ _ rfl rfl) | exact .const _ _ _ _
  · cases args with
    | nil =>
      cases r <;> first | exact receiver_below _ _ _ _ _ _ (getter _ _ rfl rfl) | exact .const _ _ _ _
    | cons a args => cases r <;> exact .const _ _ _ _

private theorem call_hoist (m : String) (f : String) (args outer : List RawExpr)
    (member : m = "push" ∨ m = "pop") (K : DecodeKnot C) :
    (callBodyRec C K).hoistStmt (memberCall (.call f args) m outer) =
      hoistCallArgsWith C (callBodyRec C K).hoist (fun s => K (.stmt s)) f args >>= fun v =>
        pure (v.1, memberCall (.call f v.2) m outer) := by
  rw [StmtConditional.statementPrepare_eq]
  rcases member with rfl | rfl <;> rfl

private theorem ordinary_hoist (m : String) (r : RawExpr) (outer : List RawExpr)
    (ordinary : ∀ f args, r ≠ .call f args) (K : DecodeKnot C) :
    (callBodyRec C K).hoistStmt (memberCall r m outer) =
      (callBodyRec C K).hoist r >>= fun v => captureBefore C v.2 outer >>= fun w =>
        hoistArgsWith C (callBodyRec C K).hoist outer >>= fun u =>
          pure (v.1 ++ w.1 ++ u.1, memberCall w.2 m u.2) := by
  rw [StmtConditional.statementPrepare_eq]
  cases r <;> first | exact (ordinary _ _ rfl).elim | rfl

private theorem hoistArgs_empty (H : RawExpr → ElabM (SProg C × RawExpr)) (args : List RawExpr) :
    Obs (hoistArgsWith C H args) (fun v => v.2 = [] ↔ args = []) := by
  cases args with
  | nil => exact ElabControlProof.obs_pure (by rfl)
  | cons a args =>
    unfold hoistArgsWith
    refine ElabControlProof.obs_any fun _ => ?_
    dsimp only
    repeat' first
      | exact ElabControlProof.obs_any fun _ => ElabControlProof.obs_any fun _ =>
          ElabControlProof.obs_pure (by simp)
      | split

private theorem bytes_empty {funs : List (Name × FunDecl)} {Γ : ECtx} {e w : RawExpr} {s₁ s₂ : RawStmt}
    {args : List RawExpr}
    (first : (memberCall e "push" []).mapExprsM (RawExpr.orderNamed funs) = .ok s₁)
    (second : s₁.mapExprsM (fnPure C Γ) = .ok s₂)
    (bytes : bytesStmt C Γ s₂ = .ok (.call w args)) : args = [] := by
  obtain ⟨_, _, first⟩ := bind_ok first
  obtain ⟨_, held, first⟩ := bind_ok first
  cases held; cases first
  obtain ⟨_, _, second⟩ := bind_ok second
  obtain ⟨_, held, second⟩ := bind_ok second
  cases held; cases second
  unfold bytesStmt at bytes
  obtain ⟨_, bytePass, bytes⟩ := bind_ok bytes
  obtain ⟨_, _, bytePass⟩ := bind_ok bytePass
  obtain ⟨_, held, bytePass⟩ := bind_ok bytePass
  cases held; cases bytePass
  simp only [List.reverse_nil] at bytes
  cases bytes; rfl

private abbrev Finish (k : DecodeKnot C) (B : DecodeSite → Prop) (m : String) (sc : ElabScope)
    (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) : Prop :=
  ∀ (P : SProg C) r args st memo,
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (memberCall r m args)) sc st memo →
    Below C k B (fun K => G K (P, memberCall r m args)) sc st memo

private theorem prepared_below {r m outer sc st memo} (form : Shape m outer)
    (outputs : ∀ e, Obs ((callBodyRec C k).hoist e) (fun v => R e v.2))
    (callArgs : ∀ f args, r = .call f args → ∀ a ∈ args, ∀ st memo,
      HoistSlice.Covered C k (fun K => (callBodyRec C K).hoist a) sc st memo B)
    (late : ∀ f args, r = .call f args → C.evalOrder.binaryLeftToRight = true →
      (f = "constructor" ∨ sc.funs.any (·.1 == f) = true) → ∀ T y x st memo,
        B ⟨.stmt (.declMemory T y (some (.name x))), sc, st, memo⟩)
    (callGetter : ∀ f args args', r = .call f args → outer = [] → TailCodings.Aligned R args args' →
      ∀ st memo, B ⟨getterCall f args', sc, st, memo⟩)
    (ordinary : (∀ f args, r ≠ .call f args) → Hoists k B sc r ∧ ∀ a ∈ outer, Hoists k B sc a)
    (ordinaryGetter : (∀ f args, r ≠ .call f args) → outer = [] → ∀ f args, R r (.call f args) →
      ∀ st memo, B ⟨getterCall f args, sc, st, memo⟩)
    (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (finish : Finish k B m sc G) :
    Below C k B (fun K => (callBodyRec C K).hoistStmt (memberCall r m outer) >>= G K) sc st memo := by
  by_cases call : ∃ f args, r = .call f args
  · obtain ⟨f, args, rfl⟩ := call
    have member : m = "push" ∨ m = "pop" := form.elim (fun h => .inl h.1) Or.inr
    simp only [call_hoist m f args outer member, bind_assoc, pure_bind]
    have covered := HoistCallTailDecreases.arguments_coveredV2 (fun K => (callBodyRec C K).hoist)
      f args st memo (callArgs f args rfl) (late f args rfl)
    obtain ⟨sites, trace, all⟩ := covered
    refine .bind ⟨sites, .ofV1 trace, all⟩ fun v st' memo' run => ?_
    have aligned := TailCodings.aligned_of_outputs outputs (fun s => k (.stmt s)) f args
      sc st memo v st' memo' run
    refine finish _ _ _ _ _ (final_below _ _ _ _ _ _ form fun g xs same empty => ?_)
    cases same
    exact callGetter f args v.2 rfl empty aligned st' memo'
  · have notCall (f args) (h : r = .call f args) : False := call ⟨f, args, h⟩
    obtain ⟨recv, args⟩ := ordinary notCall
    simp only [ordinary_hoist m r outer notCall, bind_assoc, pure_bind]
    refine .bind (recv st memo) fun v st₁ memo₁ ranRecv => ?_
    refine .bind (.const _ _ _ _) fun w st₂ memo₂ ranCapture => ?_
    refine .bind (hoistArgs_below outer args st₂ memo₂) fun u st₃ memo₃ ranArgs => ?_
    have empty := hoistArgs_empty _ outer sc st₂ memo₂ u st₃ memo₃ ranArgs
    have form' : Shape m u.2 := form.elim (fun h => .inl ⟨h.1, empty.mpr h.2⟩) Or.inr
    refine finish _ _ _ _ _ (final_below _ _ _ _ _ _ form' fun f xs same nil => ?_)
    rcases ElabCallArgsGood.captureBefore_shape C v.2 outer _ _ _ _ _ _ ranCapture with kept | ⟨x, captured⟩
    · exact ordinaryGetter notCall (empty.mp nil) f xs ((kept.symm.trans same) ▸ outputs r _ _ _ _ _ _ ranRecv) _ _
    · cases captured.symm.trans same

end Certificate

section Entry
variable {k : DecodeKnot C} {B : DecodeSite → Prop}

local macro "array_bytes_shape" mode:ident args:ident first:ident second:ident bytes:ident : tactic =>
  if mode.getId == `push then
    `(tactic| (have empty := bytes_empty $first $second $bytes; subst $args))
  else `(tactic| skip)

-- The member/binary alternatives come from the same preprocessing certificates as transfer.
local macro "array_rest" pass₁:ident go:ident member:ident mode:ident : tactic => `(tactic|
  (repeat refine Below.known rfl ?_
   recorded_pass pass₂
   obtain ⟨_, one, outer⟩ := bind_ok pass₂
   obtain ⟨_, _, eq⟩ := bind_ok outer; cases eq
   have shape₂ := fnPure_member $member one
   repeat refine Below.known rfl ?_
   recorded_pass pass₃
   obtain ⟨_, args₃, eq, shape₃, _⟩ := bytes_member $member shape₂ pass₃; cases eq
   clear outer one shape₂
   array_bytes_shape $mode args₃ $pass₁ pass₂ pass₃
   rcases shape₃ with ⟨_, eq⟩ | ⟨_, _, _, eq⟩ <;> cases eq
   all_goals
     repeat refine Below.known rfl ?_
     first
     | refine Below.known (by split <;> rfl) ?_
     | refine Below.ite (fun _ => ?_) (fun _ => ?_)
   all_goals as_aux_lemma =>
     repeat refine Below.known rfl ?_
     check_stage
     repeat refine Below.known rfl ?_
     recorded_pass pass₄
     obtain ⟨_, narrow, outer⟩ := bind_ok pass₄
     obtain ⟨args₄, argsRun, eq⟩ := bind_ok outer; cases eq
     first
     | (have refusal := narrow_computed narrow
        refine computed_below _ _ refusal _ _ _ _ fun _ _ => ?_
        refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
        refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
        refine .bind (computed_final _ _ refusal _ _ _) fun _ _ _ _ => ?_
        target_finish)
     | (rw [narrowPure_field] at narrow
        obtain ⟨_, _, eq⟩ := bind_ok narrow; cases eq
        refine $go _ _ ⟨_, _, _, $pass₁, pass₂, pass₃, pass₄⟩ ?_ _ _ _ ?_
        · first | exact .inr rfl | exact .inl ⟨rfl, (Except.ok.inj argsRun).symm⟩
        · intro P r args st memo final
          repeat refine Below.known rfl ?_
          exact .bind final fun _ _ _ _ => .const _ _ _ _)))

omit [FreshNames] in
private theorem builtin_member_call (m : String) (builtin : ∀ n, ¬ builtinMember n m = true)
    (r : RawExpr) (as : List RawExpr) :
    elabStmtPWith.match_15 (fun _ => RawStmt) (.call (.field r m) as)
      (fun n g args => if builtinMember n g then .eval [.call (n ++ "." ++ g) args] else .call (.field r m) as)
      (fun f args =>
        if (byteBuiltin f || f == "erc7201" || f.startsWith "#slice") && (lookupBy f C.funs).isNone then
          .eval [.call f args] else .call (.field r m) as)
      (fun _ => .call (.field r m) as) = .call (.field r m) as := by
  cases r <;> first | exact if_neg (builtin _) | rfl

local macro "array_entry" mode:ident m:term:max go:ident : tactic => `(tactic|
  (have mem : $m = "push" ∨ $m = "pop" := by first | exact .inl rfl | exact .inr rfl
   have member : Member $m := .inr mem
   have builtin (n : String) : ¬ builtinMember n $m = true := by simp [builtinMember]
   refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
   unfold elabStmtPWith
   repeat refine Below.known rfl ?_
   refine Below.bind (Below.const _ _ _ _) fun s _ _ run => ?_
   obtain ⟨pass₁, same⟩ := lift_ok run; cases same; clear run
   obtain ⟨_, hf, outerRun⟩ := bind_ok pass₁
   obtain ⟨_, _, eq⟩ := bind_ok outerRun; cases eq
   obtain ⟨_, shape⟩ := orderNamed_field hf; cases shape
   clear hf outerRun
   repeat refine Below.known rfl ?_
   as_aux_lemma =>
     rw [builtin_member_call _ builtin]
     array_rest pass₁ $go member $mode))

private abbrev EntrySteps (k : DecodeKnot C) (B : DecodeSite → Prop) (s : RawStmt)
    (m : String) (sc : ElabScope) (Γ : ECtx) : Prop :=
  ∀ r args, Prepared C sc Γ s (memberCall r m args) → Shape m args →
    ∀ st memo G, Finish k B m sc G →
      Below C k B (fun K => (callBodyRec C K).hoistStmt (memberCall r m args) >>= G K) sc st memo

set_option smartUnfolding false in
private theorem push_entry_below (e : RawExpr) (sc st memo)
    (go : EntrySteps k B (memberCall e "push" []) "push" sc st.1) :
    Below C k B (fun K => knotF C K (.stmt (memberCall e "push" []))) sc st memo := by
  array_entry push "push" go

set_option smartUnfolding false in
private theorem pop_entry_below (e : RawExpr) (outer : List RawExpr) (sc st memo)
    (go : EntrySteps k B (memberCall e "pop" outer) "pop" sc st.1) :
    Below C k B (fun K => knotF C K (.stmt (memberCall e "pop" outer))) sc st memo := by
  array_entry pop "pop" go

private theorem entry_below (e : RawExpr) (m : String) (outer : List RawExpr) (sc st memo)
    (form : Shape m outer) (go : EntrySteps k B (memberCall e m outer) m sc st.1) :
    Below C k B (fun K => knotF C K (.stmt (memberCall e m outer))) sc st memo := by
  rcases form with ⟨rfl, rfl⟩ | rfl
  · exact push_entry_below e sc st memo go
  · exact pop_entry_below e outer sc st memo go

end Entry

variable [DecidableRel (WellFoundedRelation.rel (α := α))]

private theorem selected (out : WithinV2 C R p) (e : RawExpr) (m : String) (outer : List RawExpr)
    (form : Shape m outer) (bounds : Bounds C R p (memberCall e m outer) m) (sc st memo) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (memberCall e m outer) sc st memo := by
  let k := knotWith (ElabV3.weightedRank C p) C
  have outputs (e) : Obs ((callBodyRec C k).hoist e) (fun v => R e v.2) :=
    fun sc st memo v st' memo' run => out e sc v ⟨st, memo, st', memo', run⟩
  refine entry_below e m outer sc st memo form fun r args prep form' st' memo' G finish => ?_
  refine prepared_below form' outputs ?_ ?_ ?_ ?_ ?_ G finish
  · intro f xs same a ha st memo
    cases same
    exact (HoistCallTailDecreases.hoist_covered outputs a sc st memo).mono
      fun ⟨i, _, _, _⟩ ⟨scope, request⟩ => by
        cases scope
        exact ReceiverPushDecreasesV2.underV2_request request (bounds.callArgument _ _ _ _ _ prep a ha i request)
  · intro f xs same on known T y x st memo
    cases same
    exact Prod.Lex.right _ (bounds.lateCopy _ _ _ _ _ prep on known T y x)
  · intro f xs xs' same empty aligned st memo
    cases same; cases empty
    exact Prod.Lex.right _ (bounds.callGetter _ _ _ _ _ prep aligned)
  · intro notCall
    have low := bounds.ordinary _ _ _ _ prep notCall
    exact ⟨low_hoistsV2 out fun i r => low i (.inl r),
      fun a ha => low_hoistsV2 out fun i r => low i (.inr ⟨a, ha, r⟩)⟩
  · intro notCall empty f xs received st memo
    cases empty
    exact Prod.Lex.right _ (bounds.ordinaryGetter _ _ _ _ _ prep notCall received)

/-- The empty push statement family. -/
theorem pushEmpty (out : WithinV2 C R p)
    (bounds : ∀ e, Bounds C R p (.call (.field e "push") []) "push") :
    ∀ e, Always C p (.call (.field e "push") []) :=
  fun e => selected out e "push" [] (.inl ⟨rfl, rfl⟩) (bounds e)

/-- The pop statement family, including preparation before refusal of extra arguments. -/
theorem pop (out : WithinV2 C R p)
    (bounds : ∀ e args, Bounds C R p (.call (.field e "pop") args) "pop") :
    ∀ e args, Always C p (.call (.field e "pop") args) :=
  fun e args => selected out e "pop" args (.inr rfl) (bounds e args)

/-- The two results fill their corresponding fields, with the remaining families supplied separately. -/
example (rest : StatementCasesV2.StatementFamilies C p) (out : WithinV2 C R p)
    (push : ∀ e, Bounds C R p (.call (.field e "push") []) "push")
    (popBounds : ∀ e args, Bounds C R p (.call (.field e "pop") args) "pop") :
    StatementCasesV2.StatementFamilies C p :=
  { rest with pushEmpty := pushEmpty out push, pop := pop out popBounds }

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementEmptyPushPopGeneralOrder.pushEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pushEmpty
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementEmptyPushPopGeneralOrder.pop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pop

end Solidity.ElabKnotLaws.RankClosed.StatementEmptyPushPopGeneralOrder
