import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Assign

/-! `e.push();`, `e.push(a);` and `e.pop();`, on every receiver. A receiver that is a call
has its arguments hoisted, any other receiver is hoisted before the pushed value. Where a
call `g(bs)` is left, the final arm requests its result and only then hoists the pushed
value. The hoists are assumed `Within` a chosen relation, as in `Assign`.
`ReceiverPushDecreases` treats `f(as).push(a)` under inequalities of its own. -/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2 StmtTraceExistence ElabControlProof
open HoistCallTailDecreases (Requests)

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- The receiver first, then the arguments. -/
theorem member_shape (e : RawExpr) (m : String) (as : List RawExpr) (own : m = "push" ∨ m = "pop")
    (plain : isCall e = false) (K : DecodeKnot C) :
    (callBodyRec C K).hoistStmt (.call (.field e m) as) = (callBodyRec C K).hoist e >>= fun v =>
      captureBefore C v.2 as >>= fun c => hoistArgsWith C (callBodyRec C K).hoist as >>= fun w =>
        pure (v.1 ++ c.1 ++ w.1, .call (.field c.2 m) w.2) := by
  rw [StmtConditional.statementPrepare_eq]
  rcases own with rfl | rfl <;> cases e <;> first | rfl | cases plain

/-- A call as receiver has its arguments hoisted, and nothing else is. -/
theorem getter_shape (g : String) (bs : List RawExpr) (m : String) (as : List RawExpr) (own : m = "push" ∨ m = "pop")
    (K : DecodeKnot C) : (callBodyRec C K).hoistStmt (.call (.field (.call g bs) m) as) =
      (callBodyRec C K).hoistCallArgs g bs >>= fun v => pure (v.1, .call (.field (.call g v.2) m) as) := by
  rw [StmtConditional.statementPrepare_eq]
  rcases own with rfl | rfl <;> rfl

/-- A receiver read for `push()` or `pop()` requests the call's result only. -/
theorem receiver_below (g : String) (bs : List RawExpr) (op) (sc st memo)
    (called : ∀ st memo, B ⟨.callRet g bs none 256 false false false false, sc, st, memo⟩) :
    Below C k B (fun K => (callBodyRec C K).elabCallReceiver g bs op) sc st memo := by
  change Below C k B (fun K => elabCallReceiverWith C (panicProducerWithCallbacks C (fun s => K (.stmt s))
    fun f args res w t c n s => K (.callRet f args res w t c n s)) g bs op) sc st memo
  unfold elabCallReceiverWith
  exact .bind (.call _ _ _ _ (called _ _)) fun _ _ _ _ => .const _ _ _ _

-- The indexed receiver matcher has no generated splitter; reduce its definition.
set_option smartUnfolding false in
/-- `g(bs).push(a)`: the call's result, then the pushed value's hoist behind a storage array. -/
theorem pushReceiver_below (g : String) (bs : List RawExpr) (a : RawExpr) (sc st memo)
    (called : ∀ st memo, B ⟨.callRet g bs none 256 false false false false, sc, st, memo⟩) (pushed : Hoists k B sc a) :
    Below C k B (fun K => (callBodyRec C K).elabCallReceiverPush g bs a) sc st memo := by
  change Below C k B (fun K => elabCallReceiverPushWith C (panicProducerWithCallbacks C (fun s => K (.stmt s))
    fun f args res w t c n s => K (.callRet f args res w t c n s)) (callBodyRec C K).hoist g bs a) sc st memo
  unfold elabCallReceiverPushWith
  refine .known rfl (.bind (.call _ _ _ _ (called _ _)) fun out _ _ run => ?_)
  clear run
  rcases out with ⟨_ | ⟨⟨Γ, Δ, s⟩, _ | _⟩, metadata, locals⟩ <;> try exact .const _ _ _ _
  cases s <;> try exact .const _ _ _ _
  rename_i ret
  cases ret <;> dsimp only [elabCallReceiverWith.match_1] <;> try exact .const _ _ _ _
  case rets bs =>
    cases bs <;> try exact .const _ _ _ _
    rcases Γ with _ | ⟨⟨name, T⟩, tail⟩; · exact .const _ _ _ _
    cases T <;> try exact .const _ _ _ _
    cases ‹RefTy› <;> exact .const _ _ _ _
  case storage R r body =>
    cases R <;> try exact .const _ _ _ _
    exact .bind (pushed _ _) fun _ _ _ _ => .const _ _ _ _

/-- The final arm: the result of a call left as receiver, and then the pushed value's hoist. -/
theorem member_final (e : RawExpr) (m : String) (as : List RawExpr) (own : m = "push" ∨ m = "pop") (sc st memo)
    (called : ∀ g bs, e = .call g bs → ∀ st memo, B ⟨.callRet g bs none 256 false false false false, sc, st, memo⟩)
    (pushed : ∀ g bs, e = .call g bs → ∀ a ∈ as, Hoists k B sc a) :
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (.call (.field e m) as)) sc st memo := by
  refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
  cases e
  case call g bs =>
    have called := called g bs rfl
    have pushed := pushed g bs rfl
    rcases own with rfl | rfl <;> rcases as with _ | ⟨a, _ | _⟩ <;> first
      | exact .const _ _ _ _
      | exact receiver_below g bs _ _ _ _ called
      | exact pushReceiver_below g bs a sc _ _ called (pushed a (by simp))
  all_goals rcases own with rfl | rfl <;> rcases as with _ | ⟨_, _ | _⟩ <;> exact .const _ _ _ _

/-- The stages up to the pushed value's own check. -/
local macro "member_checks" : tactic => `(tactic|
  repeat' first
    | refine Below.known rfl ?_
    | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done)))

/-- The width checks, the last pass, the hoists and the final arm. -/
local macro "member_finish " pass₁:ident pass₂:ident pass₃:ident own:ident : tactic => `(tactic|
  (refine .bind (.const _ _ _ _) fun _ _ _ run => ?_
   cases keeps_loop _ (fun _ _ => by
     dsimp only
     split
     · exact keeps_bind (keeps_throw _) fun _ => keeps_pure _
     · exact keeps_bind (keeps_pure _) fun _ => keeps_pure _) _ _ _ _ _ _ _ _ run
   clear run
   repeat refine Below.known rfl ?_
   recorded_pass pass₄
   obtain ⟨_, narrow, outer⟩ := bind_ok pass₄
   obtain ⟨_, _, eq⟩ := bind_ok outer; cases eq
   first
   | (have refusal := narrow_computed narrow
      refine computed_below _ _ refusal _ _ _ _ fun _ _ => ?_
      refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
      refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
      exact .bind (computed_final _ _ refusal _ _ _) fun _ _ _ _ => .const _ _ _ _)
   | (rw [narrowPure_field] at narrow
      obtain ⟨_, _, eq⟩ := bind_ok narrow; cases eq
      refine $own _ _ ⟨_, _, _, $pass₁, $pass₂, $pass₃, pass₄⟩ _ _ _ fun _ _ _ _ _ final => ?_
      refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
      refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
      exact .bind (final _ _) fun _ _ _ _ => .const _ _ _ _)))

/-- The stages after the first pass. -/
local macro "member_tail " member:ident pass₁:ident own:ident : tactic => `(tactic|
  (repeat refine Below.known rfl ?_
   recorded_pass pass₂
   obtain ⟨_, one, outer⟩ := bind_ok pass₂
   obtain ⟨_, _, eq⟩ := bind_ok outer; cases eq
   have shape₂ := fnPure_member $member one
   repeat refine Below.known rfl ?_
   recorded_pass pass₃
   obtain ⟨_, as₃, eq, shape₃, _⟩ := bytes_member $member shape₂ pass₃; cases eq
   clear outer one shape₂
   rcases shape₃ with ⟨_, eq⟩ | ⟨_, _, _, eq⟩ <;> cases eq
   all_goals
     refine .bind (.const _ _ _ _) fun _ _ _ here => ?_
     cases here
     refine (fun tail => .ite (fun _ => tail) fun _ => .known rfl tail) ?_
     member_checks
     all_goals first
       | member_finish $pass₁ pass₂ pass₃ $own
       | (rcases as₃ with _ | ⟨_, _ | _⟩ <;> member_checks <;> member_finish $pass₁ pass₂ pass₃ $own)))

/-- **`e.push();`, `e.push(a);` and `e.pop();`**, after the pure preprocessing from
what hoisting the statement and its final arm request (`own`); a packed external member of
that name is refused with nothing hoisted. -/
theorem member_below (e : RawExpr) (m : String) (as : List RawExpr) (hm : m = "push" ∨ m = "pop") (sc st memo)
    (own : ∀ e' as', Prepared C sc st.1 (.call (.field e m) as) (.call (.field e' m) as') →
      ∀ (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) st memo,
        (∀ P e₂ as₂ st memo, (∀ st memo, Below C k B (fun K => (callBodyRec C K).elabStmt1 (.call (.field e₂ m) as₂)) sc st memo) →
          Below C k B (fun K => G K (P, .call (.field e₂ m) as₂)) sc st memo) →
        Below C k B (fun K => (callBodyRec C K).hoistStmt (.call (.field e' m) as') >>= G K) sc st memo) :
    Below C k B (fun K => knotF C K (.stmt (.call (.field e m) as))) sc st memo := by
  have member : Member m := .inr hm
  refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
  unfold elabStmtPWith
  repeat refine Below.known rfl ?_
  refine Below.bind (Below.const _ _ _ _) fun s _ _ run => ?_
  obtain ⟨pass₁, same⟩ := lift_ok run; cases same; clear run
  obtain ⟨f, hf, outer⟩ := bind_ok pass₁
  obtain ⟨as₁, _, eq⟩ := bind_ok outer; cases eq
  obtain ⟨e', rfl⟩ := orderNamed_field hf
  clear hf outer
  repeat refine Below.known rfl ?_
  split <;> rename_i eq
  · cases eq; rw [if_neg (by rcases hm with rfl | rfl <;> simp [builtinMember])]
    rcases hm with rfl | rfl <;> member_tail member pass₁ own
  · cases eq
  · clear eq
    rcases hm with rfl | rfl <;> member_tail member pass₁ own

/-- Hoisting a list leaves captures and what the hoists return. -/
theorem hoistArgs_prepared {R : RawExpr → RawExpr → Prop} {H : RawExpr → ElabM (SProg C × RawExpr)}
    (outputs : ∀ e, Obs (H e) fun v => R e v.2) (as : List RawExpr) :
    Obs (hoistArgsWith C H as) fun v => HoistCallTailDecreases.Prepared R as v.2 := by
  cases as with
  | nil => exact obs_pure nofun
  | cons a as =>
    exact ElabCallArgsGood.ordinary_good C (fun b => b ∈ a :: as ∨ ∃ s ∈ a :: as, HoistCallTailDecreases.Output R s b)
      (fun x => .inr ⟨a, List.mem_cons_self, .inl ⟨x, rfl⟩⟩) H _ fun s hs sc st m out st' m' run =>
        .inr ⟨s, hs, .inr (outputs s sc st m out st' m' run)⟩

/-- What is left of the receiver `e`: a call at prepared arguments, or what its hoist returns. -/
theorem captured_left {R : RawExpr → RawExpr → Prop} {e v : RawExpr} (later : List RawExpr) (left : Left R e v) :
    Obs (captureBefore C v later) fun c => ∀ g bs, c.2 = .call g bs → Left R e (.call g bs) := by
  intro _ _ _ _ _ _ run g bs call
  rcases ElabCallArgsGood.captureBefore_shape C v later _ _ _ _ _ _ run with same | ⟨_, same⟩
  · exact call ▸ same ▸ left
  · cases same.symm.trans call

/-- **`e.push();`, `e.push(a);` and `e.pop();`**, on every receiver: what the receiver and the
arguments request; where a call is left as receiver (`Left`), its result, and what hoisting a
pushed value requests, hoisted once before or not. -/
theorem anyMember {R : RawExpr → RawExpr → Prop} {p : Call → ElabScope → Nat} (out : Within C R p) (e : RawExpr)
    (m : String) (as : List RawExpr) (hm : m = "push" ∨ m = "pop") (sc st memo)
    (low : ∀ Γ e' as', Prepared C sc Γ (.call (.field e m) as) (.call (.field e' m) as') →
      ∀ i, (Reaches C R e' i ∨ ∃ a ∈ as', Requests C R a i) → p i sc < p (.stmt (.call (.field e m) as)) sc)
    (called : ∀ Γ e' as', Prepared C sc Γ (.call (.field e m) as) (.call (.field e' m) as') →
      ∀ g bs, Left R e' (.call g bs) →
        p (.callRet g bs none 256 false false false false) sc < p (.stmt (.call (.field e m) as)) sc ∧
        ∀ a ∈ as', ∀ b, R a b → ∀ i, Requests C R b i → p i sc < p (.stmt (.call (.field e m) as)) sc) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.call (.field e m) as) sc st memo := by
  refine member_below e m as hm sc st memo fun e' as' prep G st memo tail => ?_
  have low := low _ e' as' prep
  have called := called _ e' as' prep
  have values (a) (ha : a ∈ as') := low_hoists out fun i request => low i (.inr ⟨a, ha, request⟩)
  have final (e₂ as₂) (left : ∀ g bs, e₂ = .call g bs → Left R e' (.call g bs))
      (args : HoistCallTailDecreases.Prepared R as' as₂) (st memo) := member_final (k := knotWith (ElabV3.weightedRank C p) C)
    (B := Under C p (.call (.field e m) as) sc) e₂ m as₂ hm sc st memo
    (fun g bs eq _ _ => Prod.Lex.right _ (called g bs (left g bs eq)).1) fun g bs eq b hb => by
      rcases args b hb with same | ⟨a, ha, ⟨x, rfl⟩ | returned⟩
      · exact values b same
      · exact low_hoists out fun i request => by
          cases request with
          | operand m => simp [HoistCallTailDecreases.operands] at m
          | generated g => cases g
      · exact low_hoists out ((called g bs (left g bs eq)).2 a ha b returned)
  cases call : isCall e' with
  | true =>
    cases e' <;> cases call
    rename_i g bs
    simp only [getter_shape g bs m as' hm, bind_assoc, pure_bind]
    refine .bind (args_low out g bs (fun i request => low i (.inl (.inr ⟨g, bs, rfl, request⟩))) _ _) fun v _ _ run =>
      tail _ _ _ _ _ (final _ _ (fun _ _ eq => eq ▸ args_left out g bs _ _ _ _ _ _ run) fun _ h => .inl h)
  | false =>
    simp only [member_shape e' m as' hm call, bind_assoc, pure_bind]
    refine .bind (low_hoists out (fun i request => low i (.inl (.inl request))) _ _) fun v _ _ first => ?_
    have left := hoist_left out e' _ _ _ _ _ _ first
    refine .bind (.const _ _ _ _) fun c _ _ held => ?_
    have kept := captured_left as' left _ _ _ _ _ _ held
    refine .bind (hoistArgs_below as' values _ _) fun w _ _ args => tail _ _ _ _ _ (final _ _ kept ?_)
    exact hoistArgs_prepared (outputs_of out) as' _ _ _ _ _ _ args

end Solidity.ElabAgree.StmtDecreases
