import Solidity.Correctness.Elab.KnotStable.StmtDecreases
import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreases.Preparation
import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Bounds

/-!
# Decreases of the receiver-return push `f(args).push(a);`

`receiverPush` proves `StmtSelectedDecreasesAt` for this entry at every argument, reader,
state and memo, for every potential with `ReceiverPushBounds`. Production hoists the getter's
arguments, calls the getter (`.callRet`) at the hoisted ones, then hoists the pushed argument
(`entry_below`, `final_below`); a receiver that the passes made no call is hoisted first, with
the argument (`value_steps`). `refused_sites` covers every refusal of the receiver.

Remaining hypotheses: the bounds, and `OutputsWithin R` on what hoisting returns, which
`et3r-hoist-outputs-within` is to supply. `receiverPush_quiet` needs no `OutputsWithin`, only
that the passes leave a getter without arguments and a `quiet` pushed argument.
This file neither defines `rankV3` nor proves `Solidity.Goals.elabKernelTotal`.
-/

namespace Solidity.ElabAgree.ReceiverPushDecreases
open Semantics ElabV2 StmtTraceExistence StmtArmConditional StmtDecreases
open HoistCallTailDecreases (Requests Output)

/-- `r.push(b);`, the shape the entry keeps through its passes. -/
abbrev pushOn (r b : RawExpr) : RawStmt := .call (.field r "push") [b]

variable {C : Contract}

section Shapes

/-- Follow a successful pure run to the value it returns, on every path. -/
local macro "peel " h:ident : tactic => `(tactic|
  repeat' first
    | with_reducible (have step := bind_ok $h; clear $h; obtain ⟨_, _, $h:ident⟩ := step)
    | split at $h:ident
    | cases $h:ident)

private theorem one {f : RawExpr → Except String RawExpr} {e a : RawExpr} {s : RawStmt}
    (h : (RawStmt.call e [a]).mapExprsM f = .ok s) : ∃ e' a', s = .call e' [a'] ∧ f e = .ok e' := by
  obtain ⟨e', he, h⟩ := bind_ok h
  obtain ⟨as, hs, h⟩ := bind_ok h; cases h; rw [List.mapM_cons] at hs
  obtain ⟨a', _, h⟩ := bind_ok hs; cases h
  exact ⟨e', a', rfl, he⟩

private theorem ordered {funs : List (Name × FunDecl)} {f : String} {args : List RawExpr}
    {e : RawExpr} (h : (RawExpr.field (.call f args) "push").orderNamed funs = .ok e) :
    (∃ g as, e = .field (.call g as) "push") ∨
      ∃ op a b m, e = .field (.modular op a b m) "push" := by
  obtain ⟨n, fuel⟩ : ∃ n, RawExpr.mapMSlack + (RawExpr.field (.call f args) "push").fuel =
      n + 1 + 1 := ⟨_, (Nat.sub_add_cancel (m := 2) (by unfold RawExpr.mapMSlack; omega)).symm⟩
  unfold RawExpr.orderNamed RawExpr.mapM at h
  rw [fuel, RawExpr.mapMFuel_succ] at h
  obtain ⟨r, hr, h⟩ := bind_ok (x := RawExpr.mapMFuel _ (n + 1) (.call f args)) h
  cases h; rw [RawExpr.mapMFuel_succ] at hr
  obtain ⟨c, hc, hr⟩ := bind_ok hr
  have shape : c = .call f args ∨ ∃ op a b m, c = .modular op a b m := by
    dsimp only at hc; repeat' split at hc
    all_goals first | (cases hc; done) | (cases hc; simp)
  rcases shape with rfl | ⟨op, a, b, m, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok hr; cases h; exact .inl ⟨_, _, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok hr; obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h; cases h; exact .inr ⟨_, _, _, _, rfl⟩

/-- What the passes leave of the callee when the contract has a function `push`:
an external function value, which is no receiver of a push. -/
private def Value (e : RawExpr) : Prop := (∃ op a b, e = .binop op a b) ∨ ∃ g as, e = .call g as

private def Ends (x : Except String RawExpr) : Prop := ∀ e, x = .ok e → Value e

private theorem ends_bind {α : Type} {x : Except String α} {g : α → Except String RawExpr}
    (next : ∀ v, Ends (g v)) : Ends (x >>= g) :=
  fun e h => let ⟨v, _, h⟩ := bind_ok h; next v e h

private theorem ends_pure {e : RawExpr} (h : Value e) : Ends (pure e) :=
  fun _ run => by cases run; exact h

variable [FreshNames] {Γ : ECtx} {unc : Bool} {r a x y : RawExpr} {s : RawStmt}

private theorem fn {e : RawExpr} (h : fnPure C Γ (.field r "push") = .ok e) :
    (∃ r', e = .field r' "push") ∨ ∃ a b, e = .binop .add a b := by
  rw [fnPure_field, if_neg (by decide)] at h; peel h
  · exact .inr ⟨_, _, rfl⟩
  · exact .inl ⟨_, rfl⟩

private theorem bytes (h : bytesStmt C Γ (pushOn r a) = .ok s) : ∃ r' a', s = pushOn r' a' := by
  obtain ⟨t, ht, h⟩ := bind_ok h
  obtain ⟨e, b, rfl, he⟩ := one ht
  rw [bytesPure_field C Γ r "push" (by decide)] at he; peel he
  obtain ⟨b', _, h⟩ := bind_ok h; cases h
  exact ⟨_, b', rfl⟩

private theorem bytes_value (h : bytesStmt C Γ (.call (.binop .add x y) [a]) = .ok s) :
    ∃ x y a', s = .call (.binop .add x y) [a'] := by
  obtain ⟨t, ht, h⟩ := bind_ok h
  obtain ⟨e, b, rfl, he⟩ := one ht
  rw [bytesPure_binop] at he; peel he; cases h
  exact ⟨_, _, b, rfl⟩

private theorem narrow (h : (pushOn r a).mapExprsM (narrowPure C unc Γ) = .ok s) :
    ∃ r' a', s = pushOn r' a' := by
  obtain ⟨e, b, rfl, he⟩ := one h
  rw [narrowPure_field] at he; peel he
  exact ⟨_, b, rfl⟩

private theorem narrow_value
    (h : (RawStmt.call (.binop .add x y) [a]).mapExprsM (narrowPure C unc Γ) = .ok s) :
    ∃ e a', s = .call e [a'] ∧ Value e := by
  have ends (x y : RawExpr) : Ends (narrowWrapNode C unc Γ (.binop .add x y)) := by
    unfold narrowWrapNode; dsimp only
    repeat' first
      | exact ends_pure (.inl ⟨_, _, _, rfl⟩)
      | exact ends_pure (.inr ⟨_, _, rfl⟩)
      | refine ends_bind fun _ => ?_
      | refine iteInduction (motive := Ends) (fun _ => ?_) fun _ => ?_
      | split
      | dsimp only
  obtain ⟨e, b, rfl, he⟩ := one h
  rw [narrowPure_binop] at he
  obtain ⟨_, _, he⟩ := bind_ok he; obtain ⟨_, _, he⟩ := bind_ok he
  exact ⟨e, b, rfl, ends _ _ _ he⟩

end Shapes

variable [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- The callback of the getter call of `g(as).push(b);`. -/
abbrev getterCall (g : String) (as : List RawExpr) : Call :=
  .callRet g as none 256 false false false false

/-- The programs a push accepts: one call returning a storage dynamic array. -/
def StorageArray (P : SProg C) : Prop :=
  ∃ (Γ : NCtx) (ps Γf : Ctx) (g : Name) (as : Args C Γ.ctx ps) (E : Ty) (r : Var)
    (body : Prog C ([.alias (.array E)] ++ ps) Γf),
    P = [.of Γ (.call g as (.storage (.array E) r) body)]

-- The indexed receiver matcher has no generated splitter; reduce its definition.
set_option smartUnfolding false in
/-- The final arm: the getter call, then the pushed argument in the state the call
returns, and only behind a storage dynamic array. Any other receiver calls nothing. -/
theorem final_below (r b : RawExpr) (sc : ElabScope) (st memo)
    (call : ∀ g as, r = .call g as → B ⟨getterCall g as, sc, st, memo⟩ ∧
      ∀ out st' memo', k (getterCall g as) sc st memo = .ok ((out, st'), memo') →
        StorageArray out.1 → Below C k B (fun K => (callBodyRec C K).hoist b) sc st' memo') :
    Below C k B (fun K => elabStmt1With C (callBodyRec C K) (pushOn r b)) sc st memo := by
  cases r with
  | call g as =>
    obtain ⟨entry, pushed⟩ := call g as rfl
    simp only [receiverPush_dispatch]
    change Below C k B (fun K => elabCallReceiverPushWith C
      (panicProducerWithCallbacks C (fun s => K (.stmt s))
        (fun f args res w targets ctor resNew selfFrame =>
          K (.callRet f args res w targets ctor resNew selfFrame)))
      (callBodyRec C K).hoist g as b) sc st memo
    unfold elabCallReceiverPushWith
    refine .known rfl (.bind (.call (getterCall g as) sc st memo entry) fun out st' memo' run => ?_)
    have pushed := pushed out st' memo' run; clear run
    rcases out with ⟨_ | ⟨⟨Γ, Δ, s⟩, _ | _⟩, metadata, locals⟩ <;> try exact .const _ _ _ _
    cases s <;> try exact .const _ _ _ _
    rename_i ret
    cases ret <;> dsimp only [elabCallReceiverWith.match_1] <;> try exact .const _ _ _ _
    case rets bs =>
      cases bs <;> try exact .const _ _ _ _
      cases Γ with
      | nil => exact .const _ _ _ _
      | cons named tail =>
        rcases named with ⟨name, T⟩
        cases T <;> try exact .const _ _ _ _
        cases ‹RefTy› <;> exact .const _ _ _ _
    case storage R r body =>
      cases R <;> try exact .const _ _ _ _
      exact .bind (pushed ⟨_, _, _, _, _, _, _, _, rfl⟩) fun _ _ _ _ => .const _ _ _ _
  | _ => exact .const _ _ _ _

/-- The width check of the operands keeps the state; its body is split at the
found width only, not at the types production computes it from. -/
local macro "width_checks" : tactic => `(tactic|
  (refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
   have same := keeps_loop _ (fun x _ => by
     obtain ⟨e, base⟩ := x
     dsimp only
     generalize (if base = true then _ else _) = w
     cases w <;> first
       | exact keeps_bind (keeps_throw _) fun _ => keeps_pure _
       | exact keeps_bind (keeps_pure _) fun _ => keeps_pure _) _ _ _ _ _ _ _ _ run
   cases same; clear run))

/-- One pure pass that succeeded, recorded as `h`. -/
local macro "pass " h:ident : tactic => `(tactic|
  (repeat refine Below.known rfl ?_
   refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
   obtain ⟨$h:ident, same⟩ := lift_ok run; cases same; clear run))

/-- The hoisting stage of `r.push(b);`, and the final arm on whatever it leaves. -/
def Steps (k : DecodeKnot C) (B : DecodeSite → Prop) (r b : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  Below C k B (fun K => (callBodyRec C K).hoistStmt (pushOn r b)) sc st memo ∧
    ∀ v st' memo', (callBodyRec C k).hoistStmt (pushOn r b) sc st memo = .ok ((v, st'), memo') →
      ∃ r' b', v.2 = pushOn r' b' ∧
        Below C k B (fun K => elabStmt1With C (callBodyRec C K) (pushOn r' b')) sc st' memo'

/-- The entry `f(args).push(a);`, for any outcome of the pure passes: when the passes
turn the callee into a function value, or an own check refuses, nothing is called. -/
theorem entry_below (f : String) (args : List RawExpr) (a : RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo)
    (steps : ∀ r b, Prepared C sc st.1 (pushOn (.call f args) a) (pushOn r b) →
      ∀ st memo, Steps k B r b sc st memo) :
    Below C k B (fun K => knotF C K (.stmt (pushOn (.call f args) a))) sc st memo := by
  refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
  unfold elabStmtPWith
  pass h₁
  obtain ⟨_, a₁, rfl, he⟩ := one h₁
  rcases ordered he with ⟨g, as, rfl⟩ | ⟨op, x, y, m, rfl⟩
  all_goals
    pass h₂
    obtain ⟨_, a₂, rfl, he⟩ := one h₂
    rcases fn he with ⟨r₂, rfl⟩ | ⟨x₂, y₂, rfl⟩
    all_goals
      pass h₃
      first
        | obtain ⟨x₃, y₃, a₃, rfl⟩ := bytes_value h₃
        | obtain ⟨r₃, a₃, rfl⟩ := bytes h₃
      repeat' first
        | refine Below.known rfl ?_
        | width_checks
        | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done))
  all_goals
    pass h₄
    first
    | obtain ⟨r₄, a₄, rfl⟩ := narrow h₄
      obtain ⟨hoisted, after⟩ := steps r₄ a₄ ⟨_, _, _, h₁, h₂, h₃, h₄⟩ st _
      refine .bind hoisted fun v st' memo' run => ?_
      obtain ⟨r', b', same, final⟩ := after v st' memo' run
      obtain ⟨P, _⟩ := v; cases same
      repeat own_stage
      exact .bind (.transfer (fun K => by rw [StmtConditional.statementFinal_eq]) final)
        fun _ _ _ _ => .const _ _ _ _
    | obtain ⟨e, a₄, rfl, value⟩ := narrow_value h₄
      rcases value with ⟨op, x, y, rfl⟩ | ⟨g, as, rfl⟩
      all_goals
        refine .bind (.transfer (fun K => by
            rw [StmtConditional.statementPrepare_eq]; unfold hoistStmtWith; rfl)
          (.const (pure ([], _)) _ _ _)) fun _ _ _ run => ?_
        cases run; repeat own_stage

omit [FreshNames] in
/-- A successful run of a bind, split at the bind. -/
theorem obs_run {β γ : Type} {F : ElabM β} {G : β → ElabM γ} {sc st memo v st' memo'}
    (h : (F >>= G) sc st memo = .ok ((v, st'), memo')) :
    ∃ w st₁ memo₁, F sc st memo = .ok ((w, st₁), memo₁) ∧
      G w sc st₁ memo₁ = .ok ((v, st'), memo') :=
  let ⟨((w, st₁), memo₁), one, rest⟩ := bind_ok (x := F sc st memo) h
  ⟨w, st₁, memo₁, one, rest⟩

/-- `Steps` for a getter: production hoists its arguments, not the getter call. -/
theorem getter_steps {g : String} {as : List RawExpr} {b : RawExpr} {sc st memo}
    (hoists : Below C k B (fun K => hoistCallArgsWith C (callBodyRec C K).hoist
      (fun s => K (.stmt s)) g as) sc st memo)
    (final : ∀ v st' memo', hoistCallArgsWith C (callBodyRec C k).hoist (fun s => k (.stmt s))
      g as sc st memo = .ok ((v, st'), memo') → Below C k B
        (fun K => elabStmt1With C (callBodyRec C K) (pushOn (.call g v.2) b)) sc st' memo') :
    Steps k B (.call g as) b sc st memo := by
  have shape (K : DecodeKnot C) : (callBodyRec C K).hoistStmt (pushOn (.call g as) b) =
      hoistCallArgsWith C (callBodyRec C K).hoist (fun s => K (.stmt s)) g as >>= fun v =>
        pure (v.1, pushOn (.call g v.2) b) := by
    rw [StmtConditional.statementPrepare_eq]; unfold hoistStmtWith; rfl
  refine ⟨by simp only [shape]; exact .bind hoists fun _ _ _ _ => .const _ _ _ _,
    fun v st' memo' run => ?_⟩
  rw [shape] at run; obtain ⟨w, _, _, first, rest⟩ := obs_run run
  cases rest; exact ⟨_, _, rfl, final w _ _ first⟩

/-- `Steps` for a receiver that is no call: production hoists it, then the pushed
argument, and the receiver may still hoist to a call. -/
theorem value_steps {R : RawExpr → RawExpr → Prop} {r b : RawExpr} {sc st memo}
    (value : ∀ g as, r ≠ .call g as)
    (out : ∀ e, ElabControlProof.Obs ((callBodyRec C k).hoist e) (fun o => R e o.2))
    (hoists : ∀ e ∈ [r, b], ∀ st memo,
      Below C k B (fun K => (callBodyRec C K).hoist e) sc st memo)
    (final : ∀ r' b', (∀ g as, r' = .call g as → R r r') → R b b' → ∀ st memo,
      Below C k B (fun K => elabStmt1With C (callBodyRec C K) (pushOn r' b')) sc st memo) :
    Steps k B r b sc st memo := by
  have shape (K : DecodeKnot C) : (callBodyRec C K).hoistStmt (pushOn r b) =
      (callBodyRec C K).hoist r >>= fun v => captureBefore C v.2 [b] >>= fun w =>
        hoistArgsWith C (callBodyRec C K).hoist [b] >>= fun u =>
          pure (v.1 ++ w.1 ++ u.1, .call (.field w.2 "push") u.2) := by
    rw [StmtConditional.statementPrepare_eq]; unfold hoistStmtWith
    cases r <;> first | exact (value _ _ rfl).elim | rfl
  refine ⟨?_, fun v st' memo' run => ?_⟩
  · simp only [shape, hoistArgsWith]
    refine .bind (hoists r (by simp) _ _) fun _ _ _ _ => .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    refine .bind (.bind (hoists b (by simp) _ _) fun _ _ _ _ => ?_) fun _ _ _ _ => .const _ _ _ _
    exact .const _ _ _ _
  · rw [shape] at run
    obtain ⟨v, _, _, first, run⟩ := obs_run run
    obtain ⟨w, _, _, held, run⟩ := obs_run run
    obtain ⟨u, _, _, args, run⟩ := obs_run run
    cases run
    unfold hoistArgsWith at args
    obtain ⟨⟨P, c⟩, s, m, second, args⟩ := obs_run args
    have same : captureBefore C c [] sc s m = .ok ((([], c), s), m) := by
      simp only [captureBefore, List.any_nil, Bool.and_false, Bool.or_false]; rfl
    obtain ⟨_, _, _, kept, args⟩ := obs_run args
    rw [same] at kept; cases kept; cases args
    refine ⟨_, _, rfl, final w.2 c (fun g as call => ?_) (out b _ _ _ _ _ _ second) _ _⟩
    rcases ElabCallArgsGood.captureBefore_shape C v.2 [b] _ _ _ _ _ _ held with h | ⟨x, h⟩
    · exact h ▸ out r _ _ _ _ _ _ first
    · cases h.symm.trans call

/-- What the final arm receives for a prepared push `r.push(b);`, when hoisting `e`
may return any `e'` with `R e e'`: a getter keeps its name and its pushed argument,
and its arguments are hoisted; another receiver is hoisted, then the argument. -/
inductive Received (R : RawExpr → RawExpr → Prop) (b : RawExpr) :
    RawExpr → String → List RawExpr → RawExpr → Prop
  | getter {g as as'} : HoistCallTailDecreases.Prepared R as as' → Received R b (.call g as) g as' b
  | value {r g as b'} : (∀ g as, r ≠ .call g as) → R r (.call g as) → R b b' →
      Received R b r g as b'

/-- The expressions hoisted before the final arm: the arguments of a getter, or else the
receiver and the pushed argument. -/
def hoistedFirst (b : RawExpr) : RawExpr → List RawExpr
  | .call _ as => as
  | r => [r, b]

/-- **Inequalities that suffice for `f(args).push(a);`**, all at its own reader. `r.push(b);`
ranges over the outcomes of the pure passes at any typing context, `R e e'` over
what hoisting `e` may return. Only `p`, raw syntax, scopes and the passes occur. -/
structure ReceiverPushBounds (C : Contract) (R : RawExpr → RawExpr → Prop)
    (p : Call → ElabScope → Nat) : Prop where
  /-- What production hoists before the final arm. -/
  first : ∀ f args a sc Γ r b, Prepared C sc Γ (pushOn (.call f args) a) (pushOn r b) →
    ∀ e ∈ hoistedFirst b r, ∀ i, Requests C R e i → p i sc < p (.stmt (pushOn (.call f args) a)) sc
  /-- The copy of a storage argument that the source-order schedule runs last; asked at every
  type and name, more than production requests, as in `CallTailBounds.lateCopy`. -/
  late : ∀ f args a sc T y x,
    p (.stmt (.declMemory T y (some (.name x)))) sc < p (.stmt (pushOn (.call f args) a)) sc
  /-- The getter call, at its hoisted arguments. -/
  getter : ∀ f args a sc Γ r b g as b', Prepared C sc Γ (pushOn (.call f args) a) (pushOn r b) →
    Received R b r g as b' → p (getterCall g as) sc < p (.stmt (pushOn (.call f args) a)) sc
  /-- The pushed argument, hoisted after the getter call. -/
  pushed : ∀ f args a sc Γ r b g as b', Prepared C sc Γ (pushOn (.call f args) a) (pushOn r b) →
    Received R b r g as b' → ∀ i, Requests C R b' i →
    p i sc < p (.stmt (pushOn (.call f args) a)) sc

variable {R : RawExpr → RawExpr → Prop} {p : Call → ElabScope → Nat}

omit [FreshNames] in
/-- The getter call runs at the statement's own reader and is no constructor call, so
the scope part of its rank is the statement's: the potential alone must decrease. -/
theorem getter_scope (g : String) (as : List RawExpr) (s : RawStmt) (sc : ElabScope) :
    (ElabV3.weightedRank C p (getterCall g as) sc).1 =
      (ElabV3.weightedRank C p (.stmt s) sc).1 := rfl

omit [FreshNames] in
/-- A request keeps the reader and calls no constructor: the potential decides. -/
theorem under_request {i : Call} {e : RawExpr} {s : RawStmt} {sc : ElabScope} {st memo}
    (request : Requests C R e i) (h : p i sc < p (.stmt s) sc) :
    Under C p s sc ⟨i, sc, st, memo⟩ := by
  induction request with
  | operand _ _ ih => exact ih h
  | _ => exact Prod.Lex.right _ h

/-- **`f(args).push(a);`** at every reader, state and memo, for every contract,
argument and receiver. The one hypothesis left besides the bounds is `out`. -/
theorem receiverPush (bounds : ReceiverPushBounds C R p)
    (out : HoistBuiltinDecreases.OutputsWithin R (knotWith (ElabV3.weightedRank C p) C))
    (f : String) (args : List RawExpr) (a : RawExpr) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) :
    StmtSelectedDecreasesAt C p (.call (.field (.call f args) "push") [a]) sc st memo := by
  have outputs (e) : ElabControlProof.Obs
      ((callBodyRec C (knotWith (ElabV3.weightedRank C p) C)).hoist e) (fun o => R e o.2) :=
    fun sc st m o st' m' run => out e sc o ⟨st, m, st', m', run⟩
  have hoisted (e) (low : ∀ i, Requests C R e i →
      p i sc < p (.stmt (pushOn (.call f args) a)) sc) (st memo) :
      HoistSlice.Covered C (knotWith (ElabV3.weightedRank C p) C)
        (fun K => (callBodyRec C K).hoist e) sc st memo
        (Under C p (pushOn (.call f args) a) sc) :=
    (HoistCallTailDecreases.hoist_covered outputs e sc st memo).mono fun ⟨i, _, _, _⟩ ⟨same, request⟩ => by
      cases same; exact under_request request (low i request)
  have below {β} {F : DecodeKnot C → ElabM β} {sc st memo B}
      (h : HoistSlice.Covered C (knotWith (ElabV3.weightedRank C p) C) F sc st memo B) :
      Below C _ B F sc st memo := let ⟨sites, trace, all⟩ := h; ⟨sites, .ofV1 trace, all⟩
  refine entry_below f args a sc st memo fun r b prep st memo => ?_
  have first := bounds.first f args a sc _ r b prep
  have arm (r' b') (received : ∀ g as, r' = .call g as → Received R b r g as b') (st memo) :
      Below C _ (Under C p (pushOn (.call f args) a) sc)
        (fun K => elabStmt1With C (callBodyRec C K) (pushOn r' b')) sc st memo :=
    final_below r' b' sc st memo fun g as same =>
      have received := received g as same
      ⟨Prod.Lex.right _ (bounds.getter f args a sc _ r b g as b' prep received),
        fun _ _ _ _ _ => below (hoisted b'
          (bounds.pushed f args a sc _ r b g as b' prep received) _ _)⟩
  by_cases call : ∃ g as, r = .call g as
  · obtain ⟨g, as, rfl⟩ := call
    refine getter_steps (below (HoistCallTailDecreases.arguments_covered
      (fun K => (callBodyRec C K).hoist) g as st memo (fun e he => hoisted e (first e he))
      fun _ _ _ _ _ => Prod.Lex.right _ (bounds.late f args a sc _ _ _))) fun v _ _ run => ?_
    refine arm _ _ (fun g' as' same => ?_) _ _
    cases same
    exact .getter (HoistCallTailDecreases.prepared_of_outputs outputs _ g as _ _ _ _ _ _ run)
  · have value (g as) (h : r = .call g as) : False := call ⟨g, as, h⟩
    have all : hoistedFirst b r = [r, b] := by
      cases r <;> first | exact (value _ _ rfl).elim | rfl
    exact value_steps value outputs (fun e he _ _ => below (hoisted e (first e (all ▸ he)) _ _))
      fun r' b' hr hb => arm r' b' fun g as same => .value value (same ▸ hr g as same) hb

omit [FreshNames] in
/-- The requests of a quiet expression are among those of any expression. -/
theorem requests_mem (e : RawExpr) : ∀ r ∈ requests C e, Requests C R e (.hoist r) := by
  have sub {e a r} (h : a ∈ HoistCallTailDecreases.operands e) (q : Requests C R a (.hoist r)) :=
    Requests.operand h q
  fun_induction requests C e <;>
    grind (ematch := 12) (gen := 12) (splits := 20)
      [Requests.call, Requests.named, HoistCallTailDecreases.operands, List.not_mem_nil]

/-- **A quiet push**: the premise `calm` says that the pure passes leave a getter without
arguments and a `quiet` pushed argument. Holds for any `R`: no hoisted output is bounded. -/
theorem receiverPush_quiet (bounds : ReceiverPushBounds C R p)
    (f : String) (args : List RawExpr) (a : RawExpr) (sc st memo)
    (calm : ∀ r b, Prepared C sc st.1 (pushOn (.call f args) a) (pushOn r b) →
      (∃ g, r = .call g []) ∧ quiet b = true) :
    StmtSelectedDecreasesAt C p (.call (.field (.call f args) "push") [a]) sc st memo := by
  refine entry_below f args a sc st memo fun r b prep st memo => ?_
  obtain ⟨⟨g, rfl⟩, hq⟩ := calm r b prep
  have received : Received R b (.call g []) g [] b := .getter nofun
  obtain ⟨sites, trace, all⟩ := HoistCallTailDecreases.arguments_covered
    (P := Under C p (pushOn (.call f args) a) sc) (k := knotWith (ElabV3.weightedRank C p) C)
    (fun K => (callBodyRec C K).hoist) g [] st memo nofun
    fun _ _ _ _ _ => Prod.Lex.right _ (bounds.late f args a sc _ _ _)
  refine getter_steps ⟨sites, .ofV1 trace, all⟩ fun v st' memo' run => ?_
  rw [ElabCallArgsGood.hoistCallArgsWith_nil C _ _ g sc st st' memo memo' v run]
  refine final_below _ _ sc st' memo' fun g' as' same => ?_
  cases same
  exact ⟨Prod.Lex.right _ (bounds.getter f args a sc _ _ b _ _ b prep received),
    fun _ _ _ _ _ => hoist_below b hq sc _ _ fun r hr _ _ => Prod.Lex.right _
      (bounds.pushed f args a sc _ _ b _ _ b prep received _ (requests_mem b r hr))⟩

/-- **Every refusal of the receiver**: when the getter call fails or returns no storage dynamic array, the
final arm reaches that call and nothing further; a receiver that is no call reaches nothing. -/
theorem refused_sites (r b : RawExpr) (sc : ElabScope) (st memo)
    (refused : ∀ g as, r = .call g as → ∀ out st' memo',
      k (getterCall g as) sc st memo = .ok ((out, st'), memo') → ¬StorageArray out.1) :
    Below C k (fun site => ∃ g as, r = .call g as ∧ site = ⟨getterCall g as, sc, st, memo⟩)
      (fun K => elabStmt1With C (callBodyRec C K) (pushOn r b)) sc st memo :=
  final_below r b sc st memo fun g as same =>
    ⟨⟨g, as, same, rfl⟩, fun out _ _ run array => (refused g as same out _ _ run array).elim⟩

/-- info: 'Solidity.ElabAgree.ReceiverPushDecreases.receiverPush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms receiverPush

/-- info: 'Solidity.ElabAgree.ReceiverPushDecreases.receiverPush_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms receiverPush_quiet

end Solidity.ElabAgree.ReceiverPushDecreases
