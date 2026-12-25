import Solidity.Correctness.Elab.KnotStable.ReceiverPushDecreases
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential

/-! The receiver push `f(args).push(a);` at the landed `potential` and `Within`, through the cost
functions. The fields of `ReceiverPushBounds`, at one entry:

* `late` holds (`late_lt`).
* `first`, `getter` and `pushed` hold where what the pure passes leave is `PushPaid` (`first_lt`,
  `getter_lt` at all three kinds of name in `callCost_cases`, `pushed_lt`). For a getter call this
  is necessary at operands that are calls (`paid_necessary`); otherwise only shown sufficient.
* For every contract each fails at some push. The passes can raise an argument of the getter `f`
  or `#callValue` (`getter_fails`; `first` is refuted for `f` only) or the pushed argument
  (`pushed_fails`). A pushed call of a declared function can be too heavy as written
  (`pushed_declared_fails`). The number of arguments causes no failure (`callCost_le`,
  `callCost_lt_weight`).

So `ReceiverPushDecreases.receiverPush` says nothing at `potential` (`not_receiverPushBounds`).
`receiverPush_entry` has its conclusion from the bounds at one entry, and `receiverPush_paid` at
`potential` from `PushPaid` and `OutputsWithin` (landed: `RankPotential.outputsWithin_knotWith`);
`f().push(0);` is `PushPaid` (`zero_paid`). Nothing here proves `Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankPotential.ReceiverPush
open Semantics ElabV2 ElabAgree StmtDecreases ReceiverPushDecreases
open HoistCallTailDecreases (Requests)
open ElabControlProof (Obs)

variable {C : Contract} {sc : ElabScope}

/-- A statement that hoisting a structural node writes costs less than the node. -/
theorem generated_lt {e : RawExpr} {s : RawStmt}
    (g : HoistCallTailDecreases.Generated (Within C) e s) : stmtCost C sc s < hoistCost C e := by
  have u := sixteen_le_unit (C := C)
  have output {a b : RawExpr} (h : HoistCallTailDecreases.Output (Within C) a b) :
      weight C b ≤ weight C a :=
    h.elim (fun ⟨x, same⟩ => same ▸ weight_pos a) id
  cases g with
  | @power a b _ _ _ _ _ _ ha hb hs =>
    have := output ha; have := output hb
    refine power_lt (m := max (weight C a) (weight C b)) (by omega) (by omega) ?_ hs
    simp only [hoistCost, weight, binary]; omega
  | shortCircuit _ short h hs =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, hoistCost, weight, short_binary short,
      Within] at *
    rcases hs with rfl | rfl <;> (try split) <;> statement_cost
  | @ternary c _ _ _ _ _ _ h hs =>
    have := weight_pos (C := C) c
    simp only [List.mem_cons, List.not_mem_nil, or_false, hoistCost, weight, Within] at *
    rcases hs with rfl | rfl | rfl <;> statement_cost
  | assign h => have := output h; simp only [hoistCost, weight]; statement_cost
  | opAssign => simp only [hoistCost, weight]; statement_cost

/-- **Hoisting `e` requests nothing costlier than `e`**, and only cheaper calls and
statements unless `e` is itself a call, which is requested as it stands. -/
theorem request_cost {e : RawExpr} {i : Call} (q : Requests C (Within C) e i) :
    potential C i sc ≤ hoistCost C e ∧
      ((∀ f args, e ≠ .call f args) → potential C i sc < hoistCost C e) := by
  induction q with
  | call f args => exact ⟨Nat.le_refl _, fun value => (value _ _ rfl).elim⟩
  | named f ns args =>
    have := (potential_structuralBounds C sc).named f ns args
    exact ⟨Nat.le_of_lt this, fun _ => this⟩
  | @operand e a i h _ ih =>
    have low := hoistCost_le (C := C) a
    have := operand_weight (C := C) h
    rw [hoistCost_eq (e := e) fun f args same => by subst same; cases h]
    exact ⟨by omega, fun _ => by omega⟩
  | generated g => exact ⟨Nat.le_of_lt (generated_lt g), fun _ => generated_lt g⟩

/-- A captured call costs less than its weight, at every name. -/
theorem callCost_lt_weight (g : String) (as : List RawExpr) :
    callCost C sc g as < weight C (.call g as) := by
  have := unit_le_reserve (C := C) g as.length
  have := sixteen_le_unit (C := C)
  unfold callCost; rw [call_weight]; split <;> omega

/-- The cost of a captured call grows with its arguments' weight; their number is fixed,
as `callCost` counts it at `#callValue`. -/
theorem callCost_le {g : String} {as as' : List RawExpr} (same : as'.length = as.length)
    (low : weights C as' ≤ weights C as) : callCost C sc g as' ≤ callCost C sc g as := by
  unfold callCost; rw [call_weight, call_weight, same]; split <;> omega

/-- What a captured call costs, by its name. A declared function owes its arguments only, any
other keeps its reserve, and `#callValue`, declared or not, also counts its arguments. -/
theorem callCost_cases (g : String) (as : List RawExpr) :
    (g ≠ callValueName → sc.funs.any (·.1 == g) = true → callCost C sc g as = 1 + weights C as) ∧
    (g ≠ callValueName → sc.funs.any (·.1 == g) = false →
      callCost C sc g as = unit C * ElabCallHeight.cost g + weights C as - 1) ∧
    callCost C sc callValueName as = unit C * 9 + as.length + weights C as - 1 := by
  refine ⟨fun h d => if_pos ⟨h, d⟩, fun h d => ?_, ?_⟩ <;> unfold callCost <;>
    rw [call_weight, callReserve]
  · rw [if_neg (by simp [d]), if_neg h, Nat.add_zero]
  · rw [if_neg (by simp), if_pos rfl]; rfl

/-- Prepared arguments weigh no more, where hoisting is `Within`. -/
theorem prepared_weights {as as' : List RawExpr}
    (h : HoistCallTailDecreases.Prepared (Within C) as as') : weights C as' ≤ weights C as :=
  weights_le.mpr fun b hb => by
    rcases h b hb with hb | ⟨a, ha, ⟨x, rfl⟩ | low⟩
    · exact weight_le_weights hb
    · exact Nat.le_trans (weight_pos a) (weight_le_weights ha)
    · exact Nat.le_trans low (weight_le_weights ha)

/-- What a push costs: its receiver's weight and its pushed argument's charge. -/
theorem push_cost (r a : RawExpr) :
    stmtCost C sc (pushOn r a) = 1 + max (1 + weight C r) (charge C sc true a) := by
  show 1 + max (max (1 + weight C r) (max (charge C sc true a) 0)) 0 = _
  omega

theorem push_room (r a : RawExpr) : weight C r + 2 ≤ stmtCost C sc (pushOn r a) := by
  rw [push_cost]; omega

variable {n : Nat} {r b : RawExpr}

/-- **What suffices of the passes at `f(args).push(a);`**, which leave a receiver `r` and an argument
`b`, where the statement costs `n`: a getter call, its arguments and `b` cost less. `Within` lets any
other receiver hoist to any call as heavy, and `b` to any expression, so there the weights count. -/
def PushPaid (C : Contract) (sc : ElabScope) (n : Nat) (b : RawExpr) : RawExpr → Prop
  | .call g as => (∀ e ∈ as, hoistCost C e < n) ∧ callCost C sc g as < n ∧ hoistCost C b < n
  | r => weight C r ≤ n ∧ weight C b < n

theorem PushPaid.value (paid : PushPaid C sc n b r) (value : ∀ g as, r ≠ .call g as) :
    weight C r ≤ n ∧ weight C b < n := by cases r <;> first | exact paid | cases value _ _ rfl

theorem PushPaid.pushed (paid : PushPaid C sc n b r) : hoistCost C b < n := by
  have := hoistCost_le (C := C) b
  cases r <;> first | exact paid.2.2 | (have := paid.2; omega)

/-- **`first`**: what is hoisted before the final arm. -/
theorem first_lt (paid : PushPaid C sc n b r) {e : RawExpr} (he : e ∈ hoistedFirst b r) {i : Call}
    (q : Requests C (Within C) e i) : potential C i sc < n := by
  have cost := request_cost (sc := sc) q
  cases r
  case call g as => exact Nat.lt_of_le_of_lt cost.1 (paid.1 e he)
  all_goals
    simp only [hoistedFirst, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact Nat.lt_of_lt_of_le (cost.2 nofun) (Nat.le_trans (hoistCost_le _) paid.1)
    · exact Nat.lt_of_le_of_lt cost.1 paid.pushed

/-- **`late`**, with no premise. -/
theorem late_lt (T : RawTy) (y x : String) (r a : RawExpr) :
    stmtCost C sc (.declMemory T y (some (.name x))) < stmtCost C sc (pushOn r a) := by
  have := push_room (C := C) (sc := sc) r a
  have := weight_pos (C := C) r
  statement_cost

/-- **`getter`**, at any name: the call at its hoisted arguments. -/
theorem getter_lt (paid : PushPaid C sc n b r) {g : String} {as : List RawExpr} {b' : RawExpr}
    (received : Received (Within C) b r g as b') : callCost C sc g as < n := by
  cases received with
  | getter same prep => exact Nat.lt_of_le_of_lt (callCost_le same (prepared_weights prep)) paid.2.1
  | value value to _ =>
    exact Nat.lt_of_lt_of_le (callCost_lt_weight g as) (Nat.le_trans to (paid.value value).1)

/-- **`pushed`**: the pushed argument, after the getter call. -/
theorem pushed_lt (paid : PushPaid C sc n b r) {g : String} {as : List RawExpr} {b' : RawExpr}
    (received : Received (Within C) b r g as b') {i : Call} (q : Requests C (Within C) b' i) :
    potential C i sc < n := by
  refine Nat.lt_of_le_of_lt (request_cost q).1 ?_
  cases received with
  | getter => exact paid.pushed
  | value value _ low =>
    exact Nat.lt_of_le_of_lt (Nat.le_trans (hoistCost_le _) low) (paid.value value).2

/-- **At a getter call `PushPaid` is necessary**, but for operands that are no calls: the three
fields at one entry give the rest of it. -/
theorem paid_necessary {g : String} {as : List RawExpr}
    (first : ∀ e ∈ as, ∀ i, Requests C (Within C) e i → potential C i sc < n)
    (getter : ∀ as' b', Received (Within C) b (.call g as) g as' b' → callCost C sc g as' < n)
    (pushed : ∀ i, Requests C (Within C) b i → potential C i sc < n) :
    callCost C sc g as < n ∧ ∀ e ∈ b :: as, (∃ f args, e = .call f args) → hoistCost C e < n := by
  refine ⟨getter as b (.getter rfl fun _ h => .inl h), fun e he ⟨f, args, call⟩ => ?_⟩
  subst call
  rcases List.mem_cons.mp he with rfl | he
  · exact pushed _ (.call f args)
  · exact first _ he _ (.call f args)

private theorem mapM_pass {α : Type} {F : RawExpr → Except String RawExpr} (l : List α)
    (g h : α → RawExpr) (each : ∀ x ∈ l, F (g x) = pure (h x)) :
    (l.map g).mapM F = pure (l.map h) := by
  induction l <;> simp_all

/-- Any arity but the one declared leaves the arguments of a call as they are. -/
private def Apart (C : Contract) (f : String) (n : Nat) : Prop :=
  ∀ d, lookupBy f C.funs = some d → d.params.length ≠ n

private theorem apart (C : Contract) (f : String) (x : RawExpr × RawExpr) :
    ∃ l, (l = [x] ∨ l = [x, x]) ∧ (l = [] ∨ Apart C f l.length) := by
  by_cases h : Apart C f 1
  · exact ⟨_, .inl rfl, .inr h⟩
  · refine ⟨_, .inr rfl, .inr fun d found two => h fun d' found' one => ?_⟩
    cases found.symm.trans found'; cases two.symm.trans one

/-- Nodes that ordering named arguments leaves alone, whatever their operands. -/
private def fixed : RawExpr → Bool | .call .. | .named .. => false | _ => true

/-- Ordering named arguments leaves `e` alone where its nodes are `fixed` or calls of `f`. -/
private theorem ordered {f : String} (name : f = "f" ∨ f = callValueName) (e : RawExpr)
    (h : ∀ (F : RawExpr → Except String RawExpr) q, (∀ as, F (.call f as) = pure (.call f as)) →
      (∀ e, fixed e = true → F e = pure e) → RawExpr.mapMFuel F (q + 6) e = pure e) :
    e.orderNamed sc.funs = pure e := by
  have mod : ModOp.ofName? f = none := by rcases name with rfl | rfl <;> rfl
  have fuel := (Nat.sub_add_cancel (n := RawExpr.mapMSlack + e.fuel) (m := 6)
    (by unfold RawExpr.mapMSlack; omega)).symm
  unfold RawExpr.orderNamed RawExpr.mapM; rw [fuel]
  refine h _ _ (fun as => by simp [mod]) fun e plain => ?_
  cases e <;> first | rfl | cases plain

private theorem byteAt_cost : hoistCost C (byteAt (.name "y")) = 7 * unit C + 1 := by
  unfold hoistCost byteAt
  refine (if_neg (by simp [RawExpr.bytesLit?, bytesLitName])).trans ?_
  show unit C * 1 + 0 + (unit C * 6 + 0 + 1) = _; omega

variable [FreshNames] {R : RawExpr → RawExpr → Prop} {p : Call → ElabScope → Nat} {Γ : ECtx}

/-- **`f(args).push(a);` from the bounds at this entry alone**, for any potential and relation:
`ReceiverPushDecreases.receiverPush` asks for them at every push and is proved by the same steps. -/
theorem receiverPush_entry (f args a sc st memo) (cost : p (.stmt (pushOn (.call f args) a)) sc = n)
    (bounds : ∀ r b, Prepared C sc st.1 (pushOn (.call f args) a) (pushOn r b) →
      (∀ e ∈ hoistedFirst b r, ∀ i, Requests C R e i → p i sc < n) ∧
      ∀ g as b', Received R b r g as b' → p (getterCall g as) sc < n ∧
        ∀ i, Requests C R b' i → p i sc < n)
    (late : ∀ T y x, p (.stmt (.declMemory T y (some (.name x)))) sc < n)
    (out : HoistBuiltinDecreases.OutputsWithin R (knotWith (ElabV3.weightedRank C p) C)) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (pushOn (.call f args) a) sc st memo := by
  subst cost
  let k : DecodeKnot C := knotWith (ElabV3.weightedRank C p) C
  let B := Under C p (pushOn (.call f args) a) sc
  have outputs (e) : Obs ((callBodyRec C k).hoist e) (fun o => R e o.2) :=
    fun sc st m o st' m' run => out e sc o ⟨st, m, st', m', run⟩
  have hoisted (e) (low : ∀ i, Requests C R e i → p i sc < p (.stmt (pushOn (.call f args) a)) sc)
      (st memo) : HoistSlice.Covered C k (fun K => (callBodyRec C K).hoist e) sc st memo B :=
    (HoistCallTailDecreases.hoist_covered outputs e sc st memo).mono
      fun ⟨i, _, _, _⟩ ⟨same, request⟩ => by cases same; exact under_request request (low i request)
  have below {β} {F : DecodeKnot C → ElabM β} {st memo}
      (h : HoistSlice.Covered C k F sc st memo B) : Below C k B F sc st memo :=
    let ⟨sites, trace, all⟩ := h; ⟨sites, .ofV1 trace, all⟩
  refine entry_below f args a sc st memo fun r b prep st memo => ?_
  obtain ⟨first, after⟩ := bounds r b prep
  have arm (r' b') (received : ∀ g as, r' = .call g as → Received R b r g as b') (st memo) :
      Final k B r' b' sc st memo :=
    final_below r' b' sc st memo fun g as same =>
      have low := after g as b' (received g as same)
      ⟨Prod.Lex.right _ low.1, fun _ _ _ _ _ => below (hoisted b' low.2 _ _)⟩
  by_cases call : ∃ g as, r = .call g as
  · obtain ⟨g, as, rfl⟩ := call
    refine getter_steps (below (HoistCallTailDecreases.arguments_covered
      (fun K => (callBodyRec C K).hoist) g as st memo (fun e he => hoisted e (first e he))
      fun _ _ _ _ _ => Prod.Lex.right _ (late _ _ _))) fun v _ _ run => ?_
    refine arm _ _ (fun g' as' same => ?_) _ _; cases same
    exact .getter (callArgs_count _ _ g as _ _ _ _ _ _ run)
      (HoistCallTailDecreases.prepared_of_outputs outputs _ g as _ _ _ _ _ _ run)
  · have value (g as) (h : r = .call g as) : False := call ⟨g, as, h⟩
    have all : hoistedFirst b r = [r, b] := by cases r <;> first | exact (value _ _ rfl).elim | rfl
    exact value_steps value outputs (fun e he _ _ => below (hoisted e (first e (all ▸ he)) _ _))
      fun r' b' hr hb => arm r' b' fun g as same => .value value (same ▸ hr g as same) hb

/-- **`f(args).push(a);` at the landed potential**, at every state and memo. The premises are
`paid`, on this entry's costs, and `out`, on what hoisting returns. -/
theorem receiverPush_paid (f args a sc st memo)
    (paid : ∀ r b, Prepared C sc st.1 (pushOn (.call f args) a) (pushOn r b) →
      PushPaid C sc (stmtCost C sc (pushOn (.call f args) a)) b r)
    (out : HoistBuiltinDecreases.OutputsWithin (Within C)
      (knotWith (ElabV3.weightedRank C (potential C)) C)) :
    StmtArmConditional.StmtSelectedDecreasesAt C (potential C)
      (.call (.field (.call f args) "push") [a]) sc st memo :=
  receiverPush_entry f args a sc st memo rfl
    (fun r b prep => ⟨fun _ he _ q => first_lt (paid r b prep) he q, fun _ _ _ received =>
      ⟨getter_lt (paid r b prep) received, fun _ q => pushed_lt (paid r b prep) received q⟩⟩)
    (fun T y x => late_lt T y x _ a) out

/-- The passes at one operand, from `e` to `e'`; ordering named arguments is apart. -/
structure Pass (C : Contract) (unc : Bool) (Γ : ECtx) (e e' : RawExpr) : Prop where
  fn : fnPure C Γ e = pure e
  ext : extMember? C Γ e = none
  bytes : bytesPure C Γ e = pure e'
  narrow : narrowPure C unc Γ e' = pure e'

private theorem call_pass {f : String} (name : f = "f" ∨ f = callValueName) {unc : Bool}
    (l : List (RawExpr × RawExpr)) (each : ∀ x ∈ l, Pass C unc Γ x.1 x.2)
    (far : l = [] ∨ Apart C f l.length) :
    Pass C unc Γ (.call f (l.map (·.1))) (.call f (l.map (·.2))) where
  fn := by
    cases l with
    | nil => exact fnPure_call_nil C Γ f
    | cons x l =>
      have one := each x List.mem_cons_self
      have rest := mapM_pass (F := fnPure C Γ) l (·.1) (·.1) fun y hy =>
        (each y (List.mem_cons_of_mem _ hy)).fn
      rcases name with rfl | rfl
      · rw [List.map_cons, fnPure_call_cons C Γ _ _ _ (by decide) (by
          simp [show encodeBuiltin "f" = false from by decide]) (by decide), one.fn, rest]; rfl
      · rw [List.map_cons, fnPure_callValue C Γ _ _ _ (by decide) (by
          simp [show encodeBuiltin callValueName = false from by decide]) (by decide), one.ext]
        simp only [one.fn, rest]; rfl
  ext := rfl
  bytes := by
    have args := mapM_pass (F := bytesPure C Γ) l (·.1) (·.2) fun x hx => (each x hx).bytes
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ : f.startsWith "#bytesPrefix" = false ∧
        (f == "string.concat") = false ∧ (f == "bytes.concat") = false ∧ (f == "erc7201") = false ∧
        bytesTy? f = none ∧ dynBytesTy f = false ∧ encodeBuiltin f = false := by
      have h (g : String) (hg : g.get 0 ≠ 'b') : bytesTy? g = none := if_neg (by
        rw [HoistConditional.prefix_first_ne_export _ _ (by decide) hg]; decide)
      rcases name with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, h _ (by decide), ?_, ?_⟩ <;> decide
    rw [bytesPure_call C Γ _ _ (by rcases name with rfl | rfl <;> decide)]
    simp only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, args, Bool.false_and, Bool.false_eq_true, if_false,
      pure_bind]
    cases found : lookupBy f C.funs with
    | none => rfl
    | some d =>
      rcases far with rfl | far
      · simp
      · have := far d found
        exact if_pos (by simpa using this)
  narrow := by
    have args := mapM_pass (F := narrowPure C unc Γ) l (·.2) (·.2) fun x hx => (each x hx).narrow
    rw [narrowPure_call, args]; rfl

/-- The passes at `f(…).push(a);`, from what they make of the operands. -/
private theorem push_prepared {f : String} (name : f = "f" ∨ f = callValueName)
    (l : List (RawExpr × RawExpr)) (each : ∀ x ∈ l, Pass C sc.unchecked Γ x.1 x.2)
    (far : l = [] ∨ Apart C f l.length) {a a' : RawExpr} (ha : Pass C sc.unchecked Γ a a')
    (word : bytesOf? C Γ a = none) (text : a.bytesLit? = none)
    (order : (pushOn (.call f (l.map (·.1))) a).mapExprsM (RawExpr.orderNamed sc.funs) =
      pure (pushOn (.call f (l.map (·.1))) a)) :
    Prepared C sc Γ (pushOn (.call f (l.map (·.1))) a) (pushOn (.call f (l.map (·.2))) a') := by
  have hr := call_pass name l each far
  have value : extRecv? C Γ (.call f (l.map (·.1))) = none := by
    unfold extRecv?
    rcases name with rfl | rfl <;> simp [synth, callValueName] <;> rfl
  generalize RawExpr.call f (l.map (·.1)) = r at *
  generalize RawExpr.call f (l.map (·.2)) = r' at *
  have ext : extMember? C Γ (.field r "push") = none := by simp [extMember?, value]
  have keep (n) : toBytesAt? C Γ n a a' = pure a' := by
    cases n <;> simp [toBytesAt?, toBytesAt, word, text]
  have callee : fnPure C Γ (.field r "push") = pure (.field r "push") := by
    rw [fnPure_field, if_neg (by decide)]; simp only [extMember?_match_eq, ext, hr.fn]; rfl
  refine ⟨_, pushOn r a, pushOn r' a', order, ?_, ?_, ?_⟩
  · simp only [RawStmt.mapExprsM, callee, ha.fn, List.mapM_cons, List.mapM_nil, pure_bind]; rfl
  · simp only [bytesStmt, RawStmt.mapExprsM, bytesPure_field C Γ r "push" (by decide), hr.bytes,
      ha.bytes, List.mapM_cons, List.mapM_nil, pure_bind, keep]; rfl
  · simp only [RawStmt.mapExprsM, narrowPure_field, hr.narrow, ha.narrow, List.mapM_cons,
      List.mapM_nil, pure_bind]; rfl

/-- `x[y]`, with `x` a `bytes32`; the passes turn it into `byteAt (.name "y")`. -/
def element : RawExpr := .index (.name "x") (.name "y")

private theorem word_bytes : bytesOf? C byteCtx (.name "x") = some 32 := by
  rw [bytesOf?_name]; simp [localBytes?, byteCtx, lookupBy, LocalTy.shape]

private theorem element_pass (unc : Bool) : Pass C unc byteCtx element (byteAt (.name "y")) where
  fn := by simp only [element, fnPure_index, (fnPure_other C byteCtx).2.1, pure_bind]
  ext := rfl
  bytes := by
    rw [element, bytesPure_index]
    simp only [(bytesPure_other C byteCtx).2.1, word_bytes, RawExpr.hasIncDec, RawExpr.any,
      pure_bind]; rfl
  narrow := by
    simp only [byteAt, narrowPure_call, List.mapM_cons, List.mapM_nil,
      (narrowPure_other C unc byteCtx).1, (narrowPure_other C unc byteCtx).2.1, pure_bind]

private theorem num_pass (unc : Bool) (n : Nat) : Pass C unc Γ (.num n) (.num n) :=
  ⟨(fnPure_other C Γ).1 n, rfl, (bytesPure_other C Γ).1 n, (narrowPure_other C unc Γ).1 n⟩

/-- `y++`, which no pass changes. -/
def bump : RawExpr := .incDec .postInc (.name "y")

/-- Ordering named arguments leaves a push alone, where `ordered` applies to both operands. -/
local macro "order_call " name:term : tactic => `(tactic| (
  simp only [RawStmt.mapExprsM, element, bump, List.map_cons, List.map_nil, List.mapM_cons,
    List.mapM_nil]
  rw [ordered $name, ordered $name]; · rfl
  all_goals
    intro F q call rest
    simp only [RawExpr.mapMFuel_succ, call, rest, fixed, pure_bind, List.mapM_cons, List.mapM_nil]))

/-- A test of two such elements: it is a `bool`, so the push converts nothing. -/
def test (e : RawExpr) : RawExpr := .binop .eqB e e

private theorem test_pass (unc : Bool) :
    Pass C unc byteCtx (test element) (test (byteAt (.name "y"))) where
  fn := by simp only [test, fnPure_binop, (element_pass unc).fn, pure_bind]
  ext := rfl
  bytes := by
    have element_bytes : bytesOf? C byteCtx element = some 1 := by
      rw [element, bytesOf?_index]; simp only [word_bytes]; rfl
    rw [test, bytesPure_binop]
    simp only [(element_pass unc).bytes, element_bytes, joinBytes, toBytesAt?, toBytesAt, pure_bind]
    rfl
  narrow := by
    simp only [test, narrowPure_binop, (element_pass unc).narrow, narrowWrapNode_eqB, pure_bind]

/-- **`getter` fails at the landed potential**, and `first` for `f`, at every contract and scope. At
`f(x[y]).push(0);`, `x` a `bytes32`, the passes turn `x[y]` into `uint8(#bytesIndex(x, y, 32))`,
which weighs seven units; the statement reserves one for `f`, and nine for `#callValue`. -/
theorem getter_fails (C : Contract) (sc : ElabScope) {f : String}
    (name : f = "f" ∨ f = callValueName) : ∃ args as,
      Prepared C sc byteCtx (pushOn (.call f args) (.num 0)) (pushOn (.call f as) (.num 0)) ∧
      stmtCost C sc (pushOn (.call f args) (.num 0)) ≤ callCost C sc f as ∧
      (f = "f" → ∃ g xs, .call g xs ∈ as ∧
        stmtCost C sc (pushOn (.call f args) (.num 0)) ≤ hoistCost C (.call g xs)) := by
  have u := sixteen_le_unit (C := C)
  have light : weight C element = 2 := rfl
  have heavy := byteAt_cost (C := C)
  have zero : charge C sc true (.num 0) = 1 := rfl
  have whole := hoistCost_le (C := C) (byteAt (.name "y"))
  have pass := element_pass (C := C) sc.unchecked
  have cost : f = "f" ∧ ElabCallHeight.cost f = 1 ∨
      f = callValueName ∧ ElabCallHeight.cost f = 9 := by
    rcases name with rfl | rfl <;> first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩
  obtain ⟨l, short, far⟩ := apart C f (element, byteAt (.name "y"))
  rcases short with rfl | rfl <;>
  · refine ⟨_, _, push_prepared name _ (by simpa using pass) far (num_pass _ 0)
      ((bytesOf?_other C byteCtx).1 0) rfl (by order_call name), ?_, fun h =>
      ⟨_, _, List.mem_cons_self, ?_⟩⟩
    · rw [push_cost, zero, call_weight, callReserve]
      unfold callCost; rw [call_weight, callReserve]
      simp only [List.map_cons, List.map_nil, weights, light, List.length_cons, List.length_nil]
      rcases cost with ⟨rfl, c⟩ | ⟨rfl, c⟩ <;> rw [c] <;> split <;> split <;>
        first | omega | exact absurd rfl (‹_ ∧ _›).1
    · subst h
      rw [push_cost, zero, call_weight, callReserve, if_neg (by decide),
        show ElabCallHeight.cost "f" = 1 from rfl]
      show _ ≤ hoistCost C (byteAt (.name "y"))
      simp only [List.map_cons, List.map_nil, weights, light, heavy]; omega

/-- **`pushed` fails at the landed potential**, for every contract and scope: the passes raise
the pushed argument of `f().push(x[y] == x[y]);` in the same way. -/
theorem pushed_fails (C : Contract) (sc : ElabScope) : ∃ b i,
    Prepared C sc byteCtx (pushOn (.call "f" []) (test element)) (pushOn (.call "f" []) b) ∧
    Requests C (Within C) b i ∧
    stmtCost C sc (pushOn (.call "f" []) (test element)) ≤ potential C i sc := by
  refine ⟨test (byteAt (.name "y")), .hoist (byteAt (.name "y")), push_prepared
    (.inl rfl) [] nofun (.inl rfl) (test_pass _) rfl rfl
    (by unfold test; order_call (Or.inl rfl)), .operand List.mem_cons_self (.call _ _), ?_⟩
  have u := sixteen_le_unit (C := C)
  have receiver : weight C (.call "f" []) = unit C * 1 + 0 + 0 := rfl
  have argument : charge C sc true (test element) = 4 + 2 := rfl
  rw [push_cost, receiver, argument]
  show _ ≤ hoistCost C (byteAt (.name "y"))
  rw [byteAt_cost]; omega

/-- **`pushed` also fails where the passes change nothing**: production hoists the whole pushed
call of `f().push(f(y++));`, while the statement charges a call of a declared function for its
arguments only (`root`). Here `f` returns no `bytesN`, which a push would convert. -/
theorem pushed_declared_fails (C : Contract) (sc : ElabScope) (Γ : ECtx)
    (declared : sc.funs.any (·.1 == "f") = true) (word : bytesOf? C Γ (.call "f" []) = none) :
    ∃ args, Prepared C sc Γ (pushOn (.call "f" []) (.call "f" args))
        (pushOn (.call "f" []) (.call "f" args)) ∧
      stmtCost C sc (pushOn (.call "f" []) (.call "f" args)) ≤ hoistCost C (.call "f" args) := by
  have pass : Pass C sc.unchecked Γ bump bump := by
    refine ⟨?_, rfl, ?_, ?_⟩
    · rw [bump, fnPure_incDec, (fnPure_other C Γ).2.1]; rfl
    · rw [bump, bytesPure_incDec, (bytesPure_other C Γ).2.1]; rfl
    · rw [bump, narrowPure_incDec, (narrowPure_other C _ Γ).2.1]; rfl
  have u := sixteen_le_unit (C := C)
  have receiver : weight C (.call "f" []) = unit C * 1 + 0 + 0 := rfl
  have cost (args : List RawExpr) (two : weights C args = 2) :
      stmtCost C sc (pushOn (.call "f" []) (.call "f" args)) ≤ hoistCost C (.call "f" args) := by
    have own : charge C sc true (.call "f" args) = 2 + weights C args := by
      unfold charge root; exact (if_neg (by decide)).trans ((if_pos rfl).trans (if_pos (.inr declared)))
    have whole : hoistCost C (.call "f" args) = unit C * 1 + 0 + weights C args := by
      unfold hoistCost; exact (if_neg (by simp [RawExpr.bytesLit?, bytesLitName])).trans (call_weight _ _)
    rw [push_cost, receiver, own, whole]; omega
  obtain ⟨l, short, far⟩ := apart C "f" (bump, bump)
  rcases short with rfl | rfl <;>
  exact ⟨_, push_prepared (.inl rfl) [] nofun (.inl rfl)
    (call_pass (.inl rfl) _ (by simpa using pass) far) word rfl
    (by order_call (Or.inl rfl)), cost _ rfl⟩

/-- The landed potential has no `ReceiverPushBounds`, whatever hoisting may return. -/
theorem not_receiverPushBounds (C : Contract) (R : RawExpr → RawExpr → Prop) :
    ¬ ReceiverPushBounds C R (potential C) := fun bounds =>
  let ⟨args, as, prep, high, _⟩ := getter_fails C {funs := []} (.inl rfl)
  Nat.not_lt.mpr high
    (bounds.getter _ args _ {funs := []} _ _ _ _ as _ prep (.getter rfl fun _ h => .inl h))

/-- `PushPaid` holds at `f().push(0);`, whatever the contract, scope and context. -/
theorem zero_paid (C : Contract) (sc : ElabScope) (Γ : ECtx) (r b : RawExpr)
    (prep : Prepared C sc Γ (pushOn (.call "f" []) (.num 0)) (pushOn r b)) :
    PushPaid C sc (stmtCost C sc (pushOn (.call "f" []) (.num 0))) b r := by
  have known := push_prepared (sc := sc) (.inl rfl) [] nofun (.inl rfl) (num_pass _ 0)
    ((bytesOf?_other C Γ).1 0) rfl (by order_call (Or.inl rfl))
  obtain ⟨_, _, _, h₁, h₂, h₃, h₄⟩ := prep
  obtain ⟨_, _, _, k₁, k₂, k₃, k₄⟩ := known
  cases h₁.symm.trans k₁; cases h₂.symm.trans k₂; cases h₃.symm.trans k₃; cases h₄.symm.trans k₄
  have := push_room (C := C) (sc := sc) (.call "f" []) (.num 0)
  have := callCost_lt_weight (C := C) (sc := sc) "f" []
  have : hoistCost C (.num 0) = 1 := rfl
  exact ⟨nofun, show callCost C sc "f" [] < _ by omega, by omega⟩

/-- info: 'Solidity.ElabKnotLaws.RankPotential.ReceiverPush.receiverPush_paid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms receiverPush_paid
/-- info: 'Solidity.ElabKnotLaws.RankPotential.ReceiverPush.not_receiverPushBounds' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_receiverPushBounds
end Solidity.ElabKnotLaws.RankPotential.ReceiverPush
