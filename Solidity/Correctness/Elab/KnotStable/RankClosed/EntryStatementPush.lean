import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedEntry
import Solidity.Correctness.Elab.KnotStable.RankClosed.ReasonTrailing
import Solidity.Correctness.Elab.KnotStable.RankClosed.ReservedOutputCharges
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementEmptyPushPopGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementPushPopReserve

/-! `b.push(…);` and `b.pop(…);` at the entry rank: the fields `receiverPush`, `pushValue`, `pushEmpty`,
`pushMany` and `pop` of `StatementCasesV2.StatementFamilies` at `rank V W q`, **from premises**.

`Asked` covers what the landed bounds of the five fields ask about. That a run asks for nothing else is
what those landed entries say, not this file. No request is a call statement (`Asked.no_call`).

* **The two earlier components.** `V` and `W` are the values of two schemes that suit (`Suits`: a head
  costs no more than its call, the names of `Written` are free, hoisting returns nothing costlier), or
  extensions of them at `tryCall` and all-gas sends (`Extends`). Neither rises at a request
  (`Components.le`), by `StatementPushPopReserve.asks_le`, whose premise `Suits.keeps` proves.
* **The last component** is a parameter `q`. `Last` asks that it drops where `V` and `W` tie, which is
  exactly what the requests in `Asked` need (`Components.drops_iff`). `Last.transfer` moves it to another `q`.
* **The fields**: `families`, from `Components`, `Last` and `WithinV2`. `receiverBounds` and `valueBounds`
  are inputs that `StatementClosed.Own` asks for; `StatementClosed.Open` takes the fields of `emptyBounds` whole.
* **The instance**: `entry_components`, at `RaisedEntry.entry` with reserve 1 at `leadV2` and reserve 3 at
  the sliced payment. `KeptBy C` meets both premises on the output relation (`keptBy_outputs`), so there
  `Last` is the only premise left (`entry_families`).
* **What `trailing C` leaves**: below these statements it drops exactly where `refined C` does
  (`trailing_iff`, `last_trailing`), as at a late copy (`copy_drops`). Given `Components`, `Last` fails for
  it at `x.push(f());` and `x.pop(f());`, for most declared `f`, if the passes keep `f()` and leave a
  receiver that is no call (`trailing_stuck`).

`Solidity.Goals.elabKernelTotal` is not proved here. -/
namespace Solidity.ElabKnotLaws.RankClosed.EntryStatementPush
open Semantics ElabV2 ElabV3 ElabAgree StatementLexLift
open ElabAgree.StmtDecreases (Prepared)
open ElabAgree.HoistCallTailDecreases (Requests Generated powerBlock)
open ElabAgree.ReceiverPushDecreases (getterCall hoistedFirst Received)
open AnyHoistV2 (WithinV2)
open DispatchReserve (Scheme Part scheme scheme_call roots value value_count value_payment weight_le)
open FreshCallValue (refined) open StatementPushPopReserve (Asks Keeps) open StatementCasesV2 (Always)
open RankPotential (weight weight_pos hoistCost)
open ReasonTrailing (trailing) open TryPushCodings (Written)

/-! ## The requests -/
/-- `b.m(args);`, for `m` one of `push` and `pop`. -/
abbrev own (m : String) (b : RawExpr) (args : List RawExpr) : RawStmt := .call (.field b m) args

/-- The receiver is no call, so production hoists it whole. -/
abbrev Plain (r : RawExpr) : Prop := ∀ g as, r ≠ .call g as

/-- The argument lists, written and prepared, at which the final arm calls a getter. -/
def Calls (m : String) (args args' : List RawExpr) : Prop :=
  args = [] ∧ args' = [] ∨ m = "push" ∧ (∃ a, args = [a]) ∧ ∃ a, args' = [a]

/-- The late copy of a storage argument of a getter. -/
abbrev lateCopy (T : RawTy) (y x : String) : Call := .stmt (.declMemory T y (some (.name x)))

/-- **The requests that the comparisons cover**, at the reader `sc` of the statement. `Γ` is a typing
context, `r` and `args'` are what the four passes leave. The guards are those of the landed bounds, except
that `PushValueBounds.pushed` also asks for a getter run that returned a storage array. -/
inductive Asked [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (m : String) (b : RawExpr)
    (args : List RawExpr) (sc : ElabScope) : Call → Prop
  /-- The late copy of `f(as).push(a);`: `ReceiverPushBoundsV2.late` has no guard. -/
  | copy {f as a} (T y x) : m = "push" → b = .call f as → args = [a] → Asked C R m b args sc (lateCopy T y x)
  /-- The late copy where the prepared receiver is a call. -/
  | late {Γ g as args'} (T y x) : Prepared C sc Γ (own m b args) (own m (.call g as) args') →
      C.evalOrder.binaryLeftToRight = true → (g = "constructor" ∨ sc.funs.any (·.1 == g) = true) →
      Asked C R m b args sc (lateCopy T y x)
  /-- Hoisting an argument of a getter call. -/
  | getterArgument {Γ g as args' e i} : Prepared C sc Γ (own m b args) (own m (.call g as) args') →
      e ∈ as → Requests C R e i → Asked C R m b args sc i
  /-- Hoisting any other receiver, and the arguments after it. -/
  | ordinary {Γ r args' e i} : Prepared C sc Γ (own m b args) (own m r args') → Plain r →
      e ∈ r :: args' → Requests C R e i → Asked C R m b args sc i
  /-- The getter call, at its hoisted arguments. -/
  | getter {Γ g as as' args'} : Prepared C sc Γ (own m b args) (own m (.call g as) args') →
      Calls m args args' → as'.length = as.length → HoistCallTailDecreases.Prepared R as as' →
      (args = [] → TailCodings.Aligned R as as') → Asked C R m b args sc (getterCall g as')
  /-- The getter call that hoisting another receiver returned. -/
  | hoistedGetter {Γ r args' g as} : Prepared C sc Γ (own m b args) (own m r args') →
      Calls m args args' → Plain r → R r (.call g as) → Asked C R m b args sc (getterCall g as)
  /-- The pushed argument after the getter call. -/
  | argument {Γ g as a i} : Prepared C sc Γ (own m b args) (own m (.call g as) [a]) →
      Calls m args [a] → Requests C R a i → Asked C R m b args sc i
  /-- The same after a hoisted receiver, where the argument is hoisted already. -/
  | hoistedArgument {Γ r a a' g as i} : Prepared C sc Γ (own m b args) (own m r [a]) →
      Calls m args [a] → Plain r → R r (.call g as) → R a a' → Requests C R a' i → Asked C R m b args sc i

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {m : String} {b : RawExpr}
  {args : List RawExpr} {sc : ElabScope} {i : Call}

/-- The statements for whose own `.callRet` an extension of `roots` may charge. -/
def runsSelf : RawStmt → Bool
  | .tryCall .. | .send _ _ _ _ true => true
  | _ => false

/-- A list read off statements is empty at every statement that hoisting writes, if it is empty at all
but the call statements and those of `runsSelf`. -/
theorem generated_none {β : Type} {x : RawStmt → List β}
    (none : ∀ s, runsSelf s = false → (∀ e as, s ≠ .call e as) → x s = [])
    {e : RawExpr} {s : RawStmt} (g : Generated R e s) : s.flatMapDeep x = [] := by
  cases g with
  | power _ _ _ _ _ hs | shortCircuit _ _ _ hs | ternary _ _ _ hs =>
    simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;>
      simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, none, runsSelf]
  | assign | opAssign => simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, none, runsSelf]

theorem requested_none {β : Type} {x : RawStmt → List β}
    (none : ∀ s, runsSelf s = false → (∀ e as, s ≠ .call e as) → x s = [])
    {e : RawExpr} {t : RawStmt} (q : Requests C R e (.stmt t)) : t.flatMapDeep x = [] := by
  generalize same : Call.stmt t = i at q
  induction q with
  | call | named => cases same
  | operand _ _ ih => exact ih same
  | generated g => cases same; exact generated_none none g

theorem Asked.none [FreshNames] {β : Type} {x : RawStmt → List β}
    (none : ∀ s, runsSelf s = false → (∀ e as, s ≠ .call e as) → x s = [])
    {t : RawStmt} (h : Asked C R m b args sc (.stmt t)) : t.flatMapDeep x = [] := by
  cases h with
  | copy | late => simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, none, runsSelf]
  | getterArgument _ _ q | ordinary _ _ _ q | argument _ _ q | hoistedArgument _ _ _ _ _ q =>
    exact requested_none none q

/-- A call statement, as a list. -/
def callOf : RawStmt → List RawStmt | .call f as => [.call f as] | _ => []

/-- **No request is a call statement or contains one**, so the last component may charge those more. -/
theorem Asked.no_call [FreshNames] {t : RawStmt} (h : Asked C R m b args sc (.stmt t)) :
    t.flatMapDeep callOf = [] :=
  h.none fun s _ other => by cases s <;> first | rfl | exact (other _ _ rfl).elim

/-- Every request but a late copy is one of `StatementPushPopReserve.Asks`, at the prepared statement. -/
theorem Asked.asks [FreshNames] (own' : m = "push" ∨ m = "pop") (h : Asked C R m b args sc i) :
    (∃ T y x, i = lateCopy T y x) ∨ ∃ Γ r args', Prepared C sc Γ (own m b args) (own m r args') ∧
      Asks C R sc (fun _ _ => True) m r args' i := by
  have calls {xs : List RawExpr} (c : Calls m args xs) : m = "push" ∧ xs.length ≤ 1 ∨ m = "pop" ∧ xs = [] :=
    c.elim (fun ⟨_, h⟩ => own'.imp (⟨·, h ▸ Nat.zero_le _⟩) (⟨·, h⟩))
      fun ⟨h, _, _, h'⟩ => .inl ⟨h, h' ▸ Nat.le_refl _⟩
  have push {a : RawExpr} (c : Calls m args [a]) : m = "push" := c.elim (fun h => nomatch h.2) (·.1)
  cases h with
  | copy T y x | late T y x => exact .inl ⟨T, y, x, rfl⟩
  | getterArgument p he q => exact .inr ⟨_, _, _, p, .argument rfl he q⟩
  | ordinary p plain he q => exact .inr ⟨_, _, _, p, .operand plain he q⟩
  | getter p c len out => exact .inr ⟨_, _, _, p, .result (x := .num 0) (calls c) (.getter len out)⟩
  | hoistedGetter p c plain to => exact .inr ⟨_, _, _, p, .result (calls c) (.value plain to to)⟩
  | @argument _ _ as _ _ p c q =>
    exact .inr ⟨_, _, _, p, .pushed (push c) rfl (.getter rfl fun _ h => .inl h) trivial q⟩
  | hoistedArgument p c plain to low q =>
    exact .inr ⟨_, _, _, p, .pushed (push c) rfl (.value plain to low) trivial q⟩

/-! ## The conditions on a component -/
/-- **What the comparisons use of a scheme** at `sc`: its form, that a head costs no more than the call,
that the names which the passes write are free, and that hoisting returns nothing costlier. -/
structure Suits (R : RawExpr → RawExpr → Prop) (S : ElabScope → Scheme) (p : Part) (sc : ElabScope) :
    Prop where
  form : ∃ c h, S sc = scheme c h p
  enter : ∀ f, (S sc).head f ≤ (S sc).w.call f
  free : ∀ f, Written f → (S sc).w.call f = 0
  keep : ∀ a a', R a a' → exprPotential (S sc).w a' ≤ exprPotential (S sc).w a

/-- **`V` is `value S`, but may charge more a statement that holds one of `runsSelf`**, by a list `more` of
further roots, such as the own `.callRet` of those two. -/
structure Extends (S : ElabScope → Scheme) (V : Call → ElabScope → Nat) : Prop where
  le : ∀ i sc, value S i sc ≤ V i sc
  same : ∃ more : RawStmt → List RawExpr, (∀ s, runsSelf s = false → more s = []) ∧
    ∀ i sc, (∀ s, i = .stmt s → s.flatMapDeep more = []) → V i sc = value S i sc

theorem Extends.refl (S : ElabScope → Scheme) : Extends S (value S) :=
  ⟨fun _ _ => Nat.le_refl _, fun _ => [], fun _ _ => rfl, fun _ _ _ => rfl⟩

variable {S : ElabScope → Scheme} {V : Call → ElabScope → Nat} {p : Part}

/-- **The facts about expression, call and head charges**: a scheme that suits meets `Keeps`. -/
theorem Suits.keeps [FreshNames] (h : Suits R S p sc) : Keeps C R S sc := by
  obtain ⟨⟨c, k, form⟩, enter, free, keep⟩ := h
  have call : (S sc).w.call = c := by rw [form]; exact funext fun f => (scheme_call f).1
  rw [call] at free
  have conditions := TryPushCodings.count_conditions free
  refine ⟨by rw [form]; exact DispatchReserve.scheme_light .., fun prep => ?_, fun {e i} q => ?_, keep, enter⟩
  · rw [form]
    cases p with
    | leading => exact PassCodings.prepared_peak conditions prep
    | payment => exact PassPaymentCharges.prepared_peak ⟨fun f h _ => free f h⟩ prep
  · have bare : value S i sc = value (fun _ => scheme c (fun _ => 0) p) i sc := by
      rcases StatementPushPopReserve.request_shape q with ⟨a, rfl⟩ | ⟨s, rfl, none⟩
      · rw [value, value, form]; cases p <;> rfl
      · rw [value, value, form, Scheme.weight, Scheme.weight, none]; cases p <;> rfl
    rw [bare]
    simp only [form] at keep ⊢
    cases p with
    | leading => rw [value_count (fun _ => c)]; exact TryPushCodings.requests_le conditions keep q
    | payment => rw [value_payment]; exact stays_nat_iff.mp (LoopPaymentCharges.requests_stays (sc := sc)
        (free _ (.fixed (by decide))) keep q)

/-- **No request rises** at a value of a scheme that suits, or at an extension of it. -/
theorem Suits.le [FreshNames] (ex : Extends S V) (h : Suits R S p sc) (own' : m = "push" ∨ m = "pop")
    (ask : Asked C R m b args sc i) : V i sc ≤ V (.stmt (own m b args)) sc := by
  obtain ⟨more, none, same⟩ := ex.same
  rw [same i sc (by rintro s rfl; exact ask.none fun s h _ => none s h)]
  refine Nat.le_trans ?_ (ex.le _ _)
  rcases ask.asks own' with ⟨T, y, x, rfl⟩ | ⟨_, _, _, prep, h'⟩
  · exact Nat.le_trans (DispatchReserve.capture_le (h.keeps (C := C)).light (args := [])
      ⟨.name x, T, y, .inr ⟨x, rfl⟩, .inr (.inl rfl)⟩) (Nat.zero_le _)
  · exact StatementPushPopReserve.asks_le h.keeps own' prep h'

/-! ## The comparison at the nested rank -/
/-- **The last premise**: `q` drops at each request where both earlier components tie. -/
def Last [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (V W q : Call → ElabScope → Nat)
    (m : String) (b : RawExpr) (args : List RawExpr) (sc : ElabScope) : Prop :=
  ∀ i, Asked C R m b args sc i → V i sc = V (.stmt (own m b args)) sc →
    W i sc = W (.stmt (own m b args)) sc → q i sc < q (.stmt (own m b args)) sc

/-- The nested rank of two components and a last one. -/
abbrev rank (V W q : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair V W) q

/-- The premises on the two earlier components `V` and `W`, of the schemes `S` and `T`. -/
structure Components (R : RawExpr → RawExpr → Prop)
    (S T : ElabScope → Scheme) (V W : Call → ElabScope → Nat) : Prop where
  leading : Extends S V ∧ ∀ sc, Suits R S .leading sc
  payment : Extends T W ∧ ∀ sc, Suits R T .payment sc

variable {T : ElabScope → Scheme} {W q q' : Call → ElabScope → Nat} [FreshNames]

/-- **Neither component rises at a request.** -/
theorem Components.le (P : Components R S T V W) (own' : m = "push" ∨ m = "pop")
    (h : Asked C R m b args sc i) :
    V i sc ≤ V (.stmt (own m b args)) sc ∧ W i sc ≤ W (.stmt (own m b args)) sc :=
  ⟨(P.leading.2 sc).le P.leading.1 own' h, (P.payment.2 sc).le P.payment.1 own' h⟩

/-- **Every request drops exactly if `Last` holds.** -/
theorem Components.drops_iff (P : Components R S T V W) (own' : m = "push" ∨ m = "pop") : (∀ i, Asked C R m b args sc i →
      WellFoundedRelation.rel (rank V W q i sc) (rank V W q (.stmt (own m b args)) sc)) ↔
    Last C R V W q m b args sc := by
  refine forall_congr' fun i => forall_congr' fun h => ?_
  have ⟨first, second⟩ := P.le own' h
  rw [rel_iff, Falls, rel_iff, falls_nat_iff, Prod.mk.injEq]
  omega

/-- **The transfer of the last component**, at the requests of the statement only: `carry` where the
request is no statement, `written` at a statement, which is no call statement and contains none. -/
theorem Last.transfer (h : Last C R V W q m b args sc)
    (carry : ∀ i, Asked C R m b args sc i → (∀ t, i ≠ .stmt t) →
      q i sc < q (.stmt (own m b args)) sc → q' i sc < q' (.stmt (own m b args)) sc)
    (written : ∀ t, Asked C R m b args sc (.stmt t) → t.flatMapDeep callOf = [] →
      q (.stmt t) sc < q (.stmt (own m b args)) sc →
      q' (.stmt t) sc < q' (.stmt (own m b args)) sc) : Last C R V W q' m b args sc := by
  intro i ask tie tie'; have low := h i ask tie tie'
  cases i <;> first | exact written _ ask ask.no_call low | exact carry _ ask (fun _ eq => nomatch eq) low

omit [FreshNames] in
/-- `trailing C` charges `b.m(args);` nothing on top of `refined C`. -/
theorem trailing_iff : trailing C i sc < trailing C (.stmt (own m b args)) sc ↔
    refined C i sc < refined C (.stmt (own m b args)) sc :=
  ReasonTrailing.drop_iff.trans ⟨fun h => h.elim id fun h => absurd h.2 (Nat.not_lt_zero _), .inl⟩

/-- **At `trailing C` the premise is the one at `refined C`**, so it settles no site where that ties. -/
theorem last_trailing : Last C R V W (trailing C) m b args sc ↔ Last C R V W (refined C) m b args sc := by
  simp only [Last, trailing_iff]

omit [FreshNames] in
/-- The late copy drops at `refined C` below `b.m(args);`, so also at `copy`. -/
theorem copy_drops (T : RawTy) (y x : String) :
    refined C (lateCopy T y x) sc < refined C (.stmt (own m b args)) sc := by
  refine (RefinedPotential.stmt_iff rfl).mpr (Nat.lt_of_lt_of_le ?_ (Nat.le_add_right _ _))
  have := weight_pos (C := C) b
  show 2 < 1 + max (max (1 + weight C b) _) 0; omega

/-! ## The five fields -/
omit [FreshNames] in
/-- A pass at a call statement gives one, without arguments only if there were none. -/
private theorem call_ok {F : RawExpr → Except String RawExpr} {e : RawExpr} {s : RawStmt}
    (h : (RawStmt.call e args).mapExprsM F = .ok s) : ∃ f xs, s = .call f xs ∧ (xs = [] → args = []) := by
  obtain ⟨f, _, h⟩ := StmtDecreases.bind_ok h; obtain ⟨xs, l, h⟩ := StmtDecreases.bind_ok h; cases h
  refine ⟨f, xs, rfl, fun none => ?_⟩
  cases args with
  | nil => rfl
  | cons a as =>
    rw [List.mapM_cons] at l
    obtain ⟨_, _, l⟩ := StmtDecreases.bind_ok l; obtain ⟨_, _, l⟩ := StmtDecreases.bind_ok l; cases l; cases none

/-- The passes leave no empty argument list where the statement has arguments. -/
theorem prepared_empty {Γ : ECtx} {e w : RawExpr} (prep : Prepared C sc Γ (.call e args) (.call w [])) :
    args = [] := by
  obtain ⟨_, _, _, h₁, h₂, h₃, h₄⟩ := prep
  obtain ⟨_, _, rfl, k₁⟩ := call_ok h₁; obtain ⟨_, _, rfl, k₂⟩ := call_ok h₂
  obtain ⟨_, mid, h₃⟩ := StmtDecreases.bind_ok h₃; obtain ⟨_, _, rfl, k₃⟩ := call_ok mid
  split at h₃
  all_goals first
    | (cases ‹RawStmt.call _ _ = _›; done)
    | (cases ‹RawStmt.call _ _ = RawStmt.call _ [_]›; obtain ⟨_, _, h₃⟩ := StmtDecreases.bind_ok h₃; cases h₃
       obtain ⟨_, _, eq, k₄⟩ := call_ok h₄; cases eq; cases k₄ rfl)
    | (cases h₃; obtain ⟨_, _, eq, k₄⟩ := call_ok h₄; cases eq; exact k₁ (k₂ (k₃ (k₄ rfl))))

omit [FreshNames] in
/-- Arguments prepared position by position are as many, and each is prepared. -/
theorem aligned_prepared {as as' : List RawExpr} (h : TailCodings.Aligned R as as') :
    as'.length = as.length ∧ HoistCallTailDecreases.Prepared R as as' := by
  induction h with
  | nil => exact ⟨rfl, nofun⟩
  | cons head _ ih =>
    refine ⟨congrArg (· + 1) ih.1, fun x hx => (List.mem_cons.mp hx).elim (fun eq => ?_) fun hx =>
      (ih.2 x hx).imp (.tail _) fun ⟨a, ha, out⟩ => ⟨a, .tail _ ha, out⟩⟩
    subst eq; exact head.elim (fun eq => .inl (eq ▸ .head _)) fun out => .inr ⟨_, .head _, out⟩

/-- What is hoisted before the final arm of a push of one argument. -/
theorem Asked.first {Γ : ECtx} {r x e : RawExpr} (prep : Prepared C sc Γ (own m b args) (own m r [x]))
    (he : e ∈ hoistedFirst x r) (q : Requests C R e i) : Asked C R m b args sc i := by
  by_cases call : ∃ g as, r = .call g as
  · obtain ⟨g, as, rfl⟩ := call; exact .getterArgument prep he q
  · have plain : Plain r := fun g as eq => call ⟨g, as, eq⟩
    refine .ordinary prep plain ?_ q
    cases r <;> first | exact he | exact (plain _ _ rfl).elim

/-- The getter call of a push of one argument, and that argument after it. -/
theorem Asked.received {Γ : ECtx} {r x x' : RawExpr} {g : String} {as : List RawExpr}
    (prep : Prepared C sc Γ (own m b args) (own m r [x])) (calls : Calls m args [x]) (some : args ≠ [])
    (got : Received R x r g as x') :
    Asked C R m b args sc (getterCall g as) ∧ ∀ i, Requests C R x' i → Asked C R m b args sc i := by
  cases got with
  | getter len out => exact ⟨.getter prep calls len out fun none => (some none).elim, fun _ q => .argument prep calls q⟩
  | value plain to low =>
    exact ⟨.hoistedGetter prep calls plain to, fun _ q => .hoistedArgument prep calls plain to low q⟩

/-- The five fields of `StatementCasesV2.StatementFamilies`, at a potential `μ`. -/
def Fields {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
    (C : Contract) (μ : Call → ElabScope → α) : Prop :=
  (∀ f as a, Always C μ (.call (.field (.call f as) "push") [a])) ∧
  (∀ b a, (∀ f as, b ≠ .call f as) → Always C μ (.call (.field b "push") [a])) ∧
  (∀ b, Always C μ (.call (.field b "push") [])) ∧
  (∀ b a a' args, Always C μ (.call (.field b "push") (a :: a' :: args))) ∧
  ∀ b args, Always C μ (.call (.field b "pop") args)

section Fields
variable (P : Components R S T V W)
include P

/-- The bounds of `b.push();` and `b.pop(…);`. -/
theorem emptyBounds (own' : m = "push" ∨ m = "pop") (last : ∀ sc, Last C R V W q m b args sc) :
    StatementEmptyPushPopGeneralOrder.Bounds C R (rank V W q) (own m b args) m :=
  have drop sc := (P.drops_iff own').mpr (last sc)
  { callArgument := fun sc _ _ _ _ prep _ ha i q => drop sc i (.getterArgument prep ha q)
    lateCopy := fun sc _ _ _ _ prep order known T y x => drop sc _ (.late T y x prep order known)
    callGetter := fun sc _ _ _ _ prep same => drop sc _ (.getter prep (.inl ⟨prepared_empty prep, rfl⟩)
      (aligned_prepared same).1 (aligned_prepared same).2 fun _ => same)
    ordinary := fun sc _ _ _ prep plain i h =>
      h.elim (fun q => drop sc i (.ordinary prep plain (.head _) q)) fun ⟨_, ha, q⟩ => drop sc i (.ordinary prep plain (.tail _ ha) q)
    ordinaryGetter := fun sc _ _ _ _ prep plain to =>
      drop sc _ (.hoistedGetter prep (.inl ⟨prepared_empty prep, rfl⟩) plain to) }

/-- The bounds of `f(as).push(a);`. -/
theorem receiverBounds (last : ∀ f as a sc, Last C R V W q "push" (.call f as) [a] sc) :
    ReceiverPushDecreasesV2.ReceiverPushBoundsV2 C R (rank V W q) :=
  have drop f as a sc := (P.drops_iff (.inl rfl)).mpr (last f as a sc)
  have got {f as a sc} {Γ : ECtx} {r x x' : RawExpr} {g as'} (prep : Prepared C sc Γ _ (own "push" r [x])) :=
    Asked.received (R := R) (x' := x') (g := g) (as := as') prep
      (.inr ⟨rfl, ⟨a, rfl⟩, x, rfl⟩ : Calls "push" [a] [x]) nofun (b := .call f as) (sc := sc)
  ⟨fun f as a sc _ _ _ prep _ he i q => drop f as a sc i (.first prep he q),
    fun f as a sc T y x => drop f as a sc _ (.copy T y x rfl rfl rfl),
    fun f as a sc _ _ _ _ _ _ prep h => drop f as a sc _ (got prep h).1,
    fun f as a sc _ _ _ _ _ _ prep h i q => drop f as a sc i ((got prep h).2 i q)⟩

variable [DecidableRel (WellFoundedRelation.rel (α := (Nat × Nat) × Nat))]
/-- The bounds of `b.push(a);`. -/
theorem valueBounds (a : RawExpr) (last : ∀ sc, Last C R V W q "push" b [a] sc) :
    StatementPushValueGeneralOrder.PushValueBounds C R (rank V W q) b a :=
  have drop sc := (P.drops_iff (.inl rfl)).mpr (last sc)
  ⟨fun sc _ _ _ prep _ he i q => drop sc i (.first prep he q),
    fun sc _ _ _ _ prep order known T y x => drop sc _ (.late T y x prep order known),
    fun sc _ _ _ _ _ _ prep h =>
      drop sc _ (Asked.received prep (.inr ⟨rfl, ⟨a, rfl⟩, _, rfl⟩) nofun h).1,
    fun sc _ _ _ _ _ _ prep h _ _ _ _ _ _ _ i q =>
      drop sc i ((Asked.received prep (.inr ⟨rfl, ⟨a, rfl⟩, _, rfl⟩) nofun h).2 i q)⟩

/-- **The five fields together**, as `StatementFamilies` states them. -/
theorem families (out : WithinV2 C R (rank V W q))
    (last : ∀ m b args sc, m = "push" ∨ m = "pop" → Last C R V W q m b args sc) :
    Fields C (rank V W q) :=
  have drop {b args sc} := (P.drops_iff (.inl rfl)).mpr (last "push" b args sc (.inl rfl))
  ⟨ReceiverPushDecreasesV2.receiverPushV2 (receiverBounds P fun _ _ _ _ => last _ _ _ _ (.inl rfl)) out,
    fun b a plain => StatementPushValueGeneralOrder.pushValue out b a plain
      (valueBounds P a fun _ => last _ _ _ _ (.inl rfl)),
    StatementEmptyPushPopGeneralOrder.pushEmpty out fun _ =>
      emptyBounds P (.inl rfl) fun _ => last _ _ _ _ (.inl rfl),
    fun b a a' args sc st memo => StatementPushManyGeneralOrder.pushMany out b a a' args sc st memo
      (fun _ _ _ _ _ prep _ he i q => drop i (.getterArgument prep he q))
      (fun _ _ _ _ _ prep order known T y x => drop _ (.late T y x prep order known))
      fun _ _ _ _ plain prep _ hx i q => drop i (.ordinary prep plain hx q),
    StatementEmptyPushPopGeneralOrder.pop out fun _ _ =>
      emptyBounds P (.inr rfl) fun _ => last _ _ _ _ (.inr rfl)⟩
end Fields

/-! ## The entry scheme -/
omit [FreshNames] in
/-- `leadV2` is free at the names that the passes write. -/
theorem lead_free {f : String} (h : Written f) : DecodeDeclaredSlice.leadV2 sc f = 0 :=
  (DecodeDeclaredSlice.leadV2_other fun coder => PassCodings.coding_unwritten h (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at coder
    rcases coder with rfl | rfl | rfl <;> decide)).trans
      (LeadingCount.lead_other (PassCodings.coding_unwritten h))

omit [FreshNames] in
/-- **The entry scheme suits** wherever the charge is free at the names that the passes write and hoisting
returns nothing costlier. No bound of the charge by the reserve is needed. -/
theorem entry_suits {r : Nat} {u : ElabScope → String → Nat} (free : ∀ f, Written f → u sc f = 0)
    (keep : ∀ a a', R a a' → exprPotential (RaisedEntry.entry r u p sc).w a' ≤
      exprPotential (RaisedEntry.entry r u p sc).w a) : Suits R (RaisedEntry.entry r u p) p sc where
  form := ⟨_, _, rfl⟩
  enter f := Nat.le_of_eq (RaisedEntry.enter f)
  free f h := by
    rw [RaisedEntry.entry, (scheme_call f).1]
    exact (if_neg (RaisedEntry.raised_written h)).trans (free f h)
  keep := keep

/-- The leading scheme of the final common rank: `leadV2` with a reserve of one. -/
noncomputable abbrev leading : ElabScope → Scheme := RaisedEntry.entry 1 DecodeDeclaredSlice.leadV2 .leading

/-- **What hoisting returns costs no more** at either scheme. -/
def OutputsKeep (R : RawExpr → RawExpr → Prop) : Prop := ∀ sc a a', R a a' →
  exprPotential (leading sc).w a' ≤ exprPotential (leading sc).w a ∧
    exprPotential (RaisedEntry.payment sc).w a' ≤ exprPotential (RaisedEntry.payment sc).w a

/-- What hoisting returns: nothing heavier, and nothing costlier at either scheme. -/
def KeptBy (C : Contract) (e a : RawExpr) : Prop := RankPotential.Within C e a ∧ ∀ sc,
  exprPotential (leading sc).w a ≤ exprPotential (leading sc).w e ∧
    exprPotential (RaisedEntry.payment sc).w a ≤ exprPotential (RaisedEntry.payment sc).w e

/-- **`KeptBy C` meets both premises on the output relation**, at every rank. -/
theorem keptBy_outputs {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
    (C : Contract) (μ : Call → ElabScope → α) : OutputsKeep (KeptBy C) ∧ WithinV2 C (KeptBy C) μ := by
  have written (f) (h : OutputCodings.Silent f) : Written f := h.elim (.primitive <| .inr <| .inl ·)
    (·.elim (fun lit => lit ▸ .fixed (by decide)) (.primitive <| .inl ·))
  have apart (sc f h) := RaisedEntry.raised_written (sc := sc) (written f h)
  have pay (sc) := ReservedOutputCharges.charge_transfer (RaisedEntry.Raised sc) 3
    (SlicePayment.sliced LoopPayment.hoistWeights.call) LoopPayment.hoistWeights.call (apart sc)
    (fun f h => Nat.le_antisymm (by rw [OutputsPaymentCharges.sliced_silent f h]; exact Nat.zero_le _)
      (OutputsPaymentCharges.sliced_landed f)) OutputsPaymentCharges.sliced_landed
  exact ⟨fun sc _ _ h => h.2 sc, OutputRelation.outputsWithin_scoped (ElabV3.weightedRank C μ) C _ _
    (fun sc f h => (if_neg (apart sc f h)).trans (lead_free (written f h)))
    (fun sc => (pay sc).1) fun sc => (pay sc).2⟩

omit [FreshNames] in
/-- **The instance**: the leading and the payment component at the entry scheme, or extensions of them. -/
theorem entry_components (keep : OutputsKeep R)
    (first : Extends leading V) (second : Extends RaisedEntry.payment W) :
    Components R leading RaisedEntry.payment V W where
  leading := ⟨first, fun sc => entry_suits (fun _ => lead_free) fun a a' o => (keep sc a a' o).1⟩
  payment := ⟨second, fun sc => entry_suits (fun f h => if lit : f = bytesLitName then
    lit ▸ (by decide) else PassPaymentCharges.sliced_free.free f h lit) fun a a' o => (keep sc a a' o).2⟩

/-- **The five fields at the entry rank, from the last component alone.** -/
theorem entry_families [DecidableRel (WellFoundedRelation.rel (α := (Nat × Nat) × Nat))]
    (last : ∀ m b args sc, m = "push" ∨ m = "pop" →
      Last C (KeptBy C) (value leading) (value RaisedEntry.payment) q m b args sc) :
    Fields C (rank (value leading) (value RaisedEntry.payment) q) :=
  have kept := keptBy_outputs C (rank (value leading) (value RaisedEntry.payment) q)
  families (entry_components kept.1 (.refl _) (.refl _)) kept.2 last

/-! ## A site that `trailing C` does not settle -/
/-- **`Last` fails at `trailing C`** at `x.push(f());` and `x.pop(f());`, request `.hoist (f())` of the
constructor `ordinary`, for a declared `f`, if the passes keep the argument and leave a receiver that is
no call. Both earlier components tie there. -/
theorem trailing_stuck (P : Components R S T V W) {Γ : ECtx} {x f : String} {r : RawExpr}
    (hm : m = "push" ∨ m = "pop") (declared : sc.funs.any (·.1 == f) = true)
    (other : f ∉ [callValueName, bytesLitName, "address"])
    (prep : Prepared C sc Γ (own m (.name x) [.call f []]) (own m r [.call f []])) (plain : Plain r) :
    ¬ Last C R V W (trailing C) m (.name x) [.call f []] sc := by
  intro last; have ask : Asked C R m (.name x) [.call f []] sc (.hoist (.call f [])) :=
    .ordinary prep plain (.tail _ (.head _)) (.call f [])
  have tie {S V p} (ex : Extends S V) (suits : Suits R S p sc) :
      V (.stmt (own m (.name x) [.call f []])) sc ≤ V (.hoist (.call f [])) sc := by
    obtain ⟨_, _, form⟩ := suits.form
    have bare : roots (own m (.name x) [.call f []]) = [] := by rcases hm with rfl | rfl <;> simp [roots, builtinMember]
    obtain ⟨more, none, same⟩ := ex.same
    rw [same _ _ (by rintro _ ⟨⟩; rw [RawStmt.flatMapDeep_eq, none _ rfl]; rfl)]
    refine DispatchReserve.Fits.value ⟨rfl, weight_le.mpr ⟨fun e he => Nat.le_trans ?_ (ex.le _ _),
      by rw [bare]; exact Nat.zero_le _, nofun⟩⟩
    rcases List.mem_cons.mp he with rfl | he
    · rw [form]; cases p <;> exact Nat.zero_le _
    · cases List.mem_singleton.mp he; exact Nat.le_refl _
  have low := trailing_iff.mp (last _ ask
    (Nat.le_antisymm (P.le hm ask).1 (tie P.leading.1 (P.leading.2 sc)))
    (Nat.le_antisymm (P.le hm ask).2 (tie P.payment.1 (P.payment.2 sc))))
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
  have low := (RefinedPotential.stmt_iff rfl).mp low
  have cost : RankPotential.stmtCost C sc (own m (.name x) [.call f []]) = 3 := by
    show 1 + max (max (1 + 1) (max (RankPotential.charge C sc true (.call f [])) 0)) 0 = 3
    rw [RankPotential.charge, if_neg (by simp [other]), RankPotential.root, if_pos rfl, if_pos (.inr declared)]; rfl
  have high : 8 ≤ hoistCost C (.call f []) := by
    have := RankPotential.unit_le_reserve (C := C) f 0
    simp only [hoistCost, weight, RankPotential.weights, List.length_nil, RankPotential.unit] at *
    split <;> omega
  rw [show RefinedPotential.slack (.hoist (.call f [])) sc = 0 from if_neg fun h => other.1 h.1] at low
  change hoistCost C (.call f []) < RankPotential.stmtCost C sc _ + 0 at low; omega

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementPush.entry_families' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_families
end Solidity.ElabKnotLaws.RankClosed.EntryStatementPush
