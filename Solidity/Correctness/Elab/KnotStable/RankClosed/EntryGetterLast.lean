import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementPush
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryPushLast
/-! The last component of the final common rank at the getter receivers of `b.push(…);` and `b.pop(…);`: a charge
on top of any base `t`, in place of the drop that `EntryPushLast.getter_stuck` shows missing at `refined C`.

`last B t` adds `1 + B s` for the costliest statement `s` of that form in a request, and nothing elsewhere.

* **The drop.** `getter_drops`: at every request of `Getter`, tied or not, for every contract and `FreshNames`. All
  that is asked of `t` is `Capped`: `B` bounds it there. `Getter` has the sites of `EntryPushLast.Site` but `argument`.
* **The bound.** `ceiling C s` bounds the weight of all that the four passes leave of `s`, in every scope and context
  (`prepared_ceiling`). So a base below a monotone function of `potential C` is `Capped`, if hoisting returns nothing
  heavier (`capped`), as `trailing C`, which gives `component C` for the final rank (`trailing_capped`).
* **`Last`.** `kept_last` has it through `last_of`, where the passes keep the statement light. `owed` fails at the
  request of `getter_stuck`, so `site_last` and `asked_last` take it from the drops. They leave the hoist of a
  pushed or popped argument (`x.push(f());`) to the premise `Arguments`, which is not proved here.
* **The fields.** `entry_fields`, at the entry rank: `pushEmpty`, and under `Arguments` `receiverPush` and `pop`.
* **The transfer.** `transfer_iff` is the exact condition for a drop of `t` to stay one. The charge does not rise to
  a request of an expression (`charge_request`), to what a capture or a dispatch of a call writes (`dispatch_charge`,
  `chain_charge`) or into a block (`nested_charge`).
* **Not treated.** The charge rises where `unchecked` turns `b.push() += v;` into `b.push(v);` (`wrapped_iff` is the
  condition there), and it is not compared across the rewriting of `unchecked { … }` or the lowering of a loop.
* **The ties and the runs.** At `f(x[y] == b).push();` both entry components tie at the getter call of the prepared
  argument, for every `f` (`entry_ties`). A run asks for that call where `f` is a function value (`value_unhoisted`).
  Otherwise the runs evaluated below hoist the argument first, and ask for the hoist of `uint8(#bytesIndex(x, y, 32))`.

`Solidity.Goals.elabKernelTotal` is not proved here. -/
namespace Solidity.ElabKnotLaws.RankClosed.EntryGetterLast
open Semantics ElabV2 ElabV3 ElabAgree RankPotential FreshCallValue
open ElabAgree.StmtDecreases (Prepared)
open ElabAgree.HoistCallTailDecreases (Requests)
open ElabAgree.ReceiverPushDecreases (getterCall)
open LoopPreparationPeak (Keeps ArgsLE Constructors ByteCasts ByteTerms FunctionTerms fnPure_keep bytesPure_keep toBytesAt_keep)
open ElabNarrowBounds (obs_pure obs_any)
open ElabCallHeight (height heights cost)
variable {C : Contract} {sc : ElabScope} {e : RawExpr} {f : String} {as bs : List RawExpr}
mutual
/-- The largest number of arguments of a call of `#callValue`, or of labels of named members, in an expression. -/
def wide : RawExpr → Nat
  | .num _ | .name _ | .bool _ | .env _ => 0
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => wide a
  | .index a b | .binop _ a b | .assign a b | .opAssign _ a b => max (wide a) (wide b)
  | .ternary a b c | .modular _ a b c => max (wide a) (max (wide b) (wide c))
  | .call f as => max (if f = callValueName then as.length else 0) (wides as)
  | .named _ ns as => max ns.length (wides as)
  | .tuple as => wides as
def wides : List RawExpr → Nat
  | [] => 0
  | a :: as => max (wide a) (wides as)
end
private theorem wides_le {n : Nat} : wides as ≤ n ↔ ∀ a ∈ as, wide a ≤ n := by
  induction as <;> simp_all [wides, Nat.max_le]
private theorem written (h : TryPushCodings.Written f) : ¬ f = callValueName :=
  fun eq => DispatchReserve.callable_written _ h (.inl eq)
local macro "free" : tactic => `(tactic|
  first | exact .type _ _ | exact .mark _ | exact .bytePrefix _ | exact .primitive ‹_› | (refine .fixed ?_; decide))
/-- Reduce to the variables: no written call is one of `#callValue`. -/
local macro "narrowed" : tactic => `(tactic| (simp (disch := free) only [wide, wides, written, if_false]; try omega))
private theorem args_le (h : ArgsLE wide bs as) : wides bs ≤ wides as ∧ bs.length = as.length := by
  induction h <;> simp only [wides, List.length_cons] <;> first | omega | simp
private theorem constructors : Constructors wide := by
  constructor
  case call | named | tuple => intros; rename_i h; have := args_le h; simp only [wide, this.2] at *; omega
  all_goals intros; simp only [wide] at *; omega
private theorem casts : ByteCasts wide := by constructor <;> intros <;> (try unfold widenBytes) <;> narrowed
private theorem maps {F : RawExpr → Except String RawExpr} (run : as.mapM F = .ok bs)
    (keep : ∀ a ∈ as, ∀ b, F a = .ok b → wide b ≤ wide a) : wides bs ≤ wides as ∧ bs.length = as.length := by
  induction as generalizing bs with
  | nil => cases run; exact ⟨Nat.le_refl _, rfl⟩
  | cons a as ih =>
    rw [List.mapM_cons] at run; obtain ⟨b, hb, run⟩ := bind_ok run; obtain ⟨cs, hs, run⟩ := bind_ok run
    cases run; have := keep a (.head _) b hb; have := ih hs fun x hx => keep x (.tail _ hx)
    simp only [wides, List.length_cons]; omega
/-- A pass by fuel keeps `wide` if its step does; so does putting named arguments in order. -/
private theorem fuel_keep {F : RawExpr → Except String RawExpr} (keep : Keeps wide F) (fuel : Nat) (e out : RawExpr)
    (run : e.mapMFuel F fuel = .ok out) : wide out ≤ wide e := by
  induction fuel generalizing e out with
  | zero => cases run
  | succ fuel ih =>
    rw [RawExpr.mapMFuel_succ] at run; obtain ⟨mid, hm, run⟩ := bind_ok run
    apply Nat.le_trans ?_ (keep _ _ hm); cases mid <;> simp only [] at run
    all_goals
      repeat' first
        | (obtain ⟨b, hb, run⟩ := bind_ok run; have := ih _ _ hb)
        | (obtain ⟨bs, hs, run⟩ := bind_ok run; obtain ⟨_, len⟩ := maps hs fun a _ b => ih a b)
      cases run; simp only [wide] at *; (try rw [len]); omega
private theorem order_keep : Keeps wide (RawExpr.orderNamed sc.funs) := by
  intro e out run; unfold RawExpr.orderNamed at run; refine fuel_keep (fun a b hb => ?_) _ e out run
  cases a <;> simp only [] at hb
  case named f ns as =>
    have pick (ps : List String) : wides (ps.map fun p => (lookupBy p (ns.zip as)).getD (.num 0)) ≤ wides as :=
      wides_le.2 fun a ha => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha; cases hl : lookupBy p (ns.zip as)
        · exact Nat.zero_le _
        · exact wides_le.1 (Nat.le_refl _) _ (List.of_mem_zip (lookupBy_eq_some_mem hl)).2
    (repeat' first | simp only [pure_bind] at hb | split at hb) <;> cases hb <;> try exact Nat.le_refl _
    have len : ns.length = ‹FunDecl›.params.length := by simp_all
    have := pick (‹FunDecl›.params.map (·.1))
    simp only [wide, List.length_map, len] at *; split <;> omega
  all_goals (repeat' first | simp only [pure_bind] at hb | split at hb) <;> cases hb <;>
    first | exact Nat.le_refl _ | (simp only [wide, wides]; omega)
variable [FreshNames] {Γ : ECtx}
private theorem functions : FunctionTerms C Γ wide := by
  constructor
  case receiver =>
    intro e r f hm; unfold extMember? extRecv? at hm; repeat' split at hm
    all_goals simp only [Option.map_some, Option.map_none, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hm
    all_goals obtain ⟨rfl, rfl⟩ := hm; narrowed
  case project => intro m e _; dsimp only; split <;> narrowed
  case cast =>
    intro T a b run
    rcases FreshBounds.encodeCallArg_primitive run with rfl | ⟨rfl, _⟩ <;> first | exact Nat.le_refl _ | narrowed
  all_goals intros; narrowed
private theorem bytesTerms : ByteTerms C Γ wide := by
  constructor
  case fixed =>
    intro f n o a out _ run; cases lit : o.bytesLit? <;> simp only [lit, pure_bind] at run
    case some => obtain ⟨_, _, run⟩ := bind_ok run; cases run; exact Nat.zero_le _
    split at run <;> cases run <;> (repeat' split) <;> first | (unfold widenBytes; narrowed; done) | narrowed
  case byteIndex => intro n b i y run; unfold bytesAt at run; (repeat' split at run) <;> cases run <;> narrowed
  all_goals intros; narrowed
private theorem node_keep (unc : Bool) (e : RawExpr) : ElabNarrowBounds.Obs (narrowWrapNode C unc Γ e) (wide · ≤ wide e) := by
  unfold narrowWrapNode; dsimp only
  repeat' first
    | cases ‹RawExpr.binop _ _ _ = .binop .shl _ _› | with_reducible exact obs_pure (Nat.le_refl _)
    | (with_reducible refine obs_pure ?_; (repeat' split) <;> narrowed; done) | (intro _ run; cases run; done)
    | rw [pure_bind] | with_reducible refine iteInduction (motive := (ElabNarrowBounds.Obs · _)) (fun _ => ?_) fun _ => ?_
    | with_reducible refine obs_any fun _ => ?_ | split
private theorem narrow_keep (unc : Bool) (e out : RawExpr) (run : narrowPure C unc Γ e = .ok out) :
    wide out ≤ wide e := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) (b : RawExpr) (hb : narrowPure C unc Γ a = .ok b) := narrow_keep unc a b hb
  obtain ⟨num, name, bool, env, tuple, assign, opAssign⟩ := narrowPure_other C unc Γ
  cases e <;> simp only [RawExpr.nodes] at ih
  all_goals simp only [num, name, bool, env, tuple, assign, opAssign, narrowPure_binop, narrowPure_unop, narrowPure_field,
    narrowPure_index, narrowPure_ternary, narrowPure_incDec, narrowPure_newArr, narrowPure_call, narrowPure_modular,
    narrowPure_named] at run
  case' index a k =>
    replace run : (do pure (RawExpr.index (← narrowPure C unc Γ a) (← narrowPure C unc Γ k))) = Except.ok out := by
      repeat' split at run
      · exact (bind_ok run).choose_spec.2
      all_goals simpa only [pure_bind] using run
  all_goals
    repeat' first
      | (obtain ⟨b, hb, run⟩ := bind_ok run; have := ih _ (by omega) b hb)
      | (obtain ⟨bs, hs, run⟩ := bind_ok run
         obtain ⟨_, len⟩ := maps hs fun a ha b hb => ih a (by have := RawExpr.nodes_lt_of_mem ha; omega) b hb)
    first
      | (refine Nat.le_trans (node_keep unc _ _ run) ?_; simp only [wide] at *; omega)
      | (cases run; simp only [wide] at *; (try rw [len]); omega)
termination_by e.nodes
omit [FreshNames] in
/-- **Weight against height**: the factor is constant but for the arguments of `#callValue`. -/
private theorem weighs (C : Contract) (g : Nat) :
    (∀ e, 3 * unit C + 28 + (C.structFields callValueName).length + wide e ≤ g → weight C e ≤ g * height e) ∧
    ∀ as, 3 * unit C + 28 + (C.structFields callValueName).length + wides as ≤ g → weights C as ≤ g * heights as := by
  have reserve (f : String) (n : Nat) (h : unit C + (if f = callValueName then n else 0) ≤ g) :
      callReserve C f n ≤ g * cost f := by
    have pos : 0 < cost f := by unfold cost; split <;> first | decide | (split <;> decide)
    have := Nat.mul_le_mul_right (cost f) h
    have := Nat.le_mul_of_pos_right (if f = callValueName then n else 0) pos
    rw [Nat.add_mul] at *; unfold callReserve; omega
  apply wide.mutual_induct <;> intros
  case case15 f as ih h =>
    simp only [wide] at h; have := ih (by omega); have := reserve f as.length (by omega)
    simp only [weight, height, Nat.mul_add]; omega
  case case16 f _ as ih h =>
    simp only [wide] at h; have := ih (by omega)
    have := reserve f (C.structFields f).length (by split <;> first | (subst_vars; omega) | omega)
    simp only [weight, height, Nat.mul_add]; omega
  all_goals
    have (op : BinOp) : binary C op ≤ 2 * unit C + 24 := by unfold binary; split <;> (try split) <;> omega
    simp only [wide, wides, weight, weights, height, heights, Nat.mul_add, ← Nat.mul_max_mul_left] at *
    first | omega | (rename_i op _ _ _ _ _; have := this op; omega)
omit [FreshNames] in
private theorem mapped {F : RawExpr → Except String RawExpr} (keep : Keeps wide F) {s out : RawStmt} {n : Nat}
    (run : s.mapExprsM F = .ok out) (low : ∀ x ∈ s.exprs, wide x ≤ n) : ∀ y ∈ out.exprs, wide y ≤ n := fun y hy => by
  simpa using RawStmt.mapExprsM_own_bound F s out run y hy wide 1 0 n (Nat.le_refl _) low (by simpa using keep)
private theorem bytes_own {s out : RawStmt} {n : Nat} (run : bytesStmt C Γ s = .ok out)
    (low : ∀ x ∈ s.exprs, wide x ≤ n) : ∀ y ∈ out.exprs, wide y ≤ n := by
  unfold bytesStmt at run; obtain ⟨mid, step, run⟩ := bind_ok run
  have kept := mapped (bytesPure_keep constructors casts bytesTerms) step low
  split at run
  case h_5 => cases run; exact kept
  all_goals
    obtain ⟨v, cast, run⟩ := bind_ok run; cases run
    have := toBytesAt_keep casts _ _ _ _ cast
    simp only [RawStmt.exprs, List.forall_mem_cons] at kept ⊢; grind
/-- The factor of weight against height. -/
def factor (C : Contract) (n : Nat) : Nat := 3 * unit C + 28 + (C.structFields callValueName).length + n
/-- **A bound on the weights of what the passes leave of a statement.** -/
def ceiling (C : Contract) (s : RawStmt) : Nat := factor C (wides s.exprs) * (2112 * heights s.exprs + 110)
/-- **The four passes leave no expression above it**, in every scope and context. -/
theorem prepared_ceiling {s s' : RawStmt} (prep : Prepared C sc Γ s s') : ∀ e ∈ s'.exprs, weight C e ≤ ceiling C s := by
  obtain ⟨s₁, s₂, s₃, h₁, h₂, h₃, h₄⟩ := prep; intro e he
  have low := mapped (narrow_keep _) h₄ (bytes_own h₃ (mapped (fnPure_keep constructors casts functions) h₂
    (mapped order_keep h₁ (wides_le.1 (Nat.le_refl _))))) e he
  have high := fnStmt_bytes_narrow_weighted_height_fresh C Γ Γ Γ _ s₁ s₂ s₃ s' h₂ h₃ h₄
  have first := mapExprsM_weighted_height 1 (by decide) _ (fun a b h => by simpa using orderNamed_height _ a b h) s s₁ h₁
  exact Nat.le_trans ((weighs C _).1 e (Nat.add_le_add_left low _))
    (Nat.mul_le_mul_left _ (by have := ElabCallHeight.mem_height_le he; omega))

/-! ## The component -/
open EntryPushLast (own Plain Site Kept Last Tied last_of)
open EntryStatementPush (lateCopy Asked rank Components runsSelf)
open StatementCasesV2 (Always)
open RankPotential.ReceiverPush (request_cost callCost_lt_weight callCost_le prepared_weights)
/-- The charges of `b.push(…);` and `b.pop(…);`, one above `B`. Every other statement has none. -/
def paid (B : RawStmt → Nat) : RawStmt → List Nat
  | .call (.field b m) args => if m = "push" ∨ m = "pop" then [1 + B (own m b args)] else []
  | _ => []
/-- **The charge**: the largest one in a statement, and none at another request. -/
def charge (B : RawStmt → Nat) : Call → Nat
  | .stmt s => (s.flatMapDeep (paid B)).foldr max 0
  | _ => 0
/-- **The last component**: the charge on top of the base `t`. -/
def last (B : RawStmt → Nat) (t : Call → ElabScope → Nat) (i : Call) (sc : ElabScope) : Nat :=
  t i sc + charge B i
/-- **The requests at a getter receiver**, those of `EntryPushLast.Site` but for its `argument`, with fewer guards. -/
inductive Getter (C : Contract) (R : RawExpr → RawExpr → Prop) (m : String) (b : RawExpr)
    (args : List RawExpr) (sc : ElabScope) : Call → Prop
  | late (T y x) : Getter C R m b args sc (lateCopy T y x)
  | getterArgument {Γ g as args' e i} : Prepared C sc Γ (own m b args) (own m (.call g as) args') →
      e ∈ as → Requests C R e i → Getter C R m b args sc i
  | receiver {Γ r args' i} : Prepared C sc Γ (own m b args) (own m r args') → Plain r →
      Requests C R r i → Getter C R m b args sc i
  | getter {Γ g as as' args'} : Prepared C sc Γ (own m b args) (own m (.call g as) args') →
      as'.length = as.length → HoistCallTailDecreases.Prepared R as as' → Getter C R m b args sc (getterCall g as')
  | hoistedGetter {Γ r args' g as} : Prepared C sc Γ (own m b args) (own m r args') →
      Plain r → R r (.call g as) → Getter C R m b args sc (getterCall g as)
  | hoistedArgument {Γ r a a' i} : Prepared C sc Γ (own m b args) (own m r [a]) →
      R a a' → Requests C R a' i → Getter C R m b args sc i
/-- **All that is asked of the base**: `B` bounds it at those requests. -/
def Capped (C : Contract) (R : RawExpr → RawExpr → Prop) (B : RawStmt → Nat) (t : Call → ElabScope → Nat) : Prop :=
  ∀ m b args sc i, m = "push" ∨ m = "pop" → Getter C R m b args sc i → t i sc ≤ B (own m b args)
/-- The premise left to the argument sites: a drop at what hoisting a prepared argument requests. -/
def Arguments (C : Contract) (R : RawExpr → RawExpr → Prop) (q : Call → ElabScope → Nat) (m : String) (b : RawExpr)
    (args : List RawExpr) (sc : ElabScope) : Prop :=
  ∀ Γ r args' e i, Prepared C sc Γ (own m b args) (own m r args') → e ∈ args' → Requests C R e i →
    q i sc < q (.stmt (own m b args)) sc
variable {R : RawExpr → RawExpr → Prop} {B : RawStmt → Nat} {t : Call → ElabScope → Nat} {m : String}
  {b : RawExpr} {args : List RawExpr} {i j : Call} {s u : RawStmt} {sc' : ElabScope} {c : Nat}
omit [FreshNames] in
private theorem fold_le {l : List Nat} {n : Nat} : l.foldr max 0 ≤ n ↔ ∀ x ∈ l, x ≤ n := by
  induction l <;> simp_all [Nat.max_le]
omit [FreshNames] in
theorem charge_own (hm : m = "push" ∨ m = "pop") (B : RawStmt → Nat) :
    charge B (.stmt (own m b args)) = 1 + B (own m b args) := by
  simp [charge, RawStmt.flatMapDeep_eq, RawStmt.blocks, paid, hm]
omit [FreshNames] in
private theorem paid_none (s : RawStmt) (_ : runsSelf s = false) (other : ∀ e as, s ≠ .call e as) : paid B s = [] := by
  cases s <;> first | rfl | exact (other _ _ rfl).elim
omit [FreshNames] in
/-- **Nothing is charged at a request of an expression**, a statement that hoisting writes included. -/
theorem charge_request (h : Requests C R e i) : charge B i = 0 := by
  cases i <;> first | rfl | (rw [charge, EntryStatementPush.requested_none paid_none h]; rfl)
/-- Nothing is charged at the requests of `b.push(…);` and `b.pop(…);`. -/
theorem Getter.free (h : Getter C R m b args sc i) : charge B i = 0 := by
  cases h with
  | late => simp [charge, RawStmt.flatMapDeep_eq, RawStmt.blocks, paid]
  | getter | hoistedGetter => rfl
  | getterArgument _ _ q | receiver _ _ q | hoistedArgument _ _ q => exact charge_request q
/-- **The strict drop at every getter site**, for every contract and `FreshNames`, tied or not. -/
theorem getter_drops (cap : Capped C R B t) (hm : m = "push" ∨ m = "pop") (h : Getter C R m b args sc i) :
    last B t i sc < last B t (.stmt (own m b args)) sc := by
  have := cap _ _ _ _ _ hm h; simp only [last, h.free, charge_own hm]; omega
/-- A site of `EntryPushLast` is one of these requests, or one of hoisting an argument. -/
theorem of_site (h : Site C R Γ m b args sc i c) : Getter C R m b args sc i ∨
    ∃ r args' e, Prepared C sc Γ (own m b args) (own m r args') ∧ e ∈ args' ∧ Requests C R e i := by
  cases h with
  | late T y x => exact .inl (.late T y x)
  | getterArgument p he q => exact .inl (.getterArgument p he q)
  | receiver p plain q => exact .inl (.receiver p plain q)
  | argument p _ he q => exact .inr ⟨_, _, _, p, he, q⟩
  | getter p _ len out => exact .inl (.getter p len out)
  | hoistedGetter p _ plain to => exact .inl (.hoistedGetter p plain to)
  | hoistedArgument p _ _ _ to q => exact .inl (.hoistedArgument p to q)
/-- **`EntryPushLast.Last`** from the drops, without `owed`: `last_of` cannot give it at a `Stuck` request. -/
theorem site_last {K : String → Prop} (cap : Capped C R B t) (hm : m = "push" ∨ m = "pop")
    (rest : Arguments C R (last B t) m b args sc) : Last K C R Γ m b args sc (last B t) := fun _ _ h _ =>
  (of_site h).elim (getter_drops cap hm) fun ⟨_, _, _, p, he, q⟩ => rest _ _ _ _ _ p he q
/-- **`Last` through `last_of`** where the passes keep the statement light (`Kept`), argument sites included.
There a drop of `refined C` must be one of the base. -/
theorem kept_last {K : String → Prop} (sub : ∀ e e', R e e' → Within C e e') (k : Kept C Γ m b args sc)
    (follow : ∀ i, refined C i sc < refined C (.stmt (own m b args)) sc → t i sc < t (.stmt (own m b args)) sc) :
    Last K C R Γ m b args sc (last B t) := by
  have free {i c} (h : Site C R Γ m b args sc i c) : charge B i = 0 :=
    (of_site h).elim (·.free) fun ⟨_, _, _, _, _, q⟩ => charge_request q
  refine last_of sub (fun _ _ h _ => Nat.lt_of_lt_of_le (k.low h) (Nat.le_add_right _ _))
    (fun i _ h _ low => ?_) fun s _ h _ low => ?_
  all_goals have := follow _ low; have := free h; simp only [last] at *; omega

/-! ## The bound on the base -/
/-- **`Capped` for a base bounded by `potential C`**, if hoisting returns nothing heavier. -/
theorem capped {cap : Nat → Nat} (sub : ∀ e e', R e e' → Within C e e') (mono : ∀ m n, m ≤ n → cap m ≤ cap n)
    (low : ∀ i sc, t i sc ≤ cap (potential C i sc)) : Capped C R (fun s => cap (ceiling C s)) t := by
  intro m b args sc i _ h
  refine Nat.le_trans (low i sc) (mono _ _ ?_)
  have head {Γ r args'} (p : Prepared C sc Γ (own m b args) (own m r args')) : 1 + weight C r ≤ ceiling C (own m b args) :=
    prepared_ceiling p (.field r m) (.head _)
  have cost {e i} (q : Requests C R e i) : potential C i sc ≤ weight C e :=
    Nat.le_trans (request_cost (TailLexLift.requests_mono sub q)).1 (hoistCost_le _)
  cases h with
  | late => exact Nat.le_trans (by decide : 2 ≤ 28 * 110) (Nat.mul_le_mul (by unfold factor; omega) (by omega))
  | @getterArgument _ g as _ e _ p he q =>
    have := head p; have := cost q; have := weight_le_weights (C := C) he; rw [call_weight] at *; omega
  | receiver p _ q => have := head p; have := cost q; omega
  | @getter _ g as _ _ p len out =>
    have := head p; have := callCost_lt_weight (C := C) (sc := sc) g as
    have : potential C (getterCall g _) sc ≤ callCost C sc g as := callCost_le len (prepared_weights (TailLexLift.prepared_mono sub out))
    omega
  | @hoistedGetter _ r _ g as p _ to =>
    have := head p; have : weight C (.call g as) ≤ weight C r := sub _ _ to
    have : potential C (getterCall g as) sc < _ := callCost_lt_weight (C := C) (sc := sc) g as; omega
  | @hoistedArgument _ r a a' _ p to q =>
    exact Nat.le_trans (cost q) (Nat.le_trans (sub _ _ to) (prepared_ceiling p a (.tail _ (.head _))))
/-- **The component for `et3r-rank-closed-final-rank`**, on the base `ReasonTrailing.trailing C`. -/
def component (C : Contract) : Call → ElabScope → Nat :=
  last (fun s => 12 * ceiling C s + 2) (ReasonTrailing.trailing C)
theorem trailing_capped (sub : ∀ e e', R e e' → Within C e e') :
    Capped C R (fun s => 12 * ceiling C s + 2) (ReasonTrailing.trailing C) :=
  capped (cap := fun n => 12 * n + 2) sub (fun _ _ h => by dsimp only; omega) fun i sc => by
    have := refined_le (C := C) i sc; have := ReasonTrailing.level_le i
    unfold ReasonTrailing.trailing; dsimp only; omega

/-! ## The transfer -/
omit [FreshNames] in
/-- **The exact condition**: a drop of the base stays one where the charge rises by less than the base falls. -/
theorem transfer_iff (low : t i sc < t j sc') :
    last B t i sc < last B t j sc' ↔ charge B i < (t j sc' - t i sc) + charge B j := by
  unfold last; omega
omit [FreshNames] in
/-- So it stays one where the charge does not rise. -/
theorem transfer (low : t i sc < t j sc') (le : charge B i ≤ charge B j) : last B t i sc < last B t j sc' :=
  Nat.add_lt_add_of_lt_of_le low le
omit [FreshNames] in
/-- **It does not rise into a block.** -/
theorem nested_charge (hb : as' ∈ s.blocks) (hu : u ∈ as') : charge B (.stmt u) ≤ charge B (.stmt s) :=
  fold_le.2 fun x hx => fold_le.1 (Nat.le_refl _) x (by
    rw [RawStmt.flatMapDeep_eq _ s]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hb, List.mem_flatMap.mpr ⟨u, hu, hx⟩⟩))
omit [FreshNames] in
/-- **Where the charge rises**: from push arithmetic, which has none, to the push that `unchecked` writes for it. -/
theorem wrapped_iff {s : RawStmt} {v : RawExpr} (hs : (∃ op r, s = .pushOpAssign op b r) ∨ ∃ op, s = .pushIncDec op b)
    (low : t (.stmt (own "push" u' [v])) sc' < t (.stmt s) sc) :
    last B t (.stmt (own "push" u' [v])) sc' < last B t (.stmt s) sc ↔
      1 + B (own "push" u' [v]) < t (.stmt s) sc - t (.stmt (own "push" u' [v])) sc' := by
  have : charge B (.stmt s) = 0 := by
    rcases hs with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [charge, RawStmt.flatMapDeep_eq, RawStmt.blocks, paid]
  rw [transfer_iff low, charge_own (.inl rfl), this, Nat.add_zero]
/-- A statement that holds no push and no pop. -/
local macro "uncharged" : tactic => `(tactic| simp [charge, RawStmt.flatMapDeep_eq, RawStmt.blocks,
  paid, CallArm.panicRevert, CallDispatchConditional.candidateCall])
omit [FreshNames] in
private theorem test_charge {e : RawExpr} (hs : charge B (.stmt s) ≤ 0) (hu : charge B (.stmt u) ≤ 0) :
    charge B (.stmt (.ite e [s] [u])) ≤ 0 := fold_le.2 fun x hx => by
  simp only [RawStmt.flatMapDeep_eq _ (.ite ..), RawStmt.blocks, paid, List.nil_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.mem_append] at hx
  exact hx.elim (fold_le.1 hs x) (fold_le.1 hu x)
omit [FreshNames] in
/-- **A chain of tests is charged nothing**, if the statements it guards and its end are not. The chains of a
memory and of a tuple dispatch have this form. -/
theorem chain_charge {tag : RawExpr} {body : String → RawStmt} {fail : RawStmt} (cands : List (String × Nat))
    (low : ∀ g, charge B (.stmt (body g)) ≤ 0) (last : charge B (.stmt fail) ≤ 0) :
    charge B (.stmt (cands.foldr (fun (g, k) rest => .ite (.binop .eqB tag (.num k)) [body g] [rest]) fail)) ≤ 0 := by
  induction cands with | nil => exact last | cons c cs ih => exact test_charge (low c.1) ih
/-- **Nothing is charged at what a capture or a dispatch of a call writes**: every shape of `LeadingBounds`. -/
theorem dispatch_charge {res : Option (Var × PrimTy)} {f : String} :
    OutsideOrdinary.LeadingBounds C (fun i _ => charge B i) sc f args res 0 where
  capture := by rintro _ ⟨_, _, _, _, rfl | rfl | rfl⟩ <;> uncharged
  destination _ _ := by uncharged
  memoryChain _ dst as cands _ _ _ _ := chain_charge (body := fun g => .assign (.name dst) (.call g as)) cands
    (fun _ => by uncharged) (by unfold CallArm.memoryFail; split <;> uncharged)
  candidate _ _ _ _ _ _ := by rcases res with _ | ⟨_, _⟩ <;> uncharged
  address _ _ _ := by uncharged
  selector _ _ _ _ := by uncharged
  receiver _ _ _ _ := by uncharged
  selectorChain := by
    intro _ r sl as n s _ _ small h; clear small
    have external {g xs s} (h : CallArm.GeneratedExtCall (.name r) g xs s) : charge B (.stmt s) ≤ 0 := by cases h <;> uncharged
    induction h with | other e => exact external e | test g sel _ e ih => exact test_charge (external e) ih

/-! ## The fields -/
/-- **What `EntryStatementPush` asks of the last component**, from the drops: `rest` is the only premise on it. -/
theorem asked_last {V W : Call → ElabScope → Nat} (cap : Capped C R B t) (hm : m = "push" ∨ m = "pop")
    (rest : Arguments C R (last B t) m b args sc) : EntryStatementPush.Last C R V W (last B t) m b args sc := by
  intro i ask _ _
  have low {i} := getter_drops (i := i) (sc := sc) (b := b) (args := args) cap hm
  cases ask with
  | copy T y x | late T y x => exact low (.late T y x)
  | getterArgument p he q => exact low (.getterArgument p he q)
  | ordinary p plain he q => exact (List.mem_cons.mp he).elim (fun eq => low (.receiver p plain (eq ▸ q))) (rest _ _ _ _ _ p · q)
  | getter p _ len out => exact low (.getter p len out)
  | hoistedGetter p _ plain to => exact low (.hoistedGetter p plain to)
  | argument p _ q => exact rest _ _ _ _ _ p (.head _) q
  | hoistedArgument p _ _ _ to q => exact low (.hoistedArgument p to q)
/-- Without arguments nothing is left to `rest`. -/
theorem no_arguments {q : Call → ElabScope → Nat} : Arguments C R q m b [] sc := by
  rintro Γ r args' e i ⟨s₁, s₂, s₃, h₁, h₂, h₃, h₄⟩ he
  simp only [RawStmt.mapExprsM, List.mapM_nil, pure_bind] at h₁
  obtain ⟨b₁, _, h₁⟩ := bind_ok h₁; cases h₁
  simp only [RawStmt.mapExprsM, List.mapM_nil, pure_bind] at h₂
  obtain ⟨b₂, _, h₂⟩ := bind_ok h₂; cases h₂
  simp only [bytesStmt, RawStmt.mapExprsM, List.mapM_nil, pure_bind, bind_assoc] at h₃
  obtain ⟨b₃, _, h₃⟩ := bind_ok h₃; cases h₃
  simp only [RawStmt.mapExprsM, List.mapM_nil, pure_bind] at h₄
  obtain ⟨b₄, _, h₄⟩ := bind_ok h₄; cases h₄; cases he
section Entry
open EntryStatementPush (KeptBy keptBy_outputs entry_components leading)
open DispatchReserve (value)
variable [DecidableRel (WellFoundedRelation.rel (α := (Nat × Nat) × Nat))] (cap : Capped C (KeptBy C) B t)
include cap
/-- **The fields `pushEmpty`, `receiverPush` and `pop` at the entry rank**, with `last B t` as its last component.
`pushEmpty` has no premise but `cap`; the other two leave the requests of hoisting an argument to `rest`. -/
theorem entry_fields : let μ := rank (value leading) (value RaisedEntry.payment) (last B t)
    (∀ b, Always C μ (.call (.field b "push") [])) ∧
    ((∀ f as a sc, Arguments C (KeptBy C) (last B t) "push" (.call f as) [a] sc) →
      ∀ f as a, Always C μ (.call (.field (.call f as) "push") [a])) ∧
    ((∀ b args sc, Arguments C (KeptBy C) (last B t) "pop" b args sc) → ∀ b args, Always C μ (.call (.field b "pop") args)) :=
  have ⟨keep, out⟩ := keptBy_outputs C (rank (value leading) (value RaisedEntry.payment) (last B t))
  have P := entry_components keep (.refl _) (.refl _)
  ⟨StatementEmptyPushPopGeneralOrder.pushEmpty out fun _ => EntryStatementPush.emptyBounds P (.inl rfl) fun _ =>
      asked_last cap (.inl rfl) no_arguments,
    fun rest => ReceiverPushDecreasesV2.receiverPushV2 (EntryStatementPush.receiverBounds P fun _ _ _ _ =>
      asked_last cap (.inl rfl) (rest _ _ _ _)) out,
    fun rest => StatementEmptyPushPopGeneralOrder.pop out fun _ _ => EntryStatementPush.emptyBounds P (.inr rfl) fun _ =>
      asked_last cap (.inr rfl) (rest _ _ _)⟩
end Entry

/-! ## The ties and the runs -/
omit [FreshNames] in
/-- **The ties at the entry schemes**, at `f(x[y] == b).m(0, …);` for every `f`: always at the getter call of the
prepared argument, and at the hoist of `uint8(#bytesIndex(x, y, 32))` in it exactly where a call of `f` is free. -/
theorem entry_ties (hm : m = "push" ∨ m = "pop") (f : String) (n : Nat) {S : ElabScope → DispatchReserve.Scheme}
    (hS : S = EntryStatementPush.leading ∨ S = RaisedEntry.payment) :
    let s := own m (.call f [byteTest (.name "y")]) (List.replicate n (.num 0))
    DispatchReserve.value S (getterCall f [EntryPushLast.raisedTest]) sc = DispatchReserve.value S (.stmt s) sc ∧
    (DispatchReserve.value S (.hoist (byteAt (.name "y"))) sc = DispatchReserve.value S (.stmt s) sc ↔ (S sc).w.call f = 0) := by
  have ⟨a, un, bin, head, free⟩ : (S sc).w.atom = 0 ∧ (S sc).w.unary = 0 ∧ (S sc).w.binary .eqB = 0 ∧
      (S sc).head f = (S sc).w.call f ∧ ∀ g ∈ ["uint8", bytesIndexName], (S sc).w.call g = 0 := by
    rcases hS with rfl | rfl <;> refine ⟨rfl, rfl, rfl, RaisedEntry.enter f, fun g hg => ?_⟩
    all_goals
      have w : TryPushCodings.Written g := .fixed (by revert g; decide)
      refine (DispatchReserve.scheme_call _).1.trans ((if_neg (RaisedEntry.raised_written w)).trans ?_)
    · exact EntryStatementPush.lead_free w
    · clear w; revert g; exact (by decide : ∀ g ∈ ["uint8", bytesIndexName], SlicePayment.sliced LoopPayment.hoistWeights.call g = 0)
  have u8 := free _ (.head _); have ix := free _ (.tail _ (.head _))
  have zero : LoopCodings.most (exprPotential (S sc).w) (List.replicate n (.num 0)) = 0 :=
    Nat.le_zero.mp (LoopCodings.most_le.mpr fun _ ha => by rw [List.eq_of_mem_replicate ha]; exact Nat.le_of_eq a)
  have all : DispatchReserve.value S (.stmt (own m (.call f [byteTest (.name "y")]) (List.replicate n (.num 0)))) sc = (S sc).w.call f := by
    show max (max _ (LoopCodings.most _ _)) (LoopCodings.most _ (RawStmt.flatMapDeep _ _)) + _ * 0 = _
    rw [zero, RawStmt.flatMapDeep_eq, show DispatchReserve.roots (own m _ _) = [] by rcases hm with rfl | rfl <;> rfl]
    simp [RawStmt.blocks, LoopCodings.most, exprPotential, exprPotentials, byteTest, a, un, bin]
  dsimp only; rw [all]
  simp only [DispatchReserve.value, byteAt, exprPotential, exprPotentials, a, bin, u8, ix, head]
  simp [eq_comm]
/-- **Whether a run hoists the argument first**: not at a function value, for any `hoist`. So there the getter is
asked for at the prepared argument itself, the request of `EntryPushLast.getter_stuck`. -/
theorem value_unhoisted {hoist : RawExpr → ElabM (SProg C × RawExpr)} {stmt : RawStmt → ElabM (SProg C)} {f : String} {k : Nat} {memo : CallMemo}
    (ne : f ≠ "constructor") (free : sc.funs.all (·.1 != f) = true) (typed : (fnTyOf? C Γ f).isSome = true) :
    hoistCallArgsWith C hoist stmt f args sc (Γ, k) memo = .ok ((([], args), (Γ, k)), memo) := by
  have go : (f != "constructor" && sc.funs.all (·.1 != f) && (fnTyOf? C Γ f).isSome) = true := by simp [ne, free, typed]
  show (if (f != "constructor" && sc.funs.all (·.1 != f) && (fnTyOf? C Γ f).isSome) = true then _ else _ : ElabM _) sc (Γ, k) memo = _
  rw [if_pos go]; rfl
section Runs
local instance : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"
/-- A contract that declares `f(bool) returns (uint[] storage)`, or nothing. -/
private def world (d : Bool) : Contract := { vars := [], funs := if d then [("f",
  { params := [("c", .prim .bool)], rets := [("r", .ref (.array (.prim .uint)))], retStorage := true, body := [] })] else [] }
private def run (d : Bool) : Nat → ElabV2.Knot Call (Call.Res (world d))
  | 0 => fun _ => throw "fuel"
  | n + 1 => fun i => knotF (world d) (run d n) i
/-- The first call that `s` asks for, or the first hoist if `stop`. -/
private def asks (d stop : Bool) (Γ : ECtx) (s : RawStmt) : String :=
  match knotF (world d) (fun
    | .callRet f as .. => throw s!"{f}({as.map (·.toStr)})"
    | .hoist e => if stop then throw s!"hoist {e.toStr}" else run d 30 (.hoist e)
    | i => run d 30 i) (.stmt s) { funs := (world d).funs, top := false } (Γ, 0) {} with
  | .ok _ => "" | .error e => e
/-- `f(x[y] == b).push();`, `f(x[y] == b).push(0);` and `f(x[y] == b).pop();`. -/
private def sites : List RawStmt := [("push", []), ("push", [.num 0]), ("pop", [])].map fun (m, as) =>
  own m (.call "f" [byteTest (.name "y")]) as
-- A function value is asked for at the prepared argument, with no hoist before it.
#guard sites.all fun s => [true, false].all fun stop =>
  asks false stop (byteCtx ++ [("f", .val .uint 256 [("#function(bool)returns(uint[]storage)", 0)])]) s ==
    s!"f([{EntryPushLast.raisedTest.toStr}])"
-- At `byteCtx`, `f` declared or not, the byte read is hoisted first, and then `f` is asked for at captured names.
#guard sites.all fun s => [true, false].all fun d => asks d true byteCtx s == s!"hoist {(byteAt (.name "y")).toStr}" &&
  asks d false byteCtx s == "f([se3 == se0])"
end Runs
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryGetterLast.trailing_capped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms trailing_capped
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryGetterLast.kept_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms kept_last
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryGetterLast.dispatch_charge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatch_charge
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryGetterLast.entry_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_fields
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryGetterLast.entry_ties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_ties
end Solidity.ElabKnotLaws.RankClosed.EntryGetterLast
