import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleDispatch
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleTail

/-!
# Tuple statements at the raised common rank

The comparisons from a tuple declaration or assignment to what `elabTupleWith` requests, for right
sides that do not decode, at `DispatchReserve.value` of `raised K 1 u .leading` and of
`raised K 3 (fun _ => sliced hoistWeights.call) .payment`. `K` holds `#callValue` and no name in
`Written`; `u` is at most one, and free there (`Admissible`, met by `Callable`, `LeadingCount.lead`).

`Reached` lists candidates for them, by the right side that the passes leave: a ternary, a literal tuple, a
function value or a call. `reached_le` compares them at a scheme that `Suits`, `raised_le` and
`raised_falls` at the rank.

Inputs: `Outputs`, that the outputs of the knot raise neither charge; `Entry K u sc f`, only for an
`f` outside `K` whose call the request enters (`Enters`); and for `raised_falls`, that the last
component drops. **`Entry` fails at some of those sites**, for every admissible `K` and `u`: both
components rise at `(a, b) = keccak256();` where no function `keccak256` is declared, the name has a
function type and a function of `K` is in scope, to a candidate chain (`dispatch_rises`); and where
`keccak256` is not called as a function value, to its `.callRet` (`result_rises`). Nothing is claimed for
a function value with no function of `K` in scope. These names need a guard or another charge.

`roots` is read in `leaf_le`, `reached_le`, `heads_unread` and the section of `transfer`: no request
makes a call of its own, so a component that differs only at entries with a call statement, a `try` or
a value send meets the same comparisons.

Not proved here: that `elabTupleWith` requests nothing else (`StmtDecreases.tuple_literal` certifies a
literal tuple, `StatementTupleTail` a ternary and a call that is no dispatch, `callValue` and `named` of
`StatementTupleDispatch` the dispatches); the decoding right sides; the inputs.
**`Solidity.Goals.elabKernelTotal` is not proved** and stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedStatementTuples
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional CallArm DispatchReserve
open ElabAgree.StmtDecreases (Prepared Component)
open ElabAgree.HoistCallTailDecreases (Callee Requests powerBlock)
open LoopCodings (peak peak_le)
open ElabLoopMeasure (stmtCount)
open LoopPayment (hoistWeights)
open OutputCodings (count)
open SlicePayment (sliced)
open StatementLexLift (pair rel_iff stays_nat_iff)
open TryPushCodings (Written)
open StatementTupleDispatch (tree)
open StatementTupleTail (FallThrough)

/-! ## What a tuple statement requests -/

/-- `s` hands `elabTuple` the targets `ts` and the right side `r`; `direct` marks a declaration. -/
inductive Assigns : RawStmt → Bool → List (Option RawExpr) → RawExpr → Prop
  | assign (ts r) : Assigns (.tupleAssign ts r) false ts r
  | decl (vs r) : Assigns (.tupleDecl vs r) true (vs.map fun v => v.map fun (_, x) => .name x) r

/-- `f(args)` runs the function value `h` on `rest`, and `h` has a function type at `Δ`. -/
def Dispatches [FreshNames] (C : Contract) (sc : ElabScope) (Δ : ECtx) (f : String)
    (args : List RawExpr) (h : RawExpr) (rest : List RawExpr) : Prop :=
  Callee sc f args h rest ∧ ∃ ty, fnTyOfExpr C Δ h = some ty

/-- `f(args)` is entered as a call of a function: `f` is no conversion, and both dispatches miss at `Δ`. -/
def Direct [FreshNames] (C : Contract) (sc : ElabScope) (Δ : ECtx) (f : String) (args : List RawExpr) :
    Prop := castTy? f = none ∧ FallThrough C sc Δ f args

/-- **Candidates for the requests of `elabTupleWith`**, by the shape of the right side; some guards of
production are left out. `Δ` is the context that `elabTupleWith` reads. -/
inductive Request [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope)
    (Δ : ECtx) (direct : Bool) (ts : List (Option RawExpr)) : RawExpr → Call → Prop
  | ternary (c a b) : Request C R sc Δ direct ts (.ternary c a b)
      (.stmt (.ite c [.tupleAssign ts a] [.tupleAssign ts b]))
  | component {es s} : Component direct ts es s → Request C R sc Δ direct ts (.tuple es) (.stmt s)
  | callee {h rest} (ty y) : Dispatches C sc Δ callValueName (h :: rest) h rest →
      Request C R sc Δ direct ts (.call callValueName (h :: rest)) (.stmt (.decl (.named ty) y (some h)))
  | capture {f args h rest s} : Dispatches C sc Δ f args h rest → Capture (Operand (h :: rest)) s →
      Request C R sc Δ direct ts (.call f args) (.stmt s)
  | chain {f args h rest tag as fail cands} : Dispatches C sc Δ f args h rest →
      Operand (h :: rest) tag → DispatchNames as → as.length = rest.length →
      (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) → fail = .revert ∨ fail = panicRevert →
      Request C R sc Δ direct ts (.call f args) (.stmt (tree ts tag as cands fail))
  | argument {f args a i} : a ∈ args → Requests C R a i → Request C R sc Δ direct ts (.call f args) i
  | lateCopy {f args} (T y x) :
      Request C R sc Δ direct ts (.call f args) (.stmt (.declMemory T y (some (.name x))))
  | result {f args args'} : Direct C sc Δ f args → HoistCallTailDecreases.Prepared R args args' →
      Request C R sc Δ direct ts (.call f args) (.callRet f args' none 256 true false false false)
  | write {f args t} (x : String) : some t ∈ ts →
      Request C R sc Δ direct ts (.call f args) (.stmt (.assign t (.name x)))

/-- **Candidates for the requests of `s`**: the declarations of a tuple declaration, and the requests at
the right side that the passes leave. The passes read `Γ`; `Δ` is to be taken as `Γ` for an
assignment, and for a declaration as `Γ` after its locals. The comparisons hold at every `Δ`. -/
inductive Reached [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope)
    (Γ Δ : ECtx) (s : RawStmt) : Call → Prop
  | declare {vs r T x} : s = .tupleDecl vs r → some (T, x) ∈ vs →
      Reached C R sc Γ Δ s (.stmt (.decl T x none))
  | request {s' direct ts r i} : Prepared C sc Γ s s' → Assigns s' direct ts r →
      Request C R sc Δ direct ts r i → Reached C R sc Γ Δ s i

/-- **The request `i` enters the call `f(args)`** that the passes leave on the right: as its
`.callRet`, or as the chain of its dispatch. For these two `reached_le` asks that the head of `f` cost
no more than its call. -/
def Enters [FreshNames] (C : Contract) (sc : ElabScope) (Γ Δ : ECtx) (s : RawStmt) (f : String)
    (args : List RawExpr) (i : Call) : Prop :=
  ∃ s' direct ts, Prepared C sc Γ s s' ∧ Assigns s' direct ts (.call f args) ∧
    ((Direct C sc Δ f args ∧ ∃ args', i = .callRet f args' none 256 true false false false) ∨
      ∃ h rest tag as fail cands, Dispatches C sc Δ f args h rest ∧
        i = .stmt (tree ts tag as cands fail))

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {S : ElabScope → Scheme}
  {sc : ElabScope} {Γ Δ : ECtx} {s : RawStmt} {direct : Bool} {ts : List (Option RawExpr)}
  {r : RawExpr} {i : Call} {f : String} {args : List RawExpr} {n : Nat}

/-- **What the comparisons use of a scheme**, at the scope of the statement. -/
structure Suits [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (S : ElabScope → Scheme)
    (sc : ElabScope) : Prop where
  pays : ∀ f, Pays (S sc) sc f
  passes : ∀ {Γ s s'}, Prepared C sc Γ s s' →
    peak (exprPotential (S sc).w) s' ≤ peak (exprPotential (S sc).w) s
  asks : ∀ {a i}, Requests C R a i → value S i sc ≤ exprPotential (S sc).w a
  keeps : ∀ e a, R e a → exprPotential (S sc).w a ≤ exprPotential (S sc).w e

/-- A statement without a loop, a call of its own or a block costs its expressions. -/
private theorem leaf_le {s : RawStmt} (loops : stmtCount s = 0) (none : roots s = [])
    (blocks : s.blocks = []) (all : ∀ e ∈ s.exprs, exprPotential (S sc).w e ≤ n) :
    value S (.stmt s) sc ≤ n :=
  Fits.value ⟨loops, weight_le.mpr ⟨all, none ▸ Nat.zero_le _, blocks ▸ nofun⟩⟩

private theorem targets_mem {t : RawExpr} (h : some t ∈ ts) : t ∈ ts.filterMap id :=
  List.mem_filterMap.mpr ⟨_, h, rfl⟩
private theorem args_le (rhs : exprPotential (S sc).w (.call f args) ≤ n) :
    exprPotentials (S sc).w args ≤ n := Nat.le_trans (Nat.le_add_left _ _) rhs

section Requests
variable [FreshNames] (F : Suits C R S sc)
include F
private theorem name_le (x : String) : exprPotential (S sc).w (.name x) ≤ n := by
  rw [exprPotential, (F.pays "").light.atom]; exact Nat.zero_le _

/-- The operands of a dispatch cost no more than the arguments of the call. -/
private theorem dispatch_le {h : RawExpr} {rest : List RawExpr} (d : Dispatches C sc Δ f args h rest) :
    exprPotentials (S sc).w (h :: rest) ≤ exprPotentials (S sc).w args := by
  rcases d.1 with ⟨_, rfl⟩ | ⟨_, rfl, rfl⟩
  · exact Nat.le_refl _
  · exact Nat.max_le.mpr ⟨name_le F _, Nat.le_refl _⟩

/-- **From a tuple statement to each of its requests**, at any scheme that suits. The head of a call
that the passes leave on the right is to cost no more than the call. -/
theorem reached_le (enter : ∀ f args, Enters C sc Γ Δ s f args i → (S sc).head f ≤ (S sc).w.call f)
    (q : Reached C R sc Γ Δ s i) : value S i sc ≤ value S (.stmt s) sc := by
  rcases q with _ | @⟨s', direct, ts, r, _, prep, form, q⟩
  · exact leaf_le rfl rfl rfl nofun
  generalize hn : value S (.stmt s) sc = n
  have own (e) (he : e ∈ s'.exprs) : exprPotential (S sc).w e ≤ n :=
    hn ▸ Nat.le_trans ((peak_le.mp (F.passes prep)).1 e he)
      (Nat.le_trans (Nat.le_add_right _ _) (statement_le_iff.mp (Nat.le_refl _)).1)
  have rhs : exprPotential (S sc).w r ≤ n := own r (by cases form <;> simp [RawStmt.exprs])
  have targets : ∀ t ∈ ts.filterMap id, exprPotential (S sc).w t ≤ n := fun t ht => by
    cases form with
    | assign => exact own t (List.mem_append_left _ ht)
    | decl vs =>
      obtain ⟨_, m, rfl⟩ := List.mem_filterMap.mp ht
      obtain ⟨v, _, eq⟩ := List.mem_map.mp m
      cases v <;> cases eq; exact name_le F _
  have L := (F.pays "").light
  cases q with
  | ternary c a b =>
    have part (e) (h : e ∈ (RawExpr.ternary c a b).parts) :=
      Nat.le_trans (part_potential_le (S sc).w _ e h) rhs
    have branch (e) (h) : (S sc).weight (.tupleAssign ts e) ≤ n := weight_le.mpr
      ⟨fun x hx => (List.mem_append.mp hx).elim (targets x) fun hx =>
        List.mem_singleton.mp hx ▸ part e h, Nat.zero_le _, nofun⟩
    refine Fits.value ⟨rfl, weight_le.mpr ⟨fun e he => part e ?_, Nat.zero_le _, ?_⟩⟩
    · cases List.mem_singleton.mp he; exact .head _
    · simpa [RawStmt.blocks] using ⟨branch a (.tail _ (.head _)), branch b (.tail _ (.tail _ (.head _)))⟩
  | @component es s c =>
    have value {t e} (m : (t, e) ∈ ts.zip es) : exprPotential (S sc).w e ≤ n :=
      Nat.le_trans (part_potential_le (S sc).w (.tuple es) e (List.of_mem_zip m).2) rhs
    have target {t e} (m : (some t, e) ∈ ts.zip es) := targets t (targets_mem (List.of_mem_zip m).1)
    cases c with
    | direct m => exact leaf_le rfl rfl rfl (by simpa [RawStmt.exprs] using ⟨target m, value m⟩)
    | write x m => exact leaf_le rfl rfl rfl (by simpa [RawStmt.exprs] using ⟨target m, name_le F x⟩)
    | value _ _ m | memory _ _ m | storage _ _ m | drop m =>
      exact leaf_le rfl rfl rfl (by simpa [RawStmt.exprs] using value m)
  | callee ty y d => exact Nat.le_trans (capture_le L ⟨_, _, y, .inl (.head _), .inl rfl⟩) (args_le rhs)
  | capture d hs => exact Nat.le_trans (capture_le L hs) (Nat.le_trans (dispatch_le F d) (args_le rhs))
  | @chain f args h rest tag as fail cands d ht names _ scope hf =>
    refine tupleChain_le L ?_ names targets (fun g hg => ?_) scope hf
    · rcases ht with ht | ⟨z, rfl⟩
      · exact Nat.le_trans (argument_le _ ht) (Nat.le_trans (dispatch_le F d) (args_le rhs))
      · exact name_le F z
    · exact Nat.le_trans ((F.pays f).call g hg) (Nat.le_trans (Nat.le_add_right_of_le
        (enter f args ⟨s', _, _, prep, form, .inr ⟨_, _, _, _, _, _, d, rfl⟩⟩)) rhs)
  | argument ha q => exact Nat.le_trans (F.asks q) (Nat.le_trans (argument_le _ ha) (args_le rhs))
  | lateCopy T y x => exact leaf_le rfl rfl rfl (by simpa [RawStmt.exprs] using name_le F x)
  | @result f args args' d prepared =>
    refine Nat.le_trans (Nat.add_le_add (enter f args ⟨s', _, _, prep, form, .inl ⟨d, _, rfl⟩⟩)
      (potentials_le _ _ _ fun b hb => ?_)) rhs
    rcases prepared b hb with hb | ⟨a, ha, ⟨x, rfl⟩ | h⟩
    · exact argument_le _ hb
    · exact name_le F x
    · exact Nat.le_trans (F.keeps _ _ h) (argument_le _ ha)
  | write x m =>
    exact leaf_le rfl rfl rfl (by simpa [RawStmt.exprs] using ⟨targets _ (targets_mem m), name_le F x⟩)
end Requests

/-! ## Where `roots` is read

No request is a statement with a call of its own, whatever a second version of `roots` adds. -/

/-- The statements that can make a call of their own: call statements, `try` and value sends. -/
def ownCall : RawStmt → Bool
  | .call .. | .tryCall .. | .send .. => true
  | _ => false

/-- `ρ` lists calls at those statements only. -/
abbrev Quiet (ρ : RawStmt → List RawExpr) : Prop := ∀ s, ownCall s = false → ρ s = []

theorem roots_quiet : Quiet roots := fun s h => by cases s <;> first | rfl | cases h

/-- No statement in the entry makes a call that `ρ` lists. -/
def Rootless (ρ : RawStmt → List RawExpr) : Call → Prop
  | .stmt s => s.flatMapDeep ρ = []
  | _ => True

local macro "rootless" : tactic =>
  `(tactic| simp [Rootless, RawStmt.flatMapDeep_eq, RawStmt.blocks, ownCall, panicRevert, *])

section Transfer
variable {ρ : RawStmt → List RawExpr} (Q : Quiet ρ)
include Q
private theorem requests_rootless {a : RawExpr} (q : Requests C R a i) : Rootless ρ i := by
  induction q with
  | call | named => trivial
  | operand _ _ ih => exact ih
  | generated g =>
    cases g with
    | power T r i _ _ hs | shortCircuit x _ _ hs | ternary T x _ hs =>
      simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> rootless
    | assign | opAssign => rootless

private theorem chain_rootless {tag : RawExpr} {as : List RawExpr} {fail : RawStmt}
    (hf : fail = .revert ∨ fail = panicRevert) (cands : List (String × Nat)) :
    Rootless ρ (.stmt (tree ts tag as cands fail)) := by
  induction cands with
  | nil => rcases hf with rfl | rfl <;> rootless
  | cons c cs ih =>
    have own : (RawStmt.tupleAssign ts (.call c.1 as)).flatMapDeep ρ = [] := by rootless
    simp only [Rootless] at ih ⊢
    rw [RawStmt.flatMapDeep_eq]
    simpa [RawStmt.blocks, Q, ownCall, own] using ih

/-- **No request of a tuple statement makes a call that `ρ` lists.** -/
theorem reached_rootless [FreshNames] (q : Reached C R sc Γ Δ s i) : Rootless ρ i := by
  cases q with
  | declare => rootless
  | request _ _ q =>
    cases q with
    | argument _ q => exact requests_rootless Q q
    | result => trivial
    | component c => cases c <;> rootless
    | capture _ h =>
      obtain ⟨_, _, _, _, rfl | rfl | rfl⟩ := h <;> rootless
    | chain _ _ _ _ _ hf => exact chain_rootless Q hf _
    | _ => rootless

/-- **Transfer to another reading of the calls that statements make**: a component `v` that agrees
with `value S` at the entries without such a call meets the same comparison. -/
theorem transfer [FreshNames] {v : Call → ElabScope → Nat}
    (same : ∀ i sc, Rootless ρ i → v i sc = value S i sc)
    (tuple : Assigns s direct ts r) (q : Reached C R sc Γ Δ s i)
    (low : value S i sc ≤ value S (.stmt s) sc) : v i sc ≤ v (.stmt s) sc := by
  rw [same _ _ (reached_rootless Q q), same _ _ (by cases tuple <;> rootless)]; exact low
end Transfer

/-! ## The raised common rank -/

variable {K : String → Prop} {u : ElabScope → String → Nat}

/-- The leading scheme. -/
noncomputable abbrev leadingS (K : String → Prop) (u : ElabScope → String → Nat) := raised K 1 u .leading
/-- The payment scheme. -/
noncomputable abbrev paymentS (K : String → Prop) :=
  raised K 3 (fun _ => sliced hoistWeights.call) .payment

/-- What is asked of `K` and `u`. -/
structure Admissible (K : String → Prop) (u : ElabScope → String → Nat) : Prop where
  callValue : K callValueName
  unwritten : ∀ f, Written f → ¬ K f
  free : ∀ sc f, Written f → u sc f = 0
  low : ∀ sc f, u sc f ≤ 1

/-- **The working instance.** -/
theorem callable_admissible : Admissible Callable LeadingCount.lead :=
  ⟨.inl rfl, callable_written, fun _ _ h => LeadingCount.lead_other (PassCodings.coding_unwritten h),
    fun _ f => (charges_low f).1⟩

/-- **The input on outputs**: they raise neither charge. -/
structure Outputs (K : String → Prop) (u : ElabScope → String → Nat) (R : RawExpr → RawExpr → Prop)
    (sc : ElabScope) : Prop where
  leading : ∀ e a, R e a → count (charge K 1 (u sc)) a ≤ count (charge K 1 (u sc)) e
  payment : LoopPaymentCharges.OutputsKeep (charge K 3 (sliced hoistWeights.call)) R

/-- **The input on entries**: at both schemes the head of `f` costs no more than its call. -/
def Entry (K : String → Prop) (u : ElabScope → String → Nat) (sc : ElabScope) (f : String) : Prop :=
  (leadingS K u sc).head f ≤ (leadingS K u sc).w.call f ∧
    (paymentS K sc).head f ≤ (paymentS K sc).w.call f

/-- There the charge of heads is not read. -/
private theorem heads_unread {c h : ElabScope → String → Nat} {p : Part} {a : RawExpr}
    (q : Requests C R a i) : value (fun sc => scheme (c sc) (h sc) p) i sc =
      value (fun sc => scheme (c sc) (fun _ => 0) p) i sc := by
  have none := requests_rootless roots_quiet q
  cases i with
  | hoist => cases p <;> rfl
  | callRet =>
    generalize hi : Call.callRet .. = i at q
    induction q <;> first | cases hi; done | exact ‹_ → _› hi
  | stmt s =>
    simp only [value, Scheme.weight, show s.flatMapDeep roots = [] from none, LoopCodings.most]
    cases p <;> rfl

theorem leading_suits [FreshNames] (A : Admissible K u) (O : Outputs K u R sc) : Suits C R (leadingS K u) sc :=
  have cond : TryPushCodings.Conditions (count (charge K 1 (u sc))) :=
    TryPushCodings.count_conditions fun f h => (if_neg (A.unwritten f h)).trans (A.free sc f h)
  { pays := raised_pays (A.low sc)
    passes := PassCodings.prepared_peak cond
    asks := fun q => Nat.le_trans (Nat.le_of_eq ((heads_unread q).trans
      (value_count (fun sc => charge K 1 (u sc)) _ sc))) (TryPushCodings.requests_le cond O.leading q)
    keeps := O.leading }

theorem payment_suits [FreshNames] (A : Admissible K u) (O : Outputs K u R sc) : Suits C R (paymentS K) sc where
  pays := raised_pays fun f => (charges_low (sc := sc) f).2
  passes := PassPaymentCharges.prepared_peak
    ⟨fun f h ne => (if_neg (A.unwritten f h)).trans (PassPaymentCharges.sliced_free.free f h ne)⟩
  asks q := Nat.le_trans (Nat.le_of_eq ((heads_unread q).trans
      (congrFun (congrFun (value_payment _) _) sc)))
    (stays_nat_iff.mp (LoopPaymentCharges.requests_stays (sc := sc)
      ((if_neg (A.unwritten _ (.fixed (by decide)))).trans (by decide)) O.payment q))
  keeps := O.payment

/-- **Tuple statements at the raised rank**: neither component rises from a tuple statement to a
request of it. `entry` is asked only for a name outside `K` whose call this request enters. -/
theorem raised_le [FreshNames] (A : Admissible K u) (O : Outputs K u R sc)
    (entry : ∀ f args, ¬ K f → Enters C sc Γ Δ s f args i → Entry K u sc f)
    (q : Reached C R sc Γ Δ s i) :
    value (leadingS K u) i sc ≤ value (leadingS K u) (.stmt s) sc ∧
      value (paymentS K) i sc ≤ value (paymentS K) (.stmt s) sc := by
  have all (f args) (h : Enters C sc Γ Δ s f args i) : Entry K u sc f := (Classical.em (K f)).elim
    (fun h => ⟨(raised_enter f).2.mpr (.inl h), (raised_enter f).2.mpr (.inl h)⟩) (entry f args · h)
  exact ⟨reached_le (leading_suits A O) (fun f args h => (all f args h).1) q,
    reached_le (payment_suits A O) (fun f args h => (all f args h).2) q⟩

/-- **The rank falls** at the request, where a last component `d` drops there. -/
theorem raised_falls [FreshNames] {d : Call → ElabScope → Nat} (A : Admissible K u) (O : Outputs K u R sc)
    (entry : ∀ f args, ¬ K f → Enters C sc Γ Δ s f args i → Entry K u sc f)
    (q : Reached C R sc Γ Δ s i) (drop : d i sc < d (.stmt s) sc) :
    WellFoundedRelation.rel (pair (pair (value (leadingS K u)) (value (paymentS K))) d i sc)
      (pair (pair (value (leadingS K u)) (value (paymentS K))) d (.stmt s) sc) :=
  rel_iff.mpr (.of_stays (NestedOrdinaryOutside.stays_pair_iff.mpr (.inr (raised_le A O entry q))) drop)

/-! ## Names outside `K` -/

/-- A chain costs at least the call of each candidate. -/
theorem chain_call {tag : RawExpr} {as : List RawExpr} {fail : RawStmt} {cands : List (String × Nat)}
    (low : value S (.stmt (tree ts tag as cands fail)) sc ≤ n) :
    ∀ c ∈ cands, (S sc).w.call c.1 ≤ n := by
  replace low := Nat.le_trans (Nat.le_add_right _ _) low
  induction cands with
  | nil => nofun
  | cons c cs ih =>
    have blocks := (weight_le.mp low).2.2
    refine List.forall_mem_cons.mpr ⟨?_, ih (blocks _ (.tail _ (.head _)) _ (.head _))⟩
    exact Nat.le_trans (Nat.le_add_right _ _) ((weight_le.mp (blocks _ (.head _) _ (.head _))).1
      (.call c.1 as) (List.mem_append_right _ (.head _)))

/-- `(a, b) = keccak256();` -/
def keccakPair : RawStmt := .tupleAssign [some (.name "a"), some (.name "b")] (.call "keccak256" [])

private theorem first_ne (p : String) (hp : 0 < p.endPos.byteIdx) (ne : 'k' ≠ p.get 0) :
    "keccak256".startsWith p = false := HoistConditional.prefix_first_ne_export _ p hp ne

private theorem keccak_prepared [FreshNames] (C : Contract) (sc : ElabScope) (Γ : ECtx) :
    Prepared C sc Γ keccakPair keccakPair := by
  have named : RawExpr.orderNamed sc.funs (.call "keccak256" []) = pure (.call "keccak256" []) := by
    unfold RawExpr.orderNamed RawExpr.mapM
    cases h : RawExpr.mapMSlack + _ with
    | zero => simp [RawExpr.mapMSlack] at h
    | succ fuel =>
      simp only [RawExpr.mapMFuel_succ, show ModOp.ofName? "keccak256" = none by decide]
      split <;> rfl
  have ty : bytesTy? "keccak256" = none := by
    unfold bytesTy?; rw [first_ne "bytes" (by decide) (by decide)]; rfl
  have bytes : bytesPure C Γ (.call "keccak256" []) = pure (.call "keccak256" []) := by
    rw [bytesPure_call _ _ _ _ (by decide), first_ne "#bytesPrefix" (by decide) (by decide), ty,
      show dynBytesTy "keccak256" = false by decide, show encodeBuiltin "keccak256" = false by decide,
      show ("keccak256" == "string.concat") = false by decide,
      show ("keccak256" == "bytes.concat") = false by decide,
      show ("keccak256" == "erc7201") = false by decide]
    simp only [Bool.false_and, Bool.false_eq_true, if_false, List.mapM_nil, pure_bind]
    split
    · simp only [List.zip_nil_right, List.mapM_nil, pure_bind, ite_self]
    · rfl
  refine ⟨keccakPair, keccakPair, keccakPair, ?_, ?_, ?_, ?_⟩ <;>
    simp only [keccakPair, bytesStmt, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, Option.mapM,
      named, (orderNamed_leaves _).2.1, fnPure_call_nil, (fnPure_other C Γ).2.1, bytes,
      (bytesPure_other C Γ).2.1, narrowPure_call, (narrowPure_other C _ Γ).2.1] <;> rfl

/-- Two locals `a` and `b`, and a local `keccak256` of a function type with two results. -/
def pointerCtx : ECtx := [("a", .val .uint 256 []), ("b", .val .uint 256 []),
  ("keccak256", .val .uint 256 [("#function()returns(uint,uint)", 1)])]

/-- The premise `typed` of `dispatch_rises` holds there. -/
theorem pointer_typed (C : Contract) :
    ∃ ty, fnTyOfExpr C pointerCtx (.name "keccak256") = some ty := by
  have row : "#function()returns(uint,uint)".startsWith "#function(" = true :=
    (Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk
      "#function()returns(uint,uint)".data "#function(".data).trans (by decide)
  simp [pointerCtx, fnTyOfExpr, fnTyOf?, localFn?, lookupBy, LocalTy.shape, fnRow?, row]

private theorem keccak_free (L : Light (S sc)) (free : (S sc).w.call "keccak256" = 0) :
    value S (.stmt keccakPair) sc ≤ 0 :=
  leaf_le rfl rfl rfl (by simp [keccakPair, RawStmt.exprs, exprPotential, exprPotentials, L.atom, free])

/-- Both schemes charge nothing for a name that the passes write. -/
private theorem written_free (A : Admissible K u) (sc : ElabScope) (h : Written f)
    (zero : sliced hoistWeights.call f = 0) :
    (leadingS K u sc).w.call f = 0 ∧ (paymentS K sc).w.call f = 0 :=
  ⟨(if_neg (A.unwritten f h)).trans (A.free sc f h), (if_neg (A.unwritten f h)).trans zero⟩

/-- `i` is a candidate request of `(a, b) = keccak256();`, and both components rise to it. -/
def Rises [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (K : String → Prop)
    (u : ElabScope → String → Nat) (sc : ElabScope) (Γ : ECtx) (i : Call) : Prop :=
  Reached C R sc Γ Γ keccakPair i ∧
    value (leadingS K u) (.stmt keccakPair) sc < value (leadingS K u) i sc ∧
    value (paymentS K) (.stmt keccakPair) sc < value (paymentS K) i sc

/-- **The dispatch rises at a name outside `K`**: where no function `keccak256` is declared, the name has
a function type at `Γ` (as at `pointerCtx`) and a function `g` of `K` is in scope, both components rise
from `(a, b) = keccak256();` to the candidate chain with `g` alone. So `raised_le` needs an input there. -/
theorem dispatch_rises [FreshNames] (A : Admissible K u) {g : String} (reserved : K g)
    (scope : sc.funs.any (·.1 == g) = true) (own : sc.funs.all (·.1 != "keccak256") = true)
    (typed : ∃ ty, fnTyOfExpr C Γ (.name "keccak256") = some ty) :
    Rises C R K u sc Γ (Call.stmt (tree [some (.name "a"), some (.name "b")] (.name "keccak256") [] [(g, 1)]
      .revert)) := by
  have key := written_free A sc (f := "keccak256") (.fixed (by decide)) (by decide)
  have rises {S : ElabScope → Scheme} (L : Light (S sc)) (free : (S sc).w.call "keccak256" = 0)
      (pos : 0 < (S sc).w.call g) : value S (.stmt keccakPair) sc < value S (.stmt (tree
        [some (.name "a"), some (.name "b")] (.name "keccak256") [] [(g, 1)] .revert)) sc :=
    Nat.lt_of_le_of_lt (keccak_free L free) <| Nat.lt_of_not_le fun low =>
      Nat.not_le_of_lt pos (chain_call low (g, 1) (.head _))
  have charged {r c} (hr : 0 < r) : 0 < charge K r c g := by rw [charge, if_pos reserved]; omega
  exact ⟨.request (keccak_prepared C sc _) (.assign _ _)
    (.chain ⟨.inr ⟨own, rfl, rfl⟩, typed⟩ (.inr ⟨_, rfl⟩)
      nofun rfl (List.forall_mem_singleton.mpr scope) (.inl rfl)),
    rises (scheme_light ..) key.1 (charged (by decide)),
    rises (scheme_light ..) key.2 (charged (by decide))⟩

/-- **The result rises at a name outside `K`**: where `keccak256` is not called as a function value,
both components rise from `(a, b) = keccak256();` to its `.callRet`, whether it is declared or not. -/
theorem result_rises [FreshNames] (A : Admissible K u)
    (plain : sc.funs.all (·.1 != "keccak256") = true → fnTyOf? C Γ "keccak256" = none) :
    Rises C R K u sc Γ (Call.callRet "keccak256" [] none 256 true false false false) := by
  have key := written_free A sc (f := "keccak256") (.fixed (by decide)) (by decide)
  have cast : castTy? "keccak256" = none := by
    unfold castTy? narrowTy?
    rw [first_ne "uint" (by decide) (by decide), first_ne "int" (by decide) (by decide)]; rfl
  refine ⟨.request (keccak_prepared C sc _) (.assign _ _)
    (.result ⟨cast, nofun, plain⟩ nofun),
    Nat.lt_of_le_of_lt (keccak_free (scheme_light ..) key.1) ?_,
    Nat.lt_of_le_of_lt (keccak_free (scheme_light ..) key.2) ?_⟩
  · change 0 < max (u sc "keccak256") 1 + 0; omega
  · change 0 < max (sliced hoistWeights.call "keccak256") 3 + 0; omega

-- `elabTupleWith`, run on `(a, b) = keccak256();`: it requests the chain with the candidate `g` at
-- `pointerCtx`, and the `.callRet` where `keccak256` is no local.
#guard
  let d : FunDecl := { params := [], rets := .replicate 2 ("uint", .prim .uint), body := [] }
  let C : Contract := { vars := [], funs := [("g", d)] }
  let stop {α : Type} (m : String) : ElabM α := throw m
  let rc : ElabRec C := { (default : ElabRec C) with hoistCallArgs := fun _ as => pure (default, as) }
  let pr : PanicProducerRec C := ⟨fun _ _ _ _ _ _ _ _ => stop "", fun
    | [.ite (.binop .eqB (.name "keccak256") (.num 1)) [.tupleAssign _ (.call "g" [])] [.revert]] =>
      stop "chain"
    | _ => stop "", fun _ _ => stop "", fun f _ _ _ _ _ _ _ => stop f⟩
  let run (Γ : ECtx) : String := match elabTupleWith C rc pr [some (.name "a"), some (.name "b")]
      (.call "keccak256" []) false { funs := C.funs } (Γ, 0) {} with
    | .error e => e | .ok _ => ""
  run pointerCtx == "chain" && run (pointerCtx.take 2) == "keccak256"

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTuples.transfer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transfer
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTuples.raised_falls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_falls
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTuples.dispatch_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatch_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTuples.result_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms result_rises

end Solidity.ElabKnotLaws.RankClosed.RaisedStatementTuples
