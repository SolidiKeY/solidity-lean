import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputsPayment
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailAlignedRoute
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailDispatchPaymentCharges
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailDeclaredReachedPaymentCharges
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailPreparationPaymentCharges
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailDispatchAssembly

/-! # Memory dispatches of the call tail, through any name

A call of a local `f` of function type with a result in memory is written as a chain of tests, one for each
function that `f` can hold (`TailRequest.dispatchTree`). If `f` is a name that the passes write, such as `bool8`,
or `#sliceV`, charges as those of `RaisedEntry.entry` can leave `f` free, and the chain can cost more.

* **What production asks for.** Each successful preparation writes a chain of exactly the `candidates`
  (`reached_of_run`): the functions in scope with the signature of the value that may be a value, whatever their
  names are. For a route, `memory_below` gives the memory clauses of the tail field from the captures, the
  destination and `Reached` in place of `dispatchTree`. `tail_route` does not need it.
* **There the rank rises.** `tail_fails`: the tail field does not hold at `pair (pair (value A) (value B)) q`,
  whatever `B` and `q` are, if a run writes a chain at `f()` with a candidate that `A` charges more than `f`. The
  example after it has such charges. The runs at the end, with callbacks that only return, not at a measured knot,
  make that chain at `bool8` and `#sliceV`, with a function `#callValue` in scope. They also test the typing of
  `f`, a premise because `canonFnTy` is `partial`.
* **The repair** is that of `EntryResidual.lean` (step `et3r-rank-closed-entry-residual`), repeated here because it
  has not landed: each candidate costs the floor. `comp_stays`: a component of a measure that `Covers` rises at no
  constructor of `TailRequest`, for outputs that it does not charge more. `entry_covering` gives `Covers` for the
  entry charges, names of `K` at least `r` and others `u`, if `#callValue` is in `K`, `r` bounds `u` and the
  functions in scope are in `D`. `leading_covers`, `calls_covers` and `loops_stays` are for the three components.
* **The tail field.** `rank_bounds`: `rank q`, these three components before any `q`, has the bounds that `q` has,
  for outputs that are `Kept`. `tail_route`: `CallEntry.TailRoute`, the statement of `RankCompose.OpenRoutes.tail`,
  at `rank (FreshCallValue.refined C)`, for the knot of any rank, every contract and every choice of fresh names.

**What is left.** That the three components do not rise at the other families of requests is not proved here:
* the passes; the hoist before the call tail (slices, encoders, decoders, hashes); the statements that these,
  `ecrecover`, `erc7201`, slice copies, `**` and loops write;
* statements that become statements: `require` and `revert` with errors, tuples and their dispatch, dispatches
  with memory results outside the tail, pushes, sends, `try`, compound assignments;
* the arms of a `.callRet`: scalar dispatches, the captured call and external calls.
**`Solidity.Goals.elabKernelTotal` is not proved here.** -/
namespace Solidity.ElabKnotLaws.RankClosed.EntryTailDispatch
open Semantics ElabV2 ElabV3 ElabV3.StructLiterals ElabAgree ElabAgree.CallDispatchConditional CallArm
open ElabAgree.HoistCallTailDecreases ElabAgree.HoistBuiltinDecreases
open DispatchReserve (roots charge)
open LoopCodings (most peak peaks most_le peaks_le peak_le)
open StatementLexLift (stays_nat_iff)
open TailCodings (Declared)
open TailDispatchAssembly (tree)
open TailLexLift (TailRequest pair)
open TryPushCodings (Written Conditions le_most)
open ElabAgree.Out CallArm.Out
/-! ## What production writes -/
section Reached
variable {C : Contract} {sc : ElabScope} {h : RawExpr} {ty : String} {rest : List RawExpr}
/-- **The functions that a dispatch at the type `ty` tests**, with their tags: those of `C` with that
signature that may be a value and are in scope. No name is excluded. -/
def candidates (C : Contract) (sc : ElabScope) (ty : String) : List (String × Nat) :=
  (C.funs.zipIdx.filter fun ((g, d), _) => fnInternal C g && FunDecl.sigTy? C d == some ty &&
    fnReachable C g && sc.funs.any (·.1 == g)).map fun ((g, _), i) => (g, i + 1)
/-- **The chain of tests that production writes** when it calls the value `h`, of the type `ty`, on `rest`. The
tag is `h` itself or a capture, never an argument. -/
def Reached (C : Contract) (sc : ElabScope) (h : RawExpr) (ty : String) (rest : List RawExpr) (i : Call) : Prop :=
  ∃ (tag : RawExpr) (dst : String) (ys : List String), (∃ ps r, fnParts? ty = some (ps, [r], false)) ∧
    ys.length = rest.length ∧ (tag = h ∨ ∃ t, tag = .name t) ∧ i = tree sc tag dst ys (candidates C sc ty)
theorem candidate_declared {c : String × Nat} (hc : c ∈ candidates C sc ty) : Declared sc c.1 := by
  obtain ⟨⟨⟨g, d⟩, i⟩, hm, rfl⟩ := List.mem_map.mp hc
  simpa using (Bool.and_eq_true_iff.mp (List.mem_filter.mp hm).2).2
/-- So each is a request of `TailRequest.dispatchTree`. -/
theorem Reached.request {R : RawExpr → RawExpr → Prop} {f : String} {args : List RawExpr} {i : Call}
    (v : ValueCall C sc f args h rest) (hi : Reached C sc h ty rest i) : TailRequest C R sc f args i := by
  obtain ⟨_, dst, _, _, length, tag, rfl⟩ := hi
  exact .dispatchTree dst v (tag.imp_right .inr) length (by
    simpa [candidates] using List.length_filter_le _ C.funs.zipIdx) fun _ => candidate_declared
variable [FreshNames]
attribute [local irreducible] fnParts? fnRefElem? fnRefStruct? fnCompTy? fnInternal FunDecl.sigTy? fnReachable
  fnTaken dispatchCaptures freshCapture
/-- **Every successful preparation writes that chain.** -/
theorem reached_of_run {d : MemoryDispatchInput} (ho : ElabAgree.Out sc (memoryDispatchPrefix C h ty rest) d) :
    Reached C sc h ty rest (.stmt (d.dispatch sc)) := by
  obtain ⟨-, -, names, length, -⟩ := memoryPrefix_out C ho (fun _ => True) trivial (fun _ _ => trivial)
    fun _ => trivial
  obtain ⟨ys, actuals⟩ : ∃ ys : List String, d.actuals = ys.map .name :=
    ⟨d.actuals.map fun | .name y => y | _ => "", by
      rw [List.map_map]
      exact (List.map_id _).symm.trans (List.map_congr_left fun a ha => by obtain ⟨y, rfl⟩ := names a ha; rfl)⟩
  suffices (∃ ps r, fnParts? ty = some (ps, [r], false)) ∧ (d.tag = h ∨ ∃ t, d.tag = .name t) ∧
      d.cands = candidates C sc ty by
    refine ⟨d.tag, d.dst, ys, this.1, by simpa [actuals] using length, this.2.1, ?_⟩
    rw [MemoryDispatchInput.dispatch, actuals, this.2.2]; rfl
  clear names length actuals
  unfold memoryDispatchPrefix at ho
  split at ho
  case h_2 => exact (not_throw ho).elim
  rename_i ps r parts
  refine ⟨⟨ps, r, parts⟩, ?_⟩
  dsimp -zeta only at ho
  extract_lets taken cands finish at ho
  have hf (T : RawTy) (hr : ElabAgree.Out sc (finish T) d) :
      (d.tag = h ∨ ∃ t, d.tag = .name t) ∧ d.cands = candidates C sc ty := by
    dsimp only [finish] at hr
    split at hr
    case isFalse => exact (not_throw hr).elim
    simp only [pure_bind] at hr
    split at hr; · exact (not_throw hr).elim
    obtain ⟨scope, hs, hr⟩ := hr.bind
    cases (show scope = sc by rcases hs with ⟨_, _, _, _, hs⟩; cases hs; rfl)
    obtain ⟨cs, hc, hr⟩ := hr.bind
    have hc : cs = candidates C sc ty := by
      refine out_forIn_prefix (sc := sc) (seen := []) (fun seen cs => cs = (seen.filter fun ((g, d), _) =>
        fnInternal C g && FunDecl.sigTy? C d == some ty && fnReachable C g && sc.funs.any (·.1 == g)).map
          fun ((g, _), i) => (g, i + 1)) ?_ rfl hc
      rintro seen ⟨⟨g, d⟩, i⟩ cs r - rfl hstep
      repeat' split at hstep
      all_goals first
        | exact ⟨_, pure_value hstep, by simp_all [List.filter_append]⟩
        | (obtain ⟨_, ht, _⟩ := hstep.bind; exact (not_throw ht).elim)
    split at hr
    · obtain ⟨t, _, hr⟩ := hr.bind
      obtain ⟨dst, _, hr⟩ := hr.bind
      rw [pure_value hr]; exact ⟨.inr ⟨_, rfl⟩, hc⟩
    · obtain ⟨cap, hcap, hr⟩ := hr.bind
      obtain ⟨dst, _, hr⟩ := hr.bind
      rw [pure_value hr]; refine ⟨?_, hc⟩
      obtain ⟨_, _, _, tag, _⟩ := dispatchCaptures_shape C sc h ty ps rest cap hcap
      unfold DispatchTag at tag; split at tag
      · exact .inr ⟨_, tag.choose_spec.2⟩
      · exact .inl tag.2
  repeat' first
    | exact hf _ ho | exact (not_throw ho).elim | (simp only [pure_bind] at ho) | split at ho
/-- **The step of a route of the tail field that uses `Reached` in place of `TailRequest.dispatchTree`**: the
two clauses `memory` of `HoistConditional.DispatchBelow` have this form, at the type `ty` of the value. -/
theorem memory_below {α : Type} [WellFoundedRelation α] {μ : Call → ElabScope → α} {a : α}
    {k : DecodeKnot C} {st : ECtx × Nat} {memo : CallMemo}
    (capture : ∀ s, Capture (Operand (h :: rest)) s → WellFoundedRelation.rel (μ (.stmt s) sc) a)
    (destination : ∀ T y, WellFoundedRelation.rel (μ (.stmt (.declMemory T y none)) sc) a)
    (chain : ∀ i, Reached C sc h ty rest i → WellFoundedRelation.rel (μ i sc) a) :
    MemoryDecrease C μ a k sc h ty rest st memo := by
  intro d st₁ m₁ run
  obtain ⟨pre, -⟩ := memoryPrefix_out C ⟨_, _, _, _, run⟩ (Operand (h :: rest)) (.inl (.head _))
    (fun _ ha => .inl (.tail _ ha)) fun z => .inr ⟨z, rfl⟩
  refine ⟨statementsDecrease_of_mem (fun s hs => ?_) _ _, fun _ st₂ m₂ _ =>
    statementsDecrease_of_mem (fun s hs => ?_) _ _⟩
  · rcases List.mem_append.mp hs with hs | hs
    · exact capture s (pre s hs)
    cases List.mem_singleton.mp hs; exact destination _ _
  · cases List.mem_singleton.mp hs; exact chain _ (reached_of_run ⟨_, _, _, _, run⟩)
end Reached
/-! ## There the entry rank rises -/
section Rises
open DispatchReserve (Scheme value nested_le statement_call)
variable {C : Contract} {sc : ElabScope} {f g : String} {A B : ElabScope → Scheme}
private theorem chain_pays {tag dst as fail} {cands : List (String × Nat)} {c : String × Nat} (hc : c ∈ cands) :
    (A sc).w.call c.1 ≤ value A (.stmt (CallArm.memoryChain tag dst as fail cands)) sc := by
  induction cands with
  | nil => cases hc
  | cons d cands ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (statement_call (.tail _ (.head _))))
        (nested_le (t := .assign (.name dst) (.call c.1 as)) (.head _) (.head _) rfl)
    · exact Nat.le_trans (ih hc) (nested_le (.tail _ (.head _)) (.head _) rfl)
variable [FreshNames]
/-- **The route of the tail field fails** at `f()` for a local `f` whose first charge is below that of a
function that production tests, as soon as a run writes the chain: `prefixRun` and `captures` are the two
steps that `HoistConditional.NamedValueBelow.memory` speaks of. No second scheme and no last component help. -/
theorem tail_fails {β : Type} [WellFoundedRelation β] {q : Call → ElabScope → β} {k : DecodeKnot C}
    {st st₁ st₂ : ECtx × Nat} {memo m₁ m₂ : CallMemo} {ty r : String} {ps : List String} {ext : Bool}
    {d : MemoryDispatchInput} {P : SProg C} {n : Nat}
    (v : ValueCall C sc f [] (.name f) []) (other : f ≠ callValueName)
    (typed : fnTyOf? C st.1 f = some ty) (parts : fnParts? ty = some (ps, [r], ext)) (mem : fnMemRet C r = true)
    (prefixRun : Returned (memoryDispatchPrefix C (.name f) ty []) sc st memo d st₁ m₁)
    (captures : Returned (elabStmtsPWith C (fun s => k (.stmt s))
      (d.pre ++ [.declMemory d.dstTy d.dst none])) sc st₁ m₁ P st₂ m₂)
    (hg : (g, n) ∈ candidates C sc ty) (more : (A sc).w.call f < (A sc).w.call g) :
    ¬ HoistBuiltinDecreases.CallEntry.TailRoute C (pair (pair (value A) (value B)) q) k := fun route => by
  have none {a : Nat × Nat × Nat} : ¬ WellFoundedRelation.rel a a :=
    WellFoundedRelation.wf.induction (C := fun a => ¬ WellFoundedRelation.rel a a) a fun a ih h => ih a h h
  have undeclared : sc.funs.all (·.1 != f) = true := v.callee.elim (absurd ·.1 other) (·.1)
  have below := route f [] sc st memo v.dispatched.enters.generic v.dispatched.enters.literal
    v.dispatched.enters.later
  simp only [HoistConditional.CallTailBelow, v.dispatched.unselected, undeclared, Bool.true_and, typed,
    show (!(C.structFields f).isEmpty) = false by simpa [undeclared] using v.dispatched.plain,
    HoistConditional.DispatchBelow, beq_eq_false_iff_ne.mpr other, Bool.false_eq_true, if_false, if_true] at below
  have low := ((below.memory ps r ext parts mem d st₁ m₁ prefixRun).2 P st₂ m₂ captures).1
  obtain ⟨tag, dst, ys, _, _, _, e⟩ := reached_of_run ⟨_, _, _, _, prefixRun⟩
  rw [e] at low
  have low := ((Prod.lex_def.mp low).resolve_left none).2
  have low : value A (tree sc tag dst ys (candidates C sc ty)) sc ≤ (A sc).w.call f := by
    rcases Prod.lex_def.mp low with low | ⟨same, _⟩
    · exact (Prod.lex_def.mp low).elim Nat.le_of_lt fun h => Nat.le_of_eq h.1
    · exact Nat.le_of_eq (congrArg Prod.fst same)
  exact Nat.not_le.mpr more (Nat.le_trans (chain_pays hg) low)
/-- The entry charges are such an `A` where `f` is neither raised nor charged, as names of `Written` are. -/
example {K : String → Prop} {u h : String → Nat} {p} (reserve : K callValueName) (out : ¬ K f) (free : u f = 0) :
    (DispatchReserve.scheme (charge K 1 u) h p).w.call f <
      (DispatchReserve.scheme (charge K 1 u) h p).w.call callValueName := by
  simp only [DispatchReserve.scheme_call, charge, if_pos reserve, if_neg out]; omega
end Rises
/-! ## The repair: down to `calls`, the definitions of the step `et3r-rank-closed-entry-residual` -/
section Repair
variable {g : RawExpr → Nat} {k n : Nat} {sc : ElabScope} {f : String} {args as : List RawExpr}
  {res : Option (Var × PrimTy)} {w : Nat} {t c₀ rn sf : Bool}
/-- The most that `g` gives an expression of `s`, or a call that a call statement in `s` makes. -/
def weigh (g : RawExpr → Nat) (s : RawStmt) : Nat := max (peak g s) (most g (s.flatMapDeep roots))
/-- What a `.callRet` is measured at: only `#callValue` pays for its head. -/
def entry (g : RawExpr → Nat) (f : String) (as : List RawExpr) : Nat :=
  if f = callValueName then g (.call f as) else most g as
/-- **The component of a measure `g`**, which may read the scope, less a floor `k`. -/
def comp (g : ElabScope → RawExpr → Nat) (k : Nat) : Call → ElabScope → Nat
  | .hoist e, sc => g sc e - k
  | .callRet f as .., sc => entry (g sc) f as - k
  | .stmt s, sc => weigh (g sc) s - k
theorem weigh_le {s : RawStmt} : weigh g s ≤ n ↔ (∀ e ∈ s.exprs, g e ≤ n) ∧
    (∀ e ∈ roots s, g e ≤ n) ∧ ∀ b ∈ s.blocks, ∀ t ∈ b, weigh g t ≤ n := by
  rw [weigh, Nat.max_le, peak_le, RawStmt.flatMapDeep_eq]
  simp only [weigh, Nat.max_le, peaks_le, most_le, List.mem_append, List.mem_flatMap]
  exact ⟨fun ⟨⟨own, blocks⟩, deep⟩ => ⟨own, fun e he => deep e (.inl he), fun b hb t ht =>
      ⟨blocks b hb t ht, fun e he => deep e (.inr ⟨b, hb, t, ht, he⟩)⟩⟩,
    fun ⟨own, root, all⟩ => ⟨⟨own, fun b hb t ht => (all b hb t ht).1⟩, fun e he => he.elim (root e)
      fun ⟨b, hb, t, ht, he⟩ => (all b hb t ht).2 e he⟩⟩
open Classical in
/-- **What a call of `f` is due**, if its arguments are due `n`: `n` for a name that the passes write;
one for a name in `D` if `n` is zero; else `u f` more than `n`, or than one if `n` is zero. -/
noncomputable def owed (D : String → Prop) (u : String → Nat) (f : String) (n : Nat) : Nat :=
  if Written f then n else if n = 0 ∧ D f then 1 else u f + max n 1
mutual
/-- The due of an expression along its costliest path. Operators are free, `**` included. -/
noncomputable def due (D : String → Prop) (u : String → Nat) : RawExpr → Nat
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => due D u a
  | .index a b | .assign a b | .opAssign _ a b | .binop _ a b => max (due D u a) (due D u b)
  | .ternary c a b | .modular _ c a b => max (due D u c) (max (due D u a) (due D u b))
  | .call f as | .named f _ as => owed D u f (dues D u as)
  | .tuple as => dues D u as
  | .num _ | .name _ | .bool _ | .env _ => 0
/-- The largest due in a list. -/
noncomputable def dues (D : String → Prop) (u : String → Nat) : List RawExpr → Nat
  | [] => 0
  | a :: as => max (due D u a) (dues D u as)
end
variable {D : String → Prop} {u : String → Nat}
theorem owed_bounds {i j : Nat} (h : i ≤ j) : i ≤ owed D u f i ∧ owed D u f i ≤ owed D u f j := by
  unfold owed; repeat' split
  all_goals first | omega | simp_all
theorem dues_most (as : List RawExpr) : dues D u as = most (due D u) as := by
  induction as <;> simp_all [dues, most]
theorem conditions : Conditions (due D u) where
  part e := by
    cases e <;> simp only [RawExpr.parts, ← dues_most, due, dues, Nat.le_refl]
    case call | named => exact (owed_bounds (Nat.le_refl _)).1
    all_goals omega
  plain e p := by
    cases e <;> first
      | (cases p; done)
      | (simp only [due, RawExpr.parts, most, dues_most]; omega)
  written f as h := by rw [due, owed, if_pos h, dues_most]; exact Nat.le_refl _
  call f as bs h := (owed_bounds (by simpa only [dues_most] using h)).2
  named f ns as bs h := ⟨(owed_bounds (by simpa only [dues_most] using h)).2,
    (owed_bounds (by simpa only [dues_most] using h)).2⟩
/-- The names spared a charge on arguments that are due nothing. -/
def Spared (sc : ElabScope) (f : String) : Prop :=
  Declared sc callValueName ∨ Declared sc f ∨ f ≠ callValueName ∧ f ≠ "#slice"
/-- The charge of `LeadingCount.lead`, with one at `#callValue` where it is undeclared. -/
noncomputable def coders (sc : ElabScope) : String → Nat :=
  charge (fun f => f = callValueName ∧ ¬ Declared sc callValueName) 1 (LeadingCount.lead sc)
/-- **The leading count**: nothing is spared. -/
noncomputable abbrev leading : Call → ElabScope → Nat := comp (fun sc => due (fun _ => False) (coders sc)) 1
/-- **The payment for calls**: the landed charges, with a reserve of three at `#callValue`. -/
noncomputable abbrev calls : Call → ElabScope → Nat :=
  comp (fun sc => due (Spared sc) (charge (· = callValueName) 3 (SlicePayment.sliced LoopPayment.hoistWeights.call))) 1
/-! ## It rises at no request of the call tail -/
/-- **What the comparisons use of a measure**: the landed conditions, and for a function in scope that it costs
at most `k` on names and that `#callValue` covers its redirected call. -/
structure Covers (g : RawExpr → Nat) (k : Nat) (sc : ElabScope) : Prop extends Conditions g where
  scope : ∀ f as, Declared sc f → DispatchNames as → g (.call f as) ≤ k
  redirect : ∀ f x as, Declared sc f → g (.call f as) ≤ max k (g (.call callValueName (x :: as)))
variable {C : Contract} {R : RawExpr → RawExpr → Prop} {i : Call} {G : ElabScope → RawExpr → Nat}
/-- Hoisting an expression asks for no call statement. -/
private theorem requests_roots {a : RawExpr} {s : RawStmt} (q : Requests C R a (.stmt s)) :
    s.flatMapDeep roots = [] := by
  generalize e : Call.stmt s = i at q
  induction q with
  | call | named => cases e
  | operand _ _ ih => exact ih e
  | generated g =>
    cases e
    cases g <;> first
      | (simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots]; done)
      | (rename_i hs
         simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
         rcases hs with rfl | rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots])
/-- A chain of tests costs no more than its tag or the floor, whatever functions in scope it calls. -/
private theorem chain_weighs (L : Covers g k sc) {tag fail dst} {cands : List (String × Nat)}
    (names : DispatchNames as) (ht : g tag ≤ n) (floor : k ≤ n) (known : ∀ c ∈ cands, Declared sc c.1)
    (hf : fail = .revert ∨ fail = panicRevert) : weigh g (CallArm.memoryChain tag dst as fail cands) ≤ n := by
  have num (z : Nat) : g (.num z) ≤ n := L.node_le rfl nofun
  induction cands with
  | nil =>
    rcases hf with rfl | rfl <;> refine weigh_le.mpr ⟨?_, nofun, nofun⟩; · nofun
    exact List.forall_mem_singleton.mpr <| L.written_le (.fixed (by decide)) (by simp [num])
  | cons c cands ih =>
    have own := Nat.le_trans (L.scope _ _ (known c (.head _)) names) floor
    have one : weigh g (.assign (.name dst) (.call c.1 as)) ≤ n := weigh_le.mpr ⟨by
      simpa [RawStmt.exprs] using ⟨L.node_le (e := .name dst) rfl nofun, own⟩, nofun, nofun⟩
    have test : g (.binop .eqB tag (.num c.2)) ≤ n := L.node_le rfl (by simpa [RawExpr.parts] using ⟨ht, num _⟩)
    exact weigh_le.mpr ⟨by simpa [CallArm.memoryChain, RawStmt.exprs] using test, nofun, by
      simpa [CallArm.memoryChain, RawStmt.blocks, one] using ih fun c hc => known c (.tail _ hc)⟩
/-- **No request of the call tail costs more than the call**, at any measure that `Covers`, for outputs that
it does not charge more. At `dispatchTree` no candidate is charged, whatever name `f` is. -/
theorem comp_stays (L : Covers (G sc) k sc) (keeps : ∀ e a, R e a → G sc a ≤ G sc e)
    (r : TailRequest C R sc f args i) : comp G k i sc ≤ comp G k (.hoist (.call f args)) sc := by
  have arg {f args a} (ha : a ∈ args) : G sc a ≤ G sc (.call f args) := L.mem (e := .call f args) ha
  have name (z : String) {n} : G sc (.name z) ≤ n := L.node_le rfl nofun
  have asks {a i n} (q : Requests C R a i) (le : G sc a ≤ n) : comp G k i sc ≤ n - k := by
    have low := Nat.le_trans (TryPushCodings.requests_le L.toConditions keeps q) le
    cases i with
    | hoist => exact Nat.sub_le_sub_right low k
    | callRet => exact (TailAlignedRoute.requests_no_result q).elim
    | stmt s => exact Nat.sub_le_sub_right (Nat.max_le.mpr ⟨low, by rw [requests_roots q]; exact Nat.zero_le _⟩) k
  have leaf {s : RawStmt} {n} (own : ∀ e ∈ s.exprs, G sc e ≤ n) (h : roots s = []) (b : s.blocks = []) :
      comp G k (.stmt s) sc ≤ n - k := Nat.sub_le_sub_right (weigh_le.mpr ⟨own, by simp [h], by simp [b]⟩) k
  have result {args' : List RawExpr} {res w t c₀ rn sf} (le : most (G sc) args' ≤ most (G sc) args) :
      comp G k (.callRet f args' res w t c₀ rn sf) sc ≤ comp G k (.hoist (.call f args)) sc := by
    refine Nat.sub_le_sub_right ?_ k
    unfold entry; split <;> first | exact L.call _ _ _ le | exact Nat.le_trans le (L.part (.call f args))
  have held {h e : RawExpr} {rest : List RawExpr} (v : ValueCall C sc f args h rest)
      (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) : G sc e ≤ G sc (.call f args) := by
    rcases v.callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases he with rfl | he | ⟨z, rfl⟩ <;>
      first | exact name _ | exact arg (by simp_all)
  have base {b : RawExpr} : G sc b ≤ G sc (.call callValueName [.field b "push"]) :=
    Nat.le_trans (L.mem (e := .field b "push") (.head _)) (arg (.head _))
  cases r with
  | conversion _ _ r => exact asks r (arg (.head _))
  | argument _ _ ha r => exact asks r (arg ha)
  | lateCopy T y x => exact leaf (by simpa [RawStmt.exprs] using name x) rfl rfl
  | declaredResult _ _ _ prepared =>
    refine result (most_le.mpr fun b hb => ?_)
    rcases prepared b hb with hb | ⟨a, ha, ⟨x, rfl⟩ | out⟩ <;> first | exact le_most hb | exact name x | skip
    exact Nat.le_trans (keeps _ _ out) (le_most ha)
  | valueResult => exact result (Nat.le_refl _)
  | structCapture y _ _ _ hm =>
    have own := arg (f := f) (List.of_mem_zip hm).2
    unfold StructLiterals.capture; split <;> exact leaf (by simpa [RawStmt.exprs] using own) rfl rfl
  | structWrite _ order hs =>
    simp only [writes, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨m, a⟩, hm, rfl⟩
    · exact leaf nofun rfl rfl
    have ha := (List.of_mem_zip hm).2
    refine leaf (List.forall_mem_cons.mpr ⟨L.node_le rfl (List.forall_mem_singleton.mpr (name _)),
      List.forall_mem_singleton.mpr ?_⟩) rfl rfl
    rcases order with ⟨_, rfl⟩ | ⟨_, ys, rfl⟩
    · exact arg ha
    · obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha; exact name y
  | base _ r => exact asks r base
  | push T x _ out => exact leaf (List.forall_mem_singleton.mpr (Nat.le_trans (keeps _ _ out) base)) rfl rfl
  | @redirect g rest _ known => have := L.redirect g (.name g) rest known; simp only [comp]; omega
  | dispatchCapture v he hs =>
    have own := held v he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> exact leaf (by simp [RawStmt.exprs, own]) rfl rfl
  | @dispatchTree _ _ _ _ tag dst ys cands v ht _ _ known =>
    have low := chain_weighs L (dst := dst) (as := ys.map .name) (n := max k (G sc (.call f args)))
      (fun e he => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp he; exact ⟨y, rfl⟩)
      (Nat.le_trans (held v ht) (Nat.le_max_right _ _)) (Nat.le_max_left _ _) known
      (fail := if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) (by split <;> simp)
    simp only [comp]; omega
/-- **When the due `Covers`**: a function in scope is free, or is in `D` and charged no more than
`#callValue`. -/
theorem due_covering (free : ∀ f, Declared sc f → u f = 0 ∨ D f ∧ u f ≤ u callValueName) :
    Covers (due D u) 1 sc where
  toConditions := conditions
  scope f as h names := by
    have none : dues D u as = 0 := (dues_most as).trans (Nat.le_zero.mp (most_le.mpr fun a ha => by
      obtain ⟨z, rfl⟩ := names a ha; exact Nat.le_refl _))
    have := free f h
    rw [due, none, owed]; repeat' split <;> simp_all
  redirect f x as h := by
    have := free f h
    simp only [due, dues, owed, if_neg (DispatchReserve.callable_written callValueName · (.inl rfl))]
    repeat' split
    all_goals first | omega | (simp_all; done) | (simp_all; omega)
/-- **The entry charges are covered too**: names of `K` cost at least `r`, any other what `u` says, if
`#callValue` is in `K`, `r` bounds `u`, and the functions in scope are spared. -/
theorem entry_covering {K : String → Prop} {r : Nat} (reserve : K callValueName) (low : ∀ f, u f ≤ r)
    (spared : ∀ f, Declared sc f → D f) : Covers (due D (charge K r u)) 1 sc :=
  due_covering fun f h => .inr ⟨spared f h, by
    have := low f; have := low callValueName; unfold charge; rw [if_pos reserve]; split <;> omega⟩
theorem leading_covers : Covers (due (fun _ => False) (coders sc)) 1 sc := due_covering fun _ h =>
  .inl ((if_neg fun k => k.2 (k.1 ▸ h)).trans (LeadingCount.lead_declared h))
theorem calls_covers : Covers (due (Spared sc) (charge (· = callValueName) 3 (SlicePayment.sliced
    LoopPayment.hoistWeights.call))) 1 sc :=
  entry_covering rfl (fun f => (DispatchReserve.charges_low (sc := sc) f).2) fun _ h => .inr (.inl h)
end Repair
/-! ## The tail -/
section Tail
variable {C : Contract} {R : RawExpr → RawExpr → Prop} {β : Type} [WellFoundedRelation β]
/-- **What a hoisted value keeps**: it has no effect, no more `**` and no more weight. -/
def Kept (C : Contract) (e a : RawExpr) : Prop :=
  a.hasIncDec = false ∧ OutputsPayment.powers a ≤ OutputsPayment.powers e ∧ RankPotential.Within C e a
/-- **An expression without effects costs nothing**, at any measure with the landed conditions. -/
theorem silent {g : RawExpr → Nat} (h : Conditions g) (e : RawExpr) (calm : e.hasIncDec = false) : g e ≤ 0 := by
  have parts (a) (ha : a ∈ e.parts) : g a ≤ 0 := by
    have : a.nodes < e.nodes := RawExpr.measure_nodes.part e a ha
    refine silent h a ?_
    cases e <;> simp_all [RawExpr.parts, RawExpr.hasIncDec, RawExpr.any] <;>
      first | exact calm.2 a ha | (rcases ha with rfl | rfl | rfl <;> simp_all) | skip
  cases e with
  | call f args =>
    refine h.written_le ?_ parts
    simp only [RawExpr.hasIncDec, RawExpr.any, Bool.or_eq_false_iff] at calm
    by_cases lit : f = bytesLitName; · exact .fixed (lit ▸ by decide)
    cases hc : castTy? f <;> cases hb : bytesTy? f <;> simp_all <;> exact .primitive (by simp_all)
  | named => simp [RawExpr.hasIncDec, RawExpr.any] at calm
  | _ => exact h.node_le rfl parts
termination_by e.nodes
/-- The payment for `**` and source loops: the landed one, with every call free. -/
abbrev loops : Call → ElabScope → Nat := SlicePayment.paymentAt fun _ => 0
open TailPreparationPaymentCharges TailDispatchPaymentCharges in
theorem loops_stays {sc : ElabScope} {f : String} {args : List RawExpr} {i : Call}
    (keep : ∀ e a, R e a → OutputsPayment.powers a ≤ OutputsPayment.powers e) (r : TailRequest C R sc f args i) :
    loops i sc ≤ loops (.hoist (.call f args)) sc := by
  refine stays_nat_iff.mp ?_
  have keep : LoopPaymentCharges.OutputsKeep (fun _ => 0) R := keep
  cases r with
  | conversion e s r => exact conversion rfl keep e s r
  | argument d n m r => exact argument rfl keep d n m r
  | lateCopy T y x d n o k => exact lateCopy T y x d n o k
  | declaredResult _ _ _ prepared => exact stays_nat_iff.mpr (Nat.le_trans
      (TailDeclaredReachedPaymentCharges.prepared_cost keep prepared) (Nat.le_add_left _ _))
  | valueResult x w v => exact valueResult x w v
  | structCapture y _ _ _ m => exact structCapture _ y m
  | structWrite _ v m => exact structWrite v m
  | base d r => exact base rfl keep d r
  | push T x _ r => exact push keep T x r
  | redirect => exact redirect_iff.mpr (Nat.le_refl _)
  | dispatchCapture v e m => exact dispatchCapture v e m
  | dispatchTree dst v t => exact (dispatchTree_iff dst v t).mpr ⟨fun _ _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
/-- **The repaired rank**: the three components in front of a later one `q`. -/
noncomputable abbrev rank (q : Call → ElabScope → β) : Call → ElabScope → Nat × Nat × Nat × β :=
  pair leading (pair calls (pair loops q))
/-- **The bounds of the call tail** at the repaired rank, for any later component `q` that has them. -/
theorem rank_bounds {q : Call → ElabScope → β} (kept : ∀ e a, R e a → Kept C e a)
    (last : CallTailBoundsV2 C R q) : CallTailBoundsV2 C R (rank q) := by
  have low {G : ElabScope → RawExpr → Nat} (L : ∀ sc, Covers (G sc) 1 sc) sc f args i
      (r : TailRequest C R sc f args i) : comp G 1 i sc ≤ comp G 1 (.hoist (.call f args)) sc :=
    comp_stays (L sc) (fun e a h => Nat.le_trans (silent (L sc).toConditions a (kept e a h).1) (Nat.zero_le _)) r
  exact TailLexLift.boundsV2_of_le (TailLexLift.boundsV2_of_le (TailLexLift.boundsV2_of_le last fun _ _ _ _ =>
    loops_stays fun e a h => (kept e a h).2.1) (low fun _ => calls_covers)) (low fun _ => leading_covers)
/-- **The tail field**, `CallEntry.TailRoute`, at the repaired rank and the knot of any rank `μ`: for every
contract and every choice of fresh names. -/
theorem tail_route [FreshNames] [DecidableRel (WellFoundedRelation.rel (α := β))]
    (μ : Call → ElabScope → β) (C : Contract) :
    HoistBuiltinDecreases.CallEntry.TailRoute C (rank (FreshCallValue.refined C)) (knotWith μ C) :=
  TailAlignedRoute.alignedCallTailBelow (R := Kept C) (.of_boundsV2 (rank_bounds (fun _ _ h => h)
      (TailLexLift.boundsV2_mono (fun _ _ h => h.2.2) (RefinedPotential.refined_tailBoundsV2 C)))) _
    fun e sc _ _ out _ _ run =>
      have ho : ElabAgree.Out sc _ out := ⟨_, _, _, _, run⟩
      ⟨OutputCodings.hoisted_calm μ C e sc out ho, OutputsPayment.outputsWithin_powers μ C e sc out ho,
        RankPotential.outputsWithin_knotWith μ C e sc out ho⟩
end Tail
/-! ## Runs of production -/
section Runs
local instance : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"
/-- One function, named `#callValue`, which returns an array in memory. -/
private def world : Contract := { vars := [], funs := [(callValueName,
  { params := [], rets := [("r", .ref bytesR)], retMem := true, body := [] })] }
private def type : String := "function()returns(uint[]memory)"
/-- Callbacks that return, but stop at a test and say which function it calls. -/
private def spy : DecodeKnot world
  | .hoist _ => pure ([], .num 0)
  | .stmt (.ite _ [.assign _ (.call g _)] _) => throw s!"tests {g}"
  | .stmt _ => pure []
  | .callRet g .. => throw s!"callRet {g}"
/-- Production asks for the chain at `f()`, for a local `f` of that type. The guards of the tail, the typing and
the candidate, premises of `tail_fails`, hold there; its premise on charges is not tested. -/
private def reaches (f : String) : Bool :=
  let scope : ElabScope := { funs := world.funs }
  let ctx : ECtx := [(f, .val .uint 256 [("#" ++ type, 1)])]
  (match knotF world spy (.hoist (.call f [])) scope (ctx, 0) {} with
    | .ok _ => false
    | .error e => e == s!"tests {callValueName}") &&
  Conversion.dedicated f [] == false && (RawExpr.call f []).bytesLit?.isNone && !Conversion.earlierBuiltin f &&
  (Conversion.select world scope f []).isNone && (world.structFields f).isEmpty && scope.funs.all (·.1 != f) &&
  fnTyOf? world ctx f == some type && candidates world scope type == [(callValueName, 1)] &&
  (match fnParts? type with | some ([], [r], false) => fnMemRet world r | _ => false)
#guard ["bool8", sliceViewName].all reaches
end Runs
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTailDispatch.Reached.request' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Reached.request
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTailDispatch.memory_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms memory_below
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTailDispatch.tail_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tail_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTailDispatch.entry_covering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_covering
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTailDispatch.tail_route' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tail_route
end Solidity.ElabKnotLaws.RankClosed.EntryTailDispatch
