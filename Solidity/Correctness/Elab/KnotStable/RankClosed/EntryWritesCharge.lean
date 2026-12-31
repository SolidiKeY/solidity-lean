import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementWrites
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementMemoryInitGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementStorageInitGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailAlignedRoute

/-!
# The dispatch charge and the unchecked power at the write statements
`EntryStatementWrites.assign` asks that no function in scope costs more than the callee (`Covers`), and `EntryStatementInit` the same of names in
`Written` and of `#sliceV` (`ExemptPay`); `EntryStatementWrites.pushes_low` leaves out `**`. The repaired rank here asks none of this.
**What production reaches.** The arm of a memory init binds only a call whose callee is declared or `Silent` (`init_callee`), that of a storage init
too (`result_callee`), and that of an assignment also one whose target the run reads as a value local (`assign_callee`). A declared callee gets a
chain only as `#callValue` (`declared_chain`). Other names are dispatched, if at all, by the hoist of the right-hand side. Whether a `Silent` name is
dispatched is left open: the comparisons hold for every callee.
**The repair of the calls** is that of the lane `et3r-rank-closed-entry-tail-dispatch`, copied until `EntryTailDispatch` lands: `calls`, and
`leading` over `LeadingCount.lead`. The leading charge of `EntryRank`, `DecodeDeclaredSlice.leadV2`, is not treated.
**The repair of `**`.** Production pushes `0 ** r` for an unchecked `b.push() **= r` with, say, a name `r`. The landed payment charges that `**`, so
the input fails (`power_rises`; at the raised charges, `RaisedStatementWrites.push_power_rises`). `loops` lets the statement pay (`powerRoots`).
**The result.** At the sites of the write statements (`Sites`) none of the three components rises (`stays`), for every contract, scope, choice of
fresh names and callee, if the output relation is `Kept`, as the outputs of the knot are (`kept_outputs`). So a request drops at `rank q` where `q`
drops at the ties (`drops`). `Sites.inputs` has the inputs `assignCalled`, `storageResult`, `memoryCalled` and `pushOpAssign` of `Own` from it.
**Open.** The drop of `q`, and that no component rises at any other request. These are: call statements, `b.push()++` and `--`, the other pushes and
`pop`, sends, `try`, slice bases, compound assignments, tuples, `require` and `revert`, `if`, blocks, `unchecked` and source loops; the hoists of an
expression and the `.callRet` arms. `loops_transfer` carries a comparison of the payment with free calls over to `loops` where the child holds no push
`**=`; `if`, blocks, `unchecked` and loops can hold one. The first component that the lane `et3r-rank-closed-entry-residual` adds for a declared
`#callValue` is not treated. **`Solidity.Goals.elabKernelTotal` is not proved here.**
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryWritesCharge
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional CallArm HoistBuiltinDecreases LoopCodings OutputCodings
open HoistCallTailDecreases (Requests Output Callee)
open ElabAgree.StmtDecreases (settled isCall top_settled lift_ok Prepared Passed Pushes Appended Left Reaches CallBelow)
open DispatchReserve (roots charge value) open EntryStatementValue (valueAt)
open EntryStatementWrites (Charges Suits headed prepared_low)
open TailCodings (Declared) open TryPushCodings (Written Conditions le_most)
open StatementMemoryInitGeneralOrder (MemoryCallBounds) open StatementStorageInitGeneralOrder (ResultCall)
variable {g : RawExpr → Nat} {k n : Nat} {sc : ElabScope} {f : String} {as : List RawExpr}
/-! ## The repair of `EntryTailDispatch`, copied until it lands -/
/-- The most that `g` gives an expression of `s`, or a call that a call statement in `s` makes. -/
def weigh (g : RawExpr → Nat) (s : RawStmt) : Nat := max (peak g s) (most g (s.flatMapDeep roots))
/-- A `.callRet`: only `#callValue` pays for its head. -/ def entry (g : RawExpr → Nat) (f : String) (as : List RawExpr) : Nat := if f = callValueName then g (.call f as) else most g as
/-- **The component of a measure `g`**, which may read the scope, less a floor `k`. -/
def comp (g : ElabScope → RawExpr → Nat) (k : Nat) : Call → ElabScope → Nat
  | .hoist e, sc => g sc e - k | .callRet f as .., sc => entry (g sc) f as - k | .stmt s, sc => weigh (g sc) s - k
theorem weigh_le {s : RawStmt} : weigh g s ≤ n ↔ (∀ e ∈ s.exprs, g e ≤ n) ∧ (∀ e ∈ roots s, g e ≤ n) ∧ ∀ b ∈ s.blocks, ∀ t ∈ b, weigh g t ≤ n := by
  rw [weigh, Nat.max_le, peak_le, RawStmt.flatMapDeep_eq]; simp only [weigh, Nat.max_le, peaks_le, most_le, List.mem_append, List.mem_flatMap]; grind
open Classical in
/-- **What a call of `f` is due**, if its arguments are due `n`: `n` for a name that the passes write; one for a name in `D` if `n` is zero; else `u
f` more than `n`, or than one if `n` is zero. -/
noncomputable def owed (D : String → Prop) (u : String → Nat) (f : String) (n : Nat) : Nat :=
  if Written f then n else if n = 0 ∧ D f then 1 else u f + max n 1
mutual
/-- The due of an expression along its costliest path. Operators are free, `**` included. -/
noncomputable def due (D : String → Prop) (u : String → Nat) : RawExpr → Nat
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => due D u a
  | .index a b | .assign a b | .opAssign _ a b | .binop _ a b => max (due D u a) (due D u b)
  | .ternary c a b | .modular _ c a b => max (due D u c) (max (due D u a) (due D u b))
  | .call f as | .named f _ as => owed D u f (dues D u as)
  | .tuple as => dues D u as | .num _ | .name _ | .bool _ | .env _ => 0
/-- The largest due in a list. -/ noncomputable def dues (D : String → Prop) (u : String → Nat) : List RawExpr → Nat
  | [] => 0 | a :: as => max (due D u a) (dues D u as)
end
variable {D : String → Prop} {u : String → Nat}
theorem owed_bounds {i j : Nat} (h : i ≤ j) : i ≤ owed D u f i ∧ owed D u f i ≤ owed D u f j := by
  unfold owed; repeat' split
  all_goals first | omega | simp_all
theorem dues_most (as : List RawExpr) : dues D u as = most (due D u) as := by induction as <;> simp_all [dues, most]
theorem conditions : Conditions (due D u) where
  part e := by
    cases e <;> simp only [RawExpr.parts, ← dues_most, due, dues, Nat.le_refl]
    case call | named => exact (owed_bounds (Nat.le_refl _)).1
    all_goals omega
  plain e p := by cases e <;> first | (cases p; done) | (simp only [due, RawExpr.parts, most, dues_most]; omega)
  written f as h := by rw [due, owed, if_pos h, dues_most]; exact Nat.le_refl _
  call f as bs h := (owed_bounds (by simpa only [dues_most] using h)).2
  named f ns as bs h := have low := (owed_bounds (by simpa only [dues_most] using h)).2; ⟨low, low⟩
/-- The names spared a charge on arguments that are due nothing. -/
def Spared (sc : ElabScope) (f : String) : Prop := Declared sc callValueName ∨ Declared sc f ∨ f ≠ callValueName ∧ f ≠ "#slice"
/-- The charge of `LeadingCount.lead`, with one at `#callValue` where it is undeclared. -/
noncomputable def coders (sc : ElabScope) : String → Nat := charge (fun f => f = callValueName ∧ ¬ Declared sc callValueName) 1 (LeadingCount.lead sc)
/-- **The leading count**: nothing is spared. -/
noncomputable abbrev leading : Call → ElabScope → Nat := comp (fun sc => due (fun _ => False) (coders sc)) 1
/-- **The payment for calls**: the landed charges, with a reserve of three at `#callValue`. -/
noncomputable abbrev calls : Call → ElabScope → Nat :=
  comp (fun sc => due (Spared sc) (charge (· = callValueName) 3 (SlicePayment.sliced LoopPayment.hoistWeights.call))) 1
/-- **What is used of a measure**: the landed conditions, and that a call of a function in scope on names costs at most `k`. -/
structure Covers (g : RawExpr → Nat) (k : Nat) (sc : ElabScope) : Prop extends Conditions g where
  scope : ∀ f as, Declared sc f → DispatchNames as → g (.call f as) ≤ k
/-- **When the due `Covers`**: each function in scope is free, or is spared. -/
theorem due_covering (free : ∀ f, Declared sc f → u f = 0 ∨ D f) : Covers (due D u) 1 sc where
  toConditions := conditions
  scope f as h names := by
    have none : dues D u as = 0 := (dues_most as).trans (Nat.le_zero.mp (most_le.mpr fun a ha => by
      obtain ⟨z, rfl⟩ := names a ha; exact Nat.le_refl _))
    have := free f h; rw [due, none, owed]; repeat' split <;> simp_all
/-- A chain of tests costs no more than its tag or the floor, whatever functions in scope it calls. -/
private theorem chain_weighs (L : Covers g k sc) {tag fail dst} {cands : List (String × Nat)} (names : DispatchNames as)
    (ht : g tag ≤ n) (floor : k ≤ n) (known : ∀ c ∈ cands, Declared sc c.1) (hf : fail = .revert ∨ fail = panicRevert) :
    weigh g (CallArm.memoryChain tag dst as fail cands) ≤ n := by
  have num (z : Nat) : g (.num z) ≤ n := L.node_le rfl nofun
  induction cands with
  | nil =>
    rcases hf with rfl | rfl; · exact weigh_le.mpr ⟨nofun, nofun, nofun⟩
    exact weigh_le.mpr ⟨List.forall_mem_singleton.mpr <| L.written_le (.fixed (by decide)) (by simp [num]), nofun, nofun⟩
  | cons c cands ih =>
    have one : weigh g (.assign (.name dst) (.call c.1 as)) ≤ n := weigh_le.mpr ⟨by simpa [RawStmt.exprs] using
      ⟨L.node_le (e := .name dst) rfl nofun, Nat.le_trans (L.scope _ _ (known c (.head _)) names) floor⟩, nofun, nofun⟩
    have test : g (.binop .eqB tag (.num c.2)) ≤ n := L.node_le rfl (by simpa [RawExpr.parts] using ⟨ht, num _⟩)
    exact weigh_le.mpr ⟨by simpa [CallArm.memoryChain, RawStmt.exprs] using test, nofun, by
      simpa [CallArm.memoryChain, RawStmt.blocks, one] using ih fun c hc => known c (.tail _ hc)⟩
/-- **An expression without effects costs nothing**, at any measure with the landed conditions. -/
theorem silent (h : Conditions g) (e : RawExpr) (calm : e.hasIncDec = false) : g e ≤ 0 := by
  have parts (a) (ha : a ∈ e.parts) : g a ≤ 0 := by
    have : a.nodes < e.nodes := RawExpr.measure_nodes.part e a ha; refine silent h a ?_
    cases e <;> simp_all [RawExpr.parts, RawExpr.hasIncDec, RawExpr.any] <;>
      first | exact calm.2 a ha | (rcases ha with rfl | rfl | rfl <;> simp_all) | skip
  cases e with
  | call f args =>
    refine h.written_le ?_ parts; simp only [RawExpr.hasIncDec, RawExpr.any, Bool.or_eq_false_iff] at calm
    by_cases lit : f = bytesLitName; · exact .fixed (lit ▸ by decide)
    cases hc : castTy? f <;> cases hb : bytesTy? f <;> simp_all <;> exact .primitive (by simp_all)
  | named => simp [RawExpr.hasIncDec, RawExpr.any] at calm
  | _ => exact h.node_le rfl parts
termination_by e.nodes
/-- **What is used of a hoisted value**: it has no effect and no more `**` than its source. -/
def Kept (e a : RawExpr) : Prop := a.hasIncDec = false ∧ OutputsPayment.powers a ≤ OutputsPayment.powers e
/-- The outputs of the knot of any rank are `Kept`. -/
theorem kept_outputs {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))] [FreshNames]
    (μ : Call → ElabScope → α) (C : Contract) : HoistBuiltinDecreases.OutputsWithin Kept (knotWith μ C) := fun e sc v out =>
  ⟨OutputCodings.hoisted_calm μ C e sc v out, OutputsPayment.outputsWithin_powers μ C e sc v out⟩
/-! ## The sites of the write statements -/
variable {C : Contract} {R : RawExpr → RawExpr → Prop} {i : Call} {s t : RawStmt}
/-- **What a write statement `s` can ask for** after its passes: by hoisting, keeping or binding an expression `e` of it, or as an unchecked push. -/
structure Sites [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (P : Call → ElabScope → RawStmt → Prop) : Prop where
  reach : ∀ {s s' sc Γ e i}, Prepared C sc Γ s s' → e ∈ s'.exprs → Reaches C R e i → P i sc s
  result : ∀ {s s' sc Γ e f as}, Prepared C sc Γ s s' → e ∈ s'.exprs → Left R e (.call f as) ∨ ResultCall R sc e f as →
    ∀ res w t c₀ rn sf, P (.callRet f as res w t c₀ rn sf) sc s
  called : ∀ {s s' sc Γ e f as}, Prepared C sc Γ s s' → e ∈ s'.exprs → Left R e (.call f as) → CallBelow C sc f as fun i => P i sc s
  push : ∀ {op b r b' r' sc Γ t}, Passed C sc Γ (.pushOpAssign op b r) (.pushOpAssign op b' r') → Pushes op b' r' t →
    P (.stmt t) sc (.pushOpAssign op b r)
/-- Relations that hold at the sites carry over to one that they imply together. -/
theorem Sites.all [FreshNames] {ι : Type} {P : ι → Call → ElabScope → RawStmt → Prop} {Q : Call → ElabScope → RawStmt → Prop}
    (h : ∀ a, Sites C R (P a)) (up : ∀ {i sc s}, (∀ a, P a i sc s) → Q i sc s) : Sites C R Q where
  reach p e m := up fun a => (h a).reach p e m
  result p e m _ _ _ _ _ _ := up fun a => (h a).result p e m ..
  called p e m := ⟨fun _ _ => up fun a => ((h a).called p e m).result .., fun _ _ c _ _ _ _ he hs => up fun a =>
    ((h a).called p e m).capture _ _ c _ _ _ _ he hs, fun _ _ c _ _ _ _ _ ht l n known hf => up fun a =>
    ((h a).called p e m).tree _ _ c _ _ _ _ _ ht l n known hf⟩
  push p m := up fun a => (h a).push p m
/-- A call that is kept, or an output of `e`, costs no more than `e`. -/
private theorem call_kept {g : RawExpr → Nat} (call : ∀ f as bs, most g bs ≤ most g as → g (.call f bs) ≤ g (.call f as))
    (name : ∀ x n, g (.name x) ≤ n) (keeps : ∀ e a, R e a → g a ≤ g e) {e : RawExpr}
    (h : Left R e (.call f as) ∨ ResultCall R sc e f as) : g (.call f as) ≤ g e := by
  have prep {args} (p : HoistCallTailDecreases.Prepared R args as) : g (.call f as) ≤ g (.call f args) :=
    call _ _ _ (most_le.mpr fun b hb => (p b hb).elim le_most fun ⟨a, ha, o⟩ => o.elim
      (fun ⟨x, eq⟩ => eq ▸ name x _) fun o => Nat.le_trans (keeps _ _ o) (le_most ha))
  rcases h with (⟨_, h⟩ | ⟨⟨⟩⟩ | ⟨_, _, _, rfl, ⟨⟩, p, _⟩) | (⟨_, h⟩ | ⟨_, _, p, _⟩) <;> first | exact keeps _ _ h | exact prep p
/-- **No component read off a measure that `Covers` rises at a site**, whatever the callee, the candidates and the operator of a push are. -/
theorem comp_sites [FreshNames] {G : ElabScope → RawExpr → Nat} (L : ∀ sc, Covers (G sc) k sc)
    (keeps : ∀ sc e a, R e a → G sc a ≤ G sc e) : Sites C R fun i sc s => comp G k i sc ≤ comp G k (.stmt s) sc := by
  have leaf {sc} {t : RawStmt} {n} (own : ∀ e ∈ t.exprs, G sc e ≤ n) (h : roots t = []) (b : t.blocks = []) :
      comp G k (.stmt t) sc ≤ n - k := Nat.sub_le_sub_right (weigh_le.mpr ⟨own, by simp [h], by simp [b]⟩) k
  have name {sc n} (z : String) : G sc (.name z) ≤ n := (L sc).node_le rfl nofun
  have num {sc n} (z : Nat) : G sc (.num z) ≤ n := (L sc).node_le rfl nofun
  have own {s s' sc Γ e} (prep : Prepared C sc Γ s s' ∨ Passed C sc Γ s s') (he : e ∈ s'.exprs) : G sc e ≤ weigh (G sc) s := by
    have low : peak (G sc) s' ≤ peak (G sc) s := prep.elim (PassCodings.prepared_peak (L sc).toConditions)
      fun p => (PassCodings.loopPrepared_kept (L sc).toConditions p).peak
    exact Nat.le_trans ((peak_le.mp low).1 e he) (Nat.le_max_left _ _)
  have asks {sc a i n} (q : Requests C R a i) (le : G sc a ≤ n) : comp G k i sc ≤ n - k := by
    have low := Nat.le_trans (TryPushCodings.requests_le (L sc).toConditions (keeps sc) q) le
    cases i with
    | hoist => exact Nat.sub_le_sub_right low k | callRet => exact (TailAlignedRoute.requests_no_result q).elim
    | stmt s => exact Nat.sub_le_sub_right (Nat.max_le.mpr ⟨low, by 
        rcases EntryStatementWrites.requests_shape q with ⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩, none⟩; rw [none]; exact Nat.zero_le _⟩) k
  have result {s s' sc Γ e f as} (prep : Prepared C sc Γ s s') (he : e ∈ s'.exprs)
      (h : Left R e (.call f as) ∨ ResultCall R sc e f as) res w t c₀ rn sf :
      comp G k (.callRet f as res w t c₀ rn sf) sc ≤ comp G k (.stmt s) sc := by
    refine Nat.sub_le_sub_right (Nat.le_trans ?_ (Nat.le_trans (call_kept (L sc).call (fun x _ => name x) (keeps sc) h) (own (.inl prep) he))) k
    unfold entry; split <;> first | exact Nat.le_refl _ | exact (L sc).part (.call f as)
  refine ⟨fun {s s' sc Γ e i} prep he h => ?_, result, fun {s s' sc Γ e f as} prep he h => ?_, fun {op b r b' r' sc Γ t} prep h => ?_⟩
  · have low := own (.inl prep) he; rcases h with h | ⟨f, args, rfl, ⟨a, ha, h⟩ | ⟨T, y, x, rfl⟩⟩
    · exact asks h low
    · exact asks h (Nat.le_trans ((L sc).mem (e := .call f args) ha) low)
    · exact leaf (List.forall_mem_singleton.mpr (name x)) rfl rfl
  · have low := Nat.le_trans (call_kept (sc := sc) (L sc).call (fun x _ => name x) (keeps sc) (.inl h)) (own (.inl prep) he)
    have held {h e : RawExpr} {rest} (c : Callee sc f as h rest) (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) : G sc e ≤ weigh (G sc) s := by
      rcases c with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases he with rfl | he | ⟨z, rfl⟩ <;>
        first | exact name _ | exact Nat.le_trans ((L sc).mem (e := .call _ _) (by simp_all [RawExpr.parts])) low
    refine ⟨fun res w => result prep he (.inl h) .., fun h rest c T y e t he ht => ?_, fun h rest c tag dst fail ys cands ht _ _ known hf => ?_⟩
    · have := held c he; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> exact leaf (by simp [RawStmt.exprs, this]) rfl rfl
    · have := chain_weighs (L sc) (dst := dst) (as := ys.map .name) (n := max k (weigh (G sc) s))
        (fun e he => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp he; exact ⟨y, rfl⟩)
        (Nat.le_trans (held c ht) (Nat.le_max_right _ _)) (Nat.le_max_left _ _)
        (fun c hc => by simpa using known c hc) (fail := fail) (by simpa [panicRevert] using hf)
      simp only [comp]; omega
  · have hb := own (.inr prep) (e := b') (.head _); have hr := own (.inr prep) (e := r') (.tail _ (.head _))
    cases h with
    | capture => exact leaf (List.forall_mem_singleton.mpr hr) rfl rfl
    | push v =>
      have arg {v : RawExpr} (h : StmtDecreases.Operand r' v) : G sc v ≤ weigh (G sc) (.pushOpAssign op b r) := by
        rcases h with ⟨a, m, rfl⟩ | ⟨y, rfl⟩ <;> first | exact name y | exact (L sc).written_le (.type a m) (by simpa using hr)
      refine leaf (List.forall_mem_cons.mpr ⟨(L sc).node_le rfl (by simpa [RawExpr.parts] using hb),
        List.forall_mem_singleton.mpr ?_⟩) (by cases b' <;> simp [roots, builtinMember]) rfl
      have node {e : RawExpr} {n} (h : TryPushCodings.plain e = true) (all : ∀ a ∈ e.parts, G sc a ≤ n) : G sc e ≤ n := (L sc).node_le h all
      cases v <;> rename_i h <;> (try have := arg h) <;>
        repeat' first
          | assumption | exact num _ | refine node rfl ?_
          | (simp only [RawExpr.parts, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]) | apply And.intro
/-! ## The unchecked `b.push() **= r` -/
/-- No call is charged: only `**` and source loops are, by the payment. -/ abbrev free : Charges := fun _ _ _ => 0
/-- **The added charge**: `b.push() **= r` pays for one more `**` over `b` and `r`. The call only carries it. -/
def powerRoots : RawStmt → List RawExpr
  | .pushOpAssign .pow b r => [.call "uint" [.binop .pow b r]] | _ => []
/-- The calls that a statement makes, and the added charge. -/
def paidRoots (s : RawStmt) : List RawExpr := roots s ++ powerRoots s
/-- **The payment for `**` and source loops**: the landed value with every call free, and the added charge. -/
abbrev loops : Call → ElabScope → Nat := valueAt paidRoots (headed free .payment)
/-- Hoisting an expression asks for no statement with the added charge, at any depth. -/
private theorem requests_free {a : RawExpr} (h : Requests C R a (.stmt s)) : s.flatMapDeep powerRoots = [] := by
  generalize e : Call.stmt s = i at h
  induction h with
  | call | named => cases e | operand _ _ ih => exact ih e
  | generated g =>
    cases e; cases g <;> (try rename_i hs; simp only [HoistCallTailDecreases.powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
                              rcases hs with rfl | rfl | rfl) <;> simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, powerRoots]
private theorem deep_split {g : RawExpr → Nat} (s : RawStmt) : most g (s.flatMapDeep paidRoots) ≤ n ↔
    most g (s.flatMapDeep roots) ≤ n ∧ most g (s.flatMapDeep powerRoots) ≤ n := by
  generalize hk : CalleeKernel.stmtWeight s = k
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    have step b (hb : b ∈ s.blocks) t (ht : t ∈ b) := ih _ (by have := (mem_le ht).2.2; have := (block_le hb).2.2; omega) t rfl
    simp only [most_le] at step ⊢; rw [RawStmt.flatMapDeep_eq, RawStmt.flatMapDeep_eq roots, RawStmt.flatMapDeep_eq powerRoots]
    simp only [paidRoots, List.mem_append, List.mem_flatMap]; grind
/-- **Transfer**: `loops` is at least the landed payment with every call free, and is that at a child that holds no push `**=` at any depth. -/
theorem loops_transfer (i : Call) (sc : ElabScope) : value (headed free .payment) i sc ≤ loops i sc ∧
    ((∀ s, i = .stmt s → s.flatMapDeep powerRoots = []) → loops i sc = value (headed free .payment) i sc) := by
  cases i with
  | stmt s =>
    simp only [loops, valueAt, value, DispatchReserve.Scheme.weight, Call.stmt.injEq, forall_eq']
    have low := (deep_split (n := most ((headed free .payment sc).root) (s.flatMapDeep paidRoots)) s).mp (Nat.le_refl _)
    refine ⟨by omega, fun none => ?_⟩; have high := (deep_split (g := (headed free .payment sc).root) (n := most _ (s.flatMapDeep roots)) s).mpr
      ⟨Nat.le_refl _, by rw [none]; exact Nat.zero_le _⟩
    omega
  | _ => exact ⟨Nat.le_refl _, fun _ => rfl⟩
private theorem flat {q : RawStmt → List RawExpr} (own : q s = []) (none : s.blocks = []) : s.flatMapDeep q = [] := by
  rw [RawStmt.flatMapDeep_eq, own, none]; rfl
private theorem chain_none {tag dst} {fail : RawStmt} (hf : fail.flatMapDeep powerRoots = []) (cands : List (String × Nat)) :
    (CallArm.memoryChain tag dst as fail cands).flatMapDeep powerRoots = [] := by
  induction cands with
  | nil => exact hf
  | cons c cs ih =>
    simpa [CallArm.memoryChain, RawStmt.flatMapDeep_eq _ (.ite ..), RawStmt.flatMapDeep_eq _ (.assign ..), RawStmt.blocks, powerRoots] using ih
/-- **What `b.push() **= r` asks for in an unchecked scope is paid**, the push of `0 ** r` included. -/
private theorem power_push [FreshNames] {b r b' r' Γ} (H : Suits R free)
    (prep : Passed C sc Γ (.pushOpAssign .pow b r) (.pushOpAssign .pow b' r')) (h : Pushes .pow b' r' t) :
    value (headed free .payment) (.stmt t) sc ≤ loops (.stmt (.pushOpAssign .pow b r)) sc := by
  let g := exprPotential (headed free .payment sc).w
  have own {e} (he : e ∈ (RawStmt.pushOpAssign .pow b' r').exprs) : g e ≤ max (g b) (g r) := by
    refine Nat.le_trans (prepared_low H (p := .payment) (.inr prep) he) ?_
    simp only [value, DispatchReserve.Scheme.weight, RawStmt.flatMapDeep_eq, RawStmt.blocks, roots, peak, most,
      RawStmt.exprs, ElabLoopMeasure.stmtCount, List.flatMap_nil, List.append_nil, g]; omega
  have paid : 1 + max (g b) (g r) ≤ loops (.stmt (.pushOpAssign .pow b r)) sc := by
    simp only [loops, valueAt, RawStmt.flatMapDeep_eq, RawStmt.blocks, paidRoots, roots, powerRoots, most,
      List.flatMap_nil, List.append_nil, List.nil_append, DispatchReserve.Scheme.root, exprPotentials, exprPotential,
      show (headed free .payment sc).w.binary .pow = 1 from rfl, g]; omega
  have hb := own (.head _); have hr := own (.tail _ (.head _)); refine Nat.le_trans ?_ paid
  have other {t} (h : Pushes .add b' r' t) : value (headed free .payment) (.stmt t) sc ≤ 1 + max (g b) (g r) :=
    EntryStatementWrites.pushes_low H h nofun (Nat.le_trans hb (Nat.le_add_left ..)) (Nat.le_trans hr (Nat.le_add_left ..))
  cases h with
  | capture q n y => exact other (.capture q n y)
  | push v =>
    cases v with
    | other =>
      have none : roots (.call (.field b' "push") [.binop .pow (.num 0) r']) = [] := by cases b' <;> simp [roots, builtinMember]
      simp only [value, DispatchReserve.Scheme.weight, RawStmt.flatMapDeep_eq, RawStmt.blocks, none, peak, most, g,
        RawStmt.exprs, ElabLoopMeasure.stmtCount, List.flatMap_nil, List.append_nil, exprPotential,
        show (headed free .payment sc).w.binary .pow = 1 from rfl, show (headed free .payment sc).w.unary = 0 from rfl,
        show (headed free .payment sc).w.atom = 0 from rfl]
      simp only [g] at hb hr; omega
    | num n l => exact other (.push (.num n l)) | neg n l => exact other (.push (.neg n l))
    | same o => exact other (.push (.same o)) | zero o => exact other (.push (.zero o))
    | signed n o => exact other (.push (.signed n o)) | unsigned n o => exact other (.push (.unsigned n o))
/-- **The third component does not rise at a site**, an unchecked push `**=` included. -/
theorem loops_sites [FreshNames] (kept : ∀ e a, R e a → Kept e a) : Sites C R fun i sc s => loops i sc ≤ loops (.stmt s) sc := by
  have H : Suits R free := ⟨fun _ _ _ _ => rfl, fun _ _ _ => Nat.le_refl _, fun p _ e a h => by
    cases p; · exact (kept e a h).2
    exact Nat.le_trans (Nat.le_of_eq (OutputCodings.count_silent (fun _ _ => rfl) a (kept e a h).1)) (Nat.zero_le _)⟩
  have up {i sc s} (low : value (headed free .payment) i sc ≤ value (headed free .payment) (.stmt s) sc)
      (none : ∀ t, i = .stmt t → t.flatMapDeep powerRoots = []) : loops i sc ≤ loops (.stmt s) sc :=
    Nat.le_trans (Nat.le_of_eq ((loops_transfer i sc).2 none)) (Nat.le_trans low (loops_transfer _ sc).1)
  have call {sc e f as} (h : Left R e (.call f as) ∨ ResultCall R sc e f as) := call_kept
    (g := exprPotential (headed free .payment sc).w) (fun f as bs le => by
      exact Nat.add_le_add_left (potentials_le _ _ _ fun b hb => Nat.le_trans (le_most hb)
        (Nat.le_trans le (most_le.mpr fun a ha => argument_le _ ha))) 0)
    (fun _ _ => Nat.zero_le _) (fun e a h => H.keep .payment sc e a h) h
  have own {s s' sc Γ e} (prep : Prepared C sc Γ s s') (he : e ∈ s'.exprs) := prepared_low H (p := .payment) (.inl prep) he
  have result {s s' sc Γ e f as} (prep : Prepared C sc Γ s s') (he : e ∈ s'.exprs) (h : Left R e (.call f as) ∨ ResultCall R sc e f as)
      res w t c₀ rn sf := up (i := .callRet f as res w t c₀ rn sf) (Nat.le_trans (call h) (own prep he)) nofun
  refine ⟨fun prep he h => up (Nat.le_trans (EntryStatementWrites.reaches_low H h) (own prep he)) ?_, result,
    fun prep he h => ?_, fun {op b r b' r' sc Γ t} prep h => ?_⟩
  · rintro t rfl; rcases h with h | ⟨f, args, rfl, ⟨a, _, h⟩ | ⟨T, y, x, ⟨⟩⟩⟩ <;> first | exact flat rfl rfl | exact requests_free h
  · have A := EntryStatementWrites.called_low (C := C) (p := .payment) H (fun _ _ _ _ => Nat.le_refl _)
      (Nat.le_trans (EntryStatementWrites.left_low H h) (own prep he))
    refine ⟨fun res w => result prep he (.inl h) .., fun h rest c T y e t he ht => up (A.capture h rest c T y e t he ht) ?_,
      fun h rest c tag dst fail ys cands ht len n known hf => up (A.tree h rest c tag dst fail ys cands ht len n known hf) ?_⟩
    · rintro _ ⟨⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl | rfl <;> exact flat rfl rfl
    · rintro _ ⟨⟩; refine chain_none ?_ cands; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> exact flat rfl rfl
  · have none : ∀ s, Call.stmt t = .stmt s → s.flatMapDeep powerRoots = [] := by rintro _ ⟨⟩; cases h <;> exact flat rfl rfl
    by_cases pow : op = .pow
    · subst pow; exact Nat.le_trans (Nat.le_of_eq ((loops_transfer _ sc).2 none)) (power_push H prep h)
    · exact up (EntryStatementWrites.pushes_low H h pow (prepared_low H (.inr prep) (.head _)) (prepared_low H (.inr prep) (.tail _ (.head _)))) none
/-! ## The three components, and the inputs of `StatementClosed.Own` -/
/-- **The repaired rank**: the three components in front of a later one `q`, of any well-founded type. -/
noncomputable abbrev rank {β : Type} (q : Call → ElabScope → β) : Call → ElabScope → Nat × Nat × Nat × β :=
  fun i sc => (leading i sc, calls i sc, loops i sc, q i sc)
/-- The three components. -/ noncomputable def component : Fin 3 → Call → ElabScope → Nat | 0 => leading | 1 => calls | 2 => loops
/-- None of the three components rises from the statement `s` to its request `i`. -/
def Stays (i : Call) (sc : ElabScope) (s : RawStmt) : Prop := ∀ a, component a i sc ≤ component a (.stmt s) sc
private theorem lex {β : Type} [WellFoundedRelation β] {a b : Nat} {x y : β} (h : a ≤ b) (tie : a = b → WellFoundedRelation.rel x y) :
    WellFoundedRelation.rel (a, x) (b, y) := (Nat.lt_or_eq_of_le h).elim (.left _ _) fun e => e ▸ .right _ (tie e)
/-- **No write statement asks for a request that raises one of the three components**, for outputs that are `Kept`, whatever the callee is. -/
theorem stays [FreshNames] (kept : ∀ e a, R e a → Kept e a) : Sites C R Stays := by
  have quiet {G : ElabScope → RawExpr → Nat} (L : ∀ sc, Covers (G sc) 1 sc) := comp_sites (C := C) L fun sc e a h =>
    Nat.le_trans (silent (L sc).toConditions a (kept e a h).1) (Nat.zero_le _)
  exact .all (P := fun a i sc s => component a i sc ≤ component a (.stmt s) sc) (fun
    | 0 => quiet fun _ => due_covering fun _ h => .inl ((if_neg fun k => k.2 (k.1 ▸ h)).trans (LeadingCount.lead_declared h))
    | 1 => quiet fun _ => due_covering fun _ h => .inr (.inr (.inl h)) | 2 => loops_sites kept) id
/-- **So every request there drops at the repaired rank**, if `q` drops where all three components tie. -/
theorem drops [FreshNames] {β : Type} [WellFoundedRelation β] (q : Call → ElabScope → β) (kept : ∀ e a, R e a → Kept e a) :
    Sites C R fun i sc s => (leading i sc = leading (.stmt s) sc → calls i sc = calls (.stmt s) sc → loops i sc = loops (.stmt s) sc →
      WellFoundedRelation.rel (q i sc) (q (.stmt s) sc)) → WellFoundedRelation.rel (rank q i sc) (rank q (.stmt s) sc) :=
  .all (fun _ : Unit => stays kept) fun h last => lex (h () 0) fun a => lex (h () 1) fun b => lex (h () 2) (last a b)
/-- **The four inputs of `StatementClosed.Own` that were open**, `assignCalled`, `storageResult`, `memoryCalled` and `pushOpAssign`, with their
guards, for any `P` in place of `Lower`: such as `Stays` (`stays`) or the drop of `drops`. -/
theorem Sites.inputs [FreshNames] {P : Call → ElabScope → RawStmt → Prop} (h : Sites C R P) :
    (∀ l r sc Γ l' r', Prepared C sc Γ (.assign l r) (.assign l' r') → ∀ f as, Left R r' (.call f as) →
      CallBelow C sc f as fun i => P i sc (.assign l r)) ∧
    (∀ T x e sc Γ e', Prepared C sc Γ (.declStorage T x (some e)) (.declStorage T x (some e')) →
      ∀ f args, ResultCall R sc e' f args → ∀ Γ' ref widths, elabTyW C T = .ok (.ref ref, widths) → shapeCheck C Γ' widths (.call f args) = .ok () →
          P (.callRet f args none 256 false false false false) sc (.declStorage T x (some e))) ∧
    (∀ T x e, T ≠ .named "#sliceBase" → ∀ sc Γ r, Prepared C sc Γ (.declMemory T x (some e)) (.declMemory T x (some r)) →
      ∀ f as, Left R r (.call f as) → MemoryCallBounds C sc f as fun i => P i sc (.declMemory T x (some e))) ∧
    ∀ op b r sc, sc.unchecked = true → ∀ Γ b' r', Passed C sc Γ (.pushOpAssign op b r) (.pushOpAssign op b' r') →
      ∀ t, Pushes op b' r' t → P (.stmt t) sc (.pushOpAssign op b r) :=
  ⟨fun _ _ _ _ _ _ prep _ _ m => h.called prep (.tail _ (.head _)) m, fun _ _ _ _ _ _ prep _ _ m _ _ _ _ _ => h.result prep (.head _) (.inr m) ..,
    fun _ _ _ _ _ _ _ prep _ _ m => have B := h.called prep (.head _) m
      ⟨fun res w _ _ => B.result res w, fun h rest c T y e s he hs => B.capture h rest c T y e s he hs, B.tree⟩,
    fun _ _ _ _ _ _ _ _ prep _ m => h.push prep m⟩
/-! ## The landed payment rises at `**`, and the repair with the error calls -/
/-- **`EntryStatementWrites.pushes_low` needs its exclusion of `**`**: at that rank the input `pushOpAssign` fails at `a.push() **= n;` in every
unchecked scope, for any charges and last component: the pushed `0 ** n` costs one. -/
theorem power_rises [FreshNames] (c : Charges) (q : Call → ElabScope → Nat) (wraps : sc.unchecked = true) :
    ¬ ∀ op b r sc, sc.unchecked = true → ∀ Γ b' r', Passed C sc Γ (.pushOpAssign op b r) (.pushOpAssign op b' r') →
      ∀ t, Pushes op b' r' t → WellFoundedRelation.rel (EntryStatementWrites.rank c q (.stmt t) sc)
        (EntryStatementWrites.rank c q (.stmt (.pushOpAssign op b r)) sc) := fun h => by
  have low := h .pow (.name "a") (.name "n") sc wraps [] (.name "a") (.name "n") ⟨_, _, rfl,
    by simp only [RawStmt.mapExprsM, fnPure_other]; rfl, by simp only [bytesStmt, RawStmt.mapExprsM, bytesPure_other]; rfl⟩
    _ (.push (.other ⟨nofun, nofun, nofun⟩))
  simp only [StatementLexLift.rel_iff, StatementLexLift.Falls, StatementLexLift.pair, value, DispatchReserve.Scheme.weight,
    RawStmt.flatMapDeep_eq, RawStmt.blocks, roots, peak, most, RawStmt.exprs, Prod.mk.injEq] at low
  simp [exprPotential, DispatchReserve.scheme, SlicePayment.withCalls, OutputCodings.callWeights, LoopPayment.hoistWeights,
    builtinMember, most, ElabLoopMeasure.stmtCount] at low
  rcases Prod.lex_def.mp low with h | ⟨_, h⟩ <;> exact absurd h (Nat.not_lt_zero _)
/-- **The same with the calls of the error statements read off**, by `EntryStatementValue.transfer`: an unchecked push does not rise there. -/
theorem push_transfer [FreshNames] (kept : ∀ e a, R e a → Kept e a) {op b r b' r' Γ}
    (prep : Passed C sc Γ (.pushOpAssign op b r) (.pushOpAssign op b' r')) (h : Pushes op b' r' t) :
    EntryStatementValue.entryValue paidRoots (headed free .payment) (.stmt t) sc ≤
      EntryStatementValue.entryValue paidRoots (headed free .payment) (.stmt (.pushOpAssign op b r)) sc :=
  EntryStatementValue.transfer.1 (EntryStatementValue.paid_of_none fun _ eq => by
    cases eq; cases h <;> exact flat rfl rfl) ((loops_sites (C := C) kept).push prep h)
/-! ## Which dispatches production reaches -/
private theorem silent_of (h : (RawExpr.call f as).hasIncDec = false) : Silent f := by
  simp only [RawExpr.hasIncDec, RawExpr.any, Bool.or_eq_false_iff] at h; unfold Silent; cases hc : castTy? f <;> cases hb : bytesTy? f <;> simp_all
/-- **The input `storageResult`**: its callee is declared, or `Silent`: a cast, `bytesN` or a literal of bytes. -/
theorem result_callee (kept : ∀ e a, R e a → Kept e a) {e : RawExpr} (h : ResultCall R sc e f as) : Declared sc f ∨ Silent f := by
  rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> first | exact .inl h | exact .inr (silent_of (kept _ _ h).1)
/-- A chain of tests for a declared callee is for `#callValue`: any other declared name is not looked up. -/
theorem declared_chain {h : RawExpr} {rest} (known : Declared sc f) (c : Callee sc f as h rest) : f = callValueName := c.elim (·.1) fun c => by
    obtain ⟨g, hg, eq⟩ := List.any_eq_true.mp known; have := List.all_eq_true.mp c.1 g hg; simp_all
private theorem found_declared {p : Name × FunDecl} (found : sc.funs.find? (·.1 == f) = some p) : Declared sc f :=
  List.any_eq_true.mpr ⟨p, List.mem_of_find?_eq_some found, List.find?_some (p := fun x : Name × FunDecl => x.1 == f) found⟩
section Reached
variable [FreshNames] {k : DecodeKnot C} {P : SProg C} {e l l' r : RawExpr}
  (calm : HoistBuiltinDecreases.OutputsWithin (fun _ a => a.hasIncDec = false) k) include calm
/-- **What a memory initializer keeps**: a call left after a successful preparation has a declared callee, or a `Silent` one. -/
theorem init_callee {T : RawTy} {x : String} (run : ElabAgree.Out sc ((callBodyRec C k).hoistStmt (.declMemory T x (some e)))
    (P, .declMemory T x (some (.call f as)))) : Declared sc f ∨ Silent f := by
  have map (e : RawExpr) : (do
      let (s, P) ← (RawStmt.mapExprsM (fun a => do let (Q, a) ← (callBodyRec C k).hoist a; modify (· ++ Q); pure a)
        (.declMemory T x (some e)) : StateT (SProg C) ElabM RawStmt).run []
      pure (P, s)) = ((callBodyRec C k).hoist e >>= fun v => pure (v.1, RawStmt.declMemory T x (some v.2))) := by
    funext sc st memo
    simp only [RawStmt.mapExprsM, Option.mapM, Functor.map, StateT.map, StateT.run, StateT.bind, StateT.lift, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, StateT.pure, bind, pure, liftM, monadLift, MonadLift.monadLift]
    cases h : (callBodyRec C k).hoist e sc st memo <;>
      simp only [ReaderT.bind, ReaderT.pure, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, List.nil_append, h]
  have whole {e} (run : ElabAgree.Out sc ((callBodyRec C k).hoist e >>= fun v => pure (v.1, RawStmt.declMemory T x (some v.2)))
      (P, .declMemory T x (some (.call f as)))) : Declared sc f ∨ Silent f := by
    obtain ⟨v, hv, eq⟩ := run.bind; have eq := congrArg Prod.snd (ElabAgree.Out.pure_value eq); have : v.2 = .call f as := by simpa using eq.symm
    exact .inr (silent_of (this ▸ calm e sc v hv))
  rw [StmtConditional.statementPrepare_eq] at run; cases e
  case newArr => simp only [hoistStmtWith] at run; obtain ⟨v, _, eq⟩ := run.bind; cases ElabAgree.Out.pure_value eq
  case call g args =>
    simp only [hoistStmtWith, map, pure_bind] at run; obtain ⟨_, ⟨_, _, _, _, ⟨⟩⟩, run⟩ := run.bind
    split at run
    · rename_i known; obtain ⟨v, _, eq⟩ := run.bind; cases ElabAgree.Out.pure_value eq
      cases found : sc.funs.find? (·.1 == f) with
      | none => rw [found] at known; cases known
      | some p => exact .inl (found_declared found)
    · exact whole run
  all_goals exact whole (by simpa only [hoistStmtWith, map, pure_bind] using run)
private theorem top_callee {v} (run : ElabAgree.Out sc (hoistTopWith C (callBodyRec C k).hoist r) v) (h : v.2 = .call f as) : Silent f := by
  cases form : settled r with
  | true =>
    obtain ⟨_, _, _, _, run⟩ := run; have : isCall v.2 = false := top_settled k r form _ _ _ _ _ _ run; rw [h] at this; cases this
  | false =>
    unfold hoistTopWith at run; obtain ⟨e', ⟨_, _, _, _, fold⟩, run⟩ := run.bind; have fold := (lift_ok (sc := sc) fold).1
    rcases ElabHoist.foldConst_same_or_lit r e' fold with rfl | lit
    · cases e' <;> cases form <;> exact silent_of (h ▸ calm _ sc v run)
    · cases r <;> cases form <;> cases fold <;> cases lit
private theorem whole_callee (run : ElabAgree.Out sc (hoistAssignWith C (callBodyRec C k).hoist l r) (P, .assign l' (.call f as))) : Silent f := by
  revert run; unfold hoistAssignWith
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal; let type ← Lean.Meta.deltaExpand (← goal.getType) (fun n => n.toString.endsWith ".hoistAssignPartsWith")
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
  intro run; obtain ⟨⟨P₃, l₃, r₃⟩, run, eq⟩ := run.bind; have eq : r₃ = .call f as := by cases ElabAgree.Out.pure_value eq; rfl
  simp only [pure_bind] at run
  split at run <;> obtain ⟨v, first, run⟩ := run.bind
  all_goals
    have one {g bs} (h : v.2 = .call g bs) : Silent g := by first | exact top_callee calm first h | exact silent_of (h ▸ calm r sc v first)
    clear first; obtain ⟨Γ, _, run⟩ := run.bind
  all_goals repeat' first
    | split at run | (cases ElabAgree.Out.pure_value run; done)
    | (have eq := (congrArg (·.2.2) (ElabAgree.Out.pure_value run)).symm.trans eq
       first
         | exact one eq | (cases eq; done)
         | (obtain ⟨_, _, _, _, cap⟩ := ‹ElabAgree.Out sc (captureExpr C _) _›
            rcases ElabCallArgsGood.captureExpr_shape C _ _ _ _ _ _ _ cap with same | ⟨_, same⟩
            · first | exact one (same ▸ eq) | cases same.symm.trans eq
            · rw [same] at eq; cases eq))
    | (obtain ⟨_, cap, run⟩ := run.bind
       try (obtain ⟨_, _, _, _, bad⟩ := cap; cases bad; done))
/-- **What an assignment keeps**: the same, unless the run reads its target as a local that holds a value, in the context it starts from. -/
theorem assign_callee {st : ECtx × Nat} {memo st' memo'}
    (run : (callBodyRec C k).hoistStmt (.assign l r) sc st memo = .ok (((P, .assign l' (.call f as)), st'), memo')) :
    Declared sc f ∨ Silent f ∨ (synth C st.1.toNCtx l matches .ok (.val _ (.simple (.local _)))) = true := by
  obtain ⟨At, look, scope, out, run⟩ : ∃ At : ElabM (SProg C × RawStmt) → Prop, (∀ {G : NCtx → _}, At (nctx >>= G) → At (G st.1.toNCtx)) ∧
      (∀ {G : ElabScope → _}, At (read >>= G) → At (G sc)) ∧ (∀ {x}, At x → ElabAgree.Out sc x (P, .assign l' (.call f as))) ∧
      At ((callBodyRec C k).hoistStmt (.assign l r)) :=
    ⟨fun x => x sc st memo = .ok (((P, .assign l' (.call f as)), st'), memo'), id, id, fun run => ⟨_, _, _, _, run⟩, run⟩
  have done (run : At ((callBodyRec C k).hoistAssign l r)) := whole_callee calm (out run)
  rw [StmtConditional.statementPrepare_eq] at run; unfold hoistStmtWith at run
  cases r <;> dsimp only at run <;> simp only [pure_bind, bind_pure] at run <;> replace run := look run
  case call g args =>
    replace run := scope run; split at run
    · rename_i found
      split at run <;> simp only [if_true, Bool.false_eq_true, if_false] at run <;> replace run := look run <;> split at run
      case h_1.isTrue | h_2.isTrue => exact .inr (.inl (done run))
      case h_1.isFalse | h_2.isFalse =>
        obtain ⟨_, _, run⟩ := (out run).bind; cases ElabAgree.Out.pure_value run; exact .inl (found_declared found)
      all_goals first | contradiction | exact .inr (.inr (by rw [‹synth C _ l = _›])) | exact .inr (.inl (done run))
    · replace run := look run
      split at run <;> first | contradiction | exact .inr (.inr (by rw [‹synth C _ l = _›])) | exact .inr (.inl (done run))
  case newArr | incDec =>
    replace run := out run; repeat' first
      | contradiction | (cases ElabAgree.Out.pure_value run; done) | split at run | exact .inr (.inl (whole_callee calm run))
      | (obtain ⟨_, _, run⟩ := run.bind)
  all_goals exact .inr (.inl (done run))
end Reached
/-! ## Runs of production -/
local instance : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"
private def world : Contract := { vars := [("a", .ref (.array (.prim .uint)))], funs := [callValueName, "g"].map fun f =>
  (f, { params := [], rets := [("r", .ref bytesR)], retMem := true, body := [] }) }
/-- What production asks for at `s`, unchecked, where `f` is a local of the type of `#callValue` and `g`, `x` a local that holds a value and `m` one
in memory: callbacks stop at a call, a chain, a `.callRet` and a push of `0 ** _`. -/
private def asks (s : RawStmt) (f := "h") : String :=
  let spy : DecodeKnot world := fun
    | .hoist (.call f _) => throw s!"hoist {f}" | .hoist e => pure ([], e) | .callRet g .. => throw s!"callRet {g}"
    | .stmt (.ite _ [.assign _ (.call g _)] _) => throw s!"tests {g}"
    | .stmt (.call (.field _ "push") [.binop .pow (.num 0) _]) => throw "power" | .stmt _ => pure []
  match knotF world spy (.stmt s) { funs := world.funs, unchecked := true }
    ([(f, .val .uint 256 [("#function()returns(uint[]memory)", 1)]), ("m", .mem bytesR), ("x", .val .uint 256 [])], 0) {} with
  | .ok _ => "ok" | .error e => e
private def inits (e : RawExpr) : List RawStmt := [.declMemory (.array (.named "uint")) "y" (some e), .assign (.name "m") e]
#guard ["bool8", sliceViewName, "keccak256"].all fun f => (inits (.call f [])).all (asks · f == s!"hoist {f}")
#guard asks (.assign (.name "x") (.call "bool8" [])) "bool8" == "callRet bool8"
#guard (inits (.call callValueName [.name "h"])).all (asks · == "tests #callValue")
#guard asks (.pushOpAssign .pow (.name "a") (.name "x")) == "power"

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryWritesCharge.drops' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryWritesCharge.push_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms push_transfer
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryWritesCharge.power_rises' depends on axioms: [propext, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms power_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryWritesCharge.assign_callee' depends on axioms: [propext, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms assign_callee
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryWritesCharge.kept_outputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms kept_outputs
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryWritesCharge.Sites.inputs' depends on axioms: [propext, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms Sites.inputs
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryWritesCharge.result_callee' depends on axioms: [propext, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms result_callee
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryWritesCharge.declared_chain' depends on axioms: [propext, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms declared_chain
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryWritesCharge.init_callee' depends on axioms: [propext, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms init_callee
end Solidity.ElabKnotLaws.RankClosed.EntryWritesCharge
