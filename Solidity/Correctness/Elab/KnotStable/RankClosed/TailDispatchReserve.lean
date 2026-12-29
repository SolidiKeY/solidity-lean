import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPaymentV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailAlignedRoute
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailDispatchAssembly

/-!
# Struct, push and dispatch tail descent at the reserved rank

`rank C` nests `DispatchReserve.value` at the reserved leading and payment schemes before
`FreshCallValue.refined C`. The six comparisons of `TailDispatchAssembly` are instantiated there,
each at the scope and under the guards of its `TailLexLift.TailRequest` constructor:

* `structCapture`, `structWrite`, `redirect` and `dispatchCapture` hold without a further premise.
  `redirect` includes a declared `#sliceCopy`: the reserve of `#callValue` pays for it.
* `push` holds under `OutputBounds`, the bounds on the output relation. They are not proved here.
* `dispatchTree` holds under `TreeFits`: both reserved charges of each candidate fit the parent, the
  payment only on a leading tie. This is the exact condition (`dispatchTree_iff`).

`TreeFits` holds for every call of `#callValue` (`callValue_fits`), and for every call whose
candidates are declared and none is named `#callValue`, `#slice` or `#sliceCopy` (`plain_fits`).

**What is left** is `TreeFits` at a call of a value through another name, with a candidate of one of
these three names. It does not follow from the guards: for each of the three, `dispatchTree_fails`
has a `TailRequest` at which `rank C` does not drop, so `TailAlignedRoute.AlignedTailBounds` is false
at this rank for some contract (`not_aligned`), whatever the output relation is. These are requests
under the guards; that production makes them is not proved here.

The transfers do not use the landed bounds they are given: each reserved comparison is proved directly.

`et3r-rank-open-discharge` is to supply `OutputBounds` and to treat the remaining case.
`Solidity.Goals.elabKernelTotal` is not proved here.
-/
namespace Solidity.ElabKnotLaws.RankClosed.TailDispatchReserve
open Semantics ElabV2 ElabV3 ElabV3.StructLiterals ElabAgree HoistCallTailDecreases CallArm
open RankPotential (Within)
open TailLexLift (pair TailRequest)
open StatementLexLift (Stays stays_nat_iff)
open DispatchReserve (Scheme Light Fits scheme_light scheme_call charge charges_low weight_le
  capture_le chain_le fail_le held_declared declared_hoist)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)
open TailDispatchAssembly (Tie tree)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {S : ElabScope → Scheme} {sc : ElabScope}
  {f : String} {args rest : List RawExpr} {h : RawExpr} {i : Call}

/-! ## The rank -/

/-- The reserved leading component. -/
noncomputable abbrev lead : Call → ElabScope → Nat := DispatchReserve.value DispatchReserve.leading

/-- The reserved payment. -/
noncomputable abbrev pay : Call → ElabScope → Nat := DispatchReserve.value DispatchReserve.payment

/-- **The nested rank**: the reserved leading component, the reserved payment, `refined C`. -/
noncomputable abbrev rank (C : Contract) : Call → ElabScope → (Nat × Nat) × Nat :=
  pair (pair lead pay) (FreshCallValue.refined C)

/-- The count of calls at the scoped leading charge, summed over subexpressions. -/
abbrev count (sc : ElabScope) : RawExpr → Nat := TailCodings.count (LeadingCount.lead sc)

/-- **The premise of the assembly at the scoped leading charge.** -/
theorem count_tail (sc : ElabScope) : TailCodings.TailCount (TailCodings.Declared sc) (count sc) :=
  (TailCodings.count_tail_iff _).mpr
    ⟨LeadingCount.lead_other (by decide), fun _ => LeadingCount.lead_declared⟩

/-- The count that charges nothing meets the premise as well. `push` uses it, so that it asks for no
bound on a summed count of hoisted values. -/
private theorem zero_tail (D : String → Prop) : TailCodings.TailCount D fun _ => 0 := by
  have none (es : List RawExpr) : TailCodings.total (fun _ => 0) es = 0 := by
    induction es <;> simp_all [TailCodings.total]
  constructor <;> simp [none]

/-- **The bounds on the output relation that `push` asks for** at the scope `sc`: a hoisted value has
no more than its source of the landed payment, both reserved charges and the weight. Assumed, not
proved. The field `landed` serves only the premise `keepPayment` of the assembly. -/
structure OutputBounds (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope) : Prop where
  landed : LoopPayment.OutputsKeep R
  leading : TailCodings.Keeps (exprPotential (DispatchReserve.leading sc).w) R
  payment : TailCodings.Keeps (exprPotential (DispatchReserve.payment sc).w) R
  weight : ∀ e e', R e e' → Within C e e'

/-- The last component drops at every request of the tail (`RefinedPotential.refined_tailBoundsV2`:
the landed bounds of `potential C` by `transfer_hoist`). -/
private theorem refined_drop (r : TailRequest C (Within C) sc f args i) :
    Lowers (FreshCallValue.refined C) sc f args i :=
  TailLexLift.boundsV2_iff_requests.mp (RefinedPotential.refined_tailBoundsV2 C) _ _ _ _ r

/-! ## The emitted statements at a scheme with free atoms -/

/-- The arguments pay for what stays below them. -/
private theorem args_stays (low : DispatchReserve.value S i sc ≤ exprPotentials (S sc).w args) :
    Stays (DispatchReserve.value S) i sc (DispatchReserve.value S (.hoist (.call f args)) sc) :=
  stays_nat_iff.mpr (Nat.le_trans low (Nat.le_add_left _ _))

/-- A statement without a block, a loop or a call of its own costs its expressions. -/
private theorem leaf_stays {s : RawStmt} (loops : ElabLoopMeasure.stmtCount s = 0)
    (none : DispatchReserve.roots s = []) (blocks : s.blocks = [])
    (all : ∀ e ∈ s.exprs, exprPotential (S sc).w e ≤ exprPotentials (S sc).w args) :
    Stays (DispatchReserve.value S) (.stmt s) sc
      (DispatchReserve.value S (.hoist (.call f args)) sc) :=
  args_stays (Fits.value ⟨loops, weight_le.mpr
    ⟨all, by rw [none]; exact Nat.zero_le _, by rw [blocks]; exact nofun⟩⟩)

/-- What a value call captures or tests is an argument or a name. -/
private theorem callee_operand {e : RawExpr} (value : ValueCall C sc f args h rest)
    (expr : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) : Operand args e := by
  unfold Operand
  rcases value.callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases expr with rfl | he | he <;> simp_all

private theorem push_stays {b b' : RawExpr} (T : RawTy) (x : String)
    (keep : exprPotential (S sc).w b' ≤ exprPotential (S sc).w b) :
    Stays (DispatchReserve.value S) (.stmt (.declStoragePush T x b')) sc
      (DispatchReserve.value S (.hoist (.call f [.field b "push"])) sc) :=
  leaf_stays rfl rfl rfl fun e he => by
    cases List.mem_singleton.mp he
    simp only [exprPotentials, exprPotential]; omega

section Sites
variable (L : Light (S sc))
include L

private theorem name_le (x : String) (n : Nat) : exprPotential (S sc).w (.name x) ≤ n := by
  rw [exprPotential, L.atom]; exact Nat.zero_le n

private theorem capture_stays {n : Name} {m : (Name × Ty) × RawExpr} (y : String)
    (member : m ∈ (C.structFields f).zip args) : Stays (DispatchReserve.value S)
      (.stmt (StructLiterals.capture n m y)) sc (DispatchReserve.value S (.hoist (.call f args)) sc) := by
  have own : Operand args m.2 := .inl (List.of_mem_zip member).2
  unfold StructLiterals.capture
  split
  · exact args_stays (capture_le L ⟨_, _, y, own, .inl rfl⟩)
  · exact args_stays (capture_le L ⟨_, _, y, own, .inr (.inl rfl)⟩)

private theorem write_stays (unary : (S sc).w.unary = 0) {values : List RawExpr} {x : String} {s : RawStmt}
    (order : C.evalOrder.binaryLeftToRight = false ∧ values = args ∨
      C.evalOrder.binaryLeftToRight = true ∧ ∃ ys : List String, values = ys.map .name)
    (member : s ∈ writes C f values x) : Stays (DispatchReserve.value S) (.stmt s) sc
      (DispatchReserve.value S (.hoist (.call f args)) sc) := by
  simp only [writes, List.mem_cons, List.mem_map] at member
  rcases member with rfl | ⟨⟨m, a⟩, hm, rfl⟩
  · exact leaf_stays rfl rfl rfl nofun
  have ha := (List.of_mem_zip hm).2
  have low : exprPotential (S sc).w a ≤ exprPotentials (S sc).w args := by
    rcases order with ⟨_, rfl⟩ | ⟨_, ys, rfl⟩
    · exact argument_le _ ha
    · obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha; exact name_le L y _
  refine leaf_stays rfl rfl rfl fun e he => ?_
  simp only [RawStmt.exprs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · simp only [exprPotential, unary, L.atom]; exact Nat.zero_le _
  · exact low

private theorem dispatchCapture_stays {T : RawTy} {y : String} {e : RawExpr} {s : RawStmt}
    (value : ValueCall C sc f args h rest) (expr : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z)
    (member : s ∈ [.decl T y (some e), .declMemory T y (some e), .declStorage T y (some e),
      .declMemory T y none]) : Stays (DispatchReserve.value S) (.stmt s) sc
        (DispatchReserve.value S (.hoist (.call f args)) sc) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  by_cases none : s = .declMemory T y none
  · subst none; exact leaf_stays rfl rfl rfl nofun
  · exact args_stays (capture_le L ⟨e, T, y, callee_operand value expr, by simp_all⟩)

/-- **A test chain fits a parent that covers its tag exactly when the parent covers the call of each
candidate**, where the literal of a panic is free. Both failure statements are covered. -/
private theorem tree_le_iff {tag : RawExpr} {dst : String} {ys : List String}
    {cands : List (String × Nat)} {n : Nat} (bytes : (S sc).w.call bytesLitName = 0)
    (low : exprPotential (S sc).w tag ≤ n) :
    DispatchReserve.value S (tree sc tag dst ys cands) sc ≤ n ↔
      ∀ c ∈ cands, (S sc).w.call c.1 ≤ n := by
  constructor
  · intro whole
    replace whole := Nat.le_trans (Nat.le_add_right _ _) whole
    induction cands with
    | nil => exact nofun
    | cons c cands ih =>
      obtain ⟨-, -, blocks⟩ := weight_le.mp whole
      refine List.forall_mem_cons.mpr ⟨?_, ih (blocks _ (.tail _ (.head _)) _ (.head _))⟩
      have call := (weight_le.mp (blocks _ (.head _) _ (.head _))).1
        (.call c.1 (ys.map .name)) (.tail _ (.head _))
      exact Nat.le_trans (Nat.le_add_right _ _) call
  · intro all
    refine chain_le L (body := fun g => .assign (.name dst) (.call g (ys.map .name))) low cands
      (fun c hc => ⟨rfl, weight_le.mpr ⟨fun e he => ?_, Nat.zero_le _, nofun⟩⟩)
      (fail_le L (bytes ▸ Nat.zero_le _) (by split <;> simp))
    simp only [RawStmt.exprs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact name_le L dst n
    · have names : exprPotentials (S sc).w (ys.map .name) ≤ 0 :=
        potentials_le _ _ _ fun e he => by
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp he; exact name_le L y 0
      have := all c hc
      simp only [exprPotential]; omega
end Sites

/-! ## The six comparisons -/

private theorem lead_light (sc : ElabScope) : Light (DispatchReserve.leading sc) := scheme_light ..
private theorem pay_light (sc : ElabScope) : Light (DispatchReserve.payment sc) := scheme_light ..

/-- The source-order capture of a struct member. -/
theorem structCapture {m : (Name × Ty) × RawExpr} {n : Name} (y : String)
    (literal : Literal C sc f args) (order : C.evalOrder.binaryLeftToRight = true)
    (name : C.structName? f = some n) (member : m ∈ (C.structFields f).zip args) :
    Lowers (rank C) sc f args (.stmt (StructLiterals.capture n m y)) :=
  TailDispatchAssembly.structCapture (count_tail sc) y literal order name member
    (fun _ => capture_stays (lead_light sc) y member)
    (fun _ _ => capture_stays (pay_light sc) y member)
    fun _ _ => refined_drop (.structCapture y literal order name member)

/-- Allocation and member writes in both evaluation orders. -/
theorem structWrite {values : List RawExpr} {x : String} {s : RawStmt} (literal : Literal C sc f args)
    (order : C.evalOrder.binaryLeftToRight = false ∧ values = args ∨
      C.evalOrder.binaryLeftToRight = true ∧ ∃ ys : List String, values = ys.map .name)
    (member : s ∈ writes C f values x) : Lowers (rank C) sc f args (.stmt s) :=
  TailDispatchAssembly.structWrite (count_tail sc) literal order member
    (fun _ => write_stays (lead_light sc) rfl order member)
    (fun _ _ => write_stays (pay_light sc) rfl order member)
    fun _ _ => refined_drop (.structWrite literal order member)

/-- The storage alias at the hoisted push base, under the bounds on the output relation. -/
theorem push (bounds : OutputBounds C R sc) {b b' : RawExpr} (T : RawTy) (x : String)
    (dispatched : Dispatched C sc callValueName [.field b "push"]) (output : R b b') :
    Lowers (rank C) sc callValueName [.field b "push"] (.stmt (.declStoragePush T x b')) :=
  TailDispatchAssembly.push (zero_tail _) (fun _ _ _ => Nat.le_refl 0) bounds.landed T x dispatched output
    (fun _ => push_stays T x (bounds.leading _ _ output))
    (fun _ _ => push_stays T x (bounds.payment _ _ output))
    fun _ _ => refined_drop (.push T x dispatched (bounds.weight _ _ output))

/-- **A redirect to a declared name**, `#sliceCopy` included: the reserve of `#callValue` covers the
charge of every name. -/
theorem redirect {d : String} (dispatched : Dispatched C sc callValueName (.name d :: rest))
    (known : TailCodings.Declared sc d) :
    Lowers (rank C) sc callValueName (.name d :: rest) (.hoist (.call d rest)) :=
  have paid := stays_nat_iff.mpr (declared_hoist (S := DispatchReserve.payment) (rest := rest)
    (held_declared (charges_low (sc := sc) d).2))
  TailDispatchAssembly.redirect (count_tail sc) dispatched known
    (fun _ => stays_nat_iff.mpr (declared_hoist (held_declared (charges_low d).1)))
    (fun _ _ => paid) (fun _ _ => paid) fun _ _ => refined_drop (.redirect dispatched known)

/-- The three captures and the destination declaration of a value dispatch. -/
theorem dispatchCapture {e : RawExpr} {T : RawTy} {y : String} {s : RawStmt}
    (value : ValueCall C sc f args h rest) (expr : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z)
    (member : s ∈ [.decl T y (some e), .declMemory T y (some e), .declStorage T y (some e),
      .declMemory T y none]) : Lowers (rank C) sc f args (.stmt s) :=
  TailDispatchAssembly.dispatchCapture (count_tail sc) value expr member
    (fun _ => dispatchCapture_stays (lead_light sc) value expr member)
    (fun _ _ => dispatchCapture_stays (pay_light sc) value expr member)
    fun _ _ => refined_drop (.dispatchCapture value expr member)

section Tree
variable {tag : RawExpr} {ys : List String} {cands : List (String × Nat)}

/-- **The condition of `dispatchTree`**: the reserved leading charge of each candidate fits the
parent, and on a leading tie the reserved payment does too. -/
def TreeFits (sc : ElabScope) (f : String) (args : List RawExpr) (tree : Call)
    (cands : List (String × Nat)) : Prop :=
  (∀ c ∈ cands, (DispatchReserve.leading sc).w.call c.1 ≤ lead (.hoist (.call f args)) sc) ∧
  (Tie lead sc f args tree →
    ∀ c ∈ cands, (DispatchReserve.payment sc).w.call c.1 ≤ pay (.hoist (.call f args)) sc)

private theorem bytes_free (sc : ElabScope) :
    (DispatchReserve.leading sc).w.call bytesLitName = 0 ∧
      (DispatchReserve.payment sc).w.call bytesLitName = 0 := by
  have ne : bytesLitName ≠ callValueName := by decide
  simp only [DispatchReserve.held, scheme_call, charge, ne, if_false]
  exact ⟨LeadingCount.lead_other (by decide), by decide⟩

/-- The two components at a dispatch tree, from the condition on its candidates. -/
private theorem tree_stays (dst : String) (value : ValueCall C sc f args h rest)
    (expr : tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t) :
    (Stays lead (tree sc tag dst ys cands) sc (lead (.hoist (.call f args)) sc) ↔
      ∀ c ∈ cands, (DispatchReserve.leading sc).w.call c.1 ≤ lead (.hoist (.call f args)) sc) ∧
    (Stays pay (tree sc tag dst ys cands) sc (pay (.hoist (.call f args)) sc) ↔
      ∀ c ∈ cands, (DispatchReserve.payment sc).w.call c.1 ≤ pay (.hoist (.call f args)) sc) := by
  have low {S : ElabScope → Scheme} (L : Light (S sc)) :
      exprPotential (S sc).w tag ≤ DispatchReserve.value S (.hoist (.call f args)) sc := by
    rcases callee_operand value expr with own | ⟨z, rfl⟩
    · exact Nat.le_trans (argument_le _ own) (Nat.le_add_left _ _)
    · exact name_le L z _
  exact ⟨stays_nat_iff.trans (tree_le_iff (lead_light sc) (bytes_free sc).1 (low (lead_light sc))),
    stays_nat_iff.trans (tree_le_iff (pay_light sc) (bytes_free sc).2 (low (pay_light sc)))⟩

/-- **The dispatch test chain with either failure statement**, where the candidates fit the parent. -/
theorem dispatchTree (dst : String) (value : ValueCall C sc f args h rest)
    (expr : tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t) (length : ys.length = rest.length)
    (size : cands.length ≤ C.funs.length) (known : ∀ c ∈ cands, TailCodings.Declared sc c.1)
    (fits : TreeFits sc f args (tree sc tag dst ys cands) cands) :
    Lowers (rank C) sc f args (tree sc tag dst ys cands) :=
  have stays := tree_stays (ys := ys) (cands := cands) dst value expr
  TailDispatchAssembly.dispatchTree (count_tail sc) dst value expr length size known
    (fun _ => stays.1.mpr fits.1) (fun tie _ => stays.2.mpr (fits.2 tie))
    (fun tie _ => stays.2.mpr (fits.2 tie))
    fun _ _ => refined_drop (.dispatchTree dst value expr length size known)

/-- **The condition is exact**: under the guards of the request, the rank drops only there. -/
theorem dispatchTree_iff (dst : String) (value : ValueCall C sc f args h rest)
    (expr : tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t) (length : ys.length = rest.length)
    (size : cands.length ≤ C.funs.length) (known : ∀ c ∈ cands, TailCodings.Declared sc c.1) :
    Lowers (rank C) sc f args (tree sc tag dst ys cands) ↔
      TreeFits sc f args (tree sc tag dst ys cands) cands := by
  refine ⟨fun low => ?_, dispatchTree dst value expr length size known⟩
  have stays := tree_stays (ys := ys) (cands := cands) dst value expr
  rw [TreeFits, ← stays.1, ← stays.2]
  rcases TailLexLift.pays_iff.mpr low with low | ⟨same, -⟩
  · rcases TailLexLift.pays_iff.mpr low with low | ⟨same, low⟩
    · exact ⟨.inl low, fun tie => absurd low (by rw [Lowers, tie]; exact Nat.lt_irrefl _)⟩
    · exact ⟨.inr same, fun _ => .inl low⟩
  · exact ⟨.inr (congrArg Prod.fst same), fun _ => .inr (congrArg Prod.snd same)⟩

/-- **A call of `#callValue` fits every candidate.** -/
theorem callValue_fits (i : Call) : TreeFits sc callValueName args i cands :=
  ⟨fun _ _ => Nat.le_trans (held_declared (charges_low _).1) (Nat.le_add_right _ _),
    fun _ _ _ => Nat.le_trans (held_declared (charges_low (sc := sc) _).2) (Nat.le_add_right _ _)⟩

/-- The three names that the reserved charges can count at a declared candidate. -/
abbrev charged : List String := [callValueName, "#slice", "#sliceCopy"]

/-- **Every call fits declared candidates with other names**: they cost nothing. -/
theorem plain_fits (i : Call) (known : ∀ c ∈ cands, TailCodings.Declared sc c.1)
    (plain : ∀ c ∈ cands, c.1 ∉ charged) : TreeFits sc f args i cands := by
  have free (c) (hc : c ∈ cands) : (DispatchReserve.leading sc).w.call c.1 = 0 ∧
      (DispatchReserve.payment sc).w.call c.1 = 0 := by
    have other := plain c hc
    simp only [charged, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
    simp only [DispatchReserve.held, scheme_call, charge, other.1, if_false]
    exact ⟨LeadingCount.lead_declared (known c hc),
      (LoopPaymentV2.charges_eq _).trans (if_neg (by simp [other.2]))⟩
  exact ⟨fun c hc => (free c hc).1 ▸ Nat.zero_le _, fun _ c hc => (free c hc).2 ▸ Nat.zero_le _⟩
end Tree

/-! ## Where the dispatch tree rises -/

/-- **`dispatchTree` fails at each charged name `d`**: at `h()`, for `h` undeclared and one declared
candidate `d`, the guards of the request hold and the rank does not drop. Its parent costs nothing
in both components, and the candidate costs three in the payment. -/
theorem dispatchTree_fails {d : String} (hd : d ∈ charged) : ∃ C sc,
    TailRequest C R sc "h" [] (tree sc (.name "h") "x" [] [(d, 1)]) ∧
    ¬ Lowers (rank C) sc "h" [] (tree sc (.name "h") "x" [] [(d, 1)]) := by
  simp only [charged, List.mem_cons, List.not_mem_nil, or_false] at hd
  have cost : 3 ≤ charge (· = callValueName) 3 (sliced hoistWeights.call) d := by
    rcases hd with rfl | rfl | rfl
    · simp only [charge, if_true]; exact Nat.le_max_right _ _
    all_goals exact Nat.le_trans (by decide) (DispatchReserve.charge_le _ _).1
  let C : Contract := { vars := [], funs := [(d, { params := [], body := [] })] }
  let sc : ElabScope := { funs := C.funs }
  have value : ValueCall C sc "h" [] (.name "h") [] := by
    rcases hd with rfl | rfl | rfl <;> exact ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, .inr ⟨rfl, rfl, rfl⟩,
      fun _ h => by cases h; rfl⟩
  have known : ∀ c ∈ [(d, 1)], TailCodings.Declared sc c.1 := by simp [C, sc]
  refine ⟨C, sc, .dispatchTree "x" value (.inl rfl) rfl (Nat.le_refl _) known, fun low => ?_⟩
  have fits := (dispatchTree_iff "x" value (.inl rfl) rfl (Nat.le_refl _) known).mp low
  have ne : "h" ≠ callValueName := by decide
  have free : lead (.hoist (.call "h" [])) sc = 0 ∧ pay (.hoist (.call "h" [])) sc = 0 := by
    simp only [DispatchReserve.value, DispatchReserve.held, exprPotential, exprPotentials,
      scheme_call, charge, ne, if_false, Nat.add_zero]
    exact ⟨LeadingCount.lead_other (by decide), by decide⟩
  have stays := (tree_stays (tag := .name "h") (ys := []) "x" value (.inl rfl)).1.mpr fits.1
  have paid := fits.2 (by rw [stays_nat_iff] at stays; rw [Tie]; omega) _ (.head _)
  simp only [free.2, DispatchReserve.held, scheme_call] at paid
  omega

/-- **So the tail bounds that `TailAlignedRoute` asks for do not hold at `rank C` for every
contract**, whatever hoisting may return. -/
theorem not_aligned (R : RawExpr → RawExpr → Prop) :
    ∃ C, ¬ TailAlignedRoute.AlignedTailBounds C R (rank C) :=
  have ⟨C, _, request, high⟩ := dispatchTree_fails (R := R) (d := "#sliceCopy") (by decide)
  ⟨C, fun bounds => high (bounds _ _ _ _ request trivial)⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchReserve.structCapture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms structCapture
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchReserve.structWrite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms structWrite
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchReserve.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms push
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchReserve.redirect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms redirect
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchReserve.dispatchCapture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatchCapture
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchReserve.dispatchTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatchTree
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchReserve.dispatchTree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatchTree_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchReserve.callValue_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callValue_fits
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchReserve.plain_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms plain_fits
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchReserve.dispatchTree_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatchTree_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchReserve.not_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_aligned

end Solidity.ElabKnotLaws.RankClosed.TailDispatchReserve
