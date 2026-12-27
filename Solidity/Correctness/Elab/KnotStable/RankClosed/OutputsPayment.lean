import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPayment
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputCodings

/-!
# Hoisting never raises the loop payment of an expression

`LoopPayment.hoistLoops` charges a path through an expression for `.pow`, for calls of
`#sliceCopy` and for named constructions of that name. `powers` charges `.pow` only, so it is
at most `hoistLoops`, and equal to it where neither of the other two occurs.

* `call_keeps`: an ordinary call's hoisted value has no more `powers` than the call, where the
  hoister that the arm calls keeps them. The other constructors are the landed
  `UncheckedNegationEntryV2.hoistWithCallbacks_output_potential`, at any weights that charge
  neither atoms nor unary operators.
* `outputsWithin_of_layer`: the knot induction for any relation on outputs.
* `outputsWithin_powers`: so for the measured knot, at every rank and contract.
* `outputsWithin_hoistLoops`: the same for `hoistLoops`. A hoisted value has no effect
  (`OutputCodings.hoisted_calm`), so it holds no `#sliceCopy` call and no named construction.
* `Kept C`: this relation, `CodingsWithin` and `Within C` at once; `outputsWithin_kept` proves
  `OutputsWithin` for it and `kept_outputsKeep` proves `LoopPayment.OutputsKeep`. `Kept.payment`,
  `Kept.codings` and `Kept.weight` are its projections.

These bound the returned expressions only. `PassesKeep` is not discharged, no potential is defined,
and `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.OutputsPayment
open Semantics ElabV3 ElabControlProof ElabAgree ElabAgree.HoistBuiltinDecreases RankPotential
open LoopPayment OutputCodings

/-! ## The charge of the powers alone -/

/-- One unit at `.pow`, and nothing else. -/
def powWeights : ExprWeights := { hoistWeights with call := fun _ => 0 }

/-- The most powers along one path of an expression. -/
abbrev powers : RawExpr → Nat := exprPotential powWeights

/-- The part of `hoistWeights` that `powWeights` leaves out. -/
def copyCost (f : String) : Nat := if f = "#sliceCopy" then 3 else 0

private theorem split_fields : powWeights.atom = 0 ∧ powWeights.unary = 0 ∧ powWeights.ternary = 0 ∧
    powWeights.assignment = 0 ∧ powWeights.named = 0 ∧ powWeights.tuple = 0 ∧
    (∀ op, powWeights.compound op = 0) ∧ (∀ f, powWeights.call f = 0) ∧
    hoistWeights.unary = 0 ∧ hoistWeights.ternary = 0 ∧ hoistWeights.assignment = 0 ∧
    hoistWeights.named = 0 ∧ hoistWeights.tuple = 0 ∧ (∀ op, hoistWeights.compound op = 0) ∧
    (∀ f, hoistWeights.call f = copyCost f) ∧ (∀ op, hoistWeights.binary op = powWeights.binary op) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl⟩

private theorem count_fields (u : String → Nat) : (callWeights u).unary = 0 ∧
    (callWeights u).ternary = 0 ∧ (callWeights u).assignment = 0 ∧ (callWeights u).named = 0 ∧
    (callWeights u).tuple = 0 ∧ (∀ op, (callWeights u).compound op = 0) ∧
    (∀ op, (callWeights u).binary op = 0) ∧ ∀ f, (callWeights u).call f = u f :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem free_binary (op : BinOp) (h : op ≠ .pow) : powWeights.binary op = 0 := by
  cases op <;> first | rfl | exact absurd rfl h

mutual
/-- `hoistLoops` lies between `powers` and `powers` with the charge of the slice copies. -/
theorem powers_bounds (e : RawExpr) :
    powers e ≤ hoistLoops e ∧ hoistLoops e ≤ powers e + count copyCost e := by
  cases e with
  | num | name | bool | env => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | field a | unop _ a | incDec _ a | newArr _ a =>
    have := powers_bounds a
    simp only [powers, hoistLoops, count, exprPotential, split_fields, count_fields] at *; omega
  | index a b | binop _ a b | assign a b | opAssign _ a b =>
    have := powers_bounds a
    have := powers_bounds b
    simp only [powers, hoistLoops, count, exprPotential, split_fields, count_fields] at *; omega
  | ternary a b c | modular _ a b c =>
    have := powers_bounds a
    have := powers_bounds b
    have := powers_bounds c
    simp only [powers, hoistLoops, count, exprPotential, split_fields, count_fields] at *; omega
  | call _ args | named _ _ args | tuple args =>
    have := powers_list args
    simp only [powers, hoistLoops, count, exprPotential, split_fields, count_fields] at *; omega
theorem powers_list (args : List RawExpr) :
    exprPotentials powWeights args ≤ exprPotentials hoistWeights args ∧
      exprPotentials hoistWeights args ≤
        exprPotentials powWeights args + exprPotentials (callWeights copyCost) args := by
  cases args with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons a args =>
    have := powers_bounds a
    have := powers_list args
    simp only [powers, hoistLoops, count, exprPotentials] at *; omega
end

theorem copyCost_silent (f : String) (h : Silent f) : copyCost f = 0 := by
  have first {p : String} (hp : 0 < p.endPos.byteIdx) (hne : "#sliceCopy".get 0 ≠ p.get 0) :=
    HoistConditional.prefix_first_ne_export "#sliceCopy" p hp hne
  have cast : castTy? "#sliceCopy" = none := by
    unfold castTy? narrowTy?
    rw [first (by decide) (by decide), first (by decide) (by decide)]; rfl
  have bytes : bytesTy? "#sliceCopy" = none := by
    unfold bytesTy?
    rw [first (by decide) (by decide)]; rfl
  unfold copyCost
  split
  · subst f
    simp only [Silent, cast, bytes, Option.isSome_none, Bool.false_eq_true, false_or, or_false] at h
    exact absurd h (by decide)
  · rfl

/-! ## Ordinary calls -/

variable {C : Contract}

/-- Every successful result of `x` has at most `n` powers on a path. -/
abbrev Keeps (n : Nat) (x : ElabM (SProg C × RawExpr)) : Prop := Obs x (fun out => powers out.2 ≤ n)

theorem Keeps.mono {n m : Nat} {x : ElabM (SProg C × RawExpr)} (h : Keeps n x) (le : n ≤ m) :
    Keeps m x := fun sc st memo out st' memo' run =>
  Nat.le_trans (h sc st memo out st' memo' run) le

/-- A name has no powers. -/
theorem named_keeps (n : Nat) {x : ElabM (SProg C × RawExpr)}
    (h : Obs x (fun out => ∃ y, out.2 = .name y)) : Keeps n x :=
  fun sc st memo out st' memo' run =>
    let ⟨_, hy⟩ := h sc st memo out st' memo' run
    Nat.le_trans (Nat.le_of_eq (congrArg powers hy)) (Nat.zero_le n)

theorem name_keeps (n : Nat) (P : SProg C) (x : String) : Keeps n (pure (P, .name x)) :=
  obs_pure (Nat.zero_le n)

/-- The offset and the length of an opened view have no more powers than the view. -/
theorem slice_open_powers {t : String} {view : RawExpr} {v : SliceView} {pre : List RawStmt}
    (h : inlineSliceOpen t view = .ok (v, pre)) :
    powers v.off ≤ powers view ∧ powers v.len ≤ powers view := by
  rcases ElabCallHeight.inlineSliceOpen_cases t view v pre h with ⟨rfl, _⟩ | ⟨b, i, j, rfl⟩
  · have len := sliceSub_potential_max powWeights rfl rfl v.fin v.off
    change powers v.len = _ at len
    simp only [powers, exprPotential, exprPotentials, split_fields] at *; omega
  · obtain ⟨off, _, len⟩ := inlineSliceOpen_raw_potential_zero powWeights rfl rfl rfl t b i j v pre h
    exact ⟨Nat.le_trans (Nat.le_of_eq off) (Nat.zero_le _),
      Nat.le_trans (Nat.le_of_eq len) (Nat.zero_le _)⟩

/-- Reduce the powers of concrete expressions to those of their variables. -/
local macro "powers_arith" : tactic => `(tactic| (
  simp only [powers, exprPotential, exprPotentials, split_fields, free_binary, ne_eq, reduceCtorEq,
    not_false_eq_true] at *
  omega))

/-- Walk an arm of a call: finish with a listed bound, bind one, or forget the stage; a
returned expression is within the bound of the stage it came from. -/
local syntax "keep " term,+ : tactic
local macro_rules
  | `(tactic| keep $hs,*) => `(tactic| repeat' first
    | with_reducible exact obs_throw
    | with_reducible exact name_keeps _ _ _
    | (first $[| with_reducible exact $(hs.getElems)]*)
    | (first $[| (with_reducible apply obs_bind $(hs.getElems); rintro ⟨_, _⟩ _)]*)
    | (with_reducible apply obs_pure; dsimp only at *; omega)
    | (with_reducible apply obs_any; intro _)
    | split
    | extract_lets)

/-- Join points of the call arm, innermost first: every entry to one keeps the bound, by the
listed facts and by the join points before it. -/
local syntax "keep_tails " ident* " at " term " with " term,+ : tactic
local macro_rules
  | `(tactic| keep_tails at $_ with $_,*) => `(tactic| skip)
  | `(tactic| keep_tails $tail $rest* at $n with $hs,*) => `(tactic| (
    have h : ∀ u, Keeps $n ($tail u) := by
      intro u
      simp -zeta only [$tail:ident]
      keep $hs,*
    clear_value $tail:ident
    keep_tails $rest* at $n with h _, $hs,*))

variable [FreshNames]

theorem captureExpr_keeps (e : RawExpr) : Keeps (powers e) (captureExpr C e) :=
  fun sc st memo out st' memo' run => by
    rcases ElabCallArgsGood.captureExpr_shape C e sc st memo out st' memo' run with h | ⟨x, h⟩
    · exact Nat.le_of_eq (congrArg _ h)
    · exact Nat.le_trans (Nat.le_of_eq (congrArg powers h)) (Nat.zero_le _)

section Arms
variable {rc : ElabRec C}

/-- **Ordinary calls**: hoisting a call returns no more powers than the call has, if hoisting
any expression does and the record's encoder and memory dispatch return names. -/
theorem call_keeps (hh : ∀ a, Keeps (powers a) (rc.hoist a))
    (henc : ∀ std strs xs marks sel,
      Obs (rc.abiEncode std strs xs marks sel) (fun out => ∃ x, out.2 = .name x))
    (hmem : ∀ h ty xs, Obs (rc.fnMemoryDispatch h ty xs) (fun out => ∃ x, out.2 = .name x))
    (f : String) (args : List RawExpr) :
    Keeps (powers (.call f args)) (hoistWith C rc (.call f args)) := by
  unfold hoistWith
  rw [show (liftM (RawExpr.call f args).foldConst : ElabM RawExpr) = pure (.call f args) from rfl]
  simp -zeta only [pure_bind]
  extract_lets
  split
  case h_17 =>
    rename_i heq
    obtain ⟨rfl, rfl⟩ := RawExpr.call.inj heq
    extract_lets fields declared byName byValue structFinish structBuild structOrValue castTail
      enumTail markedArgs builtinTail
    generalize hn : powers (.call f args) = n
    have memory (h ty xs) := named_keeps n (hmem h ty xs)
    have encode (std strs xs marks sel) := named_keeps n (henc std strs xs marks sel)
    have argument (a) (ha : args = [a]) : Keeps n (rc.hoist a) :=
      (hh a).mono (by subst ha hn; powers_arith)
    have callee (g rest) (ha : args = .name g :: rest) : Keeps n (rc.hoist (.call g rest)) :=
      (hh _).mono (by subst ha hn; powers_arith)
    have capture (arm : Conversion.Arm) (e) : Keeps (powers e) (arm.capture C f e) :=
      UncheckedNegationEntryV2.conversion_capture_output_potential powWeights rfl C arm f e
    have cast (e) : Keeps (powers e) (castCapture C f e) := capture .cast e
    have enum (m e) : Keeps (powers e) (enumCapture C m e) := capture (.enum m) e
    have address (e) : Keeps (powers e) (addressCapture C e) := capture .address e
    keep_tails declared byName byValue structFinish structBuild structOrValue castTail enumTail
      at n with memory _ _ _, callee _ _ rfl, argument _ rfl, cast _, enum _ _
    have hbuiltin : ∀ u, Keeps n (builtinTail u) := by
      intro u
      simp -zeta only [builtinTail]
      refine obs_any fun scope => ?_
      extract_lets builtin addressTail decodeTail encodeTail selectorTail hashTail fallback
      have hhash : Keeps n (hoistHashWith C rc.hoist rc.abiMemBytes rc.elabStmtsP f args) :=
        named_keeps n fun sc st memo out st' memo' run =>
          hash_result_name C _ _ _ f args sc st st' memo memo' out run
      have hdecode : Keeps n
          (abiDecodeWith C rc.hoist rc.abiMemBytes rc.elabStmtsP rc.abiDecodeBytes f args) := by
        by_cases front : f = "abi.decode"
        · subst front hn
          exact UncheckedNegationEntryV2.publicDecode_output_potential powWeights rfl
            (Nat.le_refl _) C rc args fun _ _ _ => hh _
        · exact named_keeps n fun sc st memo out st' memo' run =>
            decode_internal_result_name C _ _ _ _ f args front sc st st' memo memo' out run
      have herc : Keeps n (hoistERC7201With C rc.hoist args) := hn ▸
        UncheckedNegationEntryV2.erc7201_output_potential powWeights rfl rfl rfl rfl rfl rfl C
          rc.hoist args fun _ _ _ => hh _
      keep_tails addressTail decodeTail encodeTail selectorTail hashTail fallback at n with
        ‹∀ u, Keeps n (enumTail u)› _, argument _ rfl, address _, hdecode, encode _ _ _ _ _, hhash, herc
      have word (T x) : Keeps n (rc.hoist (.call T [.name x])) := (hh _).mono (Nat.zero_le n)
      keep ‹∀ u, Keeps n (fallback u)› _, word _ _
    clear_value builtinTail
    keep hbuiltin _
  all_goals try (exfalso; contradiction)
  case h_10 =>
    rename_i b i n heq
    obtain ⟨rfl, rfl⟩ := RawExpr.call.inj heq
    refine obs_bind (hh b) fun ⟨_, b'⟩ hb => obs_bind (captureExpr_keeps b') fun ⟨_, b''⟩ hb' =>
      obs_bind (hh i) fun ⟨_, i'⟩ hi => obs_bind (captureExpr_keeps i') fun ⟨_, i''⟩ hi' => ?_
    have request := (hh (.binop .mod (.binop .shr b''
      (.binop .mulW (.num 8) (.binop .subW (.num (n - 1)) i''))) (.num 256))).mono
        (m := powers (.call "#bytesIndex" [b, i, .num n])) (by powers_arith)
    keep request
  case h_11 =>
    rename_i off len k past heq
    obtain ⟨rfl, rfl⟩ := RawExpr.call.inj heq
    refine obs_bind (hh k) fun ⟨_, k'⟩ hk => ?_
    have at_index (x : RawExpr) (hx : powers x ≤ powers k) :
        Keeps (powers (.call "#sliceIndex" [off, len, k, past])) (rc.hoist (sliceAdd off x)) :=
      (hh _).mono (by
        have := sliceAdd_potential_max powWeights rfl rfl off x
        powers_arith)
    keep at_index _ hk, at_index (.name _) (Nat.zero_le _)
  case h_12 =>
    rename_i view k heq
    obtain ⟨rfl, rfl⟩ := RawExpr.call.inj heq
    refine obs_any fun _ => obs_bind (obs_lift fun out run => slice_open_powers run)
      fun ⟨v, pre⟩ small => ?_
    have request := (hh (.index (.name v.base) (.call "#sliceIndex"
      [v.off, v.len, k, .field (.name v.base) "length"]))).mono
        (m := powers (.call "#sliceAt" [view, k])) (by powers_arith)
    keep request
  case h_13 =>
    rename_i view heq
    obtain ⟨rfl, rfl⟩ := RawExpr.call.inj heq
    refine obs_any fun _ => obs_bind (obs_lift fun out run => slice_open_powers run)
      fun ⟨v, pre⟩ small => ?_
    have request := (hh v.len).mono
      (m := powers (.call "#sliceLength" [view])) (by powers_arith)
    keep request
  case h_14 =>
    rename_i view rest _ _ _ _ heq
    obtain ⟨rfl, rfl⟩ := RawExpr.call.inj heq
    refine obs_any fun _ => obs_bind (obs_lift fun out run => slice_open_powers run)
      fun ⟨v, pre⟩ small => ?_
    have request := (hh (.call "abi.decode"
      (.call sliceViewName [.name v.base, v.off, v.len] :: rest))).mono
        (m := powers (.call "#sliceDecode" (view :: rest))) (by powers_arith)
    keep request
  case h_15 => keep captureExpr_keeps _
  case h_16 => keep captureExpr_keeps _
  case h_21 => exact obs_pure (Nat.le_refl _)

end Arms

/-! ## The measured knot -/

section Knot
variable {k : DecodeKnot C}

-- Keep the large producers folded while record projections are compared.
attribute [local irreducible] fnMemoryDispatchWith abiEncodeWith

/-- The structural hoister around `k` keeps the powers where `k` does. -/
private theorem rec_keeps (hk : ∀ e, Keeps (powers e) (k (.hoist e))) :
    ∀ e, Keeps (powers e) ((callBodyRec C k).hoist e) :=
  UncheckedNegationEntryV2.hoistWithCallbacks_output_potential powWeights rfl rfl C _ _ _ hk

/-- The arm that `knotF` runs at an expression. -/
private theorem arm_keeps (hk : ∀ e, Keeps (powers e) (k (.hoist e))) (e : RawExpr) :
    Keeps (powers e) (knotF C k (.hoist e)) := by
  by_cases call : ∃ f args, e = .call f args
  · obtain ⟨f, args, rfl⟩ := call
    change Keeps (powers (.call f args)) (hoistWith C (callBodyRec C k) (.call f args))
    exact call_keeps (rec_keeps hk)
      (fun std strs xs marks sel sc st memo out st' memo' run =>
        encode_result_name C _ std strs xs marks sel sc st st' memo memo' out run)
      (fun h ty xs => memory_dispatch_result_name C _ h ty xs) f args
  · have := rec_keeps hk e
    rw [HoistConditional.structural_entry] at this
    cases e <;> first | exact this | exact (call ⟨_, _, rfl⟩).elim
end Knot

variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- **The knot induction for any relation `R`** on outputs: if one layer of the knot (`arm`) and the
structural hoister around it (`inner`) return what `R` admits wherever the knot they call does,
so does the measured knot. -/
theorem outputsWithin_of_layer {R : RawExpr → RawExpr → Prop}
    (arm : ∀ K : DecodeKnot C, (∀ e, Obs (K (.hoist e)) (fun out => R e out.2)) →
      ∀ e, Obs (knotF C K (.hoist e)) (fun out => R e out.2))
    (inner : ∀ K : DecodeKnot C, (∀ e, Obs (K (.hoist e)) (fun out => R e out.2)) →
      ∀ e, Obs ((callBodyRec C K).hoist e) (fun out => R e out.2))
    (μ : ElabV2.Call → ElabScope → α) : OutputsWithin R (knotWith μ C) := by
  let Q : (i : ElabV2.Call) → ElabScope → ECtx × Nat → ElabV2.Call.Res C i → ECtx × Nat → Prop :=
    fun i _ _ out _ => match i, out with
      | .hoist e, out => R e out.2
      | .stmt _, _ | .callRet .., _ => True
  have fixed : ElabV2.Sat Q (knotWith μ C) := by
    refine ElabV2.fix_induction Q fun K hK i => ?_
    cases i with
    | hoist e =>
      intro sc st out st' memo memo'
      refine arm K (fun e sc st memo out st' memo' => ?_) e sc st memo out st' memo'
      exact hK (.hoist e) sc st out st' memo memo'
    | stmt | callRet => intros; trivial
  exact fun e sc v ⟨st, memo, st', memo', run⟩ =>
    inner _ (fun e sc st memo out st' memo' => fixed (.hoist e) sc st out st' memo memo')
      e sc st memo v st' memo' run

/-- **Hoisting never raises the powers**, at every measured knot. -/
theorem outputsWithin_powers (μ : ElabV2.Call → ElabScope → α) (C : Contract) :
    OutputsWithin (fun e e' => powers e' ≤ powers e) (knotWith μ C) :=
  outputsWithin_of_layer (fun _ hk => arm_keeps hk) (fun _ hk => rec_keeps hk) μ

/-- **Hoisting never raises the loop payment**, at every measured knot. -/
theorem outputsWithin_hoistLoops (μ : ElabV2.Call → ElabScope → α) (C : Contract) :
    OutputsWithin (fun e e' => hoistLoops e' ≤ hoistLoops e) (knotWith μ C) := fun e sc v run => by
  have := outputs_count_zero μ C copyCost_silent e sc v run
  have := outputsWithin_powers μ C e sc v run
  have := powers_bounds e
  have := powers_bounds v.2
  omega

/-! ## One relation for the three components -/

omit [FreshNames] in
/-- `e'` raises neither the loop payment, nor the codings in any scope, nor the weight of `e`. -/
def Kept (C : Contract) (e e' : RawExpr) : Prop :=
  hoistLoops e' ≤ hoistLoops e ∧ CodingsWithin e e' ∧ Within C e e'

/-- **Every hoisted value of a measured knot is `Kept`.** -/
theorem outputsWithin_kept (μ : ElabV2.Call → ElabScope → α) (C : Contract) :
    OutputsWithin (Kept C) (knotWith μ C) := fun e sc v run =>
  ⟨outputsWithin_hoistLoops μ C e sc v run, outputsWithin_codings_weight μ C e sc v run⟩

section Projections
omit [FreshNames]
variable (e e' : RawExpr)

/-- For the leading component: the codings, in every scope. -/
theorem Kept.codings (h : Kept C e e') : CodingsWithin e e' := h.2.1

/-- For the middle component: the loop payment. -/
theorem Kept.payment (h : Kept C e e') : hoistLoops e' ≤ hoistLoops e := h.1

/-- For the trailing component: the weight, the premise `narrow` of `LexLift`. -/
theorem Kept.weight (h : Kept C e e') : Within C e e' := h.2.2

/-- **The hypothesis of the payment steps** (`requests_stays`, `own_stays` and the others). -/
theorem kept_outputsKeep (C : Contract) : OutputsKeep (Kept C) := Kept.payment

end Projections

/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutputsPayment.outputsWithin_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outputsWithin_kept
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutputsPayment.kept_outputsKeep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms kept_outputsKeep

end Solidity.ElabKnotLaws.RankClosed.OutputsPayment
