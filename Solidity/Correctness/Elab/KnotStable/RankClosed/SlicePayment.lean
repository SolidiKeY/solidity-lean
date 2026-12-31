import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPayment
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceCodings

/-!
# Loop payment at the slice and byte-index calls

`LoopPayment.payment` on the route of `SliceRequest R` and `SliceGenerated R`, for outputs that
keep it (`LoopPayment.OutputsKeep R`, a hypothesis).

* `request_stays`: it does not rise at any request (`shifted`, `offset`, `element`, `length`,
  `decode`).
* `statement_stays_or_raw`: nor at a statement (`held`, `copy`, `prelude`), except possibly one
  that opens a `#sliceRaw` (`RawPrelude`). For `copy`, `copyBody_cost` bounds the body, with a word
  or a row as element, by the view and two for its loops; the call is charged three.
  `LoopPayment.slice_copy_stays` does not apply: it assumes a run of `sliceElementCopy`, and
  `SliceGenerated.copy` has only the shape `ElementCopy`, at any names.
* `slice_noRise_iff`: `NoRise` holds exactly when `RawOpens` does. That hypothesis concerns the
  statements of `RawPrelude` alone, which can hold what the opaque `sliceNode` returns.

**`RawOpens` fails at the landed charges**, so `slice_noRise` cannot be used there. This is given
`CopyArm`, one step of `sliceNode` that is evaluated below and not proved. A slice used as a value
in a bound, as in `b[uint(keccak256(b[0:])):]`, is a free `#slice` in the call and a `#sliceCopy`,
charged three, in the opening. So `payment` rises (`payment_raises`) and `NoRise` fails for every
`R` (`not_slice_noRise`).

The bounds above are proved for charges `u` of calls (`paymentAt u`) that meet
`SliceCodings.Charges` and charge a copy at least two (`noRise_at`). Two is necessary for `NoRise`
where `#sliceDesc` is free (`copy_charge`). Given `CopyArm`, `RawOpens u` needs `#slice` to cost no
less than `#sliceCopy` where the other slice markers are free (`slice_charge`). `sliced` makes them
equal. At it `RawOpens` is again the only condition besides that on outputs (`sliced_noRise`). It
holds on the examples below and is not proved, so no charge is shown to be sufficient. Whether the
other bounds of `LoopPayment` hold at `sliced` is not treated here.
`Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.SlicePayment
open Semantics ElabV2 ElabV3 ElabControlProof ElabAgree ElabAgree.HoistBuiltinDecreases
  ElabLoopMeasure LoopCodings RankPotential
open LoopPayment (hoistWeights payment OutputsKeep)
open SliceCodings (Charges)

variable {u : String → Nat} {n : Nat} {R : RawExpr → RawExpr → Prop}

/-! ## The component at other charges of calls -/

/-- `LoopPayment.hoistWeights` with the charges `u` of calls. -/
def withCalls (u : String → Nat) : ExprWeights := { hoistWeights with call := u }

/-- The charge of an expression along its costliest path, a call of `f` costing `u f`. -/
abbrev cost (u : String → Nat) : RawExpr → Nat := exprPotential (withCalls u)

/-- `LoopPayment.stmtPayment` at the charges `u`. -/
def stmtCost (u : String → Nat) (s : RawStmt) : Nat := peak (cost u) s + stmtCount s

/-- `LoopPayment.payment` at the charges `u`. -/
def paymentAt (u : String → Nat) : Call → ElabScope → Nat
  | .hoist e, _ => cost u e
  | .stmt s, _ => stmtCost u s
  | .callRet _ args .., _ => exprPotentials (withCalls u) args

/-- The landed component is the instance at its own charges. -/
theorem paymentAt_landed : paymentAt hoistWeights.call = payment := by
  funext i sc; cases i <;> rfl

private theorem free : (withCalls u).atom = 0 ∧ (withCalls u).unary = 0 ∧
    (withCalls u).binary .add = 0 ∧ (withCalls u).binary .lt = 0 ∧ (withCalls u).binary .mod = 0 ∧
    (withCalls u).binary .shr = 0 ∧ (withCalls u).binary .mulW = 0 ∧
    (withCalls u).binary .subW = 0 ∧ ∀ f, (withCalls u).call f = u f :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- Reduce the charge of concrete syntax to those of its variables. -/
local macro "charge" : tactic => `(tactic| (
  simp only [stmtCost, peak, peaks, most, RawStmt.exprs, RawLoopSpec.exprs, Option.toList,
    stmtCount, listCount, cost, exprPotential, exprPotentials, free, List.nil_append,
    List.flatMap_nil] at *
  try omega))

/-! ## Views -/

/-- The offset and the length of an opened view are charged no more than the view. -/
theorem open_cost {t : String} {view : RawExpr} {v : SliceView} {pre : List RawStmt}
    (h : inlineSliceOpen t view = .ok (v, pre)) :
    cost u v.off ≤ cost u view ∧ cost u v.len ≤ cost u view := by
  have len : cost u v.len = max (cost u v.fin) (cost u v.off) :=
    sliceSub_potential_max (withCalls u) rfl rfl _ _
  rcases ElabCallHeight.inlineSliceOpen_cases t view v pre h with ⟨rfl, _⟩ | ⟨b, i, j, rfl⟩
  · charge
  · obtain ⟨off, _, size⟩ :=
      inlineSliceOpen_raw_potential_zero (withCalls u) rfl rfl rfl t b i j v pre h
    simp only [cost, off, size, Nat.zero_le, and_self]

/-! ## Requests -/

/-- **No expression of `SliceRequest R` is charged more than its call.** -/
theorem request_cost (charges : Charges u) (keep : ∀ e a, R e a → cost u a ≤ cost u e)
    {e a : RawExpr} (h : SliceRequest R e a) : cost u a ≤ cost u e := by
  have element := charges.element
  have decode := charges.decode
  have held {a a' : RawExpr} (h : Held R a a') : cost u a' ≤ cost u a :=
    h.elim (keep _ _) fun ⟨_, name⟩ => name ▸ Nat.zero_le _
  cases h with
  | shifted n hb hi => have := held hb; have := held hi; clear keep held; charge
  | @offset off len ix past xv h =>
    have add : cost u (sliceAdd off xv) = max (cost u off) (cost u xv) :=
      sliceAdd_potential_max (withCalls u) rfl rfl _ _
    have : cost u xv = 0 := by rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    rw [add]; charge
  | element ix h => have := open_cost (u := u) h; charge
  | length h => have := open_cost (u := u) h; charge
  | decode rest h => have := open_cost (u := u) h; charge

/-! ## Statements -/

/-- A statement that opens the raw slice `view`. It can hold results of the opaque `sliceNode`. -/
inductive RawPrelude : RawExpr → RawStmt → Prop
  | opened {t : String} {b i j : RawExpr} {v : SliceView} {pre : List RawStmt} {s : RawStmt}
      (h : inlineSliceOpen t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre)) (hs : s ∈ pre) :
      RawPrelude (.call "#sliceRaw" [b, i, j]) s

/-- **The case left open**: no statement that opens a raw slice costs more than the slice. -/
def RawOpens (u : String → Nat) : Prop :=
  ∀ view s, RawPrelude view s → stmtCost u s ≤ cost u view

/-- **The element copy**, in both its forms. -/
theorem elementCopy_cost {source target : RawExpr} {copy : List RawStmt}
    (h : ElementCopy source target copy) (hs : cost u source ≤ n) (ht : cost u target ≤ n) :
    peaks (cost u) copy ≤ n ∧ listCount copy ≤ 1 := by
  cases h <;> charge

/-- **The copy body** costs at most two more than the view. -/
theorem copyBody_cost {t : String} {view : RawExpr} {v : SliceView} {pre copy : List RawStmt}
    (h : inlineSliceOpen t view = .ok (v, pre)) (T : RawTy) (L j r : String)
    (hc : ElementCopy (.index (.name v.base) (sliceAdd v.off (.name j)))
      (.index (.name r) (.name j)) copy) :
    ∀ s ∈ sliceCopyBody v T L j r copy, stmtCost u s ≤ cost u view + 2 := by
  have opened := open_cost (u := u) h
  have add : cost u (sliceAdd v.off (.name j)) = max (cost u v.off) (cost u (.name j)) :=
    sliceAdd_potential_max (withCalls u) rfl rfl _ _
  have inner := elementCopy_cost (u := u) (n := cost u view) hc (by charge) (by charge)
  have body : peaks (cost u) (copy ++ [.assign (.name j) (.binop .add (.name j) (.num 1))]) ≤
      cost u view := peaks_append.mpr ⟨inner.1, by charge⟩
  simp only [sliceCopyBody, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  refine ⟨by charge, by charge, by charge, ?_⟩
  simp only [stmtCost, stmtCount, listCount_append]
  charge

/-- **Every statement of `SliceGenerated R`** costs at most its call, or opens a `#sliceRaw`. -/
theorem statement_cost_or_raw (copies : 2 ≤ u "#sliceCopy")
    (keep : ∀ e a, R e a → cost u a ≤ cost u e) {e : RawExpr} {s : RawStmt}
    (h : SliceGenerated R e s) : stmtCost u s ≤ cost u e ∨
      ∃ f view rest, e = .call f (view :: rest) ∧ RawPrelude view s := by
  cases h with
  | held off len past x h => have := keep _ _ h; clear keep; exact .inl (by charge)
  | prelude rest hf h hs =>
    rcases ElabCallHeight.inlineSliceOpen_cases _ _ _ _ h with ⟨_, rfl⟩ | ⟨b, i, j, rfl⟩
    · cases hs
    · exact .inr ⟨_, _, _, rfl, .opened h hs⟩
  | copy T L j r h hc hs =>
    have := copyBody_cost (u := u) h T L j r hc _ hs
    exact .inl (by simp only [cost, exprPotential, exprPotentials, free] at *; omega)

/-- With outputs that keep the charges, only `RawOpens` is missing for `NoRise`. -/
theorem noRise_at (charges : Charges u) (copies : 2 ≤ u "#sliceCopy") (raw : RawOpens u)
    (keep : ∀ e a, R e a → cost u a ≤ cost u e) :
    LexLift.NoRise (SliceRequest R) (SliceGenerated R) (paymentAt u) where
  request _ _ _ h := request_cost charges keep h
  statement _ e s h := by
    rcases statement_cost_or_raw copies keep h with h | ⟨f, view, rest, rfl, prelude⟩
    · exact h
    · have := raw view s prelude
      simp only [paymentAt, cost, exprPotential, exprPotentials, free] at this ⊢; omega

/-- `RawOpens` is no stronger than needed where `#sliceLength` is free. -/
theorem raw_of_noRise (length : u "#sliceLength" = 0)
    (N : LexLift.NoRise (SliceRequest R) (SliceGenerated R) (paymentAt u)) : RawOpens u := by
  rintro _ s ⟨h, hs⟩
  have := N.statement { funs := [] } _ _ (.prelude (f := "#sliceLength") [] rfl h hs)
  simp only [paymentAt, cost, exprPotential, exprPotentials, free, length] at this ⊢; omega

/-- **The charge that the copy needs**: two, for the loop over the elements and the loop over a row,
where a descriptor is free. -/
theorem copy_charge (descriptor : u "#sliceDesc" = 0)
    (N : LexLift.NoRise (SliceRequest R) (SliceGenerated R) (paymentAt u)) :
    2 ≤ u "#sliceCopy" := by
  have := N.statement { funs := [] } _ _ (.copy (.named "uint") "L" "j" "r"
    (view := .call "#sliceDesc" [.name "b", .num 0, .num 0]) (t := "t") rfl
    (.row (.named "uint") "row" "i" 1) (.tail _ (.tail _ (.tail _ (.head _)))))
  simp only [paymentAt, stmtCost, stmtCount, listCount, listCount_append, cost, exprPotential,
    exprPotentials, free, descriptor] at this
  omega

/-! ## The landed component -/

/-- **`payment` does not rise at a request of the slice route.** -/
theorem request_stays (keep : OutputsKeep R) (sc : ElabScope) {e a : RawExpr}
    (h : SliceRequest R e a) : payment (.hoist a) sc ≤ payment (.hoist e) sc :=
  request_cost (u := hoistWeights.call) ⟨by decide, by decide⟩ keep h

/-- **`payment` does not rise at a statement of the slice route**, unless it opens a `#sliceRaw`. -/
theorem statement_stays_or_raw (keep : OutputsKeep R) (sc : ElabScope) {e : RawExpr} {s : RawStmt}
    (h : SliceGenerated R e s) : payment (.stmt s) sc ≤ payment (.hoist e) sc ∨
      ∃ f view rest, e = .call f (view :: rest) ∧ RawPrelude view s :=
  statement_cost_or_raw (u := hoistWeights.call) (by decide) keep h

/-- **`payment` does not rise on the slice route exactly when no raw opening raises it.** -/
theorem slice_noRise_iff (keep : OutputsKeep R) :
    LexLift.NoRise (SliceRequest R) (SliceGenerated R) payment ↔ RawOpens hoistWeights.call := by
  rw [← paymentAt_landed]
  exact ⟨raw_of_noRise (by decide), fun raw =>
    noRise_at ⟨by decide, by decide⟩ (by decide) raw keep⟩

/-- `NoRise` under the two named hypotheses. Given `CopyArm`, `raw` is false (`not_slice_noRise`). -/
theorem slice_noRise (keep : OutputsKeep R) (raw : RawOpens hoistWeights.call) :
    LexLift.NoRise (SliceRequest R) (SliceGenerated R) payment := (slice_noRise_iff keep).mpr raw

/-! ## A raw opening that raises it -/

/-- The slice `b[0:]` as a value: `sliceNode` turns it into a `#sliceCopy`. -/
def copied : RawExpr := .call "#slice" [.name "b", .num 0, .call "#sliceEnd" []]

/-- A slice of an empty view that starts at `i`. -/
def startAt (i : RawExpr) : RawExpr :=
  .call "#sliceRaw" [.call "#sliceDesc" [.name "b", .num 0, .num 0], i, .call "#sliceEnd" []]

/-- What `sliceNode` does at that bound. It is evaluated below; the kernel cannot run it. -/
def CopyArm : Prop :=
  ∃ as, (sliceNode copied (false, false) ([], [], 0, #[])).1.1 = .call "#sliceCopy" as

attribute [local irreducible] RawExpr.mapMFuel in
/-- If `sliceNode` makes a call of `f` from the bound `i`, the opening declares a call of `f`. -/
theorem startAt_open {f : String} {i : RawExpr} {as : List RawExpr}
    (h : (sliceNode i (false, false) ([], [], 0, #[])).1.1 = .call f as) (t : String) :
    ∃ v pre x as', inlineSliceOpen t (startAt i) = .ok (v, pre) ∧
      .decl (.named "uint") x (some (.call f as')) ∈ pre := by
  obtain ⟨as', h⟩ : ∃ as', (RawExpr.mapM sliceNode i (false, false) ([], [], 0, #[])).1.1 =
      .call f as' := by
    unfold RawExpr.mapM
    obtain ⟨n, hn⟩ : ∃ n, RawExpr.mapMSlack + i.fuel = n + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (by unfold RawExpr.mapMSlack; omega)).symm⟩
    rw [hn, RawExpr.mapMFuel_succ]
    generalize ho : sliceNode i (false, false) ([], [], 0, #[]) = out at h
    obtain ⟨⟨r, u'⟩, s'⟩ := out
    cases h
    simp only [bind, StateT.bind, ho]
    exact ⟨_, rfl⟩
  generalize ho : RawExpr.mapM sliceNode i (false, false) ([], [], 0, #[]) = out at h
  obtain ⟨⟨r, u'⟩, vs, os, k, ss⟩ := out
  cases h
  unfold startAt; rw [ElabSliceOpen.inlineSliceOpen_raw_eq]; unfold ElabSliceOpen.openWith
  simp only [StateT.run', StateT.run, bind, StateT.bind, ho, pure, StateT.pure, modifyThe,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.lift, monadLift,
    MonadLift.monadLift, Functor.map, StateT.map, SliceView.len, sliceSub, if_true]
  simp only [Except.pure]
  refine ⟨_, _, "#slice$" ++ t ++ "$view$" ++ "s", as', rfl, ?_⟩
  simp only [ElabSliceOpen.bindBound_eq, sliceAdd]
  simp; split <;> simp

/-- **A charge that `RawOpens` needs**: a slice costs no less than its copy, where the other
slice markers are free. -/
theorem slice_charge (arm : CopyArm) (raw : RawOpens u) (h : u "#sliceRaw" = 0)
    (h₁ : u "#sliceDesc" = 0) (h₂ : u "#sliceEnd" = 0) : u "#sliceCopy" ≤ u "#slice" := by
  obtain ⟨as, node⟩ := arm
  obtain ⟨v, pre, x, as', opened, hs⟩ := startAt_open node "t"
  have := raw _ _ (.opened opened hs)
  simp only [copied, stmtCost, peak, most, RawStmt.exprs, Option.toList, stmtCount, cost,
    exprPotential, exprPotentials, free, h, h₁, h₂] at this
  omega

/-- **`payment` rises by at least three** from a call that opens such a slice, in every scope. -/
theorem payment_raises (arm : CopyArm) (sc : ElabScope) :
    ∃ s, SliceGenerated R (.call "#sliceLength" [startAt copied]) s ∧
      payment (.hoist (.call "#sliceLength" [startAt copied])) sc + 3 ≤ payment (.stmt s) sc := by
  obtain ⟨as, node⟩ := arm
  obtain ⟨v, pre, x, as', opened, hs⟩ := startAt_open node "t"
  refine ⟨_, .prelude [] rfl opened hs, ?_⟩
  have call : payment (.hoist (.call "#sliceLength" [startAt copied])) sc = 0 := rfl
  rw [call, ← paymentAt_landed]
  have : hoistWeights.call "#sliceCopy" = 3 := by decide
  simp only [paymentAt, stmtCost, peak, most, RawStmt.exprs, Option.toList, stmtCount, cost,
    exprPotential, free, this]
  omega

/-- **So the slice route has no `NoRise` at `payment`**, for any outputs `R`. -/
theorem not_slice_noRise (arm : CopyArm) :
    ¬ LexLift.NoRise (SliceRequest R) (SliceGenerated R) payment := fun N => by
  obtain ⟨s, h, rise⟩ := payment_raises (R := R) arm { funs := [] }
  have := N.statement { funs := [] } _ _ h
  omega

/-! ## One change of the charges -/

/-- The charges `u`, but a slice costs what its copy does. -/
def sliced (u : String → Nat) (f : String) : Nat := if f = "#slice" then u "#sliceCopy" else u f

/-- With `#slice` charged three, `RawOpens` at these charges is again all that is missing. -/
theorem sliced_noRise (raw : RawOpens (sliced hoistWeights.call))
    (keep : ∀ e a, R e a → cost (sliced hoistWeights.call) a ≤ cost (sliced hoistWeights.call) e) :
    LexLift.NoRise (SliceRequest R) (SliceGenerated R) (paymentAt (sliced hoistWeights.call)) :=
  noRise_at ⟨by decide, by decide⟩ (by decide) raw keep

/-! `CopyArm`, evaluated; then the largest charge that opening a view writes beside the charge of
the view, at the landed charges and at `sliced`. -/

#guard (sliceNode copied (false, false) ([], [], 0, #[])).1.1 matches .call "#sliceCopy" _

private def opened (u : String → Nat) (view : RawExpr) : Option (Nat × Nat) :=
  (inlineSliceOpen "t" view).toOption.map fun out =>
    ((out.2.map (stmtCost u)).foldr max 0, cost u view)

-- `b[uint(keccak256(b[0:])):]`, a well-typed bound.
private def hashed : RawExpr := .call "#sliceRaw"
  [.name "b", .call "uint" [.call "keccak256" [copied]], .call "#sliceEnd" []]
-- A slice in a bound of a slice in a bound.
private def twice : RawExpr := .call "#sliceRaw" [.name "b", .call "uint" [.call "keccak256"
  [.call "#slice" [.name "b", .call "uint" [.call "keccak256" [copied]], .num 9]]], .num 9]

#guard opened hoistWeights.call (startAt copied) == some (3, 0)
#guard opened hoistWeights.call hashed == some (3, 0)
#guard opened hoistWeights.call twice == some (6, 0)
#guard opened (sliced hoistWeights.call) (startAt copied) == some (3, 3)
#guard opened (sliced hoistWeights.call) hashed == some (3, 3)
#guard opened (sliced hoistWeights.call) twice == some (6, 6)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SlicePayment.slice_noRise_iff' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slice_noRise_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SlicePayment.statement_stays_or_raw' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms statement_stays_or_raw
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SlicePayment.request_stays' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms request_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SlicePayment.not_slice_noRise' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_slice_noRise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SlicePayment.sliced_noRise' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sliced_noRise

end Solidity.ElabKnotLaws.RankClosed.SlicePayment
