import Solidity.Correctness.Elab.KnotStable.RankClosed.CallLexLift
import Solidity.Correctness.Elab.KnotStable.RankClosed.SlicePayment

/-!
# The Call arm's dispatches and the loop payment, at any charges of calls

`SlicePayment.paymentAt u` charges a call of `f` in an expression `u f`. This file compares it at the
calls that `CallLexLift.CallClauses` names with its value at their parent
`.callRet f args res w t c rn sf`, at the same scope.

* `capture`, `destination`, `memoryChain`, `named`, `captured`, `member`, `candidate`, `address`,
  `selector`, `receiver`, `selectorChain`: one lemma for each clause, in the clause's own shape. Seven
  hold at every `u`. The other four allow a rise of `m` where the calls that the dispatch itself writes
  are charged at most `m`; for `m = 0` these are free. They call the functions in scope (`memoryChain`,
  `candidate`), a generated name (`captured`), `address` (`receiver`), and the marker of byte literals
  where a failure keeps its data (`memoryChain`).
* `Within C u sc m` collects these conditions. `noRise_within`: under it no clause raises the payment by
  more than `m`, at any parent; `within_iff`: it is the weakest condition for all parents together.
  `noRise`, `stays`: the case `m = 0`, which is `Uncharged C u sc`.
* `candidateCall_cost`, `memoryChain_cost`: the exact charges. `candidate_raises`, `chain_raises`,
  `captured_raises`: parents below which a charged name raises the payment, and when `NoRise` fails there.
* `generated_free`: the names `seName k` are free where `u` charges no name that `FreshNames` reads back.
* `nested_bounds`: under `Uncharged`, `CallBoundsV2` at `(d, q)` gives it at `((d, payment), q)`.
* `Sliced`: the charges of `LoopPayment.hoistWeights`, with `#slice` charged as its copy.
  `uncharged_iff`: at names from `FreshNames.ofPrefixes`, the default ones included, what is left is
  that no function in scope is named `#slice` or `#sliceCopy`, asked only where `C` has functions or the
  scope is below the top. `fresh_slice`: other names can spell `#slice`. `within_three`: the rise is ≤ 3.
* `landed`: `LoopPayment.payment` does not rise if `#sliceCopy` is neither declared nor generated.

These conditions on names are premises, not proved of elaborated contracts. A `candidateCall` without
a result is not charged for its name, since `RawStmt.exprs` lists the callee as a name. The sites of a
declared `#callValue` are not treated, and `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.OutsidePaymentCharges
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional CallArm
open LoopCodings ElabLoopMeasure SlicePayment
open LoopPayment (hoistWeights payment)
open CallLexLift (CallClauses NoRise bounds_iff_clauses)
open StatementLexLift (Stays stays_nat_iff)

variable {u : String → Nat} {m n : Nat} {args as : List RawExpr}

/-! ## Charges of what a dispatch writes -/

private theorem free : (withCalls u).atom = 0 ∧ (withCalls u).unary = 0 ∧
    (withCalls u).binary .eqB = 0 ∧ ∀ g, (withCalls u).call g = u g := ⟨rfl, rfl, rfl, fun _ => rfl⟩

private theorem most_cost : most (cost u) as = exprPotentials (withCalls u) as := by
  induction as <;> simp_all [most, exprPotentials]

private theorem operand_le {e : RawExpr} (h : Operand args e) :
    cost u e ≤ exprPotentials (withCalls u) args := by
  rcases h with h | ⟨z, rfl⟩
  · exact argument_le (withCalls u) h
  · exact Nat.zero_le _

private theorem all_zero (h : ∀ a ∈ as, cost u a = 0) : exprPotentials (withCalls u) as = 0 :=
  Nat.le_zero.mp (potentials_le _ _ _ fun a ha => Nat.le_of_eq (h a ha))

private theorem names_zero (h : DispatchNames as) : exprPotentials (withCalls u) as = 0 :=
  all_zero fun a ha => (h a ha).elim fun _ eq => eq ▸ rfl

/-- Whether a memory dispatch at `sc` reverts with the data of a `Panic`, a literal of bytes. -/
abbrev keepsData (sc : ElabScope) : Bool := sc.selfFrame || sc.retainFailureData

/-- **The exact charge of the failure of a memory dispatch**: that of the literal, if it has one. -/
theorem memoryFail_cost (sc : ElabScope) :
    stmtCost u (memoryFail sc) = if keepsData sc then u bytesLitName else 0 := by
  have nums (ns : List Nat) : exprPotentials (withCalls u) (ns.map .num) = 0 :=
    all_zero fun a ha => (List.mem_map.mp ha).elim fun _ eq => eq.2 ▸ rfl
  unfold memoryFail
  split
  · simp only [panicRevert, RawExpr.bytesLit, stmtCost, peak, RawStmt.exprs, most, stmtCount, cost,
      exprPotential, nums, free]
    omega
  · rfl

/-- **The exact charge of the call that a dispatch writes**: its name is charged only where the result
is assigned. -/
theorem candidateCall_cost [FreshNames] (res : Option (Var × PrimTy)) (as : List RawExpr)
    (g : String) : stmtCost u (candidateCall res as g) =
      (if res.isSome then u g else 0) + exprPotentials (withCalls u) as := by
  rcases res with _ | ⟨x, q⟩ <;>
    simp [candidateCall, stmtCost, peak, RawStmt.exprs, most_cost, stmtCount, exprPotentials,
      exprPotential, free]

/-- The largest charge of a candidate's name. -/
def nameCost (u : String → Nat) (cands : List (String × Nat)) : Nat :=
  cands.foldr (fun c n => max (u c.1) n) 0

private theorem nameCost_le {cands : List (String × Nat)} (h : ∀ c ∈ cands, u c.1 ≤ m) :
    nameCost u cands ≤ m := by
  induction cands with
  | nil => exact Nat.zero_le _
  | cons c cs ih => exact Nat.max_le.mpr ⟨h c (.head _), ih fun d hd => h d (.tail _ hd)⟩

/-- **The exact charge of the test chain of a memory dispatch**: the largest of the charges of its
operand, if there is a test, of a candidate's name, and of its failure. -/
theorem memoryChain_cost (sc : ElabScope) (tag : RawExpr) (dst : String) (hn : DispatchNames as)
    (cands : List (String × Nat)) :
    stmtCost u (CallArm.memoryChain tag dst as (memoryFail sc) cands) =
      max (if cands = [] then 0 else cost u tag)
        (max (nameCost u cands) (if keepsData sc then u bytesLitName else 0)) := by
  have count (cs) : stmtCount (CallArm.memoryChain tag dst as (memoryFail sc) cs) = 0 := by
    induction cs with
    | nil => unfold CallArm.memoryChain memoryFail; dsimp only [List.foldr]; split <;> rfl
    | cons d ds ih =>
      show 0 + (0 + 0) + (stmtCount (CallArm.memoryChain tag dst as (memoryFail sc) ds) + 0) = 0
      rw [ih]
  induction cands with
  | nil => exact (memoryFail_cost sc).trans (by simp [nameCost])
  | cons c cs ih =>
    have step : stmtCost u (CallArm.memoryChain tag dst as (memoryFail sc) (c :: cs)) =
        max (cost u tag) (max (u c.1)
          (stmtCost u (CallArm.memoryChain tag dst as (memoryFail sc) cs))) := by
      show max (cost u _) (max (max (max _ (max (cost u (.call c.1 as)) 0)) 0)
        (max (peak (cost u) (CallArm.memoryChain tag dst as _ cs)) 0)) +
          (0 + (stmtCount (CallArm.memoryChain tag dst as (memoryFail sc) cs) + 0)) = _
      unfold stmtCost
      rw [count]
      simp [exprPotential, names_zero hn, free]
    rw [step, ih, if_neg (List.cons_ne_nil _ _)]
    show _ = max _ (max (max (u c.1) (nameCost u cs)) _)
    split <;> omega

private theorem extCall_le {r : RawExpr} {g : String} {s : RawStmt} (h : GeneratedExtCall r g as s)
    (hr : cost u r ≤ n) (ha : exprPotentials (withCalls u) as ≤ n) :
    stmtCost u s ≤ n ∧ stmtCount s = 0 := by
  cases h <;> refine ⟨?_, rfl⟩ <;> simp only [stmtCost, peak, peaks, RawStmt.exprs, most, most_cost,
    stmtCount, listCount, exprPotentials, exprPotential, free] <;> omega

/-! ## The clauses -/

variable {C : Contract} {sc : ElabScope} {f : String} {res : Option (Var × PrimTy)} {w : Nat}
  {t c rn sf : Bool}

/-- The clause `capture`, at every `u`. -/
theorem capture : ∀ e, Operand args e → ∀ T y,
    paymentAt u (.stmt (.decl T y (some e))) sc ≤ paymentAt u (.callRet f args res w t c rn sf) sc ∧
    paymentAt u (.stmt (.declMemory T y (some e))) sc ≤
      paymentAt u (.callRet f args res w t c rn sf) sc ∧
    paymentAt u (.stmt (.declStorage T y (some e))) sc ≤
      paymentAt u (.callRet f args res w t c rn sf) sc :=
  fun _ he _ _ => have low := Nat.max_le.mpr ⟨operand_le he, Nat.zero_le _⟩; ⟨low, low, low⟩

/-- The clause `destination`, at every `u`. -/
theorem destination : ∀ T y, paymentAt u (.stmt (.declMemory T y none)) sc ≤
    paymentAt u (.callRet f args res w t c rn sf) sc := fun _ _ => Nat.zero_le _

/-- The clause `memoryChain`, for the charges of the functions in scope and, where a failure keeps its
data, of the marker of byte literals. Functions in scope matter only if `C` has a function. -/
theorem memoryChain (literal : keepsData sc = true → u bytesLitName ≤ m)
    (declared : C.funs ≠ [] → ∀ g, sc.funs.any (·.1 == g) = true → u g ≤ m) :
    ∀ tag dst as cands, Operand args tag → DispatchNames as → as.length ≤ args.length →
      cands.length ≤ C.funs.length → (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) →
      paymentAt u (.stmt (CallArm.memoryChain tag dst as (memoryFail sc) cands)) sc ≤
        paymentAt u (.callRet f args res w t c rn sf) sc + m := by
  intro tag dst as cands ht hn _ hl hc
  have operand := operand_le (u := u) ht
  have names : nameCost u cands ≤ m := nameCost_le fun d hd =>
    declared (List.length_pos_iff.mp (Nat.lt_of_lt_of_le (List.length_pos_of_mem hd) hl)) _ (hc d hd)
  simp only [paymentAt, memoryChain_cost sc tag dst hn]
  split <;> split <;> simp_all <;> omega

/-- The clause `named`, at every `u`. -/
theorem named : ∀ g as, args = .name g :: as →
    paymentAt u (.callRet g as res w false false rn false) sc ≤
      paymentAt u (.callRet f args res w t c rn sf) sc := by
  rintro g as rfl; exact Nat.le_max_right _ _

/-- The clause `captured`, for the charges of the generated names, if there is a result to assign. -/
theorem captured [FreshNames] (generated : res.isSome → sc.top = false → ∀ k, u (seName k) ≤ m) :
    sc.top = false → ∀ a as k, args = a :: as →
      paymentAt u (.stmt (candidateCall res as (seName k))) sc ≤
        paymentAt u (.callRet f args res w t c rn sf) sc + m := by
  rintro top a as k rfl
  simp only [paymentAt, candidateCall_cost, exprPotentials]
  split
  · have := generated ‹_› top k; omega
  · omega

/-- The clause `member`, at every `u`: the name of an external call is not charged. -/
theorem member : sc.top = false → ∀ r r' g as s, args = .field r g :: as →
    (r' = r ∨ r' = .env .selfAddress) → GeneratedExtCall r' g as s →
      paymentAt u (.stmt s) sc ≤ paymentAt u (.callRet f args res w t c rn sf) sc := by
  rintro _ r r' g as s rfl hr hs
  refine (extCall_le hs ?_ (Nat.le_max_right _ _)).1
  exact hr.elim (· ▸ Nat.le_trans (Nat.le_add_left _ _) (Nat.le_max_left _ _)) (· ▸ Nat.zero_le _)

/-- The clause `candidate`, for the charges of the functions in scope, if there is a result to assign. -/
theorem candidate [FreshNames]
    (declared : res.isSome → sc.top = false → ∀ g, sc.funs.any (·.1 == g) = true → u g ≤ m) :
    sc.top = false → ∀ g as, sc.funs.any (·.1 == g) = true → DispatchNames as →
      as.length = args.length → paymentAt u (.stmt (candidateCall res as g)) sc ≤
        paymentAt u (.callRet f args res w t c rn sf) sc + m := by
  intro top g as hg hn _
  simp only [paymentAt, candidateCall_cost, names_zero hn]
  split
  · have := declared ‹_› top g hg; omega
  · omega

/-- The clause `address`, at every `u`. -/
theorem address : sc.top = false → ∀ T y,
    paymentAt u (.stmt (.decl T y (some (.binop .div (.name f) (.num selShift))))) sc ≤
      paymentAt u (.callRet f args res w t c rn sf) sc := fun _ _ _ => Nat.zero_le _

/-- The clause `selector`, at every `u`. -/
theorem selector : sc.top = false → ∀ T y a, paymentAt u (.stmt (.decl T y
      (some (.binop .sub (.name f) (.binop .mul (.name a) (.num selShift)))))) sc ≤
    paymentAt u (.callRet f args res w t c rn sf) sc := fun _ _ _ _ => Nat.zero_le _

/-- The clause `receiver`, for the charge of `address`. -/
theorem receiver (cleaned : sc.top = false → u "address" ≤ m) : sc.top = false → ∀ T y a,
    paymentAt u (.stmt (.decl T y (some (.call "address" [.name a])))) sc ≤
      paymentAt u (.callRet f args res w t c rn sf) sc + m := fun top _ _ _ => by
  refine Nat.le_add_left_of_le (Nat.le_trans (Nat.le_of_eq ?_) (cleaned top))
  simp [paymentAt, stmtCost, peak, RawStmt.exprs, most, stmtCount, exprPotentials, exprPotential, free]

/-- The clause `selectorChain`, at every `u`, by induction on its tests. -/
theorem selectorChain : sc.top = false → ∀ r sl as k s, (∀ a ∈ as, Operand args a) →
    as.length ≤ args.length → k ≤ C.funs.length → SelectorChain r sl as k s →
      paymentAt u (.stmt s) sc ≤ paymentAt u (.callRet f args res w t c rn sf) sc := by
  intro _ r sl as k s ha _ _ h
  have low : exprPotentials (withCalls u) as ≤ exprPotentials (withCalls u) args :=
    potentials_le _ _ _ fun a h => operand_le (ha a h)
  suffices stmtCost u s ≤ exprPotentials (withCalls u) args ∧ stmtCount s = 0 from this.1
  induction h with
  | other hs => exact extCall_le hs (Nat.zero_le _) (Nat.max_le.mpr ⟨Nat.zero_le _, low⟩)
  | test g sel _ hs ih =>
    have := extCall_le hs (Nat.zero_le _) low
    simp only [stmtCost, peak, peaks, stmtCount, listCount, exprPotential, free] at *
    omega

/-! ## All clauses -/

section NoRise
variable [FreshNames]

/-- **What the clauses need of `u` at `sc`**: the calls that a dispatch writes itself are charged at
most `m`. -/
structure Within (C : Contract) (u : String → Nat) (sc : ElabScope) (m : Nat) : Prop where
  /-- The data of a `Panic`, where a failure keeps it. -/
  literal : keepsData sc = true → u bytesLitName ≤ m
  /-- The functions in scope. At the top only a memory dispatch, without tests if `C` has none. -/
  declared : C.funs ≠ [] ∨ sc.top = false → ∀ g, sc.funs.any (·.1 == g) = true → u g ≤ m
  /-- The generated names: the call through a captured function value. -/
  generated : sc.top = false → ∀ k, u (seName k) ≤ m
  /-- The conversion that cleans a receiver. -/
  cleaned : sc.top = false → u "address" ≤ m

/-- The calls that a dispatch writes itself are free. -/
abbrev Uncharged (C : Contract) (u : String → Nat) (sc : ElabScope) : Prop := Within C u sc 0

/-- **Under `Within C u sc m` no dispatch raises the payment by more than `m`**, at any parent. -/
theorem noRise_within (h : Within C u sc m) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (t c rn sf : Bool) :
    NoRise C (paymentAt u) sc f args res w rn
      (paymentAt u (.callRet f args res w t c rn sf) sc + m) where
  capture e he T y := (capture e he T y).imp Nat.le_add_right_of_le
    (.imp Nat.le_add_right_of_le Nat.le_add_right_of_le)
  destination T y := Nat.le_add_right_of_le (destination T y)
  memoryChain := memoryChain h.literal fun some => h.declared (.inl some)
  named g as e := Nat.le_add_right_of_le (named g as e)
  captured := captured fun _ => h.generated
  member top r r' g as s e hr hs := Nat.le_add_right_of_le (member top r r' g as s e hr hs)
  candidate := candidate fun _ top => h.declared (.inr top)
  address top T y := Nat.le_add_right_of_le (address top T y)
  selector top T y a := Nat.le_add_right_of_le (selector top T y a)
  receiver := receiver h.cleaned
  selectorChain top r sl as k s ha hl hk hs :=
    Nat.le_add_right_of_le (selectorChain (C := C) top r sl as k s ha hl hk hs)

/-- **Where the calls that a dispatch writes are free, no clause raises the payment**, at any parent. -/
theorem noRise (h : Uncharged C u sc) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (t c rn sf : Bool) :
    NoRise C (paymentAt u) sc f args res w rn (paymentAt u (.callRet f args res w t c rn sf) sc) :=
  noRise_within h f args res w t c rn sf

/-! ## Where a name is charged -/

/-- **The counterexample to `candidate`**, below the top: a call of `g` without arguments, for a result. -/
theorem candidate_raises (g : String) (r : Var × PrimTy) :
    paymentAt u (.stmt (candidateCall (some r) [] g)) sc =
        paymentAt u (.callRet f [] (some r) w t c rn sf) sc + u g ∧
      (sc.top = false → sc.funs.any (·.1 == g) = true → 0 < u g → ¬ NoRise C (paymentAt u) sc f []
        (some r) w rn (paymentAt u (.callRet f [] (some r) w t c rn sf) sc)) := by
  refine ⟨by simp [paymentAt, candidateCall_cost, exprPotentials], fun top hg pos low => ?_⟩
  have := low.candidate top g [] hg nofun rfl
  simp only [paymentAt, candidateCall_cost, exprPotentials, Option.isSome, if_true] at this
  omega

/-- **The counterexample to `memoryChain`**, if `C` has functions, with or without a result: a chain of
one test, whose candidate is `g`, in scope. The rise is exactly `u g`, unless a kept failure costs more. -/
theorem chain_raises (g : String) :
    paymentAt u (.stmt (CallArm.memoryChain (.name "t") "d" [] (memoryFail sc) [(g, 0)])) sc =
        paymentAt u (.callRet f [] res w t c rn sf) sc +
          max (u g) (if keepsData sc then u bytesLitName else 0) ∧
      (C.funs ≠ [] → sc.funs.any (·.1 == g) = true → 0 < u g → ¬ NoRise C (paymentAt u) sc f []
        res w rn (paymentAt u (.callRet f [] res w t c rn sf) sc)) := by
  have none : DispatchNames [] := nofun
  refine ⟨by simp [paymentAt, memoryChain_cost sc _ _ none, nameCost, exprPotentials, exprPotential,
    free], fun some hg pos low => ?_⟩
  have := low.memoryChain (.name "t") "d" [] [(g, 0)] (.inr ⟨_, rfl⟩) none (Nat.le_refl _)
    (List.length_pos_iff.mpr some) (by simpa using hg)
  simp only [paymentAt, memoryChain_cost sc _ _ none, nameCost, List.foldr, exprPotentials] at this
  omega

/-- **The counterexample to `captured`**, below the top, at any arguments behind a named value. -/
theorem captured_raises (k : Nat) (r : Var × PrimTy) (h : String) (as : List RawExpr) :
    paymentAt u (.stmt (candidateCall (some r) as (seName k))) sc =
        paymentAt u (.callRet f (.name h :: as) (some r) w t c rn sf) sc + u (seName k) ∧
      (sc.top = false → 0 < u (seName k) → ¬ NoRise C (paymentAt u) sc f (.name h :: as) (some r) w rn
        (paymentAt u (.callRet f (.name h :: as) (some r) w t c rn sf) sc)) := by
  simp only [paymentAt, candidateCall_cost, exprPotentials, exprPotential, free, Option.isSome,
    if_true]
  refine ⟨by omega, fun top pos low => ?_⟩
  have := low.captured top _ as k rfl
  simp only [paymentAt, candidateCall_cost, Option.isSome, if_true] at this
  omega

/-- **`Within C u sc m` is the weakest condition** under which no clause raises the payment by more
than `m` at any parent; so the least such `m`, if there is one, is the exact bound on the rise. -/
theorem within_iff : Within C u sc m ↔ ∀ f args res w t c rn sf,
    NoRise C (paymentAt u) sc f args res w rn
      (paymentAt u (.callRet f args res w t c rn sf) sc + m) := by
  refine ⟨noRise_within, fun h => ?_⟩
  have none : DispatchNames [] := nofun
  have low (res) := h "f" [] res 256 false false false false
  let r : Var × PrimTy := (.fresh "x" 0, .uint)
  refine ⟨fun keeps => ?_, fun reached g hg => ?_, fun top k => ?_, fun top => ?_⟩
  · have := (low .none).memoryChain (.name "t") "d" [] [] (.inr ⟨_, rfl⟩) none (Nat.le_refl _)
      (Nat.zero_le _) nofun
    simpa [paymentAt, memoryChain_cost sc _ _ none, nameCost, keeps, exprPotentials] using this
  · rcases Classical.em (sc.top = false) with top | top
    · have := (low (some r)).candidate top g [] hg none rfl
      simpa [paymentAt, candidateCall_cost, exprPotentials] using this
    · have := (low .none).memoryChain (.name "t") "d" [] [(g, 0)] (.inr ⟨_, rfl⟩) none
        (Nat.le_refl _) (List.length_pos_iff.mpr (reached.resolve_right top)) (by simpa using hg)
      simp only [paymentAt, memoryChain_cost sc _ _ none, nameCost, List.foldr, exprPotentials] at this
      omega
  · have := (h "f" [.name "h"] (some r) 256 false false false false).captured top _ [] k rfl
    simpa [paymentAt, candidateCall_cost, exprPotentials, exprPotential, free] using this
  · have := (low .none).receiver top (.named "address") "y" "a"
    simpa [paymentAt, stmtCost, peak, RawStmt.exprs, most, stmtCount, exprPotentials, exprPotential,
      free] using this

/-- **The names `seName k` are free** where `u` charges no name that `FreshNames` reads as generated. -/
theorem generated_free (h : ∀ g, FreshNames.parse g ≠ none → u g = 0) (k : Nat) :
    u (seName k) = 0 :=
  h _ fun none => by
    have := FreshNames.roundTrip "se" (.head _) k
    exact absurd (none.symm.trans this) nofun

/-- `noRise` with `Stays`: the payment drops or is equal at every named call. -/
theorem stays (h : Uncharged C u sc) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (t c rn sf : Bool) :
    CallClauses C sc f args res w rn fun i =>
      Stays (paymentAt u) i sc (paymentAt u (.callRet f args res w t c rn sf) sc) :=
  (noRise h f args res w t c rn sf).mono fun _ => stays_nat_iff.mpr

variable {α : Type} [WellFoundedRelation α] {d : Call → ElabScope → α} {a : α}

/-- **Under `Uncharged` the payment between two components keeps the bounds of a call**: `CallBoundsV2`
at `(d, q)` gives it at `((d, payment), q)`. No strict drop of the payment is used. -/
theorem nested_bounds {q : Call → ElabScope → Nat} (h : Uncharged C u sc) (t c sf : Bool)
    (b : CallBoundsV2 C (StatementLexLift.pair d q) sc f args res w rn (a, n)) :
    CallBoundsV2 C (StatementLexLift.pair (StatementLexLift.pair d (paymentAt u)) q) sc f args res w rn
      ((a, paymentAt u (.callRet f args res w t c rn sf) sc), n) :=
  bounds_iff_clauses.mpr <| (bounds_iff_clauses.mp b).map₂ (fun _ falls low =>
    StatementLexLift.rel_iff.mpr <| (StatementLexLift.rel_iff.mp falls).elim
      (fun drop => .first (StatementLexLift.rel_iff.mpr (.first drop))) fun ⟨same, last⟩ =>
        low.elim (fun drop => .first (StatementLexLift.rel_iff.mpr (.inr ⟨same, drop⟩)))
          fun eq => .inr ⟨congr (congrArg Prod.mk same) eq, last⟩)
    (stays h f args res w t c rn sf)

end NoRise

/-! ## With `#slice` charged as its copy -/
namespace Sliced

/-- `LoopPayment.hoistWeights.call`, but `#slice` costs what `#sliceCopy` does. -/
local notation "charges" => sliced hoistWeights.call

/-- **These charges**: three for each of the two names, and nothing for any other. -/
theorem charge (g : String) : charges g = if g = "#slice" ∨ g = "#sliceCopy" then 3 else 0 := by
  by_cases h : g = "#slice"
  · subst h; decide
  · simp [sliced, hoistWeights, h]

/-- **At names from `FreshNames.ofPrefixes` no name `seName k` is charged**: neither charged name
ends in a digit. -/
theorem generated {se sp ie mv : String} (valid : FreshNames.prefixesValid se sp ie mv = true)
    (k : Nat) : charges (@seName (.ofPrefixes se sp ie mv valid) k) = 0 :=
  @generated_free charges (.ofPrefixes se sp ie mv valid) (fun g read => by
    rw [charge, if_neg]
    rintro (rfl | rfl) <;> exact read rfl) k

variable {C : Contract} {sc : ElabScope} {f : String} {args : List RawExpr}
  {res : Option (Var × PrimTy)} {w : Nat} {t c rn sf : Bool}

/-- **The condition on names, at any `FreshNames`**: byte literals and `address` are free. -/
theorem uncharged_iff_names [FreshNames] : Uncharged C charges sc ↔
    (C.funs ≠ [] ∨ sc.top = false → sc.funs.any (·.1 == "#slice") = false ∧
      sc.funs.any (·.1 == "#sliceCopy") = false) ∧
    (sc.top = false → ∀ k, seName k ≠ "#slice" ∧ seName k ≠ "#sliceCopy") := by
  have zero (g : String) : charges g ≤ 0 ↔ g ≠ "#slice" ∧ g ≠ "#sliceCopy" := by
    rw [charge, ← not_or]; split <;> simp_all
  constructor
  · exact fun h => ⟨fun reached =>
      ⟨Bool.eq_false_iff.mpr fun clash => ((zero _).mp (h.declared reached _ clash)).1 rfl,
        Bool.eq_false_iff.mpr fun clash => ((zero _).mp (h.declared reached _ clash)).2 rfl⟩,
      fun top k => (zero _).mp (h.generated top k)⟩
  · refine fun h => ⟨fun _ => by decide, fun reached g hg => (zero g).mpr ⟨?_, ?_⟩,
      fun top k => (zero _).mpr (h.2 top k), fun _ => by decide⟩ <;> rintro rfl <;>
      simp [h.1 reached] at hg

/-- **At names from `FreshNames.ofPrefixes`** only the functions in scope are left, where they matter. -/
theorem uncharged_iff {se sp ie mv : String} (valid : FreshNames.prefixesValid se sp ie mv = true) :
    @Uncharged (.ofPrefixes se sp ie mv valid) C charges sc ↔
      (C.funs ≠ [] ∨ sc.top = false → sc.funs.any (·.1 == "#slice") = false ∧
        sc.funs.any (·.1 == "#sliceCopy") = false) :=
  letI : FreshNames := .ofPrefixes se sp ie mv valid
  uncharged_iff_names.trans <| and_iff_left fun _ k => by
    have := generated valid k
    rw [charge] at this
    exact not_or.mp fun eq => by rw [if_pos eq] at this; cases this

/-- **`noRise` at these charges and the default names**, under the condition of `uncharged_iff`. -/
theorem noRise_default (names : C.funs ≠ [] ∨ sc.top = false →
      sc.funs.any (·.1 == "#slice") = false ∧ sc.funs.any (·.1 == "#sliceCopy") = false)
    (f : String) (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat) (t c rn sf : Bool) :
    NoRise C (paymentAt charges) sc f args res w rn
      (paymentAt charges (.callRet f args res w t c rn sf) sc) :=
  noRise ((uncharged_iff (by decide)).mpr names) f args res w t c rn sf

/-- `nested_bounds` at these charges and the default names. -/
theorem nested_bounds_default {α : Type} [WellFoundedRelation α] {d : Call → ElabScope → α} {a : α}
    {q : Call → ElabScope → Nat} {n : Nat} (names : C.funs ≠ [] ∨ sc.top = false →
      sc.funs.any (·.1 == "#slice") = false ∧ sc.funs.any (·.1 == "#sliceCopy") = false) (t c sf : Bool)
    (b : CallBoundsV2 C (StatementLexLift.pair d q) sc f args res w rn (a, n)) :
    CallBoundsV2 C (StatementLexLift.pair (StatementLexLift.pair d (paymentAt charges)) q) sc f args
      res w rn ((a, paymentAt charges (.callRet f args res w t c rn sf) sc), n) :=
  nested_bounds ((uncharged_iff (by decide)).mpr names) t c sf b

/-- **The condition for `m = 3` holds at any names**, so the rise is at most three (`noRise_within`). -/
theorem within_three [FreshNames] : Within C charges sc 3 := by
  have low (g : String) : charges g ≤ 3 := by rw [charge]; split <;> decide
  exact ⟨fun _ => low _, fun _ g _ => low g, fun _ _ => low _, fun _ => low _⟩

/-- **Below the top a function `#slice` in scope can raise the payment by three**. At the landed charges
it does not if `#sliceCopy` is neither declared nor generated (`landed`). -/
theorem slice_fails [FreshNames] (top : sc.top = false)
    (clash : sc.funs.any (·.1 == "#slice") = true) (r : Var × PrimTy) :
    paymentAt charges (.stmt (candidateCall (some r) [] "#slice")) sc =
        paymentAt charges (.callRet f [] (some r) w t c rn sf) sc + 3 ∧
      ¬ NoRise C (paymentAt charges) sc f [] (some r) w rn
        (paymentAt charges (.callRet f [] (some r) w t c rn sf) sc) :=
  (candidate_raises "#slice" r).imp_right fun fails => fails top clash (by decide)

/-- **The laws of `FreshNames` do not give `generated`**: spell `se0` as `#slice`. By
`captured_raises` it then rises by three where a named value is called for a result below the top. -/
theorem fresh_slice : ∃ F : FreshNames, @seName F 0 = "#slice" ∧ charges (@seName F 0) = 3 := by
  let D : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"
  refine ⟨{
    name := fun b k => if b = "se" ∧ k = 0 then "#slice" else @FreshNames.name D b k
    parse := fun s => if s = "#slice" then some ("se", 0) else @FreshNames.parse D s
    roundTrip := fun b hb k => ?_ }, if_pos ⟨rfl, rfl⟩, by simp [charge, seName, toString]⟩
  by_cases h : b = "se" ∧ k = 0
  · simp [h]
  · have back := @FreshNames.roundTrip D b hb k
    have other : @FreshNames.name D b k ≠ "#slice" := fun eq => by rw [eq] at back; cases back
    rwa [if_neg h, if_neg other]

end Sliced

/-- **The instance at `hoistWeights.call` is a bound of `LoopPayment.payment`**, by `paymentAt_landed`;
of the names only `#sliceCopy` matters there, where the two hypotheses ask for it. -/
theorem landed [FreshNames]
    (declared : C.funs ≠ [] ∨ sc.top = false → sc.funs.any (·.1 == "#sliceCopy") = false)
    (generated : sc.top = false → ∀ k, seName k ≠ "#sliceCopy") (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (t c rn sf : Bool) :
    NoRise C payment sc f args res w rn (payment (.callRet f args res w t c rn sf) sc) := by
  have zero {g : String} (h : g ≠ "#sliceCopy") : hoistWeights.call g ≤ 0 := Nat.le_of_eq (if_neg h)
  rw [← paymentAt_landed]
  refine noRise ⟨fun _ => zero (by decide), fun reached g hg => zero ?_,
    fun top k => zero (generated top k), fun _ => zero (by decide)⟩ f args res w t c rn sf
  rintro rfl; rw [declared reached] at hg; cases hg

/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutsidePaymentCharges.within_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms within_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutsidePaymentCharges.Sliced.uncharged_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Sliced.uncharged_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutsidePaymentCharges.Sliced.nested_bounds_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Sliced.nested_bounds_default
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutsidePaymentCharges.landed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed

end Solidity.ElabKnotLaws.RankClosed.OutsidePaymentCharges
