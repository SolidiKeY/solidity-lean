import Solidity.Correctness.Elab.KnotStable.RankClosed.CallLexLift
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputCodings

/-!
# The Call arm's dispatches do not raise a count of calls

`count P` counts the calls whose name `P sc` selects, for an arbitrary `P` that may read the scope:
summed over the subexpressions of a hoist and over the arguments of a `callRet`, and the maximum over
the expressions of a statement and of the statements nested in it (`LoopCodings.calls` and
`peak`). Unlike `phase` of the tested candidate it sums where that takes a maximum, and it adds
nothing for the data of a custom error.

* `noRise`: under `Uncounted P sc`, no call that `CallBoundsV2` names has a larger count than its
  parent `callRet`. This is the condition `CallLexLift.NoRise` on a first component, at every parent
  and scope. There is one lemma per clause before it, each a plain inequality.
* `noRise_iff`: below the top, `Uncounted` is the weakest condition for that. Besides a function in
  scope, a generated name and `address`, it has the name of byte literals where failure data is
  kept, since the data of a `Panic` is one: `memoryChain_fails` is the counterexample without it.
* `coding_uncounted_iff`: the encoders and decoders, declared names excluded, meet all of
  `Uncounted` but its field `generated`, which is a premise on `FreshNames`. The default names meet
  it (`coding_default`); the prefix `erc` does not (`coding_clash`).
* `named_stays`: the count never drops at `named`. Where the generated name is not counted,
  `captured_drops`: it drops at `captured` if the function value has a counted call, and
  `captured_stays`: if not, it stays equal at one argument.
* So the count in front of `RankPotential.potential` does not repair the failures of the two clauses
  that are known there. Both witnesses are the one parent `f(f, x)`, whose function value is a name,
  so has no counted call; nothing is claimed at other arguments. `named_pair_fails`: the
  reserve of the pair fails for `f` outside the scope and not `#callValue`. `captured_pair_fails`:
  the clause `captured` of the pair is false for `f` of cost one and not `#callValue`, where the
  parent has no result and the scope is below the top and declares no function.
* `pairFalls_outside`: under `Uncounted P sc`, at a parent that is `Outside`, the pair of the count
  and that potential needs nothing beyond `named` and `captured`, which are hypotheses. Without
  `Uncounted` other clauses can fail for the pair: `noRise_iff` says which names must not be counted.
* `bounds_callValue`: under `Uncounted P sc`, at an `Outside` parent `#callValue(…)`, all eleven
  clauses hold for that pair, provided no fresh name spells `#callValue`.

A statement is counted by `RawStmt.exprs`, which does not list the call that a statement `f(a);`
makes. No potential is proposed here, and `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.CallCodings
open Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional
open RankPotential RankCompose CallArm
open CallLexLift (pair Falls NoRise)
open LoopCodings (calls callsList calls_tuples most most_le peak peaks)

/-! ## The count -/

/-- **The count of the calls that `P` selects**, for the three kinds of `Call`. -/
def count (P : ElabScope → String → Bool) : Call → ElabScope → Nat
  | .hoist e, sc => calls (P sc) e
  | .callRet _ args .., sc => callsList (P sc) args
  | .stmt s, sc => peak (calls (P sc)) s

variable {p : String → Bool} {n : Nat} {args as : List RawExpr}

private theorem calls_le {a : RawExpr} (h : a ∈ as) : calls p a ≤ callsList p as :=
  calls_tuples p as a h

private theorem most_le_callsList : most (calls p) as ≤ callsList p as := most_le.mpr fun _ => calls_le

private theorem operand_le {e : RawExpr} (h : Operand args e) : calls p e ≤ callsList p args := by
  rcases h with h | ⟨z, rfl⟩
  · exact calls_le h
  · exact Nat.zero_le _

private theorem names_zero (h : DispatchNames as) : callsList p as = 0 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨x, rfl⟩ := h a List.mem_cons_self
    simp only [callsList, calls, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- A byte literal counts its name only. -/
private theorem calls_bytes (bs : List Nat) :
    calls p (.bytesLit bs) = if p bytesLitName then 1 else 0 := by
  have : callsList p (bs.map .num) = 0 := by induction bs <;> simp_all [callsList, calls]
  simp only [RawExpr.bytesLit, calls, this, Nat.add_zero]

/-! ## What the names need -/

/-- **What the clauses need of `P` at `sc`**: the names of the calls that a dispatch writes itself
are not counted. The name of an external function is no call of an expression, so it needs nothing. -/
structure Uncounted [FreshNames] (P : ElabScope → String → Bool) (sc : ElabScope) : Prop where
  /-- A function in scope: the candidates of the memory and internal dispatches. -/
  declared : ∀ g, sc.funs.any (·.1 == g) = true → P sc g = false
  /-- A generated name: the call through a captured function value. -/
  generated : ∀ k, P sc (seName k) = false
  /-- The conversion that cleans a receiver. -/
  address : P sc "address" = false
  /-- A byte literal: the data of a `Panic`, where `sc` keeps it (`memoryFail`). -/
  literal : (sc.selfFrame || sc.retainFailureData) = true → P sc bytesLitName = false

/-! ## The clauses -/

variable {C : Contract} {P : ElabScope → String → Bool} {sc : ElabScope} {f : String}
  {res : Option (Var × PrimTy)} {w : Nat} {t c rn sf : Bool}

/-- A captured operand, in each of its three forms. -/
theorem capture {s : RawStmt} (h : Capture (Operand args) s) :
    count P (.stmt s) sc ≤ count P (.callRet f args res w t c rn sf) sc := by
  obtain ⟨e, T, y, he, rfl | rfl | rfl⟩ := h
  all_goals exact Nat.max_le.mpr ⟨operand_le he, Nat.zero_le _⟩

/-- The destination of a memory dispatch. -/
theorem destination (T : RawTy) (y : String) : count P (.stmt (.declMemory T y none)) sc ≤
    count P (.callRet f args res w t c rn sf) sc := Nat.zero_le _

/-- One test of a chain, on an operand. -/
private theorem test_le {tag : RawExpr} {m : Nat} {s rest : RawStmt} (ht : calls p tag ≤ n)
    (hs : peak (calls p) s ≤ n) (hr : peak (calls p) rest ≤ n) :
    peak (calls p) (.ite (.binop .eqB tag (.num m)) [s] [rest]) ≤ n := by
  simp only [peak, peaks, calls]
  omega

/-- The test chain of a memory dispatch, by induction on its tests. -/
theorem memoryChain (declared : ∀ g, sc.funs.any (·.1 == g) = true → P sc g = false)
    (literal : (sc.selfFrame || sc.retainFailureData) = true → P sc bytesLitName = false)
    {tag : RawExpr} (dst : String) {cands : List (String × Nat)} (ht : Operand args tag)
    (hn : DispatchNames as) (hc : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) :
    count P (.stmt (CallArm.memoryChain tag dst as (memoryFail sc) cands)) sc ≤
      count P (.callRet f args res w t c rn sf) sc := by
  induction cands with
  | nil =>
    change peak (calls _) (memoryFail sc) ≤ _
    unfold memoryFail
    split
    · rename_i keep
      have := calls_bytes (p := P sc) ((encodePanic 0x51).map UInt8.toNat)
      rw [literal keep] at this
      exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_of_eq this) (Nat.zero_le _), Nat.zero_le _⟩
    · exact Nat.zero_le _
  | cons c cands ih =>
    refine test_le (operand_le ht) ?_ (ih fun d hd => hc d (List.mem_cons_of_mem _ hd))
    simp [peak, RawStmt.exprs, most, calls, names_zero hn, declared c.1 (hc c List.mem_cons_self)]

/-- `named`: the count stays the same, for every `P`. -/
theorem named_stays (g : String) (as : List RawExpr) {t' c' rn' sf' : Bool} :
    count P (.callRet g as res w t' c' rn' sf') sc =
      count P (.callRet f (.name g :: as) res w t c rn sf) sc := (Nat.zero_add _).symm

/-- A parenthesised function name. -/
theorem named (g : String) (as : List RawExpr) :
    count P (.callRet g as res w false false rn false) sc ≤
      count P (.callRet f (.name g :: as) res w t c rn sf) sc := Nat.le_of_eq (named_stays g as)

/-- A call of an uncounted name counts at most its arguments. -/
private theorem candidateCall_le [FreshNames] {y : String} (hy : p y = false) :
    peak (calls p) (candidateCall res as y) ≤ callsList p as := by
  have := most_le_callsList (p := p) (as := as)
  rcases res with _ | ⟨x, q⟩ <;> simp [candidateCall, peak, RawStmt.exprs, most, calls, hy, this]

/-- The call through a captured function value. -/
theorem captured [FreshNames] (generated : ∀ k, P sc (seName k) = false) (h : RawExpr)
    (as : List RawExpr) (k : Nat) : count P (.stmt (candidateCall res as (seName k))) sc ≤
      count P (.callRet f (h :: as) res w t c rn sf) sc :=
  Nat.le_trans (candidateCall_le (generated k)) (Nat.le_add_left _ _)

private theorem extCall_le {r : RawExpr} {g : String} {s : RawStmt} (h : GeneratedExtCall r g as s)
    (hr : calls p r ≤ n) (ha : ∀ a ∈ as, calls p a ≤ n) : peak (calls p) s ≤ n := by
  have := most_le.mpr ha
  cases h <;> simp [peak, peaks, RawStmt.exprs, most, calls, Nat.max_le, hr, this]

/-- The external call `r.g(…)`, whatever `g` is. -/
theorem member {r r' : RawExpr} {g : String} {s : RawStmt} (hr : r' = r ∨ r' = .env .selfAddress)
    (h : GeneratedExtCall r' g as s) : count P (.stmt s) sc ≤
      count P (.callRet f (.field r g :: as) res w t c rn sf) sc := by
  refine extCall_le h ?_ fun a ha => Nat.le_trans (calls_le ha) (Nat.le_add_left _ _)
  rcases hr with rfl | rfl
  · exact Nat.le_add_right _ _
  · exact Nat.zero_le _

/-- An internal candidate, called on generated names. -/
theorem candidate [FreshNames] (declared : ∀ g, sc.funs.any (·.1 == g) = true → P sc g = false)
    {g : String} (hg : sc.funs.any (·.1 == g) = true) (hn : DispatchNames as) :
    count P (.stmt (candidateCall res as g)) sc ≤ count P (.callRet f args res w t c rn sf) sc :=
  Nat.le_trans (candidateCall_le (declared g hg)) (names_zero (p := P sc) hn ▸ Nat.zero_le _)

/-- The address part of an external function value. -/
theorem address (T : RawTy) (y : String) :
    count P (.stmt (.decl T y (some (.binop .div (.name f) (.num selShift))))) sc ≤
      count P (.callRet f args res w t c rn sf) sc := Nat.zero_le _

/-- The selector part of an external function value. -/
theorem selector (T : RawTy) (y a : String) : count P (.stmt (.decl T y
      (some (.binop .sub (.name f) (.binop .mul (.name a) (.num selShift)))))) sc ≤
    count P (.callRet f args res w t c rn sf) sc := Nat.zero_le _

/-- The cleaned receiver address. -/
theorem receiver (address : P sc "address" = false) (T : RawTy) (y a : String) :
    count P (.stmt (.decl T y (some (.call "address" [.name a])))) sc ≤
      count P (.callRet f args res w t c rn sf) sc := by
  simp [count, peak, RawStmt.exprs, most, calls, callsList, address]

/-- The selector chain of an external dispatch, by induction on its tests. -/
theorem selectorChain {r sl : String} {m : Nat} {s : RawStmt} (ha : ∀ a ∈ as, Operand args a)
    (h : SelectorChain r sl as m s) :
    count P (.stmt s) sc ≤ count P (.callRet f args res w t c rn sf) sc := by
  have low : ∀ a ∈ as, calls (P sc) a ≤ callsList (P sc) args := fun a h => operand_le (ha a h)
  induction h with
  | other hs =>
    exact extCall_le hs (Nat.zero_le _) (List.forall_mem_cons.mpr ⟨Nat.zero_le _, low⟩)
  | test g sel _ hs ih => exact test_le (Nat.zero_le _) (extCall_le hs (Nat.zero_le _) low) ih

variable [FreshNames]

/-- **Under `Uncounted P sc` no dispatch raises the count**, at any parent: the condition that
`CallLexLift` puts on the first component of a pair. -/
theorem noRise (C : Contract) (u : Uncounted P sc) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (t c rn sf : Bool) :
    NoRise C (count P) sc f args res w rn (count P (.callRet f args res w t c rn sf) sc) where
  capture e he T y := ⟨capture ⟨e, T, y, he, .inl rfl⟩, capture ⟨e, T, y, he, .inr (.inl rfl)⟩,
    capture ⟨e, T, y, he, .inr (.inr rfl)⟩⟩
  destination := destination
  memoryChain _ dst _ _ ht hn _ _ hc := memoryChain u.declared u.literal dst ht hn hc
  named g as h := h ▸ named g as
  captured _ e as k h := h ▸ captured u.generated e as k
  member _ _ _ _ _ _ h hr hs := h ▸ member hr hs
  candidate _ _ _ hg hn _ := candidate u.declared hg hn
  address _ := address
  selector _ := selector
  receiver _ := receiver u.address
  selectorChain _ _ _ _ _ _ ha _ _ hs := selectorChain ha hs

omit [FreshNames] in
/-- **The smallest counterexample without `literal`**: a chain without tests counts one where it
fails with the data of a `Panic`; its parent, without arguments, counts none. -/
theorem memoryChain_fails (keep : (sc.selfFrame || sc.retainFailureData) = true)
    (counted : P sc bytesLitName = true) (tag : RawExpr) (dst : String) :
    count P (.callRet f [] res w t c rn sf) sc <
      count P (.stmt (CallArm.memoryChain tag dst [] (memoryFail sc) [])) sc := by
  have := calls_bytes (p := P sc) ((encodePanic 0x51).map UInt8.toNat)
  rw [counted] at this
  rw [memoryFail, if_pos keep]
  exact Nat.lt_of_lt_of_le (this ▸ Nat.zero_lt_one) (Nat.le_max_left _ _)

/-- **Below the top `Uncounted` is the weakest condition** under which no clause raises the count at
any parent. At the top `CallBoundsV2` asks less. -/
theorem noRise_iff (C : Contract) (top : sc.top = false) : Uncounted P sc ↔
    ∀ f args res w t c rn sf, NoRise C (count P) sc f args res w rn
      (count P (.callRet f args res w t c rn sf) sc) := by
  refine ⟨fun u => noRise C u, fun h => ?_⟩
  have b (args) := h "f" args (some (.fresh "x" 0, .uint)) 256 false false false false
  exact {
    declared := fun g hg => by
      simpa [count, candidateCall, peak, RawStmt.exprs, most, calls, callsList] using
        (b []).candidate top g [] hg nofun rfl
    generated := fun k => by
      simpa [count, candidateCall, peak, RawStmt.exprs, most, calls, callsList] using
        (b [.name "h"]).captured top _ _ k rfl
    address := by
      simpa [count, peak, RawStmt.exprs, most, calls, callsList] using
        (b []).receiver top (.named "address") "y" "a"
    literal := fun keep => Bool.eq_false_iff.mpr fun counted =>
      Nat.not_lt.mpr ((b []).memoryChain (.name "t") "d" [] [] (.inr ⟨_, rfl⟩) nofun
        (Nat.le_refl _) (Nat.zero_le _) nofun) (memoryChain_fails keep counted _ _) }

/-! ## The encoders and decoders -/

/-- The built-ins that write coding statements, and the two that are rewritten to one that does: the
names `codes` of the tested candidate in `Examples/ElabTotal/MeasuredKnotRepair.lean`. -/
def coders : List String := "ecrecover" :: "erc7201" :: OutputCodings.coders

/-- The encoders and decoders whose name `sc` does not declare. -/
def coding (sc : ElabScope) (f : String) : Bool := coders.contains f && sc.funs.all (·.1 != f)

omit [FreshNames] in
/-- Excluding declared names gives `declared` for any list of names. -/
private theorem coding_declared {g : String} (h : sc.funs.any (·.1 == g) = true) :
    coding sc g = false := by
  have : sc.funs.all (·.1 != g) = false := by simpa using h
  rw [coding, this, Bool.and_false]

/-- **`coding` meets `declared`, `address` and `literal` in every scope**; `generated` is what it needs
of the fresh names: none spells an encoder or decoder that the scope does not declare. -/
theorem coding_uncounted_iff : Uncounted coding sc ↔ ∀ k, coding sc (seName k) = false :=
  ⟨(·.generated), fun h =>
    { declared := fun _ => coding_declared
      generated := h
      address := by rw [coding, show coders.contains "address" = false by decide, Bool.false_and]
      literal := fun _ => by rw [coding, show coders.contains bytesLitName = false by decide,
        Bool.false_and] }⟩

omit [FreshNames] in
/-- The default names meet it, in every scope. -/
theorem coding_default : @Uncounted (.ofPrefixes "se" "sp" "ie" "mv") coding sc := by
  refine (@coding_uncounted_iff sc (.ofPrefixes "se" "sp" "ie" "mv")).mpr fun k => ?_
  have free : @seName (.ofPrefixes "se" "sp" "ie" "mv") k ∉ coders := fun h => by
    have table : ∀ f ∈ coders, f.data.take 2 ≠ ['s', 'e'] := by decide
    exact table _ h rfl
  rw [coding, Bool.eq_false_iff.mpr fun h => free (List.contains_iff_mem.mp h), Bool.false_and]

omit [FreshNames] in
/-- So the premise cannot be dropped: a file that spells the first kind of fresh names `erc…` gets
`erc7201` as its name 7201. -/
theorem coding_clash : ¬ @Uncounted (.ofPrefixes "erc" "sp" "ie" "mv") coding { funs := [] } := by
  intro u
  have spelled : @seName (.ofPrefixes "erc" "sp" "ie" "mv") 7201 = "erc7201" := by decide
  have := @u.generated 7201
  rw [spelled] at this
  exact absurd this (by decide)

/-! ## The clauses that fail at the landed potential -/

/-- `captured` drops the count where the function value has a counted call and the generated name
is not counted. -/
theorem captured_drops {h : RawExpr} {k : Nat} (generated : P sc (seName k) = false)
    (counted : 0 < calls (P sc) h) :
    count P (.stmt (candidateCall res as (seName k))) sc <
      count P (.callRet f (h :: as) res w t c rn sf) sc :=
  Nat.lt_of_le_of_lt (candidateCall_le generated) (Nat.lt_add_of_pos_left counted)

/-- Where the function value has no counted call, and the generated name is not counted, the count
stays equal with one argument. -/
theorem captured_stays {h e : RawExpr} {k : Nat} (generated : P sc (seName k) = false)
    (silent : calls (P sc) h = 0) :
    count P (.stmt (candidateCall res [e] (seName k))) sc =
      count P (.callRet f [h, e] res w t c rn sf) sc := by
  rcases res with _ | ⟨x, q⟩ <;>
    simp [count, candidateCall, peak, RawStmt.exprs, most, calls, callsList, generated, silent]

/-- **The count does not pay for `named` at the parent `f(f, x)`**: in front of
`RankPotential.potential` the reserve of that parent still fails, whatever is counted, for `f` outside
the scope and not `#callValue`. -/
theorem named_pair_fails {f : String} (h : Outside sc f c) (hf : f ≠ callValueName) (x : String) :
    ¬ CallBoundsV2 C (pair (count P) (potential C)) sc f [.name f, .name x] res w rn
      (pair (count P) (potential C) (.callRet f [.name f, .name x] res w t c rn sf) sc) := fun b =>
  Nat.ne_of_lt (CallLexLift.named_needs_drop h hf x b) (named_stays f _)

/-- **Nor for `captured` at the parent `f(f, x)` without a result**, below the top of a scope without
functions, for `f` of cost one and not `#callValue`: the clause, as `CallBoundsV2` asks it of that
parent, is false. At a function value with a counted call the count can drop (`captured_drops`). -/
theorem captured_pair_fails (C : Contract) (P : ElabScope → String → Bool) {f : String}
    (hf : f ≠ callValueName) (low : ElabCallHeight.cost f = 1) (x : String) :
    let sc : ElabScope := { funs := [], top := false }
    ¬ (sc.top = false → ∀ h as k, [.name f, .name x] = h :: as →
      WellFoundedRelation.rel (pair (count P) (potential C) (.stmt (candidateCall none as (seName k))) sc)
        (pair (count P) (potential C) (.callRet f [.name f, .name x] none w t c rn sf) sc)) := by
  intro sc clause
  obtain ⟨k, high⟩ := captured_fails C hf low x
  rw [← stmtCost_scope { funs := [] } sc rfl] at high
  exact (CallLexLift.falls_iff.mp (clause rfl _ _ k rfl)).elim (Nat.lt_irrefl _) fun h => high h.2

/-! ## The clauses that hold at the landed potential -/

/-- **Under `Uncounted P sc`, at a parent that is `Outside`, `named` and `captured` are all that the pair
still needs**: the other nine clauses hold there. The two are hypotheses, since they fail at some
parents. -/
theorem pairFalls_outside (C : Contract) (u : Uncounted P sc) {f : String} (h : Outside sc f c) {m n}
    (hm : m = count P (.callRet f args res w t c rn sf) sc)
    (hn : n = potential C (.callRet f args res w t c rn sf) sc)
    (named : ∀ g as, args = .name g :: as →
      Falls (count P) (potential C) sc m n (.callRet g as res w false false rn false))
    (captured : sc.top = false → ∀ e as k, args = e :: as →
      Falls (count P) (potential C) sc m n (.stmt (candidateCall res as (seName k)))) :
    CallLexLift.PairFalls C (count P) (potential C) sc f args res w rn m n := by
  subst hm hn
  have keep := noRise C u f args res w t c rn sf
  have room := room_outside (C := C) h args
  have low {i : Call} (a : count P i sc ≤ count P (.callRet f args res w t c rn sf) sc)
      (b : potential C i sc < potential C (.callRet f args res w t c rn sf) sc) :
      Falls (count P) (potential C) sc (count P (.callRet f args res w t c rn sf) sc)
        (potential C (.callRet f args res w t c rn sf) sc) i := .inr ⟨a, b⟩
  exact {
    capture := fun e he T y =>
      have k := keep.capture e he T y
      ⟨low k.1 (RankClosed.capture room ⟨e, T, y, he, .inl rfl⟩),
        low k.2.1 (RankClosed.capture room ⟨e, T, y, he, .inr (.inl rfl)⟩),
        low k.2.2 (RankClosed.capture room ⟨e, T, y, he, .inr (.inr rfl)⟩)⟩
    destination := fun T y => low (keep.destination T y) (RankClosed.destination room T y)
    memoryChain := fun tag dst as cands ht hn ha hl hc =>
      low (keep.memoryChain tag dst as cands ht hn ha hl hc)
        (RankClosed.memoryChain room dst ht hn hl hc (by unfold memoryFail; split <;> simp))
    named := named
    captured := captured
    member := fun top r r' g as s he hr hs =>
      low (keep.member top r r' g as s he hr hs) (RankClosed.member room he hr hs)
    candidate := fun top g as hg hn hl =>
      low (keep.candidate top g as hg hn hl) (RankClosed.candidate room res hg hn)
    address := fun top T y => low (keep.address top T y) (RankClosed.address room f T y)
    selector := fun top T y a => low (keep.selector top T y a) (RankClosed.selector room f a T y)
    receiver := fun top T y a => low (keep.receiver top T y a) (RankClosed.receiver room a T y)
    selectorChain := fun top r sl as m s ha hl hm hs =>
      low (keep.selectorChain top r sl as m s ha hl hm hs) (RankClosed.selectorChain room ha hm hs) }

/-- **Under `Uncounted P sc`, at a parent `#callValue(…)` that is `Outside`, all eleven clauses hold for
the pair**, for fresh names that never spell `#callValue`. -/
theorem bounds_callValue (C : Contract) (u : Uncounted P sc)
    (fresh : ∀ k, seName k ≠ callValueName) (h : Outside sc callValueName c) :
    CallBoundsV2 C (pair (count P) (potential C)) sc callValueName args res w rn
      (pair (count P) (potential C) (.callRet callValueName args res w t c rn sf) sc) :=
  CallLexLift.pair_bounds_of_callBounds (noRise C u _ args res w t c rn sf)
    (callBounds_callValue fresh res w t c rn sf h)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallCodings.noRise_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms noRise_iff

/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallCodings.coding_uncounted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms coding_uncounted_iff

/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallCodings.captured_stays' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms captured_stays

/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallCodings.named_pair_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms named_pair_fails

/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallCodings.captured_pair_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms captured_pair_fails

/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallCodings.captured_drops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms captured_drops

/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallCodings.memoryChain_fails' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms memoryChain_fails

/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallCodings.coding_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms coding_default

/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallCodings.coding_clash' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms coding_clash

/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallCodings.pairFalls_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pairFalls_outside

/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallCodings.bounds_callValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bounds_callValue

end Solidity.ElabKnotLaws.RankClosed.CallCodings
