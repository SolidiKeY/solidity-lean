import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailLexLift

/-!
# Dispatches through names that the passes write: a repair of the rank's charges

A value of function type can have any name, also one that the passes write, such as `bytes`, or `#sliceV`. Calls
of `Written` names are free, so a scheme that charges by name cannot keep both the step from the hoist of such a
call to its `.callRet` (`DispatchReserve.hoist_callRet_iff`) and the dispatch to a charged candidate
(`dispatch_iff`). Here the candidate is not charged. One case of the leading count is left.
**`Solidity.Goals.elabKernelTotal` is not proved here** and stays open.

## What is reached
`elabCallRetWith` looks an undeclared `f` up as a local, else as a state variable, by `fnTyOf?`. It writes the
functions in scope of an internal type, on fresh names; no name is excluded, so one can be `#sliceCopy` or
`#callValue`. For an external type it writes selectors. These places ask for the `.callRet` of `f`, as the runs
at the end show by example, for a scalar result and a value local `y`:

| `f`, undeclared and of function type | hoist of `f(…)` | `f(…);` | `y = f(…);` | `#callValue(f, …)` |
|---|---|---|---|---|
| `bool8`, `#abiBytes8` | yes | yes | yes | yes |
| `#sliceV`, `#slice` | yes | by the hoist | by the hoist | yes |
| `uint8`, `address` | no | yes | by the hoist: no | yes |
| `#array` | no | yes | yes | yes |
| `keccak256`, `abi.encode` | no | by the hoist: no | by the hoist: no | yes |

`tail_enters` is the general fact behind each `no`: the call tail asks for a `.callRet` only where the call is
`Dispatched`. Some place reaches each row, so the bounds below are proved for every `f`.

## The repair
`comp g k` reads a component off a measure `g` of expressions, less `k`. If `g` is `Calm`, no step rises from a
statement to the hoist of a call that is one of its expressions or that it makes (`statement_hoists`), on to
its `.callRet` on arguments that cost no more (`hoist_enters`), or at a clause of `LeadingBounds`
(`dispatch_stays`); nor at one of `CallValueBounds` if `#callValue` covers the captured call (`callValue_stays`).
`due D u` is `Calm` at the floor 1 if each function in scope is in `D` or free (`due_calm`): it charges `u f` for a
call of a name that is not `Written`, but spares one in `D` whose arguments are due nothing, as those of a
candidate are. Three components are proposed: `leading`; `calls`; and the landed payment with free calls, for
`**` and loops (`loops_pay`). Not treated: their assembly into a rank, the redirect of `#callValue(g, …)` at a
declared `g`, tuple dispatch, and the steps at which a component has to drop.

## What is left
Where `#callValue` is declared, `final_callValue` needs for the count that no fresh name spells a counted coder.
None does by default (`default_quiet`), but `FreshNames` allows `abi.encode`. The arms are the candidate in
`fnDispatchWith` and the capture in `callValueWith`. By `captured_conflict` no component then keeps both and the
two steps from a hoist to its `.callRet`, for calls with a result below the top level, if it reads hoists off a
measure with the landed conditions that charges the coder on free arguments, and values an assignment at least
as its right side. Other repairs, such as a component in front, are not excluded.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryResidual
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional CallArm
open ElabAgree.HoistCallTailDecreases (Dispatched Requests)
open LoopCodings (most peak most_le peaks_le peak_le)
open OutsideOrdinary (LeadingBounds)
open RankPotential.LexLift (CallValueNoRise)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)
open TryPushCodings (Written Conditions le_most)
open DispatchReserve (roots value scheme charge Pays)

variable {g : RawExpr → Nat} {k n : Nat} {sc : ElabScope} {f : String}
  {args as : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat} {t c₀ rn sf : Bool}

/-- The function `f` is in scope. -/
abbrev Declared (sc : ElabScope) (f : String) : Prop := sc.funs.any (·.1 == f) = true

/-! ## A component read off a measure of expressions -/
/-- The most that `g` gives an expression of `s`, or a call that a call statement in `s` makes.
A callee that is not a name counts as `#callValue`, unlike in `TailCodings.statement`. -/
def weigh (g : RawExpr → Nat) (s : RawStmt) : Nat := max (peak g s) (most g (s.flatMapDeep roots))
/-- What a `.callRet` is measured at: only `#callValue` pays for its head. -/
def entry (g : RawExpr → Nat) (f : String) (as : List RawExpr) : Nat :=
  if f = callValueName then g (.call f as) else most g as
/-- **The component of a measure `g`**, which may read the scope, less a floor `k`. -/
def comp (g : ElabScope → RawExpr → Nat) (k : Nat) : Call → ElabScope → Nat
  | .hoist e, sc => g sc e - k
  | .callRet f as .., sc => entry (g sc) f as - k
  | .stmt s, sc => weigh (g sc) s - k
/-- **What the steps below need of `g`**: the landed conditions, and that a function in scope costs at
most `k` on names. -/
structure Calm (g : RawExpr → Nat) (k : Nat) (sc : ElabScope) : Prop extends Conditions g where
  scope : ∀ f as, Declared sc f → DispatchNames as → g (.call f as) ≤ k
theorem weigh_le {s : RawStmt} : weigh g s ≤ n ↔ (∀ e ∈ s.exprs, g e ≤ n) ∧
    (∀ e ∈ roots s, g e ≤ n) ∧ ∀ b ∈ s.blocks, ∀ t ∈ b, weigh g t ≤ n := by
  rw [weigh, Nat.max_le, peak_le, RawStmt.flatMapDeep_eq]
  simp only [weigh, Nat.max_le, peaks_le, most_le, List.mem_append, List.mem_flatMap]
  constructor
  · rintro ⟨⟨own, blocks⟩, deep⟩
    exact ⟨own, fun e he => deep e (.inl he),
      fun b hb t ht => ⟨blocks b hb t ht, fun e he => deep e (.inr ⟨b, hb, t, ht, he⟩)⟩⟩
  · rintro ⟨own, root, all⟩
    exact ⟨⟨own, fun b hb t ht => (all b hb t ht).1⟩, fun e he => he.elim (root e)
      fun ⟨b, hb, t, ht, he⟩ => (all b hb t ht).2 e he⟩

namespace Calm
variable (L : Calm g k sc)
include L
theorem name (z : String) : g (.name z) ≤ n := L.node_le rfl nofun
theorem num (z : Nat) : g (.num z) ≤ n := L.node_le rfl nofun
theorem operand {e : RawExpr} (h : Operand args e) : g e ≤ entry g f args := by
  rcases h with h | ⟨z, rfl⟩
  · unfold entry; split
    · exact L.mem (e := .call f args) h
    · exact le_most h
  · exact L.name z
/-- A `.callRet` costs no more than the call, on arguments that cost no more. -/
theorem entry_le {as' : List RawExpr} (le : most g as' ≤ most g as) :
    entry g f as' ≤ g (.call f as) := by
  unfold entry; split
  · exact L.call _ _ _ le
  · exact Nat.le_trans le (L.part (.call f as))
theorem external {r : RawExpr} {h : String} {s : RawStmt} (gen : GeneratedExtCall r h as s)
    (hr : g r ≤ n) (ha : ∀ a ∈ as, g a ≤ n) : weigh g s ≤ n := by
  have own : ∀ e ∈ r :: as, g e ≤ n := List.forall_mem_cons.mpr ⟨hr, ha⟩
  have stop : weigh g .revert ≤ n := weigh_le.mpr ⟨nofun, nofun, nofun⟩
  cases gen <;> refine weigh_le.mpr ⟨own, nofun, ?_⟩ <;>
    simp only [RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, stop]
  exact weigh_le.mpr ⟨by simp [RawStmt.exprs, L.name], nofun, nofun⟩
theorem selectorChain {r sl : String} {j : Nat} {s : RawStmt} (h : SelectorChain r sl as j s)
    (ha : ∀ a ∈ as, g a ≤ n) : weigh g s ≤ n := by
  induction h with
  | other e => exact L.external e (L.name _) (List.forall_mem_cons.mpr ⟨L.name _, ha⟩)
  | test h sel _ e ih =>
    have low := L.external e (L.name _) ha
    refine weigh_le.mpr ⟨fun e he => ?_, nofun, by simpa [RawStmt.blocks] using ⟨low, ih⟩⟩
    cases List.mem_singleton.mp he
    exact L.node_le rfl (by simp only [RawExpr.parts, List.forall_mem_cons]; exact ⟨L.name _, L.num _, nofun⟩)
/-- A call in a statement that a dispatch writes, with a result or without. -/
theorem candidate [FreshNames] (low : g (.call f as) ≤ n) : weigh g (candidateCall res as f) ≤ n := by
  have all := fun a (ha : a ∈ as) => Nat.le_trans (L.mem (e := .call f as) ha) low
  rcases res with _ | ⟨x, p⟩ <;> refine weigh_le.mpr ⟨?_, ?_, nofun⟩ <;>
    simp_all [candidateCall, RawStmt.exprs, roots, L.name]
theorem memoryChain {tag : RawExpr} {dst : String} {fail : RawStmt} {cands : List (String × Nat)}
    (htag : g tag ≤ n) (names : DispatchNames as) (floor : k ≤ n)
    (scope : ∀ c ∈ cands, Declared sc c.1) (hf : fail = .revert ∨ fail = panicRevert) :
    weigh g (CallArm.memoryChain tag dst as fail cands) ≤ n := by
  induction cands with
  | nil =>
    rcases hf with rfl | rfl
    · exact weigh_le.mpr ⟨nofun, nofun, nofun⟩
    · refine weigh_le.mpr ⟨fun e he => ?_, nofun, nofun⟩
      cases List.mem_singleton.mp he
      refine L.written_le (.fixed (by decide)) fun a ha => ?_
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha; exact L.num v
  | cons c cs ih =>
    have low := ih fun c hc => scope c (.tail _ hc)
    have call := Nat.le_trans (L.scope c.1 as (scope c (.head _)) names) floor
    have one : weigh g (.assign (.name dst) (.call c.1 as)) ≤ n :=
      weigh_le.mpr ⟨by simp [RawStmt.exprs, L.name, call], nofun, nofun⟩
    have test : g (.binop .eqB tag (.num c.2)) ≤ n :=
      L.node_le rfl (by simp only [RawExpr.parts, List.forall_mem_cons]; exact ⟨htag, L.num _, nofun⟩)
    exact weigh_le.mpr ⟨by simpa [CallArm.memoryChain, RawStmt.exprs] using test, nofun,
      by simpa [CallArm.memoryChain, RawStmt.blocks, one] using low⟩
omit L in
theorem capture {s : RawStmt} (h : Capture (Operand args) s) (all : ∀ {e}, Operand args e → g e ≤ n) :
    weigh g s ≤ n := by
  obtain ⟨e, T, y, he, rfl | rfl | rfl⟩ := h <;>
    exact weigh_le.mpr ⟨by simpa [RawStmt.exprs] using all he, nofun, nofun⟩

end Calm

/-! ## Which names enter -/
/-- **The call tail asks for a `.callRet` of the callee only, and only where the call is `Dispatched`**: where
no arm of `hoistWith` before the call arm takes it, as a dedicated name, a literal, an earlier built-in, a
conversion or a struct. The first two, the integer casts and the enums go first in every scope; the others,
`address` among them, only where no function has the name. -/
theorem tail_enters {C : Contract} {R : RawExpr → RawExpr → Prop} {e : String}
    (h : TailLexLift.TailRequest C R sc f args (.callRet e as res w t c₀ rn sf)) :
    e = f ∧ Dispatched C sc f args := by
  have none {a : RawExpr} : ¬ Requests C R a (.callRet e as res w t c₀ rn sf) := fun r => by
    generalize eq : Call.callRet e as res w t c₀ rn sf = i at r
    induction r <;> simp_all
  cases h with
  | conversion _ _ r | argument _ _ _ r | base _ r => exact (none r).elim
  | declaredResult d => exact ⟨rfl, d⟩
  | valueResult _ _ v => exact ⟨rfl, v.dispatched⟩

section Sites
variable {G : ElabScope → RawExpr → Nat}

/-- **The hoist of a call does not rise to its `.callRet`** on arguments that cost no more, at any `f`. -/
theorem hoist_enters (L : Calm (G sc) k sc) {as' : List RawExpr}
    (le : most (G sc) as' ≤ most (G sc) as) :
    comp G k (.callRet f as' res w t c₀ rn sf) sc ≤ comp G k (.hoist (.call f as)) sc :=
  Nat.sub_le_sub_right (L.entry_le le) k
/-- **Nor does a statement to the hoist of a call that is one of its expressions**, or to the
call that a call statement makes. With `hoist_enters` this covers the step to the `.callRet`. -/
theorem statement_hoists {s : RawStmt} (h : .call f as ∈ s.exprs ∨ .call f as ∈ roots s) :
    comp G k (.hoist (.call f as)) sc ≤ comp G k (.stmt s) sc :=
  have low := weigh_le.mp (Nat.le_refl (weigh (G sc) s))
  Nat.sub_le_sub_right (h.elim (low.1 _) (low.2.1 _)) k

variable [FreshNames] {C : Contract} {h : RawExpr} {rest : List RawExpr}

/-- **No clause of `LeadingBounds` rises, through any name `f`**: `f` may be undeclared, written by the
passes, or a coding built-in, and `args` and the result are arbitrary. -/
theorem dispatch_stays (L : Calm (G sc) k sc) : LeadingBounds C (comp G k) sc f args res
    (comp G k (.callRet f args res w t false rn sf) sc) := by
  have up {e} (h : Operand args e) : G sc e ≤ max k (entry (G sc) f args) :=
    Nat.le_trans (L.operand h) (Nat.le_max_right _ _)
  have lower {s} (h : weigh (G sc) s ≤ max k (entry (G sc) f args)) :
      comp G k (.stmt s) sc ≤ comp G k (.callRet f args res w t false rn sf) sc := by
    simp only [comp]; omega
  have one {T y} {e : RawExpr} (h : ∀ {n}, G sc e ≤ n) :
      comp G k (.stmt (.decl T y (some e))) sc ≤ comp G k (.callRet f args res w t false rn sf) sc :=
    lower (weigh_le.mpr ⟨fun _ he => List.mem_singleton.mp he ▸ h, nofun, nofun⟩)
  have op (o a b) (ha : ∀ {n}, G sc a ≤ n) (hb : ∀ {n}, G sc b ≤ n) {n} : G sc (.binop o a b) ≤ n :=
    L.node_le rfl (by simp [RawExpr.parts, ha, hb])
  exact {
    capture := fun s hs => lower (Calm.capture hs up)
    destination := fun T y => lower (weigh_le.mpr ⟨nofun, nofun, nofun⟩)
    memoryChain := fun tag dst as cands ht hn _ hc =>
      lower (L.memoryChain (up ht) hn (Nat.le_max_left _ _) hc.2 (by unfold memoryFail; split <;> simp))
    candidate := fun _ g as hg hn _ =>
      lower (L.candidate (Nat.le_trans (L.scope g as hg hn) (Nat.le_max_left _ _)))
    selectorChain := fun _ r sl as n s ha _ _ chain => lower (L.selectorChain chain fun a h => up (ha a h))
    receiver := fun _ T y a =>
      one (L.written_le (.primitive (.inr (.inr (.inr rfl)))) (by simp [L.name]))
    address := fun _ T y => one (op .div _ _ (L.name _) (L.num _))
    selector := fun _ T y a => one (op .sub _ _ (L.name _) (op .mul _ _ (L.name _) (L.num _))) }

/-- **Nor does a clause of `CallValueBounds`**, where `#callValue` covers the call of the fresh name on
the remaining arguments. -/
theorem callValue_stays (L : Calm (G sc) k sc)
    (covers : ∀ i, G sc (.call (seName i) rest) ≤ max k (G sc (.call callValueName (h :: rest)))) :
    CallValueNoRise C (comp G k) sc h rest res w rn
      (comp G k (.callRet callValueName (h :: rest) res w false false rn sf) sc) := by
  have lt {a b : Nat} (h : a ≤ b) : WellFoundedRelation.rel a (b + 1) := Nat.lt_succ_of_le h
  have up {e} (o : Operand (h :: rest) e) :
      G sc e ≤ max k (G sc (.call callValueName (h :: rest))) :=
    Nat.le_trans (L.operand (f := callValueName) o) (Nat.le_max_right _ _)
  have lower {s} (low : weigh (G sc) s ≤ max k (G sc (.call callValueName (h :: rest)))) :
      WellFoundedRelation.rel (comp G k (.stmt s) sc)
        (comp G k (.callRet callValueName (h :: rest) res w false false rn sf) sc + 1) := lt (by
    simp only [comp, entry, if_true]; omega)
  have wide : most (G sc) rest ≤ most (G sc) (h :: rest) := Nat.le_max_right _ _
  exact {
    named := fun f _ => lt (Nat.sub_le_sub_right (by
      unfold entry; split
      · next e => subst e; exact L.call _ _ _ wide
      · exact Nat.le_trans wide (L.part (.call callValueName _))) k)
    callee := fun ty y => lower (Calm.capture ⟨h, .named ty, y, .inl (.head _), .inl rfl⟩ up)
    captured := fun i => lower (L.candidate (covers i))
    member := by
      rintro r r' f s rfl hr hs
      refine lower (L.external hs ?_ fun a ha => up (.inl (.tail _ ha)))
      rcases hr with rfl | rfl
      · exact Nat.le_trans (L.mem (e := .field r' f) (.head _)) (up (.inl (.head _)))
      · exact L.node_le rfl nofun
    capture := fun _ s hs => lower (Calm.capture hs up)
    destination := fun _ T y => lower (weigh_le.mpr ⟨nofun, nofun, nofun⟩)
    memoryChain := fun _ tag dst as cands fail ht hn _ _ hc hf =>
      lower (L.memoryChain (up ht) hn (Nat.le_max_left _ _) hc hf) }

end Sites

/-! ## The repaired charge -/
open Classical in
/-- **What a call of `f` is due**, if its arguments are due `n`: `n` for a name that the passes write;
one for a name in `D` if `n` is zero; else `u f` more than `n`, or than one if `n` is zero. The due is one more
than the cost, but zero says that there is no call of a name outside `Written`, so that an enclosing call in `D` can
be spared. -/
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

/-- **The due meets the landed conditions**, at any `D` and `u`. So `asked (due D u)` has the `≤` bounds of
`TryPushCodings`, for requests under its premise on outputs. `comp` differs by the floor and at call statements. -/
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
/-- `#sliceCopy`, `#sliceDesc` and `#sliceRaw` are not in `Written`. -/
theorem slice_unwritten (mem : f ∈ ["#sliceCopy", "#sliceDesc", "#sliceRaw"]) : ¬ Written f := fun h => by
  cases h with
  | primitive h =>
    have get := (by decide : ∀ f ∈ ["#sliceCopy", "#sliceDesc", "#sliceRaw"], f.get 0 = '#') f mem
    have ne (p : String) (hp : 0 < p.endPos.byteIdx) (n : '#' ≠ p.get 0) :=
      HoistConditional.prefix_first_ne_export f p hp (get ▸ n)
    have narrow : narrowTy? f = none := by
      unfold narrowTy?; rw [ne "uint" (by decide) (by decide), ne "int" (by decide) (by decide)]; rfl
    rw [show castTy? f = none by
        unfold castTy?; rw [narrow]; dsimp only; split <;> first | rfl | exact absurd get (by decide),
      show bytesTy? f = none by unfold bytesTy?; rw [ne "bytes" (by decide) (by decide)]; rfl] at h
    rcases h with h | h | rfl | rfl <;> first | cases h | exact absurd get (by decide)
  | fixed h => exact (by decide : ∀ f ∈ ["#sliceCopy", "#sliceDesc", "#sliceRaw"],
      f ∉ TryPushCodings.fixedNames) f mem h
  | type p n => unfold tyName at mem; split at mem <;> cases p <;>
      simp [String.ext_iff, PrimTy.toStr, toString] at mem
  | _ => simp [String.ext_iff, abiBytesMark, toString] at mem
/-- **A copy of a view that can be opened is never spared**, whatever `D` is. -/
theorem copy_pays {x : String} {view : RawExpr} {v : SliceView} {pre : List RawStmt}
    (h : inlineSliceOpen x view = .ok (v, pre)) :
    due D u (.call "#sliceCopy" [view]) - 1 = u "#sliceCopy" + (due D u view - 1) := by
  have pos : 1 ≤ due D u view := by
    rcases ElabCallHeight.inlineSliceOpen_cases _ _ _ _ h with ⟨rfl, _⟩ | ⟨b, i, j, rfl⟩ <;>
      simp only [due, owed, if_neg (slice_unwritten (.tail _ (.head _))),
        if_neg (slice_unwritten (.tail _ (.tail _ (.head _))))] <;> split <;> omega
  simp only [due, dues, Nat.max_zero]
  rw [owed, if_neg (slice_unwritten (.head _)), if_neg (by omega)]; omega

/-! ## The components -/
/-- The due is `Calm` if a function in scope is in `D` or free. -/
theorem due_calm (free : ∀ f, Declared sc f → D f ∨ u f = 0) : Calm (due D u) 1 sc where
  toConditions := conditions
  scope f as h names := by
    have none : dues D u as = 0 := (dues_most as).trans (Nat.le_zero.mp (most_le.mpr fun a ha => by
      obtain ⟨z, rfl⟩ := names a ha; exact Nat.le_refl _))
    have := free f h
    rw [due, none, owed]; repeat' split
    all_goals simp_all
/-- `#callValue` covers a call of `f` on the remaining arguments, if `f` is free, or is charged no more
and is spared where `#callValue` is. -/
theorem due_covers (h : RawExpr) (low : u f = 0 ∨ u f ≤ u callValueName ∧ (D callValueName → D f)) :
    due D u (.call f as) ≤ max 1 (due D u (.call callValueName (h :: as))) := by
  simp only [due, dues, owed, if_neg (DispatchReserve.callable_written callValueName · (.inl rfl))]
  repeat' split
  all_goals first | omega | (simp_all; done) | (simp_all; omega)

/-- **The names spared a charge on arguments that are due nothing**: all but `#callValue` and `#slice`;
`#callValue` too where it is declared, and `#slice` where it or `#callValue` is. -/
def Spared (sc : ElabScope) (f : String) : Prop :=
  Declared sc callValueName ∨ Declared sc f ∨ f ≠ callValueName ∧ f ≠ "#slice"
/-- The charge of `LeadingCount.lead`, with one at `#callValue` where it is undeclared. -/
noncomputable def coders (sc : ElabScope) : String → Nat :=
  charge (fun f => f = callValueName ∧ ¬ Declared sc callValueName) 1 (LeadingCount.lead sc)
/-- **The leading count**: nothing is spared. -/
noncomputable abbrev leading : Call → ElabScope → Nat := comp (fun sc => due (fun _ => False) (coders sc)) 1
/-- **The payment for calls**: the landed charges, with a reserve of three at `#callValue`. -/
noncomputable abbrev calls : Call → ElabScope → Nat :=
  comp (fun sc => due (Spared sc) (charge (· = callValueName) 3 (sliced hoistWeights.call))) 1
theorem leading_calm : Calm (due (fun _ => False) (coders sc)) 1 sc :=
  due_calm fun _ h => .inr ((if_neg fun k => k.2 (k.1 ▸ h)).trans (LeadingCount.lead_declared h))
theorem calls_calm : Calm (due (Spared sc) u) 1 sc := due_calm fun _ h => .inl (.inr (.inl h))

/-- **The payment for `**` and source loops** is `SlicePayment.paymentAt` with every call free
(`DispatchReserve.value_payment`). Every name pays at it, so `DispatchReserve.dispatch_noRise`
applies and, at `#callValue`, `DispatchReserve.callValue_stays`. -/
theorem loops_pay [FreshNames] : Pays (scheme (fun _ => 0) (fun _ => 0) .payment) sc f :=
  ⟨DispatchReserve.scheme_light _ _ _, fun _ _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
/-- **No clause of `LeadingBounds` rises** at the count and the payment for calls, through any name `f`. -/
theorem final_dispatch [FreshNames] {C : Contract} :
    LeadingBounds C leading sc f args res (leading (.callRet f args res w t false rn sf) sc) ∧
    LeadingBounds C calls sc f args res (calls (.callRet f args res w t false rn sf) sc) :=
  ⟨dispatch_stays leading_calm, dispatch_stays calls_calm⟩
/-- **Nor a clause of `CallValueBounds`**: at the count this needs that `#callValue` is undeclared, or that no
fresh name spells a coder that the scope counts. -/
theorem final_callValue [FreshNames] {C : Contract} {h : RawExpr} {rest : List RawExpr} :
    ((Declared sc callValueName → ∀ i, LeadingCount.lead sc (seName i) = 0) →
      CallValueNoRise C leading sc h rest res w rn
        (leading (.callRet callValueName (h :: rest) res w false false rn sf) sc)) ∧
    CallValueNoRise C calls sc h rest res w rn
      (calls (.callRet callValueName (h :: rest) res w false false rn sf) sc) := by
  refine ⟨fun quiet => callValue_stays leading_calm fun i => due_covers h ?_,
    callValue_stays calls_calm fun i => due_covers h (.inr ⟨?_, fun d => .inl (by simpa [Spared] using d)⟩)⟩ <;>
    have := DispatchReserve.charges_low (sc := sc) (seName i)
  · by_cases d : Declared sc callValueName
    · exact .inl ((if_neg fun k => k.2 d).trans (quiet d i))
    · refine .inr ⟨?_, nofun⟩
      simp only [coders, charge, d, not_false_eq_true, and_true, if_true]; split <;> omega
  · simp only [charge, if_true]; split <;> omega
/-- The condition holds for the default spelling of fresh names. -/
theorem default_quiet (i : Nat) :
    LeadingCount.lead sc (@seName (.ofPrefixes "se" "sp" "ie" "mv") i) = 0 :=
  LeadingCount.lead_other fun h =>
    (by decide : ∀ s ∈ CallCodings.coders, s.data.take 2 ≠ ['s', 'e']) _ h rfl

/-! ## What is left -/
/-- **The obstruction at a declared `#callValue`.** Let `d` read hoists off a measure `g` that meets the
landed conditions, less a floor `k`, and value an assignment at least as its right side. Let the passes write
`f`, let `g` find `h` and `as` free, and let the `i`-th fresh name cost more than `k` on `as`. For calls with
a result below the top level, `d` rises at an entry from a hoist, at the dispatch through `f` or at the call of
`#callValue(h, as…)`. -/
theorem captured_conflict [FreshNames] {C : Contract} (K : Conditions g) {d : Call → ElabScope → Nat}
    {h : RawExpr} {names : List RawExpr} {x : Var × PrimTy} {i w' : Nat} {rn' sf' : Bool}
    (hoists : ∀ e, d (.hoist e) sc = g e - k) (writes : ∀ l e, g e - k ≤ d (.stmt (.assign l e)) sc)
    (hf : Written f) (hn : DispatchNames names) (hh : g h = 0) (ha : most g as = 0)
    (coder : k < g (.call (seName i) as)) (top : sc.top = false) (declared : Declared sc callValueName)
    (enter : d (.callRet f names (some x) w t false rn sf) sc ≤ d (.hoist (.call f names)) sc)
    (enter' : d (.callRet callValueName (h :: as) (some x) w' false false rn' sf') sc ≤
      d (.hoist (.call callValueName (h :: as))) sc)
    (dispatch : LeadingBounds C d sc f names (some x)
      (d (.callRet f names (some x) w t false rn sf) sc)) :
    ¬ CallValueNoRise C d sc h as (some x) w' rn'
      (d (.callRet callValueName (h :: as) (some x) w' false false rn' sf') sc) := fun value => by
  obtain ⟨x, q⟩ := x
  have zero : most g names = 0 := Nat.le_zero.mp (most_le.mpr fun a ha => by
    obtain ⟨z, rfl⟩ := hn a ha; exact K.plain _ rfl)
  have same := K.call callValueName names (h :: as) (by simp only [most, hh, ha, zero]; omega)
  have free := K.written f names hf
  have candidate := dispatch.candidate top callValueName names declared hn rfl
  have captured : d (.stmt (candidateCall (some (x, q)) as (seName i))) sc ≤
      d (.callRet callValueName (h :: as) (some (x, q)) w' false false rn' sf') sc :=
    Nat.le_of_lt_succ (value.captured i)
  have := writes (.name (toString x)) (.call callValueName names)
  have := writes (.name (toString x)) (.call (seName i) as)
  simp only [candidateCall, hoists] at *
  omega
/-- **So the condition of `final_callValue` is needed**, for calls with a result below the top level: with
`#callValue` declared and a fresh name that spells a counted coder, the count rises at the capture of the value
`y ? z : z`, called without arguments. -/
theorem leading_rises [FreshNames] {C : Contract} {x : Var × PrimTy} {i : Nat} {y z : String}
    (coder : 0 < LeadingCount.lead sc (seName i)) (top : sc.top = false)
    (declared : Declared sc callValueName) :
    ¬ CallValueNoRise C leading sc (.ternary (.name y) (.name z) (.name z)) [] (some x) w rn
      (leading (.callRet callValueName [.ternary (.name y) (.name z) (.name z)] (some x) w false false rn sf) sc) :=
  captured_conflict (f := "bytes") (names := []) (w := 0) (t := false) (rn := false) (sf := false) (i := i)
    leading_calm.toConditions (fun _ => rfl)
    (fun _ _ => Nat.sub_le_sub_right ((weigh_le.mp (Nat.le_refl _)).1 _ (.tail _ (.head _))) _)
    (.fixed (by decide)) nofun rfl rfl (by
      rw [due, owed, if_neg fun h => absurd (LeadingCount.lead_other (PassCodings.coding_unwritten h))
          (Nat.ne_of_gt coder), if_neg (·.2)]
      simp only [coders, charge]; split <;> omega) top declared
    (hoist_enters leading_calm (Nat.le_refl _)) (hoist_enters leading_calm (Nat.le_refl _)) final_dispatch.1

/-! ## Runs -/
/-- One function `name`, from a `uint` to a `uint`. -/
private def world (name : String) : Contract :=
  { vars := [], funs := [(name, { params := [("uint", .prim .uint)], rets := [("uint", .prim .uint)], body := [] })] }
private def later (name : String) : ElabScope := { funs := (world name).funs, top := false }
/-- Callbacks that stop at the first call asked for. -/
private def spy (C : Contract) : DecodeKnot C
  | .hoist (.call g _) => throw s!"hoist {g}"
  | .hoist _ => pure ([], .num 0)
  | .stmt (.assign _ (.call g _)) => throw s!"calls {g}"
  | .stmt _ => pure []
  | .callRet g .. => throw s!"callRet {g}"
/-- What each entry asks for in a later function of `world name`, where `f` is a local of the type of
that function, `h` one of type `function() returns (uint)` and `y` a `uint`. -/
private def asks (F : FreshNames) (name f : String) (is : List Call) : List String :=
  let C := world name
  let row (f : String) (ps : List (Name × Ty)) : String × LocalTy := (f, .val .uint 256
    [("#" ++ (FunDecl.sigTy? C { params := ps, rets := [("uint", .prim .uint)], body := [] }).getD "", 1)])
  is.map fun i => match @knotF F C (spy C) i (later name)
      ([row f [("uint", .prim .uint)], row "h" [], ("y", .val .uint 256 [])], 0) {} with
    | .ok _ => ""
    | .error e => e
private def ret (f : String) (as : List RawExpr) : Call :=
  .callRet f as (some (.fresh "x" 0, .uint)) 256 false false false false

-- The four steps of `captured_conflict` at `bytes` and `#callValue`, for fresh names that spell an encoder
-- and for the default spelling, where the capture costs nothing.
#guard [.ofTable [("abi.encode", "se0")], .ofPrefixes "se" "sp" "ie" "mv"].map (fun F =>
    let as := [.ternary (.bool true) (.name "h") (.name "h")]
    asks F callValueName "bytes" [.hoist (.call "bytes" [.num 0]), ret "bytes" [.num 0],
      .hoist (.call callValueName as), ret callValueName as]) ==
  [["callRet bytes", "calls #callValue", "callRet #callValue", "calls abi.encode"],
    ["callRet bytes", "calls #callValue", "callRet #callValue", "calls se0"]]
-- What the hoist of `f(0)`, the statements `f(0);` and `y = f(0);`, the call of `#callValue(f, 0)` and
-- the dispatch ask for, for names of each row of the table.
private def entries (f : String) : List String :=
  asks (.ofPrefixes "se" "sp" "ie" "mv") "#sliceCopy" f [.hoist (.call f [.num 0]),
    .stmt (.call (.name f) [.num 0]), .stmt (.assign (.name "y") (.call f [.num 0])),
    ret callValueName [.name f, .num 0], ret f [.num 0]]
#guard [(["bool8", "#abiBytes8"], ["callRet ", "callRet ", "callRet ", "callRet "]),
    (["#sliceV", "#slice"], ["callRet ", "hoist ", "hoist ", "callRet "]),
    (["uint8", "address"], ["", "callRet ", "hoist ", "callRet "]),
    (["#array"], ["", "callRet ", "callRet ", "callRet "]),
    (["keccak256", "abi.encode"], ["", "hoist ", "hoist ", "callRet "])].all fun (fs, row) =>
  fs.all fun f => entries f == row.map (fun x => if x == "" then "" else x ++ f) ++ ["calls #sliceCopy"]

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.conditions' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms conditions
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.final_callValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms final_callValue
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.leading_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms leading_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.tail_enters' depends on axioms: [propext] -/ #guard_msgs (whitespace := lax) in #print axioms tail_enters
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.statement_hoists' depends on axioms: [propext, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms statement_hoists
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.copy_pays' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms copy_pays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.loops_pay' depends on axioms: [propext] -/ #guard_msgs (whitespace := lax) in #print axioms loops_pay
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.default_quiet' depends on axioms: [propext] -/ #guard_msgs (whitespace := lax) in #print axioms default_quiet

end Solidity.ElabKnotLaws.RankClosed.EntryResidual
