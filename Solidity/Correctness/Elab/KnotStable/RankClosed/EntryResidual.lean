import Solidity.Correctness.Elab.KnotStable.RankClosed.DeclaredCallValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailLexLift

/-!
# Dispatches through names that the passes write: a repair of the rank's charges

A value of function type can have any name, also one that the passes write, such as `bytes`, or `#sliceV`. Calls
of `Written` names are free, so a scheme that charges by name cannot keep both the step from the hoist of such a
call to its `.callRet` (`DispatchReserve.hoist_callRet_iff`) and the dispatch to a charged candidate
(`dispatch_iff`). Here the candidate is not charged. In one case the leading count can still rise, and a component
in front of it drops there.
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
| `#array`, a struct name | no | yes | yes | yes |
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
`**` and loops (`loops_pay`).

## The captured call
Where `#callValue` is declared, `final_callValue` needs for the count that no fresh name spells a counted coder.
None does by default (`default_quiet`), but `FreshNames` allows `abi.encode`. The arms are the candidate in
`fnDispatchWith` and the capture in `callValueWith`. By `captured_conflict` no component then keeps both and the
two steps from a hoist to its `.callRet`, for calls with a result below the top level, if it reads hoists off a
measure with the landed conditions that charges the coder on free arguments, and values an assignment at least
as its right side.

So the case needs a component that breaks those conditions. `front (arity C)` bounds the arguments that dispatches
can still capture: a call of a value costs one per argument (`full`), also at names that the passes write, and so
do named calls and, where they are assigned, literals of bytes and structs and dedicated names (`Routed`).
Each capture takes one argument away, so the component drops at the captured call whatever the fresh name spells
(`front_captured`); the count behind it may rise there. An encoder with an argument costs one, to cover the
unary calls that it writes, such as `#abiBytes8(b)`. `Front` names what is needed of the measure, `arity_front`
proves it in every scope, `front_final` gives `CallValueBounds` over any later component that has them, and
`declaredCallValue` is the agreement at a declared `#callValue`, with no condition on names.

## What is left
The component does not rise from a statement to its parts (`front_parts`), from a call that is
`Dispatched` or `Routed` to its `.callRet` (`front_enters`), or at a clause of `LeadingBounds` or
`CallValueBounds` (`front_dispatch`, `front_callValue`).
The landed comparisons for the other steps do not apply to it, since `Conditions` makes the calls of written names
free. That it does not rise is still to be proved, before it can stand in front of a rank, for
* the passes: `b[i]`, `bytesN(b)`, hashes, narrowing, slices, and `.call e as` made `#callValue(e, as…)`;
* the arms of the hoist, with `#array`, ordered named arguments and struct literals, and an assignment that asks
  for the `.callRet` of a call that is neither `Dispatched` nor `Routed`, if there is one;
* the statements that the encoders, decoders, `ecrecover`, `erc7201`, slice copies, `**` and loops write;
* statements that become statements: `require` and `revert` with errors, tuples and their dispatch,
  dispatches with memory results outside a `.callRet`, pushes, sends, `try`, compound assignments;
* the redirect of `#callValue(g, …)` at a declared `g`, and external calls.
Also not treated: the assembly of the four components into a rank, and the steps at which one has to drop.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryResidual
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional CallArm
open ElabAgree.HoistCallTailDecreases (Dispatched Enters Requests)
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

/-! ## What a dispatch writes -/
/-- The calls that a statement makes besides hoisting: those of a call statement (`roots`), the right side of a
tuple, whose function value is dispatched in place, and `f(as)` in `require(c, f(as))`, read as `requireErr`. -/
def made : RawStmt → List RawExpr
  | .requireErr _ f as => [.call f as]
  | .tupleAssign _ e | .tupleDecl _ e => [e]
  | s => roots s
theorem roots_none {s : RawStmt} (h : made s = []) : roots s = [] := by
  cases s <;> first | rfl | exact h
/-- A bound `E` of expressions and `S` of statements that plain expressions, and statements that ask for no
call, inherit from their parts. -/
structure Inherits (E : RawExpr → Prop) (S : RawStmt → Prop) : Prop where
  node : ∀ e, TryPushCodings.plain e = true → (∀ a ∈ e.parts, E a) → E e
  stmt : ∀ s, (∀ e ∈ s.exprs, E e) → made s = [] → (∀ b ∈ s.blocks, ∀ t ∈ b, S t) → S s
namespace Inherits
variable {E : RawExpr → Prop} {S : RawStmt → Prop} (B : Inherits E S)
include B
theorem name (z : String) : E (.name z) := B.node _ rfl nofun
theorem num (z : Nat) : E (.num z) := B.node _ rfl nofun
theorem binop {o : BinOp} {a b : RawExpr} (ha : E a) (hb : E b) : E (.binop o a b) :=
  B.node _ rfl (by simp [RawExpr.parts, ha, hb])
theorem external {r : RawExpr} {h : String} {s : RawStmt} (gen : GeneratedExtCall r h as s)
    (hr : E r) (ha : ∀ a ∈ as, E a) : S s := by
  have own : ∀ e ∈ r :: as, E e := List.forall_mem_cons.mpr ⟨hr, ha⟩
  have stop : S .revert := B.stmt _ nofun rfl nofun
  cases gen <;> refine B.stmt _ own rfl ?_ <;>
    simp only [RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, stop]
  exact B.stmt _ (by simp [RawStmt.exprs, B.name]) rfl nofun
theorem selectorChain {r sl : String} {j : Nat} {s : RawStmt} (h : SelectorChain r sl as j s)
    (ha : ∀ a ∈ as, E a) : S s := by
  induction h with
  | other e => exact B.external e (B.name _) (List.forall_mem_cons.mpr ⟨B.name _, ha⟩)
  | test h sel _ e ih =>
    refine B.stmt _ (fun e he => ?_) rfl (by simpa [RawStmt.blocks] using ⟨B.external e (B.name _) ha, ih⟩)
    cases List.mem_singleton.mp he
    exact B.binop (B.name _) (B.num _)
theorem memoryChain {tag : RawExpr} {dst : String} {fail : RawStmt} {cands : List (String × Nat)}
    (htag : E tag) (calls : ∀ c ∈ cands, E (.call c.1 as)) (stop : S fail) :
    S (CallArm.memoryChain tag dst as fail cands) := by
  induction cands with
  | nil => exact stop
  | cons c cs ih =>
    have one : S (.assign (.name dst) (.call c.1 as)) :=
      B.stmt _ (by simp [RawStmt.exprs, B.name, calls c (.head _)]) rfl nofun
    exact B.stmt _ (by simpa [CallArm.memoryChain, RawStmt.exprs] using B.binop htag (B.num _)) rfl
      (by simpa [CallArm.memoryChain, RawStmt.blocks, one] using ih fun c hc => calls c (.tail _ hc))
theorem fail {s : RawStmt} (panic : S panicRevert) (h : s = .revert ∨ s = panicRevert) : S s :=
  h.elim (fun e => e ▸ B.stmt _ nofun rfl nofun) (· ▸ panic)
theorem capture {s : RawStmt} (h : Capture (Operand args) s) (all : ∀ {e}, Operand args e → E e) : S s := by
  obtain ⟨e, T, y, he, rfl | rfl | rfl⟩ := h <;>
    exact B.stmt _ (by simpa [RawStmt.exprs] using all he) rfl nofun

variable [FreshNames] {C : Contract} {h : RawExpr} {rest : List RawExpr}
/-- **`LeadingBounds` from a bound**, where a function in scope is called on names. -/
theorem leadingBounds {d : Call → ElabScope → Nat} (lower : ∀ {s}, S s → d (.stmt s) sc ≤ n)
    (up : ∀ {e}, Operand args e → E e) (scope : ∀ g as, Declared sc g → DispatchNames as →
      as.length ≤ args.length → E (.call g as) ∧ S (candidateCall res as g))
    (receiver : ∀ a, E (.call "address" [.name a])) (panic : S panicRevert) :
    LeadingBounds C d sc f args res n :=
  have one {T y e} (h : E e) : d (.stmt (.decl T y (some e))) sc ≤ n :=
    lower (B.stmt _ (fun _ he => List.mem_singleton.mp he ▸ h) rfl nofun)
  { capture := fun _ hs => lower (B.capture hs up)
    destination := fun _ _ => lower (B.stmt _ nofun rfl nofun)
    memoryChain := fun _ _ as _ ht hn len hc => lower (B.memoryChain (up ht)
      (fun c h => (scope c.1 as (hc.2 c h) hn len).1) (B.fail panic (by unfold memoryFail; split <;> simp)))
    candidate := fun _ g as hg hn len => lower (scope g as hg hn (Nat.le_of_eq len)).2
    selectorChain := fun _ _ _ _ _ _ ha _ _ chain => lower (B.selectorChain chain fun a h => up (ha a h))
    receiver := fun _ _ _ a => one (receiver a)
    address := fun _ _ _ => one (B.binop (B.name _) (B.num _))
    selector := fun _ _ _ _ => one (B.binop (B.name _) (B.binop (B.name _) (B.num _))) }
/-- **The clauses of `CallValueBounds` from a bound**, but for `named` and `captured`. -/
theorem callValueClauses {Below : Call → Prop} (lower : ∀ {s}, S s → Below (.stmt s))
    (up : ∀ {e}, Operand (h :: rest) e → E e) (part : ∀ r g, h = .field r g → E r)
    (scope : ∀ g as, Declared sc g → DispatchNames as → as.length = rest.length → E (.call g as))
    (panic : S panicRevert) (named : ∀ g, h = .name g → Below (.callRet g rest res w false false rn false))
    (captured : ∀ i, Below (.stmt (candidateCall res rest (seName i)))) :
    NestedCallLift.CallValueClauses C sc h rest res w rn Below where
  named
  callee _ y := lower (B.capture ⟨h, _, y, .inl (.head _), .inl rfl⟩ up)
  captured
  member r _ g _ e hr hs := lower <| B.external hs
    (hr.elim (fun h => h ▸ part r g e) fun h => h ▸ B.node _ rfl nofun) fun _ ha => up (.inl (.tail _ ha))
  capture _ _ hs := lower (B.capture hs up)
  destination _ _ _ := lower (B.stmt _ nofun rfl nofun)
  memoryChain _ _ _ as _ _ ht hn len _ hc hf := lower <| B.memoryChain (up ht)
    (fun c h => scope c.1 as (hc c h) hn len) (B.fail panic hf)
end Inherits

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
/-- A bound at `g` is inherited. -/
theorem inherits : Inherits (g · ≤ n) (weigh g · ≤ n) where
  node _ p all := L.node_le p all
  stmt s own none all := weigh_le.mpr ⟨own, by rw [roots_none none]; nofun, all⟩
theorem external {r : RawExpr} {h : String} {s : RawStmt} (gen : GeneratedExtCall r h as s)
    (hr : g r ≤ n) (ha : ∀ a ∈ as, g a ≤ n) : weigh g s ≤ n := L.inherits.external gen hr ha
theorem selectorChain {r sl : String} {j : Nat} {s : RawStmt} (h : SelectorChain r sl as j s)
    (ha : ∀ a ∈ as, g a ≤ n) : weigh g s ≤ n := L.inherits.selectorChain h ha
theorem panic : weigh g panicRevert ≤ n := weigh_le.mpr ⟨fun e he => by
  cases List.mem_singleton.mp he
  refine L.written_le (.fixed (by decide)) fun a ha => ?_
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha; exact L.num v, nofun, nofun⟩
/-- A call in a statement that a dispatch writes, with a result or without. -/
theorem candidate [FreshNames] (low : g (.call f as) ≤ n) : weigh g (candidateCall res as f) ≤ n := by
  have all := fun a (ha : a ∈ as) => Nat.le_trans (L.mem (e := .call f as) ha) low
  rcases res with _ | ⟨x, p⟩ <;> refine weigh_le.mpr ⟨?_, ?_, nofun⟩ <;>
    simp_all [candidateCall, RawStmt.exprs, roots, L.name]
theorem memoryChain {tag : RawExpr} {dst : String} {fail : RawStmt} {cands : List (String × Nat)}
    (htag : g tag ≤ n) (names : DispatchNames as) (floor : k ≤ n)
    (scope : ∀ c ∈ cands, Declared sc c.1) (hf : fail = .revert ∨ fail = panicRevert) :
    weigh g (CallArm.memoryChain tag dst as fail cands) ≤ n :=
  L.inherits.memoryChain htag (fun c h => Nat.le_trans (L.scope c.1 as (scope c h) names) floor)
    (L.inherits.fail L.panic hf)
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
    (comp G k (.callRet f args res w t false rn sf) sc) :=
  L.inherits.leadingBounds (E := (G sc · ≤ max k (entry (G sc) f args))) (fun low => by simp only [comp]; omega)
    (fun o => Nat.le_trans (L.operand o) (Nat.le_max_right _ _))
    (fun g as hg hn _ => have low := Nat.le_trans (L.scope g as hg hn) (Nat.le_max_left _ _)
      ⟨low, L.candidate low⟩)
    (fun _ => L.written_le (.primitive (.inr (.inr (.inr rfl)))) (by simp [L.name])) L.panic

/-- **Nor does a clause of `CallValueBounds`, but for the captured call**, which `Below` has to hold at. -/
theorem callValue_clauses (L : Calm (G sc) k sc) {Below : Call → Prop} (lower : ∀ i,
      comp G k i sc ≤ comp G k (.callRet callValueName (h :: rest) res w false false rn sf) sc → Below i)
    (captured : ∀ i, Below (.stmt (candidateCall res rest (seName i)))) :
    NestedCallLift.CallValueClauses C sc h rest res w rn Below := by
  have up {e} (o : Operand (h :: rest) e) :
      G sc e ≤ max k (G sc (.call callValueName (h :: rest))) :=
    Nat.le_trans (L.operand (f := callValueName) o) (Nat.le_max_right _ _)
  have wide : most (G sc) rest ≤ most (G sc) (h :: rest) := Nat.le_max_right _ _
  exact L.inherits.callValueClauses (E := (G sc · ≤ max k (G sc (.call callValueName (h :: rest)))))
    (fun low => lower _ (by simp only [comp, entry, if_true]; omega)) up
    (fun r f e => Nat.le_trans (L.mem (e := .field r f) (.head _)) (up (.inl (e ▸ .head _))))
    (fun g as hg hn _ => Nat.le_trans (L.scope g as hg hn) (Nat.le_max_left _ _)) L.panic
    (fun f _ => lower _ (Nat.sub_le_sub_right (by
      unfold entry; split
      · next e => subst e; exact L.call _ _ _ wide
      · exact Nat.le_trans wide (L.part (.call callValueName _))) k)) captured
/-- **Nor at the captured call**, where `#callValue` covers the call of the fresh name on the remaining
arguments. -/
theorem callValue_stays (L : Calm (G sc) k sc)
    (covers : ∀ i, G sc (.call (seName i) rest) ≤ max k (G sc (.call callValueName (h :: rest)))) :
    CallValueNoRise C (comp G k) sc h rest res w rn
      (comp G k (.callRet callValueName (h :: rest) res w false false rn sf) sc) :=
  NestedCallLift.callValueBounds_iff_clauses.mpr <| callValue_clauses L (fun _ => Nat.lt_succ_of_le) fun i => by
    have low := L.candidate (res := res) (covers i)
    exact Nat.lt_succ_of_le (show weigh (G sc) _ - k ≤ entry (G sc) callValueName (h :: rest) - k by
      rw [entry, if_pos rfl]; omega)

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

/-! ## The case that the count leaves -/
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

/-! ## A component in front: the arguments still to be captured -/
/-- The charge of a call of `n` arguments, the largest of which costs `m`: one per argument. -/
def full (n m : Nat) : Nat := if n = 0 then m else max m 1 + (n - 1)
theorem full_le : m ≤ full n m := by unfold full; split <;> omega
theorem full_lt {i j : Nat} (h : i ≤ j) (zero : n = 0 → i = 0) : full n i < full (n + 1) j := by
  unfold full; split <;> simp_all <;> omega
theorem full_mono {i j : Nat} (h : i ≤ j) : full i 0 ≤ full j m := by
  unfold full; repeat' split
  all_goals omega
/-- What the `.callRet` of `f` costs. A function in scope is entered, which lowers the scope component of the
rank, unless it is named `#callValue`: production takes that name for the call of a value first. -/
def head (A : RawExpr → Nat) (sc : ElabScope) (f : String) (as : List RawExpr) : Nat :=
  if Declared sc f ∧ f ≠ callValueName then most A as else full as.length (most A as)
def headed (A : RawExpr → Nat) (sc : ElabScope) : RawExpr → Nat
  | .call f as => head A sc f as
  | .ternary _ a b => max (headed A sc a) (headed A sc b)
  | e => A e
/-- The right side of an assignment or a declaration, which makes its call without a hoist. -/
def direct : RawStmt → List RawExpr
  | .assign _ e | .decl _ _ (some e) => [e]
  | _ => []
/-- What `s` itself is charged: `A false` reads an expression that is hoisted, `A true` one that is assigned. -/
def shares (A : Bool → RawExpr → Nat) (sc : ElabScope) (s : RawStmt) : List Nat :=
  s.exprs.map (A false) ++ (direct s).map (A true) ++ (made s).map (headed (A true) sc)
def spread (A : Bool → RawExpr → Nat) (sc : ElabScope) (s : RawStmt) : Nat :=
  (s.flatMapDeep (shares A sc)).foldr max 0
/-- **The component in front**, of a measure `A` of both readings. -/
def front (A : ElabScope → Bool → RawExpr → Nat) : Call → ElabScope → Nat
  | .hoist e, sc => A sc false e
  | .callRet f as .., sc => head (A sc true) sc f as
  | .stmt s, sc => spread (A sc) sc s
/-- `f(as)` is hoisted as a struct literal, of any number of arguments. -/
def Struct (C : Contract) (sc : ElabScope) (f : String) (as : List RawExpr) : Prop :=
  Enters sc f as ∧ Conversion.select C sc f as = none ∧ ¬ Declared sc f ∧ (C.structFields f).isEmpty = false
/-- The calls that an assignment passes on to the `.callRet` though their hoist does not dispatch them: a
dedicated name, a literal, a struct literal. -/
def Routed (C : Contract) (sc : ElabScope) (f : String) (as : List RawExpr) : Prop :=
  Conversion.dedicated f as = true ∨ (RawExpr.call f as).bytesLit?.isSome = true ∨ Struct C sc f as
/-- **What the component needs of `A`.** Unlike `Conditions`, it does not ask that the calls of
written names are free, but for `address` on a name and the literal of a panic. -/
structure Front (C : Contract) (sc : ElabScope) (A : Bool → RawExpr → Nat) : Prop where
  plain : ∀ e, TryPushCodings.plain e = true → A true e = most (A true) e.parts
  below : ∀ e, A false e ≤ A true e
  call : ∀ f as, A true (.call f as) ≤ full as.length (most (A true) as)
  enters : ∀ f as, Dispatched C sc f as → head (A true) sc f as ≤ A false (.call f as)
  routed : ∀ f as, Routed C sc f as → head (A true) sc f as ≤ A true (.call f as)
  address : ∀ z, A true (.call "address" [.name z]) = 0
  panic : ∀ e ∈ panicRevert.exprs, A false e = 0

section Front
variable {A : Bool → RawExpr → Nat} {C : Contract}
theorem head_le {A : RawExpr → Nat} : head A sc f as ≤ full as.length (most A as) := by
  unfold head; split
  · exact full_le
  · exact Nat.le_refl _
theorem spread_le {s : RawStmt} : spread A sc s ≤ n ↔ (∀ e ∈ s.exprs, A false e ≤ n) ∧
    (∀ e ∈ direct s, A true e ≤ n) ∧ (∀ e ∈ made s, headed (A true) sc e ≤ n) ∧
    ∀ b ∈ s.blocks, ∀ t ∈ b, spread A sc t ≤ n := by
  have fold {l : List Nat} : l.foldr max 0 ≤ n ↔ ∀ c ∈ l, c ≤ n := by
    induction l <;> simp_all [Nat.max_le]
  simp only [spread, fold]
  rw [RawStmt.flatMapDeep_eq]
  simp only [shares, List.mem_append, List.mem_map, List.mem_flatMap]
  constructor
  · exact fun h => ⟨fun e he => h _ (.inl (.inl (.inl ⟨e, he, rfl⟩))),
      fun e he => h _ (.inl (.inl (.inr ⟨e, he, rfl⟩))), fun e he => h _ (.inl (.inr ⟨e, he, rfl⟩)),
      fun b hb t ht c hc => h c (.inr ⟨b, hb, t, ht, hc⟩)⟩
  · rintro ⟨own, right, root, all⟩ c (((⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨b, hb, t, ht, hc⟩)
    · exact own e he
    · exact right e he
    · exact root e he
    · exact all b hb t ht c hc
theorem direct_exprs {s : RawStmt} {e : RawExpr} (h : e ∈ direct s) : e ∈ s.exprs := by
  unfold direct at h; split at h <;> simp_all [RawStmt.exprs]

namespace Front
variable (L : Front C sc A)
include L
theorem inherits : Inherits (A true · ≤ n) (spread A sc · ≤ n) where
  node e p all := L.plain e p ▸ most_le.mpr all
  stmt _ own none all := spread_le.mpr ⟨fun e he => Nat.le_trans (L.below e) (own e he),
    fun e he => own e (direct_exprs he), by rw [none]; nofun, all⟩
theorem names (h : DispatchNames as) : most (A true) as = 0 :=
  Nat.le_zero.mp (most_le.mpr fun a ha => by obtain ⟨z, rfl⟩ := h a ha; exact L.inherits.name z)
theorem operand {e : RawExpr} (h : Operand args e) : A true e ≤ most (A true) args := by
  rcases h with h | ⟨z, rfl⟩
  · exact le_most h
  · exact L.inherits.name z
theorem candidate [FreshNames] : spread A sc (candidateCall res as f) ≤ full as.length (most (A true) as) := by
  have own := L.call f as
  have low := Nat.le_trans (L.below _) own
  have all := fun a (ha : a ∈ as) => Nat.le_trans (L.below a) (Nat.le_trans (le_most ha) (full_le (n := as.length)))
  rcases res with _ | ⟨x, p⟩ <;> refine spread_le.mpr ⟨?_, ?_, ?_, nofun⟩ <;>
    simp_all [candidateCall, RawStmt.exprs, direct, made, roots, headed, head_le,
      Nat.le_trans (L.below _) (L.inherits.name _)]
theorem panics : spread A sc panicRevert ≤ n :=
  spread_le.mpr ⟨fun e he => L.panic e he ▸ Nat.zero_le _, nofun, nofun, nofun⟩
/-- A function in scope, called on names. -/
theorem scope [FreshNames] {g : String} {j : Nat} (h : DispatchNames as) (len : as.length ≤ j) :
    A true (.call g as) ≤ full j m ∧ spread A sc (candidateCall res as g) ≤ full j m := by
  have low : full as.length (most (A true) as) ≤ full j m := L.names h ▸ full_mono len
  exact ⟨Nat.le_trans (L.call g as) low, Nat.le_trans L.candidate low⟩
end Front

variable {A : ElabScope → Bool → RawExpr → Nat}
/-- **A statement covers its parts**: the hoists of its expressions and its nested statements. -/
theorem front_parts {s : RawStmt} : (∀ e ∈ s.exprs, front A (.hoist e) sc ≤ front A (.stmt s) sc) ∧
    ∀ b ∈ s.blocks, ∀ t ∈ b, front A (.stmt t) sc ≤ front A (.stmt s) sc :=
  have low := spread_le.mp (Nat.le_refl (spread (A sc) sc s))
  ⟨low.1, low.2.2.2⟩
variable (L : Front C sc (A sc))
include L
/-- **The steps to a `.callRet` do not rise** from the hoist of a `Dispatched` call, from a statement that makes
the call, or from one that assigns a `Dispatched` or `Routed` call. -/
theorem front_enters : (Dispatched C sc f as →
      front A (.callRet f as res w t c₀ rn sf) sc ≤ front A (.hoist (.call f as)) sc) ∧
    ∀ s, (.call f as ∈ made s ∨ .call f as ∈ direct s ∧ (Dispatched C sc f as ∨ Routed C sc f as)) →
      front A (.callRet f as res w t c₀ rn sf) sc ≤ front A (.stmt s) sc := by
  refine ⟨L.enters f as, fun s h => ?_⟩
  have low := spread_le.mp (Nat.le_refl (spread (A sc) sc s))
  rcases h with h | ⟨h, d | d⟩
  · exact low.2.2.1 _ h
  · exact Nat.le_trans (L.enters f as d) (Nat.le_trans (L.below _) (low.2.1 _ h))
  · exact Nat.le_trans (L.routed f as d) (low.2.1 _ h)

variable [FreshNames] {h : RawExpr} {rest : List RawExpr}
/-- **No clause of `LeadingBounds` rises** through a name `f` that is not in scope, or is `#callValue`. The
dispatch is reached at no other name. -/
theorem front_dispatch (value : ¬ (Declared sc f ∧ f ≠ callValueName)) :
    LeadingBounds C (front A) sc f args res (front A (.callRet f args res w t false rn sf) sc) := by
  rw [show front A (.callRet f args res w t false rn sf) sc = _ from if_neg value]
  exact L.inherits.leadingBounds (E := (A sc true · ≤ _)) id (fun o => Nat.le_trans (L.operand o) full_le)
    (fun g as _ hn len => L.scope hn len) (fun a => Nat.le_trans (Nat.le_of_eq (L.address a)) (Nat.zero_le _)) L.panics
/-- **The component drops at the captured call**, whatever the fresh name spells: an argument fewer. -/
theorem front_captured (y : String) : front A (.stmt (candidateCall res rest y)) sc <
    front A (.callRet callValueName (h :: rest) res w false false rn sf) sc := by
  rw [show front A (.callRet callValueName (h :: rest) res w false false rn sf) sc = _ from if_neg fun k => k.2 rfl]
  exact Nat.lt_of_le_of_lt L.candidate
    (full_lt (Nat.le_max_right _ _) fun e => by rw [List.length_eq_zero_iff.mp e]; rfl)
/-- **No clause of `CallValueBounds` rises**, with no condition on names. -/
theorem front_callValue : CallValueNoRise C (front A) sc h rest res w rn
    (front A (.callRet callValueName (h :: rest) res w false false rn sf) sc) := by
  have strict := front_captured (res := res) (w := w) (rn := rn) (sf := sf) (h := h) (rest := rest) L
  have less : full rest.length (most (A sc true) rest) < full (rest.length + 1) (most (A sc true) (h :: rest)) :=
    full_lt (Nat.le_max_right _ _) fun e => by rw [List.length_eq_zero_iff.mp e]; rfl
  rw [show front A (.callRet callValueName (h :: rest) res w false false rn sf) sc =
    full (rest.length + 1) (most (A sc true) (h :: rest)) from if_neg fun k => k.2 rfl] at strict ⊢
  have up {e} (o : Operand (h :: rest) e) := Nat.le_trans (L.operand o) (full_le (n := rest.length + 1))
  exact NestedCallLift.callValueBounds_iff_clauses.mpr <| L.inherits.callValueClauses
    (E := (A sc true · ≤ full (rest.length + 1) (most (A sc true) (h :: rest)))) Nat.lt_succ_of_le up
    (fun r f e => by
      subst e
      have := up (.inl (.head _)); rw [L.plain _ rfl] at this
      exact most_le.mp this _ (.head _))
    (fun g as _ hn len => (L.scope (res := none) hn (Nat.le_succ_of_le (Nat.le_of_eq len))).1) L.panics
    (fun f _ => Nat.lt_succ_of_le (Nat.le_trans head_le (Nat.le_of_lt less)))
    fun i => Nat.lt_succ_of_lt (strict _)
end Front

/-! ### A measure -/
/-- The built-ins that write encoder statements. -/
def holder (f : String) : Bool := encodeBuiltin f || f == "ecrecover" || f == "erc7201"
/-- What a call costs that is not dispatched, if its hoisted arguments cost at most `m`. -/
def held (f : String) (n m : Nat) : Nat := if holder f = true ∧ n ≠ 0 then max m 1 else m
open Classical in
mutual
/-- **The arguments still to be captured** in an expression that is assigned (`true`) or hoisted (`false`). -/
noncomputable def arity (C : Contract) (sc : ElabScope) : Bool → RawExpr → Nat
  | _, .field a _ | _, .unop _ a | _, .incDec _ a | _, .newArr _ a => arity C sc true a
  | _, .index a b | _, .assign a b | _, .opAssign _ a b | _, .binop _ a b =>
    max (arity C sc true a) (arity C sc true b)
  | _, .ternary c a b | _, .modular _ c a b =>
    max (arity C sc true c) (max (arity C sc true a) (arity C sc true b))
  | v, .call f as =>
    if Dispatched C sc f as then
      if Declared sc f ∧ f ≠ callValueName then arities C sc true as else full as.length (arities C sc true as)
    else if v = true ∧ Routed C sc f as then full as.length (arities C sc true as)
    else held f as.length (if f = "#array" ∨ Struct C sc f as then arities C sc true as else arities C sc false as)
  | _, .named _ _ as => full as.length (arities C sc true as)
  | _, .tuple as => arities C sc true as
  | _, .num _ | _, .name _ | _, .bool _ | _, .env _ => 0
noncomputable def arities (C : Contract) (sc : ElabScope) (v : Bool) : List RawExpr → Nat
  | [] => 0
  | a :: as => max (arity C sc v a) (arities C sc v as)
end

section Measure
variable {C : Contract}
theorem arities_most (v : Bool) (as : List RawExpr) : arities C sc v as = most (arity C sc v) as := by
  induction as <;> simp_all [arities, most]
theorem held_le {i j : Nat} (h : i ≤ j) : held f n i ≤ full n j := by
  unfold held full; repeat' split
  all_goals simp_all <;> omega
mutual
theorem hoisted_le : ∀ e, arity C sc false e ≤ arity C sc true e
  | .call f as => by
    have := hoisted_all as
    rw [arity, arity]; repeat' split
    all_goals first | exact Nat.le_refl _ | exact held_le this | exact held_le (Nat.le_refl _) | simp_all
  | .field .. | .unop .. | .incDec .. | .newArr .. | .index .. | .assign .. | .opAssign .. | .binop ..
  | .ternary .. | .modular .. | .named .. | .tuple .. | .num .. | .name .. | .bool .. | .env .. => by
    simp only [arity]; exact Nat.le_refl _
theorem hoisted_all : ∀ as, arities C sc false as ≤ arities C sc true as
  | [] => Nat.le_refl _
  | a :: as => by have := hoisted_le a; have := hoisted_all as; simp only [arities]; omega
end
/-- **The measure meets the conditions in every scope**, with no condition on names. -/
theorem arity_front : Front C sc (arity C sc) where
  plain e p := by
    cases e <;> first
      | (cases p; done)
      | (simp only [arity, RawExpr.parts, most, arities_most]; try omega)
  below := hoisted_le
  call f as := by
    rw [arity, ← arities_most]; repeat' split
    all_goals first | exact full_le | exact Nat.le_refl _ | exact held_le (hoisted_all as) |
      exact held_le (Nat.le_refl _)
  enters f as d := by rw [arity, if_pos d, head, arities_most]; exact Nat.le_refl _
  routed f as r := by
    rw [arity, arities_most]; split
    · exact Nat.le_refl _
    · rw [if_pos ⟨rfl, r⟩]; exact head_le
  address z := by
    have zero v : arities C sc v [.name z] = 0 := by simp [arities, arity]
    have sel (e : Enters sc "address" [.name z]) (undeclared : ¬ Declared sc "address") :
        Conversion.select C sc "address" [.name z] ≠ none := by
      have free : sc.funs.all (·.1 != "address") = true := by
        cases all : sc.funs.all (·.1 != "address")
        · exact absurd (by simpa [Declared] using all) undeclared
        · rfl
      have later := e.later
      rw [free] at later
      simp [Conversion.select, e.generic, e.literal, free, later]
    have none : ¬ Routed C sc "address" [.name z] := by
      rintro (h | h | ⟨e, s, u, _⟩)
      · simp [Conversion.dedicated] at h
      · simp [RawExpr.bytesLit?] at h
      · exact sel e u s
    rw [arity, zero, zero]; split
    · next d =>
      split
      · rfl
      · next k => exact absurd d.unselected (sel d.enters fun h => k ⟨h, by decide⟩)
    · rw [if_neg (none ·.2)]; simp [held, show holder "address" = false by decide]
  panic e he := by
    cases List.mem_singleton.mp he
    have zero : ∀ ns : List Nat, arities C sc false (ns.map .num) = 0 := fun ns => by
      rw [arities_most]
      exact Nat.le_zero.mp (most_le.mpr fun a ha => by
        obtain ⟨n, _, rfl⟩ := List.mem_map.mp ha; simp [arity])
    rw [RawExpr.bytesLit, arity, if_neg fun d => absurd d.enters.literal (by decide), if_neg nofun, zero,
      if_neg fun h => h.elim (by decide) fun s => absurd s.1.literal (by decide)]
    simp [held, show holder bytesLitName = false by decide]
end Measure

/-! ### The declared call of a value -/
section Final
variable [FreshNames] {C : Contract} {q : Call → ElabScope → Nat} {h : RawExpr} {rest : List RawExpr}
open StatementLexLift (pair)
open NestedCallLift (callValueBounds_iff_clauses)
omit [FreshNames] in
private theorem falls {a a' b b' c c' d d' : Nat} (first : a ≤ a') (second : b ≤ b' ∨ a < a')
    (third : c ≤ c') (last : d < d') : WellFoundedRelation.rel (((a, b), c), d) (((a', b'), c'), d') := by
  rcases Nat.lt_or_eq_of_le first with h | rfl
  · exact .left _ _ (.left _ _ (.left _ _ h))
  rcases Nat.lt_or_eq_of_le (second.resolve_right (Nat.lt_irrefl _)) with h | rfl
  · exact .left _ _ (.left _ _ (.right _ h))
  rcases Nat.lt_or_eq_of_le third with h | rfl
  · exact .left _ _ (.right _ h)
  · exact .right _ last
/-- **`CallValueBounds` with a component in front**, over any later component `q` that has the bounds. The leading
count may rise at the captured call, as the component in front drops there; no other clause uses that. -/
theorem front_final {A : ElabScope → Bool → RawExpr → Nat} (L : Front C sc (A sc))
    (low : CallValueBounds C q sc h rest res w rn n) :
    CallValueBounds C (pair (pair (pair (front A) leading) calls) q) sc h rest res w rn
      (pair (pair (front A) leading) calls (.callRet callValueName (h :: rest) res w false false rn sf) sc, n) :=
  have order := callValue_clauses (C := C) (Below := fun i => leading i sc ≤
      leading (.callRet callValueName (h :: rest) res w false false rn sf) sc ∨ front A i sc <
        front A (.callRet callValueName (h :: rest) res w false false rn sf) sc)
    leading_calm (fun _ => .inl) fun i => .inr (front_captured L (seName i))
  callValueBounds_iff_clauses.mpr <| ((callValueBounds_iff_clauses.mp (front_callValue L)).map₂ (fun _ => And.intro)
    order).map₂ (fun _ x y => falls (Nat.le_of_lt_succ x.1) x.2 (Nat.le_of_lt_succ y.1) y.2)
    ((callValueBounds_iff_clauses.mp final_callValue.2).map₂ (fun _ => And.intro)
      (callValueBounds_iff_clauses.mp low))
/-- **`DeclaredCallValue`, whatever the fresh names spell**: the agreement that the final assembly takes where
`#callValue` is declared, at the component in front of the repaired charges and the landed potential. -/
theorem declaredCallValue (C : Contract) : RankCompose.DeclaredCallValue C
    (pair (pair (pair (front (arity C)) leading) calls) (FreshCallValue.refined C)) :=
  declaredCallValue_of_bounds C fun h rest res w rn sf sc declared =>
    front_final arity_front <| RankPotential.LexLift.callValueBounds_imp
      (fun _ low => RefinedPotential.transfer (by
        rintro ⟨_, _, eq | ⟨_, eq, _⟩⟩ <;> cases eq) low)
      (DeclaredCallValue.callValueBounds C h rest res w rn sf sc declared)
end Final

/-! ## Runs -/
/-- One function `name`, from a `uint` to a `uint`, and a struct `S`. -/
private def world (name : String) : Contract :=
  { vars := [], structs := [("S", "S")],
    funs := [(name, { params := [("uint", .prim .uint)], rets := [("uint", .prim .uint)], body := [] })] }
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
    (["#array", "S"], ["", "callRet ", "callRet ", "callRet "]),
    (["keccak256", "abi.encode"], ["", "hoist ", "hoist ", "callRet "])].all fun (fs, row) =>
  fs.all fun f => entries f == row.map (fun x => if x == "" then "" else x ++ f) ++ ["calls #sliceCopy"]

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.conditions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms conditions
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.final_callValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms final_callValue
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.leading_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms leading_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.front_dispatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms front_dispatch
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.declaredCallValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declaredCallValue
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.tail_enters' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms tail_enters
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.statement_hoists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms statement_hoists
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.Calm.inherits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Calm.inherits
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.copy_pays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms copy_pays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.loops_pay' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms loops_pay
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.default_quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms default_quiet
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.Front.inherits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Front.inherits
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.front_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms front_parts
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryResidual.front_enters' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms front_enters

end Solidity.ElabKnotLaws.RankClosed.EntryResidual
