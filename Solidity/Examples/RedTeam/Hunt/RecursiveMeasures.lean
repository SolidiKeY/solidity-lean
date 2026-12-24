import Solidity.Examples.TotalRecursion.Mutual
import Solidity.Examples.TotalRecursion.Sum

/-!
# Recursion hunt: decreasing measures

The target is the total layer of `Calculus/TotalRecursion/`: a `RecGroup` whose claim is accepted
by `Decreases` (over runs) or `Measured` (in the calculus). `Goals.recursiveDecreases` is proved,
so an accepted group's call returns; the cases below look for a claim that is accepted and wrong.
The older diamond without a measure does accept `⟨ spin(); ⟩ false`
(`RedTeam/Calculus/DiamondRecursion.lean`); that finding is not repeated here.

## Finding: `Decreases` reads a parameter where the body leaves it (`Sink`)

**Claim.** `Calculus/FunContract.lean:41`: "post" reads the parameters at the arguments' values, "so
the body may write its value return variables only (`writesRets`)".

**Culprit.** `RecGroup.Decreases` (`Calculus/TotalRecursion/Basic.lean`) has no `writesRets`
condition, and `RecGroup.Returns` evaluates `ensures` in the frame the body leaves.

**Witness.** `sink(n)` ends with `n = sink(0); return n;` and always returns 0. With `ensures r == n`
it has the run obligation (`sink_decreases`), hence the total claim (`sink_claim`), while
`z = sink(1);` leaves 0 in `z` (`sink_run`). `Measured` refuses it (`sink_not_measured`).
`Goals.recursiveDecreases` stays true, since it states `ensures` of that same final frame, and the
use rule `Measured.contract` does not take `Decreases`, so no `dl{ … }` formula is shown false here.

**Suggested fix.** Ask `writesRets` of the bodies in `Decreases`, or evaluate the parameters of
`ensures` where the function is entered.

## The six points

| Point | Case | Result |
|---|---|---|
| 1. equal measure | `stay`, any measure: `TotalRecursion/Refused.lean` | refused there |
| | `add(x, y)` by `x`, though it returns (`Sum.add_runs`) | `add_equal_refused` |
| 2. negative, wrapping | `add` by the checked `y - 1`, by the wrapping one | `add_negative_refused`, `add_wrap_refused` |
| | `under`, whose argument wraps, any measure | `under_refused` |
| 3. changed storage | `climb` raises `limit`, any measure | `climb_refused`, `climb_reads` |
| | `drain` lowers `left`, its measure | true: `drain_measured`, `drain_returns` |
| 4. mutual | `ping` lowers `n`, `pong` raises it, any measures | `ping_refused` |
| | `hop` lowers `n`, `skip` keeps it, both by `n`, though `skip(0)` returns | `hop_refused`, `skip_runs` |
| 5. `requires` fails | `trap(2)` calls `trap(1)`, smaller but outside `requires`, any measure | `trap_refused`, `trap_smaller` |
| 6. second call | `again(n)` after `again(n - 1)`, any measure | `again_refused` |
| | `nest(nest(n - 1))`, by the first call's `ensures` | true: `nest_measured`, `nest_returns` |

"Refused" is neither `Decreases` nor `Measured`; "any measure" is any length and any bound.
-/

namespace Solidity.HuntRecursiveMeasures

open Solidity.TotalRecursion
open Solidity.Examples.TotalRecursion (Decreasing)
open LoopMetrics (NatTuple)
open LoopLex (UIntTuple)
open scoped Scoped

/-! ## A frame at the least measure -/

/-- Nothing is below the least measure. -/
theorem not_lt_zeros : {n : Nat} → (v : NatTuple n) → ¬ NatTuple.Lt v (zeros n).toNat
  | 0, _, h => h
  | _ + 1, (_, vs), h => by
    cases h with
    | left _ _ h => exact Nat.not_lt_zero _ h
    | right _ h => exact not_lt_zeros vs h

/-- **Stuck**: a frame entered at the least measure may use no callee's contract, so one that
calls there has neither obligation, whether the function terminates or not. -/
theorem stuck {C : Contract} {ι : Type} {n : Nat} {F : RecGroup C ι n} {i : ι}
    {σ : State C (F.ps i)} (hr : holds σ (F.requires i)) (h0 : F.rank i σ = (zeros n).toNat)
    {Γ Γ' : Ctx} (ret : CallRet Γ (F.rs i) Γ')
    (hrun : Prog.run (ret.enterT σ).st (F.body i (fun _ => 0) fun _ _ => Prog.recBase) =
      .error .exhausted) :
    ¬ F.Decreases ∧ ∀ μ, ¬ F.Measured μ := by
  constructor
  · intro h
    obtain ⟨o, ho, _⟩ := h.frame i (fun _ => 0) (fun _ _ => Prog.recBase) σ hr
      (fun j τ _ hl => absurd (h0 ▸ hl) (not_lt_zeros _)) ret
    rw [hrun] at ho
    cases ho
  · intro μ h
    obtain ⟨xs, hx, he⟩ := h.defined.read hr
    have hc := h.frame i (fun _ => 0) (fun _ _ => diverges) xs fun j =>
      ⟨fun _ τ hτ => by
        obtain ⟨ys, hy, _⟩ := h.defined.read hτ.1
        have hl := (holds_below τ _ xs hy).1 hτ.2
        rw [he, h0] at hl
        exact absurd hl (not_lt_zeros _), by cases μ j <;> rfl, rfl⟩
    obtain ⟨o, ho, _⟩ := (h.unbounded i (fun _ => 0) (fun _ _ => diverges)
      (fun _ _ => Prog.recBase) fun _ => .bottom).returns (hc.1 ret σ ⟨hr, holds_equals σ _ hx⟩)
    rw [hrun] at ho
    cases ho

/-! ## `add`, which terminates, at other measures -/

section Add
local instance : InContract := ⟨Decreasing⟩

/-- `add(x, y)`, measured by `m`. -/
def AddBy (m : LoopMetrics Decreasing [.val .uint, .val .uint] 1) : RecGroup Decreasing Unit 1 :=
  { Examples.TotalRecursion.Sum.Add with measure := fun _ => m }

/-- A frame of `add` at `x` and `y`. -/
def addAt (x y : PrimTy.uint.Denote) : State Decreasing [.val .uint, .val .uint] :=
  ((State.init Decreasing).push (t := .val .uint) x).push (t := .val .uint) y

/-- `x`. -/
def first : LoopMetrics Decreasing [.val .uint, .val .uint] 1 :=
  .cons (.simple (.local (.there .here))) .nil

/-- (1) `x` is equal at the call. -/
theorem add_equal_refused : ¬ (AddBy first).Decreases ∧ ∀ μ, ¬ (AddBy first).Measured μ :=
  stuck (i := ()) (σ := addAt ⟨0, rfl⟩ ⟨1, rfl⟩) ⟨rfl, rfl⟩ rfl (Γ := [])
    (.val .uint (.user "r") none) rfl

/-- `y - 1`, checked. -/
def minusOne : LoopMetrics Decreasing [.val .uint, .val .uint] 1 :=
  .cons (.binop .sub rfl rfl (.simple (.local .here)) (.simple (.lit 1 rfl))) .nil

/-- `y - 1`, as in `unchecked`. -/
def minusOneW : LoopMetrics Decreasing [.val .uint, .val .uint] 1 :=
  .cons (.binop .subW rfl rfl (.simple (.local .here)) (.simple (.lit 1 rfl))) .nil

/-- (2) `y - 1` is negative at `y == 0`: no value, so no obligation. -/
theorem add_negative_refused : ¬ (AddBy minusOne).Decreases ∧ ∀ μ, ¬ (AddBy minusOne).Measured μ := by
  have hd : ¬ (AddBy minusOne).Defined := fun h => by
    obtain ⟨_, hv, _⟩ := h () (addAt ⟨0, rfl⟩ ⟨0, rfl⟩) ⟨rfl, rfl⟩
    cases hv
  exact ⟨fun h => hd h.defined, fun _ h => hd h.defined⟩

/-- (2) The wrapping `y - 1` goes from 0 up to `2 ^ 256 - 1` at the last call. -/
theorem add_wrap_refused : ¬ (AddBy minusOneW).Decreases ∧ ∀ μ, ¬ (AddBy minusOneW).Measured μ :=
  stuck (i := ()) (σ := addAt ⟨0, rfl⟩ ⟨1, rfl⟩) ⟨rfl, rfl⟩ rfl (Γ := [])
    (.val .uint (.user "r") none) rfl

/-- The measure of `add(0, 1)` and of the call `add(0, 0)` it makes. -/
theorem add_wraps : (AddBy minusOneW).rank () (addAt ⟨0, rfl⟩ ⟨1, rfl⟩) = (0, ()) ∧
    (AddBy minusOneW).rank () (addAt ⟨0, rfl⟩ ⟨0, rfl⟩) = (2 ^ 256 - 1, ()) := ⟨rfl, rfl⟩

end Add

/-- The hunted functions. -/
def Hunted : Contract := contract!{
  uint limit;
  uint left;
  function under(uint n) returns (uint r) { uint p = 0; unchecked { p = n - 1; } return under(p); }
  function climb(uint i) returns (uint r) {
    if (i >= limit) { return 0; } limit = limit + 1; return climb(i + 1);
  }
  function drain(uint k) returns (uint r) {
    if (left == 0) { return 0; } left = left - 1; return drain(k);
  }
  function ping(uint n) returns (uint r) { if (n == 0) { return 0; } return pong(n - 1); }
  function pong(uint n) returns (uint r) { return ping(n + 1); }
  function hop(uint n) returns (uint r) { if (n == 0) { return 0; } return skip(n - 1); }
  function skip(uint n) returns (uint r) { return hop(n); }
  function trap(uint n) returns (uint r) {
    if (n == 0) { return 0; } if (n == 1) { return trap(1); } return trap(n - 1);
  }
  function again(uint n) returns (uint r) {
    if (n == 0) { return 0; } uint a = again(n - 1); return again(n);
  }
  function nest(uint n) returns (uint r) {
    if (n == 0) { return 0; } uint a = nest(n - 1); return nest(a);
  }
  function sink(uint n) returns (uint r) { if (n == 0) { return 0; } n = sink(0); return n; }
}

local instance : InContract := ⟨Hunted⟩

def underCall := sol{ uint z = under(3); }
def climbCall := sol{ uint z = climb(0); }
def drainCall := sol{ uint z = drain(0); }
def pingCall := sol{ uint z = ping(1); }
def hopCall := sol{ uint z = hop(1); }
def trapCall := sol{ uint z = trap(2); }
def againCall := sol{ uint z = again(1); }
def nestCall := sol{ uint z = nest(2); }
def sinkCall := sol{ uint z = sink(1); }

/-! ## Groups of `f(uint n)` -/

/-- A body of a function `f(uint) returns (uint)`, its pre- and postcondition, and its partial
contract, which an exhausted run meets. -/
local macro "Body" : term => `(Prog Hunted [.val .uint, .val .uint] [.val .uint, .val .uint])
local macro "Pre" : term => `(Fml Hunted [.val .uint])
local macro "Post" : term => `(Fml Hunted ([.val .uint] ++ (Olds ++ [.val .uint])))
local macro "Box" : term => `(RecContract (C := Hunted) (ps := [.val .uint]) (rs := [.val .uint]))
local macro "Always" : term => `((Fml.tt : Pre))
local macro "Anything" : term => `((Fml.tt : Post))
local macro "Never" : term => `((Fml.not Fml.tt : Post))

abbrev Measure (k : Nat) : Type := LoopMetrics Hunted [.val .uint] k

/-- The parameter. -/
abbrev param : Val Hunted [.val .uint] .uint := .simple (.local .here)

/-- A group of such functions, with one contract. -/
abbrev Group {ι : Type} {k : Nat} (funs : List ι) (hf : ∀ i, i ∈ funs)
    (body : ι → (ι → Nat) → (ι → Unit → Body) → Body) (req : Pre) (ens : Post) (m : ι → Measure k)
    (b : NatTuple k := words k) : RecGroup Hunted ι k :=
  { ps := fun _ => [.val .uint], rs := fun _ => [.val .uint], body, requires := fun _ => req
    ensures := fun _ => ens, measure := m, bound := b, funs, complete := hf }

/-- One function. -/
abbrev One {k : Nat} (body : (Unit → Nat) → (Unit → Unit → Body) → Body) (req : Pre) (ens : Post)
    (m : Measure k) (b : NatTuple k := words k) : RecGroup Hunted Unit k :=
  Group [()] (fun _ => List.mem_singleton.2 rfl) (fun _ => body) req ens (fun _ => m) b

/-- A frame of `f(n)`, on fresh storage. -/
def at1 (n : PrimTy.uint.Denote) : State Hunted [.val .uint] :=
  (State.init Hunted).push (t := .val .uint) n

/-- What a run returns. -/
def result {Γ : Ctx} {H : HTy} : TRes (Out Hunted H (.val .uint :: Γ)) → Option Int
  | .ok o => some o.st.env.1.1
  | .error _ => none

/-- A frame that keeps a partial contract keeps it at every depth. If that contract is
`ensures false` and is met somewhere in `requires`, no measure has either obligation. -/
theorem never {k : Nat} {body : (Unit → Nat) → (Unit → Unit → Body) → Body} {req : Pre} {ens : Post} (m : Measure k)
    (b : NatTuple k) {μ : Mutability} {q : Pre} (σ : State Hunted [.val .uint])
    (hr : holds σ req) (hq : holds σ q)
    (h : ∀ D, Box μ (recUnroll Prog.recBase (fun n t => body (fun _ => n) fun _ => t) D)
      q Never) :
    ¬ (One body req ens m b).Decreases ∧ ∀ μ, ¬ (One body req ens m b).Measured μ :=
  (One body req ens m b).refused (i := ()) (Γ := []) (.val .uint (.user "r") none) σ hr hq h

/-- `frame_by ih => tac`: a frame's contract, its obligation by `tac`, the rest by its syntax. -/
macro "frame_by " ih:ident " => " tac:tacticSeq : tactic => `(tactic| (
  refine ⟨FunContract.forall_val ?_, ?_, rfl⟩
  · apply FunContract.ofValidCtx [.user "n"]
    ($tac)
  · repeat first | exact ($ih).2.1 | exact rfl | refine Bool.and_eq_true_iff.2 ⟨?_, ?_⟩))

/-- `calls_by ih`: the obligation of a frame with one call on each path, the calls by `ih`. -/
macro "calls_by " ih:ident : tactic => `(tactic| (
  sol_symex_rec
  all_goals first
    | (rec_contract $ih
       all_goals (sol_symex; sol_close))
    | sol_close))

/-- `calls_by first then ih`: of a frame with two calls on one path, by a contract each. -/
macro "calls_by " first:ident " then " ih:ident : tactic => `(tactic| (
  sol_symex_rec
  case h₁ => sol_close
  case h₂ =>
    rec_contract $first
    case pre => sol_symex; sol_close
    case post =>
      sol_symex_rec
      rec_contract $ih
      all_goals (sol_symex; sol_close)))

variable {k : Nat} (m : Measure k) (b : NatTuple k)

/-! ## (2) An argument that wraps -/

/-- `under`, measured by any `m`. -/
def Under : RecGroup Hunted Unit k :=
  One (rec_frame% underCall "under" ["under" ↦ ()]) Always Anything m b

/-- `under` returns at no depth. -/
theorem under_refused : ¬ (Under m b).Decreases ∧ ∀ μ, ¬ (Under m b).Measured μ :=
  never m b (μ := .pure) (q := Always) (at1 ⟨3, rfl⟩) trivial trivial
    (RecContract.unroll fun n t ih => by frame_by ih => calls_by ih)

/-! ## (3) A measure in storage -/

/-- `climb`, measured by any `m`. -/
def Climb : RecGroup Hunted Unit k :=
  One (rec_frame% climbCall "climb" ["climb" ↦ ()]) Always Anything m b

/-- A frame of `climb(i)` where `limit` is `l`. -/
def limited (l i : PrimTy.uint.Denote) : State Hunted [.val .uint] :=
  match Prog.run ((State.init Hunted).push (t := .val .uint) l |>.push (t := .val .uint) i)
      (.cons (.assign (.root "limit" rfl) (.val (.simple (.local (.there .here))))) .nil) with
  | .ok o => { (at1 i) with storage := o.st.storage }
  | .error _ => at1 i

/-- Below `limit`, `climb` returns at no depth. -/
theorem climb_refused : ¬ (Climb m b).Decreases ∧ ∀ μ, ¬ (Climb m b).Measured μ :=
  never m b (μ := .nonpayable) (q := cdlIn![uint i]{ i < limit }) (limited ⟨5, rfl⟩ ⟨0, rfl⟩)
    trivial rfl (RecContract.unroll fun n t ih => by frame_by ih => calls_by ih)

/-- `limit - i`. -/
def gap : Measure 1 := .cons (.binop .sub rfl rfl (.read (.root "limit" rfl)) param) .nil

/-- `climb(0)` at `limit == 5`: the measure is 5 where it is entered, 6 if read after the write, and
5 at the call. The call is smaller than the changed reading, and equal to the one that counts. -/
theorem climb_reads :
    LoopMetrics.eval (limited ⟨5, rfl⟩ ⟨0, rfl⟩) gap = .ok (5, ()) ∧
    LoopMetrics.eval (limited ⟨6, rfl⟩ ⟨0, rfl⟩) gap = .ok (6, ()) ∧
    LoopMetrics.eval (limited ⟨6, rfl⟩ ⟨1, rfl⟩) gap = .ok (5, ()) := ⟨rfl, rfl, rfl⟩

/-- `drain`, measured by the storage it lowers. -/
def Drain : RecGroup Hunted Unit 1 :=
  One (rec_frame% drainCall "drain" ["drain" ↦ ()]) cdlIn![uint k]{ left <= 100 }
    cdlIn![uint k, old, oldNet, uint r]{ left == 0 } (.cons (.read (.root "left" rfl)) .nil)

theorem drain_measured : Drain.Measured fun _ => .nonpayable where
  defined _ σ _ := ⟨_, rfl, inBox_words σ (.cons (.read (.root "left" rfl)) .nil) rfl⟩
  frame _ d t r ih := by
    replace ih := ih ()
    dsimp only [Drain, One, Group, below, equals, Val.lower] at ih ⊢
    frame_by ih =>
      at_literals sol_symex_rec
      case h₁ => sol_close
      case h₂ =>
        rec_contract ih
        all_goals (at_literals sol_symex; sol_close)
  unbounded _ d s t h := by
    dsimp only [Drain, One, Group] at h ⊢
    unbounded h

/-- `drain` returns with `left == 0`, at any depth above the value of `left`. -/
theorem drain_returns (σ : State Hunted [.val .uint]) (h : holds σ (Drain.requires ())) (D : Nat)
    (hw : weight Drain.bound (Drain.rank () σ) < D) :
    Drain.Returns () (Drain.callBody D () ()) σ :=
  drain_measured.returns () D σ h hw

/-! ## (4) Mutual recursion -/

/-- `ping` and `pong`, measured by any `m`. -/
def Ping (m : Bool → Measure k) : RecGroup Hunted Bool k :=
  Group [true, false] (by decide) (fun
    | true => rec_frame% pingCall "ping" ["ping" ↦ true, "pong" ↦ false]
    | false => rec_frame% pingCall "pong" ["ping" ↦ true, "pong" ↦ false])
    Always Anything m b

/-- `ping`'s unrolling: each call of `pong` opens its own. -/
theorem ping_callBody (m : Bool → Measure k) (D : Nat) :
    (Ping b m).callBody D true = fun _ => recUnroll Prog.recBase (fun n t =>
      (Ping b m).body true (fun | true => n | false => D) (fun
        | true => t
        | false => fun _ => recUnroll Prog.recBase (fun n' t' => (Ping b m).body false
            (fun | true => n | false => n') (fun | true => t | false => t')) D)) D := rfl

/-- `pong(n)` calls `ping(n + 1)`: it does not return if `ping` does not above 0. -/
theorem pong_frame (m : Bool → Measure k) (n n' : Nat) (t t' : Unit → Body)
    (ih : Box .pure (t ()) cdlIn![uint n]{ n > 0 } Never) :
    Box .pure ((Ping b m).body false (fun | true => n | false => n')
      (fun | true => t | false => t')) Always Never := by
  dsimp only [Ping, Group]
  frame_by ih => calls_by ih

/-- `ping(n)`, `n > 0`, calls `pong(n - 1)`: it does not return if `pong` does not. -/
theorem ping_frame (m : Bool → Measure k) (n n' : Nat) (t t' : Unit → Body)
    (ih : Box .pure (t' ()) Always Never) :
    Box .pure ((Ping b m).body true (fun | true => n | false => n')
      (fun | true => t | false => t')) cdlIn![uint n]{ n > 0 } Never := by
  dsimp only [Ping, Group]
  frame_by ih => calls_by ih

/-- `ping(1)` returns at no depth. -/
theorem ping_refused (m : Bool → Measure k) :
    ¬ (Ping b m).Decreases ∧ ∀ μ, ¬ (Ping b m).Measured μ :=
  (Ping b m).refused (i := true) (Γ := []) (.val .uint (.user "r") none) (at1 ⟨1, rfl⟩) trivial
    (μ := .pure) (req := cdlIn![uint n]{ n > 0 }) rfl fun D => by
      rw [ping_callBody]
      exact RecContract.unroll (fun n t ih => ping_frame b m n D t _
        (RecContract.unroll (fun n' t' _ => pong_frame b m n n' t t' ih) D)) D

/-- `hop` and `skip`, both measured by `n`: `hop` lowers it, `skip` keeps it. -/
def Hop : RecGroup Hunted Bool 1 :=
  Group [true, false] (by decide) (fun
    | true => rec_frame% hopCall "hop" ["hop" ↦ true, "skip" ↦ false]
    | false => rec_frame% hopCall "skip" ["hop" ↦ true, "skip" ↦ false])
    Always Anything fun _ => .cons param .nil

theorem hop_refused : ¬ Hop.Decreases ∧ ∀ μ, ¬ Hop.Measured μ :=
  stuck (i := false) (σ := at1 ⟨0, rfl⟩) trivial rfl (Γ := []) (.val .uint (.user "r") none) rfl

/-- `skip(0)` returns 0, three frames deep. -/
theorem skip_runs : result (Prog.run ((CallRet.val (Γ := []) .uint (.user "r") none).enterT
    (at1 ⟨0, rfl⟩)).st (Hop.callBody 3 false ())) = some 0 := by decide +kernel

/-! ## (5) A call outside `requires` -/

/-- `trap`, `requires n != 1`, measured by any `m`. -/
def Trap : RecGroup Hunted Unit k :=
  One (rec_frame% trapCall "trap" ["trap" ↦ ()]) cdlIn![uint n]{ n != 1 } Anything m b

/-- Above 0, `trap` returns at no depth. -/
theorem trap_refused : ¬ (Trap m b).Decreases ∧ ∀ μ, ¬ (Trap m b).Measured μ :=
  never m b (μ := .pure) (q := cdlIn![uint n]{ n > 0 }) (at1 ⟨2, rfl⟩) nofun rfl
    (RecContract.unroll fun n t ih => by frame_by ih => calls_by ih)

/-- The call `trap(1)` of `trap(2)` is at a smaller `n`, and outside `requires`. -/
theorem trap_smaller :
    NatTuple.Lt ((Trap (.cons param .nil) (words 1)).rank () (at1 ⟨1, rfl⟩))
      ((Trap (.cons param .nil) (words 1)).rank () (at1 ⟨2, rfl⟩)) ∧
    ¬ holds (at1 ⟨1, rfl⟩) ((Trap m b).requires ()) :=
  ⟨.left _ _ (show 1 < 2 by decide), fun h => h rfl⟩

/-! ## (6) A second call, after the first returned -/

/-- `again`, measured by any `m`. -/
def Again : RecGroup Hunted Unit k :=
  One (rec_frame% againCall "again" ["again" ↦ ()]) Always Anything m b

/-- Its frame keeps `ensures true`: no call panics. -/
theorem again_quiet (n : Nat) (t : Unit → Body) (ih : Box .pure (t ()) Always Anything) :
    Box .pure ((Again m b).body () (fun _ => n) fun _ => t) Always Anything := by
  dsimp only [Again, One, Group]
  frame_by ih => calls_by ih then ih

/-- Its first call may return, by `ensures true`; the second does not. -/
theorem again_frame (n : Nat) (t : Unit → Body) (quiet : Box .pure (t ()) Always Anything)
    (ih : Box .pure (t ()) cdlIn![uint n]{ n > 0 } Never) :
    Box .pure ((Again m b).body () (fun _ => n) fun _ => t) cdlIn![uint n]{ n > 0 }
      Never := by
  dsimp only [Again, One, Group]
  frame_by ih => calls_by quiet then ih

/-- Above 0, `again` returns at no depth. -/
theorem again_refused : ¬ (Again m b).Decreases ∧ ∀ μ, ¬ (Again m b).Measured μ :=
  never m b (μ := .pure) (q := cdlIn![uint n]{ n > 0 }) (at1 ⟨1, rfl⟩) trivial rfl fun D =>
    (recUnroll_induct (fun p : Body => Box .pure p Always Anything ∧
        Box .pure p cdlIn![uint n]{ n > 0 } Never)
      ⟨RecContract.base .., RecContract.base ..⟩
      (fun n t ih => ⟨again_quiet m b n t ih.1, again_frame m b n t ih.1 ih.2⟩) D).2

/-- `nest`, which returns 0, measured by `n`. -/
def Nest : RecGroup Hunted Unit 1 :=
  One (rec_frame% nestCall "nest" ["nest" ↦ ()]) cdlIn![uint n]{ n <= 100 }
    cdlIn![uint n, old, oldNet, uint r]{ r == 0 } (.cons param .nil)

/-- The second call, `nest(a)`, is at a smaller `a` by the first one's `ensures`. -/
theorem nest_measured : Nest.Measured fun _ => .pure where
  defined _ σ _ := ⟨_, rfl, inBox_words σ (.cons param .nil) rfl⟩
  frame _ d t r ih := by
    replace ih := ih ()
    dsimp only [Nest, One, Group, below, equals, Val.lower] at ih ⊢
    frame_by ih =>
      at_literals sol_symex_rec
      case h₁ => sol_close
      case h₂ =>
        rec_contract ih
        case pre => at_literals sol_symex; sol_close
        case post =>
          at_literals sol_symex_rec
          rec_contract ih
          all_goals (at_literals sol_symex; sol_close)
  unbounded _ d s t h := by
    dsimp only [Nest, One, Group] at h ⊢
    unbounded h

/-- `nest` returns 0, at the depth of a source call. -/
theorem nest_returns (σ : State Hunted [.val .uint]) (h : holds σ (Nest.requires ())) :
    Nest.Returns () (Nest.callBody recDepth () ()) σ := by
  refine nest_measured.returns () recDepth σ h ?_
  have h : σ.env.1.1 ≤ 100 := of_decide_eq_true (Option.some.inj h)
  show σ.env.1.1.toNat * 1 + 0 < 1024
  omega

/-! ## (7) A parameter the body assigns: the finding -/

/-- `sink`, `ensures r == n`, measured by `n`. -/
def Sink : RecGroup Hunted Unit 1 :=
  One (rec_frame% sinkCall "sink" ["sink" ↦ ()]) cdlIn![uint n]{ true }
    cdlIn![uint n, old, oldNet, uint r]{ r == n } (.cons param .nil)

/-- A branch not taken. -/
theorem run_else {C : Contract} {Γ Γ₁ : Ctx} {σ : State C Γ} {c : Val C Γ .bool}
    {P : Prog C Γ Γ₁} {Q : Prog C Γ Γ} {o : Out C σ.H Γ} (hc : c.evalT σ = .ok false)
    (h : Prog.run σ Q = .ok o) : Stmt.run σ (.ite c P Q) = .ok o := by
  show (c.evalT σ >>= fun v => _) = _
  rw [hc]
  show (Prog.run σ Q).map (fun o => (⟨o.st.drop Q.ext, o.ext⟩ : Out C σ.H Γ)) = _
  rw [h, Ext.self_eq_refl Q.ext]
  rfl

/-- A block that keeps its context. -/
theorem run_block {C : Contract} {Γ : Ctx} {σ : State C Γ} {P : Prog C Γ Γ} {o : Out C σ.H Γ}
    (h : Prog.run σ P = .ok o) : Stmt.run σ (.block P) = .ok o := by
  show (Prog.run σ P).map (fun o => (⟨o.st.drop P.ext, o.ext⟩ : Out C σ.H Γ)) = _
  rw [h, Ext.self_eq_refl P.ext]
  rfl

/-- A statement, then the rest. -/
theorem run_then {C : Contract} {Γ Γ₁ Γ₂ : Ctx} {σ : State C Γ} {s : Stmt C Γ Γ₁}
    {P : Prog C Γ₁ Γ₂} {o : Out C σ.H Γ₁} {o' : Out C o.st.H Γ₂} (h : Stmt.run σ s = .ok o)
    (h' : Prog.run o.st P = .ok o') : Prog.run σ (.cons s P) = .ok ⟨o'.st, o.ext.trans o'.ext⟩ := by
  rw [Prog.run_cons_ok h, h']
  rfl

/-- A recursive call, from its body's run. -/
theorem run_callRec {C : Contract} {Γ Γ' ps rs : Ctx} (f : Name) (d : Nat) {args : Args C Γ ps}
    {ret : CallRet Γ rs Γ'} {σ : State C Γ} {a : TEnv C σ.H ps}
    {b : Unit → Prog C (rs ++ ps) (rs ++ ps)} (ha : args.evalT σ = .ok a)
    {o} (h : Prog.run (ret.enterT (σ.withEnv a)).st (b ()) = .ok o) :
    Stmt.run σ (.callRec f d args ret b) = .ok ⟨o.st.withEnv
      (ret.leaveT (TEnv.wk ((ret.enterT (σ.withEnv a)).ext.trans o.ext) Γ σ.env)
        (TEnv.take rs (TEnv.drop (b ()).ext o.st.env))),
      (ret.enterT (σ.withEnv a)).ext.trans o.ext⟩ := by
  show TRun.call args ret (b ()).ext (b ()).runR σ = _
  rw [TRun.call_eq, ha]
  show TRun.callFrom ret _ _ σ _ = _
  unfold TRun.callFrom
  rw [show (b ()).runR _ = _ from h]
  rfl

/-- The run obligation holds: at the end, `r` and `n` are both what `sink(0)` returned. -/
theorem sink_decreases : Sink.Decreases where
  defined _ σ _ := ⟨_, rfl, inBox_words σ (.cons param .nil) rfl⟩
  frame _ d t σ _ ih := by
    intro Γ Γ' ret
    have main : ∃ o, Prog.run ((CallRet.val (Γ := []) .uint (.user "r") none).enterT σ).st
        (Sink.body () d t) = .ok o ∧
        holds ((o.st.drop (Sink.body () d t).ext).withOlds (Sink.rs ()) σ.net σ.storage)
          (Sink.ensures ()) := by
      rcases σ with ⟨st, H, hp, ⟨n, ⟨⟩⟩, net, sb, tx⟩
      by_cases h : n = ⟨0, rfl⟩
      · subst h
        exact ⟨_, rfl, rfl⟩
      · have hlt : NatTuple.Lt (Sink.rank () ⟨st, H, hp, (⟨0, rfl⟩, ()), net, sb, tx⟩)
            (Sink.rank () ⟨st, H, hp, (n, ()), net, sb, tx⟩) := by
          refine Prod.Lex.left _ _ ?_
          show 0 < n.1.toNat
          have := PrimTy.uint_nonneg n
          have : n.1 ≠ 0 := fun h' => h (Subtype.ext h')
          omega
        obtain ⟨o, ho, _⟩ := ih () ⟨st, H, hp, (⟨0, rfl⟩, ()), net, sb, tx⟩ trivial hlt
          (.val (Γ := [.val .uint, .val .uint]) .uint (.fresh "se" 2) (some (.there .here)))
        have hs := run_callRec (σ := (⟨st, H, hp, (n, ()), net, sb, tx⟩ :
          State Hunted [.val .uint]).push (t := .val .uint) ⟨0, rfl⟩)
          "sink" (d ()) (args := Args.nil.snoc .uint (.fresh "se" 1) (.simple (.lit 0 rfl)))
          (b := t ()) rfl ho
        have hc : (Val.binop .eqB rfl rfl (.simple (.local (.there .here)))
            (.simple (.lit 0 rfl)) : Val Hunted [.val .uint, .val .uint] .bool).evalT
            ((⟨st, H, hp, (n, ()), net, sb, tx⟩ : State Hunted [.val .uint]).push
              (t := .val .uint) ⟨0, rfl⟩) = .ok false :=
          congrArg Except.ok (decide_eq_false fun h' => h (Subtype.ext h'))
        have hset : ∀ X : State Hunted [.val .uint, .val .uint], ∃ o, Prog.run X
            (.cons (.assignLocal .here (.simple (.local (.there .here)))) .nil) = .ok o ∧
              o.st.env.1 = o.st.env.2.1 := fun X => ⟨_, rfl, rfl⟩
        obtain ⟨o', ho', hq⟩ := hset _
        have hens : ∀ (e : Ext [.val .uint, .val .uint] [.val .uint, .val .uint])
            (X : State Hunted [.val .uint, .val .uint]), X.env.1 = X.env.2.1 →
            holds ((X.drop e).withOlds (Sink.rs ()) net st) (Sink.ensures ()) := fun e X h => by
          rw [Ext.self_eq_refl e]
          exact (holds_eq_of_eval (a := Tm.pvV .here) (b := Tm.pvV (.there (.there (.there .here))))
            (x := X.env.1) (y := X.env.2.1) rfl rfl).2 h
        refine ⟨_, run_then (run_block (run_then (run_else hc (run_then hs ho')) (Prog.run_nil _)))
          (Prog.run_nil _), hens _ _ hq⟩
    cases ret with
    | val => exact main
    | rets bs =>
      cases bs with
      | snoc bs q x => cases bs; exact main

/-- The claim is about the source: `uint z = sink(1);` runs the group's body. -/
theorem sink_source : sinkCall = .cons (.declLocal .uint (.user "z") none) (.cons (.callRec "sink"
    recDepth (Args.nil.snoc .uint (.fresh "se" 1) (.simple (.lit 1 rfl)))
    (.val .uint (.fresh "se" 2) (some .here)) (Sink.callBody recDepth ())) .nil) := by
  have h : ∀ D, Sink.callBody D () = fun _ => recUnroll Prog.recBase
      (fun n t => Sink.body () (fun _ => n) fun _ => t) D := fun _ => rfl
  rw [h]
  rfl

/-- The accepted claim: `sink` returns with `r == n`. -/
theorem sink_claim (σ : State Hunted [.val .uint]) (D : Nat)
    (hw : weight Sink.bound (Sink.rank () σ) < D) : Sink.Returns () (Sink.callBody D () ()) σ :=
  sink_decreases.returns () D σ trivial hw

/-- `z = sink(1);` leaves 0 in `z`, not the argument 1. -/
theorem sink_run : result (Stmt.run (at1 ⟨7, rfl⟩) (.callRec "sink" 2
    (Args.nil.snoc .uint (.fresh "se" 1) (.simple (.lit 1 rfl)))
    (.val .uint (.fresh "se" 2) (some .here)) (Sink.callBody 2 ()))) = some 0 := by decide +kernel

/-- The calculus obligation refuses a body that writes its parameter. -/
theorem sink_not_measured : ∀ μ, ¬ Sink.Measured μ := fun μ h =>
  absurd (h.within () (fun _ => 0) (fun _ _ => Prog.recBase) fun _ => ⟨by cases μ () <;> rfl, rfl⟩).2 (by decide)

/-! ## Axioms -/

/-- Every result of this file. -/
def results := And.intro add_equal_refused <| And.intro add_negative_refused <|
  And.intro add_wrap_refused <| And.intro add_wraps <| And.intro @under_refused <|
  And.intro @climb_refused <| And.intro climb_reads <| And.intro drain_returns <|
  And.intro @ping_refused <| And.intro hop_refused <| And.intro skip_runs <|
  And.intro @trap_refused <| And.intro @trap_smaller <| And.intro @again_refused <|
  And.intro nest_returns <| And.intro sink_source <| And.intro sink_claim <|
  And.intro sink_run sink_not_measured

/-- info: 'Solidity.HuntRecursiveMeasures.results' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms results

end Solidity.HuntRecursiveMeasures
