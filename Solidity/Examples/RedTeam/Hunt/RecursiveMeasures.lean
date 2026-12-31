import Solidity.Examples.TotalRecursion.Mutual
import Solidity.Examples.TotalRecursion.Sum

/-!
# Recursion hunt: decreasing measures

The target is the total layer of `Calculus/TotalRecursion/`: a `RecGroup` whose claim is accepted
by `Decreases` (over runs) or `Measured` (in the calculus). The diamond without a measure accepts
`⟨ spin(); ⟩ false`: that is `RedTeam/Calculus/DiamondRecursion.lean`, not repeated here.

## Finding: `Decreases` reads a parameter where the body leaves it (`Sink`)

A gap between two readings of a specification, not a false theorem.

**Expected.** The use rules read "post" at the arguments' values, "so the body may write its value
return variables only (`writesRets`)" (`Calculus/FunContract.lean:41`); `Measured` asks for that.

**Found.** `RecGroup.Decreases` has no such condition, and `RecGroup.Returns` evaluates `ensures` in
the frame the body leaves. `TotalSpecs/Log2.lean` (`log2_writes_param`) records it for `TotalSpec`.

**Witness.** For `n` other than 0, `sink(n)` runs `n = sink(0); return n;`. `Decreases` accepts it
with `ensures r == n` (`sink_decreases`, `sink_claim`), while `z = sink(1);`, unrolled to depth 2,
leaves 0 in `z` (`sink_run`); `Measured` refuses it (`sink_not_measured`). `recursiveDecreases`
stays true, as it states `ensures` of that final frame, and `Measured.contract` does not take
`Decreases`: no false `dl{ … }` formula is derived here.

**Suggested fix.** Ask `writesRets` in `Decreases`, or read `ensures`' parameters at entry.

## The six points ("refused": neither obligation; "any": at every length and bound)

| Point | Case | Result |
|---|---|---|
| 1. equal | `stay`, any measure | refused in `TotalRecursion/Refused.lean` |
| | `add(x, y)` by `x`, though it returns (`Sum.add_runs`) | `add_equal_refused` |
| 2. negative, wrapping | `add` by `y - 1`, checked and wrapping | `add_negative_refused`, `add_wrap_refused` |
| 3. changed storage | `climb` raises `limit`, any measure | `climb_refused`, `climb_reads` |
| | `drain` lowers `left`, its measure | true: `drain_measured` |
| 4. mutual | `ping` lowers `n`, `pong` raises it, any measures | `ping_refused` |
| | `hop` lowers `n`, `skip` keeps it, both by `n` | `hop_refused`, though `skip_runs` |
| 5. `requires` | `trap(2)` calls `trap(1)`: smaller, but outside | `trap_refused` (any), `trap_smaller` |
| 6. second call | `again(n)` after `again(n - 1)`, any measure | `again_refused` |
| | `nest(nest(n - 1))`, by the first call's `ensures` | true: `nest_measured` |

A true case returns where its precondition holds and its measure weighs less than the depth
(`Measured.returns`).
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
        have ⟨_, hy, _⟩ := h.defined.read hτ.1
        exact absurd (h0 ▸ he ▸ (holds_below τ _ xs hy).1 hτ.2) (not_lt_zeros _), by cases μ j <;> rfl, rfl⟩
    obtain ⟨o, ho, _⟩ := (h.unbounded i (fun _ => 0) (fun _ _ => diverges)
      (fun _ _ => Prog.recBase) fun _ => .bottom).returns (hc.1 ret σ ⟨hr, holds_equals σ _ hx⟩)
    rw [hrun] at ho
    cases ho

/-! ## `add`, which terminates, at other measures -/

section
local instance : InContract := ⟨Decreasing⟩

/-- `add(x, y)`, measured by `m`. -/
abbrev AddBy (m : LoopMetrics Decreasing [.val .uint, .val .uint] 1) : RecGroup Decreasing Unit 1 :=
  { Examples.TotalRecursion.Sum.Add with measure := fun _ => m }

/-- `add`, measured by `x`. -/
def AddSame : RecGroup Decreasing Unit 1 := AddBy (.cons (.simple (.local (.there .here))) .nil)

/-- A frame of `add` at `x` and `y`. -/
def addAt (x y : PrimTy.uint.Denote) : State Decreasing [.val .uint, .val .uint] :=
  ((State.init Decreasing).push (t := .val .uint) x).push (t := .val .uint) y

/-- (1) `x` is equal at the call. -/
theorem add_equal_refused : ¬ AddSame.Decreases ∧ ∀ μ, ¬ AddSame.Measured μ :=
  stuck (i := ()) (σ := addAt ⟨0, rfl⟩ ⟨1, rfl⟩) ⟨rfl, rfl⟩ rfl (Γ := [])
    (.val .uint (.user "r") none) rfl

/-- `add`, measured by `y - 1`: checked, or wrapping as in `unchecked`. -/
def AddLess (wraps : Bool) : RecGroup Decreasing Unit 1 := AddBy (.cons (.binop
  (if wraps then .subW else .sub) (by cases wraps <;> rfl) (by cases wraps <;> rfl)
  (.simple (.local .here)) (.simple (.lit 1 rfl))) .nil)

/-- (2) `y - 1` is negative at `y == 0`: no value, so no obligation. -/
theorem add_negative_refused :
    ¬ (AddLess false).Decreases ∧ ∀ μ, ¬ (AddLess false).Measured μ := by
  have hd : ¬ (AddLess false).Defined := fun h => by
    obtain ⟨_, hv, _⟩ := h () (addAt ⟨0, rfl⟩ ⟨0, rfl⟩) ⟨rfl, rfl⟩
    cases hv
  exact ⟨(hd ·.defined), fun _ h => hd h.defined⟩

/-- (2) The wrapping `y - 1` goes from 0 at `add(0, 1)` up to `2 ^ 256 - 1` at its call. -/
theorem add_wrap_refused : (¬ (AddLess true).Decreases ∧ ∀ μ, ¬ (AddLess true).Measured μ) ∧
    (AddLess true).rank () (addAt ⟨0, rfl⟩ ⟨0, rfl⟩) = (2 ^ 256 - 1, ()) :=
  ⟨stuck (i := ()) (σ := addAt ⟨0, rfl⟩ ⟨1, rfl⟩) ⟨rfl, rfl⟩ rfl (Γ := [])
    (.val .uint (.user "r") none) rfl, rfl⟩

end

/-- The hunted functions. -/
def Hunted : Contract := contract!{
  uint limit; uint left;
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
/-- A measure of `k` components, and the parameter as one. -/
abbrev Measure (k : Nat) : Type := LoopMetrics Hunted [.val .uint] k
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

/-- If the unrolling of every depth meets the partial contract "`q`, then `ensures false`" (`h`), and
some state satisfies `requires` and `q`, no measure has either obligation. -/
theorem never {k : Nat} {body : (Unit → Nat) → (Unit → Unit → Body) → Body} {req : Pre}
    {ens : Post} (m : Measure k) (b : NatTuple k) {μ : Mutability} {q : Pre}
    (σ : State Hunted [.val .uint]) (hr : holds σ req) (hq : holds σ q) (h : ∀ D, Box μ (recUnroll Prog.recBase
      (fun n t => body (fun _ => n) fun _ => t) D) q Never) :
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
    | (rec_contract $ih <;> (sol_symex; sol_close))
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
      rec_contract $ih <;> (sol_symex; sol_close)))

variable {k : Nat} (m : Measure k) (b : NatTuple k)

/-! ## (3) A measure in storage -/

/-- `climb`, `requires i <= limit`, measured by any `m`. -/
def Climb : RecGroup Hunted Unit k :=
  One (rec_frame% climbCall "climb" ["climb" ↦ ()]) cdlIn![uint i]{ i <= limit } Anything m b

/-- A frame of `climb(i)` where `limit` is `l`. -/
def limited (l i : PrimTy.uint.Denote) : State Hunted [.val .uint] :=
  match Prog.run ((State.init Hunted).push (t := .val .uint) l |>.push (t := .val .uint) i)
      (.cons (.assign (.root "limit" rfl) (.val (.simple (.local (.there .here))))) .nil) with
  | .ok o => { (at1 i) with storage := o.st.storage }
  | .error _ => at1 i

/-- Below `limit`, `climb` returns at no depth. -/
theorem climb_refused : ¬ (Climb m b).Decreases ∧ ∀ μ, ¬ (Climb m b).Measured μ :=
  never m b (μ := .nonpayable) (q := cdlIn![uint i]{ i < limit }) (limited ⟨5, rfl⟩ ⟨0, rfl⟩)
    rfl rfl (RecContract.unroll fun n t ih => by frame_by ih => calls_by ih)

/-- `limit - i`. -/
def gap : Measure 1 := .cons (.binop .sub rfl rfl (.read (.root "limit" rfl)) param) .nil

/-- `limit - i` at the frames of `climb(0)` where `limit` is 5, after it is raised to 6, and of
`climb(1)` there: 5, 6, 5. The last is below the changed reading, and equal to the first. -/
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
      case h₂ => rec_contract ih <;> (at_literals sol_symex; sol_close)
  unbounded _ d s t h := by
    dsimp only [Drain, One, Group]
    unbounded h

/-! ## (4) Mutual recursion -/

/-- `ping` and `pong`, measured by any `m`. -/
def Ping (m : Bool → Measure k) : RecGroup Hunted Bool k :=
  Group [true, false] (by decide) (fun
    | true => rec_frame% pingCall "ping" ["ping" ↦ true, "pong" ↦ false]
    | false => rec_frame% pingCall "pong" ["ping" ↦ true, "pong" ↦ false])
    Always Anything m b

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
    (μ := .pure) (req := cdlIn![uint n]{ n > 0 }) rfl fun D =>
      RecContract.unroll (fun n t ih => ping_frame b m n D t _
        (RecContract.unroll (fun n' t' _ => pong_frame b m n n' t t' ih) D)) D

/-- `hop` and `skip`, both measured by `n`: `hop` lowers it, `skip` keeps it. -/
def Hop : RecGroup Hunted Bool 1 :=
  Group [true, false] (by decide) (fun
    | true => rec_frame% hopCall "hop" ["hop" ↦ true, "skip" ↦ false]
    | false => rec_frame% hopCall "skip" ["hop" ↦ true, "skip" ↦ false])
    Always Anything fun _ => .cons param .nil

theorem hop_refused : ¬ Hop.Decreases ∧ ∀ μ, ¬ Hop.Measured μ :=
  stuck (i := false) (σ := at1 ⟨0, rfl⟩) trivial rfl (Γ := []) (.val .uint (.user "r") none) rfl

/-- `skip(0)` returns 0, unrolled to depth 3. -/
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
    Box .pure ((Again m b).body () (fun _ => n) fun _ => t) cdlIn![uint n]{ n > 0 } Never := by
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
          rec_contract ih <;> (at_literals sol_symex; sol_close)
  unbounded _ d s t h := by
    dsimp only [Nest, One, Group] at h ⊢
    unbounded h

/-! ## (7) A parameter the body assigns: the finding -/

/-- `sink`, `ensures r == n`, measured by `n`. -/
def Sink : RecGroup Hunted Unit 1 :=
  One (rec_frame% sinkCall "sink" ["sink" ↦ ()]) cdlIn![uint n]{ true }
    cdlIn![uint n, old, oldNet, uint r]{ r == n } (.cons param .nil)

/-- The run obligation holds: `sink` returns `n` as the body leaves it, so `r == n` at the end. -/
theorem sink_decreases : Sink.Decreases where
  defined _ σ _ := ⟨_, rfl, inBox_words σ (.cons param .nil) rfl⟩
  frame _ d t σ _ ih := by
    intro Γ Γ' ret
    have main : ∃ τ, Prog.runSt (σ.push (t := .val .uint) ⟨0, rfl⟩) (Sink.body () d t) = .ok τ ∧
        τ.env.1 = τ.env.2.1 := by
      rcases σ with ⟨st, H, hp, ⟨n, ⟨⟩⟩, net, sb, tx⟩
      by_cases h : n = ⟨0, rfl⟩
      · subst h
        exact ⟨_, rfl, rfl⟩
      · let zero : TEnv Hunted H [.val .uint] := ((⟨0, rfl⟩ : PrimTy.uint.Denote), ())
        let σ' : State Hunted [.val .uint, .val .uint] := ⟨st, H, hp, (⟨0, rfl⟩, n, ()), net, sb, tx⟩
        let ret' : CallRet [.val .uint, .val .uint] [.val .uint] [.val .uint, .val .uint] :=
          .val .uint (.fresh "se" 2) (some (.there .here))
        obtain ⟨o, ho, _⟩ := ih () (σ'.withEnv zero) trivial (.left _ _ (show 0 < n.1.toNat by
            have := PrimTy.uint_nonneg n
            have : n.1 ≠ 0 := fun h' => h (Subtype.ext h')
            omega)) ret'
        have hc : (Val.binop .eqB rfl rfl (.simple (.local (.there .here)))
            (.simple (.lit 0 rfl)) : Val Hunted [.val .uint, .val .uint] .bool).evalT σ' =
              .ok false :=
          congrArg Except.ok (decide_eq_false fun h' => h (Subtype.ext h'))
        have hs : ∃ τ, Stmt.runSt σ' (.callRec "sink" (d ()) (Args.nil.snoc .uint (.fresh "se" 1)
            (.simple (.lit 0 rfl))) ret' (t ())) = .ok τ := by
          show ∃ τ, (TRun.call _ _ (t () ()).ext (t () ()).runR _).map _ = _
          rw [TRun.call_eq]
          show ∃ τ, (TRun.callFrom ret' _ _ σ' (ret'.enterT (σ'.withEnv zero))).map _ = _
          unfold TRun.callFrom
          rw [show (t () ()).runR _ = _ from ho]
          exact ⟨_, rfl⟩
        have ⟨τ, hs⟩ := hs
        refine ⟨τ.setLocal .here τ.env.2.1, ?_, rfl⟩
        show Prog.runSt σ' (.cons (.block (.cons (.ite _ _ (.cons _ (.cons _ .nil))) .nil)) .nil) = _
        rw [Prog.runSt_single, Stmt.runSt_block, TRes.map_drop_self, Prog.runSt_single,
          Stmt.runSt_ite, hc]
        show (Prog.runSt σ' _).map _ = _
        rw [TRes.map_drop_self, Prog.runSt_cons, hs]
        rfl
    have main : ∃ o, Prog.run (σ.push (t := .val .uint) ⟨0, rfl⟩) (Sink.body () d t) = .ok o ∧
        holds ((o.st.drop (Sink.body () d t).ext).withOlds (Sink.rs ()) σ.net σ.storage)
          (Sink.ensures ()) := by
      obtain ⟨_, hr, he⟩ := main
      obtain ⟨o, ho, rfl⟩ := tmap_ok_inv hr
      rw [Ext.self_eq_refl (Prog.ext _)]
      exact ⟨o, ho, (holds_eq_of_eval (a := Tm.pvV .here)
        (b := Tm.pvV (.there (.there (.there .here)))) rfl rfl).2 he⟩
    cases ret with
    | val => exact main
    | rets bs => cases bs with | snoc bs q x => cases bs; exact main

/-- The claim is about the source: `uint z = sink(1);` runs the group's body. -/
theorem sink_source : sinkCall = .cons (.declLocal .uint (.user "z") none) (.cons (.callRec "sink"
    recDepth (Args.nil.snoc .uint (.fresh "se" 1) (.simple (.lit 1 rfl)))
    (.val .uint (.fresh "se" 2) (some .here)) (Sink.callBody recDepth ())) .nil) := by
  have h : ∀ D, Sink.callBody D () = fun _ => recUnroll Prog.recBase
      (fun n t => Sink.body () (fun _ => n) fun _ => t) D := fun _ => rfl
  rw [h]
  rfl

/-- The accepted claim: `sink` returns with `r == n`, `n` as the body leaves it. -/
theorem sink_claim (σ : State Hunted [.val .uint]) (D : Nat)
    (hw : weight Sink.bound (Sink.rank () σ) < D) : Sink.Returns () (Sink.callBody D () ()) σ :=
  sink_decreases.returns () D σ trivial hw

/-- `z = sink(1);`, unrolled to depth 2, leaves 0 in `z`, not the argument 1. -/
theorem sink_run : result (Stmt.run (at1 ⟨7, rfl⟩) (.callRec "sink" 2
    (Args.nil.snoc .uint (.fresh "se" 1) (.simple (.lit 1 rfl)))
    (.val .uint (.fresh "se" 2) (some .here)) (Sink.callBody 2 ()))) = some 0 := by decide +kernel

/-- The calculus obligation refuses a body that writes its parameter. -/
theorem sink_not_measured : ∀ μ, ¬ Sink.Measured μ := fun μ h =>
  absurd (h.within () (fun _ => 0) (fun _ _ => Prog.recBase) fun _ =>
    ⟨by cases μ () <;> rfl, rfl⟩).2 (by decide)

/-- The refusals, measures and runs above, together for the axiom check. -/
def results := And.intro add_equal_refused <| And.intro add_negative_refused <|
  And.intro add_wrap_refused <| And.intro @climb_refused <| And.intro climb_reads <|
  And.intro drain_measured <| And.intro @ping_refused <| And.intro hop_refused <|
  And.intro skip_runs <| And.intro @trap_refused <| And.intro @trap_smaller <|
  And.intro @again_refused <| And.intro nest_measured <| And.intro sink_source <|
  And.intro sink_decreases <| And.intro sink_claim <| And.intro sink_run sink_not_measured

/-- info: 'Solidity.HuntRecursiveMeasures.results' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms results

end Solidity.HuntRecursiveMeasures
