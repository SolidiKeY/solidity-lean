import Solidity.Examples.TotalRecursion.Mutual
import Solidity.Examples.TotalRecursion.Sum

namespace Solidity.HuntRecursiveMeasures

open Solidity.TotalRecursion
open Solidity.Examples.TotalRecursion (Decreasing)
open LoopMetrics (NatTuple)
open LoopLex (UIntTuple)
open scoped Scoped

/-! ## A frame at the least measure -/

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

def addAt (x y : PrimTy.uint.Denote) : State Decreasing [.val .uint, .val .uint] :=
  ((State.init Decreasing).push (t := .val .uint) x).push (t := .val .uint) y

/-- (1) `x` is equal at the call. -/
theorem add_equal_refused (F) (hF : F = AddBy (.cons (.simple (.local (.there .here))) .nil)) :
    ¬ F.Decreases ∧ ∀ μ, ¬ F.Measured μ := by
  subst hF
  exact stuck (i := ()) (σ := addAt ⟨0, rfl⟩ ⟨1, rfl⟩) ⟨rfl, rfl⟩ rfl (Γ := [])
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

theorem add_wraps : (AddBy minusOneW).rank () (addAt ⟨0, rfl⟩ ⟨1, rfl⟩) = (0, ()) ∧
    (AddBy minusOneW).rank () (addAt ⟨0, rfl⟩ ⟨0, rfl⟩) = (2 ^ 256 - 1, ()) := ⟨rfl, rfl⟩

end Add

def Hunted : Contract := contract!{
  uint limit;
  uint left;
  function climb(uint i) returns (uint r) {
    if (i >= limit) { return 0; }
    limit = limit + 1;
    return climb(i + 1);
  }
  function drain(uint k) returns (uint r) {
    if (left == 0) { return 0; }
    left = left - 1;
    return drain(k);
  }
  function under(uint n) returns (uint r) {
    uint p = 0;
    unchecked { p = n - 1; }
    return under(p);
  }
  function ping(uint n) returns (uint r) { if (n == 0) { return 0; } return pong(n - 1); }
  function pong(uint n) returns (uint r) { return ping(n + 1); }
  function hop(uint n) returns (uint r) { if (n == 0) { return 0; } return skip(n - 1); }
  function skip(uint n) returns (uint r) { return hop(n); }
  function trap(uint n) returns (uint r) {
    if (n == 0) { return 0; }
    if (n == 1) { return trap(1); }
    return trap(n - 1);
  }
  function again(uint n) returns (uint r) {
    if (n == 0) { return 0; }
    uint a = again(n - 1);
    return again(n);
  }
  function nest(uint n) returns (uint r) {
    if (n == 0) { return 0; }
    uint a = nest(n - 1);
    return nest(a);
  }
  function sink(uint n) returns (uint r) {
    if (n == 0) { return 0; }
    n = sink(0);
    return n;
  }
}

local instance : InContract := ⟨Hunted⟩

def climbCall := sol{ uint z = climb(0); }
def drainCall := sol{ uint z = drain(0); }
def underCall := sol{ uint z = under(3); }
def pingCall := sol{ uint z = ping(1); }
def hopCall := sol{ uint z = hop(1); }
def trapCall := sol{ uint z = trap(2); }
def againCall := sol{ uint z = again(1); }
def sinkCall := sol{ uint z = sink(1); }
def nestCall := sol{ uint z = nest(2); }

/-! ## Groups of `f(uint n)` -/

/-- A frame of a group of functions `f(uint) returns (uint)`. -/
abbrev Frame (ι : Type) : Type :=
  (ι → Nat) → (ι → Unit → Prog Hunted [.val .uint, .val .uint] [.val .uint, .val .uint]) →
    Prog Hunted [.val .uint, .val .uint] [.val .uint, .val .uint]

abbrev Measure (k : Nat) : Type := LoopMetrics Hunted [.val .uint] k

/-- One function. -/
abbrev One {k : Nat} (body : Frame Unit) (req : Fml Hunted [.val .uint])
    (ens : Fml Hunted ([.val .uint] ++ (Olds ++ [.val .uint]))) (m : Measure k)
    (b : NatTuple k := words k) : RecGroup Hunted Unit k where
  ps _ := [.val .uint]
  rs _ := [.val .uint]
  body _ := body
  requires _ := req
  ensures _ := ens
  measure _ := m
  bound := b
  funs := [()]
  complete _ := List.mem_singleton.2 rfl

/-- Two functions, `true` and `false`, entered anywhere. -/
abbrev Two {k : Nat} (body : Bool → Frame Bool) (m : Bool → Measure k) (b : NatTuple k) :
    RecGroup Hunted Bool k where
  ps _ := [.val .uint]
  rs _ := [.val .uint]
  body := body
  requires _ := cdlIn![uint n]{ true }
  ensures _ := cdlIn![uint n, old, oldNet, uint r]{ true }
  measure := m
  bound := b
  funs := [true, false]
  complete i := by cases i <;> decide

abbrev Anything : Fml Hunted ([.val .uint] ++ (Olds ++ [.val .uint])) :=
  cdlIn![uint n, old, oldNet, uint r]{ true }

abbrev param : Val Hunted [.val .uint] .uint := .simple (.local .here)

def at1 (n : PrimTy.uint.Denote) : State Hunted [.val .uint] :=
  (State.init Hunted).push (t := .val .uint) n

variable {k : Nat} (m : Measure k) (b : NatTuple k)

/-! ## (2) An argument that wraps -/

def Under : RecGroup Hunted Unit k :=
  One (rec_frame% underCall "under" ["under" ↦ ()]) cdlIn![uint n]{ true } Anything m b

theorem under_never (D : Nat) : RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure
    ((Under m b).callBody D () ()) cdlIn![uint n]{ true } (.not .tt) .box := by
  change RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure (recUnroll Prog.recBase
    (fun n t => (Under m b).body () (fun _ => n) (fun _ => t)) D) _ _ .box
  apply RecContract.unroll
  intro n t ih
  dsimp only [Under, One]
  refine ⟨FunContract.forall_val ?_, ?_, rfl⟩
  · apply FunContract.ofValidCtx [.user "n"]
    sol_symex_rec
    all_goals
      rec_contract ih
      case pre => sol_symex; sol_close
      case post => sol_symex; sol_close
  · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
    rfl

theorem under_refused : ¬ (Under m b).Decreases ∧ ∀ μ, ¬ (Under m b).Measured μ :=
  (Under m b).refused (i := ()) (Γ := []) (.val .uint (.user "r") none) (at1 ⟨3, rfl⟩) trivial
    (req := cdlIn![uint n]{ true }) trivial (under_never m b)

/-! ## (3) A measure in storage -/

def Climb : RecGroup Hunted Unit k :=
  One (rec_frame% climbCall "climb" ["climb" ↦ ()]) cdlIn![uint i]{ true } Anything m b

theorem climb_never (D : Nat) : RecContract (ps := [.val .uint]) (rs := [.val .uint]) .nonpayable
    ((Climb m b).callBody D () ()) cdlIn![uint i]{ i < limit } (.not .tt) .box := by
  change RecContract (ps := [.val .uint]) (rs := [.val .uint]) .nonpayable (recUnroll Prog.recBase
    (fun n t => (Climb m b).body () (fun _ => n) (fun _ => t)) D) _ _ .box
  apply RecContract.unroll
  intro n t ih
  dsimp only [Climb, One]
  refine ⟨FunContract.forall_val ?_, ?_, rfl⟩
  · apply FunContract.ofValidCtx [.user "i"]
    sol_symex_rec
    case h₁ => sol_close
    case h₂ =>
      rec_contract ih
      case pre => sol_symex; sol_close
      case post => sol_symex; sol_close
  · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
    rfl

def limited (l i : PrimTy.uint.Denote) : State Hunted [.val .uint] :=
  match Prog.run ((State.init Hunted).push (t := .val .uint) l |>.push (t := .val .uint) i)
      (.cons (.assign (.root "limit" rfl) (.val (.simple (.local (.there .here))))) .nil) with
  | .ok o => { (at1 i) with storage := o.st.storage }
  | .error _ => at1 i

theorem climb_refused : ¬ (Climb m b).Decreases ∧ ∀ μ, ¬ (Climb m b).Measured μ :=
  (Climb m b).refused (i := ()) (Γ := []) (.val .uint (.user "r") none)
    (limited ⟨5, rfl⟩ ⟨0, rfl⟩) trivial (req := cdlIn![uint i]{ i < limit }) rfl (climb_never m b)

/-- `limit - i`. -/
def gap : Measure 1 := .cons (.binop .sub rfl rfl (.read (.root "limit" rfl)) param) .nil

theorem climb_reads :
    LoopMetrics.eval (limited ⟨5, rfl⟩ ⟨0, rfl⟩) gap = .ok (5, ()) ∧
    LoopMetrics.eval (limited ⟨6, rfl⟩ ⟨0, rfl⟩) gap = .ok (6, ()) ∧
    LoopMetrics.eval (limited ⟨6, rfl⟩ ⟨1, rfl⟩) gap = .ok (5, ()) := ⟨rfl, rfl, rfl⟩

def Drain : RecGroup Hunted Unit 1 :=
  One (rec_frame% drainCall "drain" ["drain" ↦ ()]) cdlIn![uint k]{ left <= 100 }
    cdlIn![uint k, old, oldNet, uint r]{ left == 0 } (.cons (.read (.root "left" rfl)) .nil)

/-! ## (4) Mutual recursion -/

def Ping (m : Bool → Measure k) : RecGroup Hunted Bool k :=
  Two (fun
    | true => rec_frame% pingCall "ping" ["ping" ↦ true, "pong" ↦ false]
    | false => rec_frame% pingCall "pong" ["ping" ↦ true, "pong" ↦ false]) m b

/-- `pong(n)` calls `ping(n + 1)`, which never returns. -/
theorem pong_frame (m : Bool → Measure k) (n n' : Nat) (t t' : Unit → Prog Hunted [.val .uint, .val .uint] [.val .uint, .val .uint])
    (ih : RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure (t ())
      cdlIn![uint n]{ n > 0 } (.not .tt) .box) :
    RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure ((Ping b m).body false (fun | true => n | false => n') (fun | true => t | false => t'))
      cdlIn![uint n]{ true } (.not .tt) .box := by
  dsimp only [Ping, Two]
  refine ⟨FunContract.forall_val ?_, ?_, rfl⟩
  · apply FunContract.ofValidCtx [.user "n"]
    sol_symex_rec
    rec_contract ih
    case pre => sol_symex; sol_close
    case post => sol_symex; sol_close
  · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
    rfl

/-- `ping(n)`, `n > 0`, calls `pong(n - 1)`, which never returns. -/
theorem ping_frame (m : Bool → Measure k) (n n' : Nat) (t t' : Unit → Prog Hunted [.val .uint, .val .uint] [.val .uint, .val .uint])
    (ih : RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure (t' ())
      cdlIn![uint n]{ true } (.not .tt) .box) :
    RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure ((Ping b m).body true (fun | true => n | false => n') (fun | true => t | false => t'))
      cdlIn![uint n]{ n > 0 } (.not .tt) .box := by
  dsimp only [Ping, Two]
  refine ⟨FunContract.forall_val ?_, ?_, rfl⟩
  · apply FunContract.ofValidCtx [.user "n"]
    sol_symex_rec
    case h₁ => sol_close
    case h₂ =>
      rec_contract ih
      case pre => sol_symex; sol_close
      case post => sol_symex; sol_close
  · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
    rfl

theorem ping_never (m : Bool → Measure k) (D : Nat) :
    RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure
      ((Ping b m).callBody D true ()) cdlIn![uint n]{ n > 0 } (.not .tt) .box := by
  change RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure (recUnroll Prog.recBase
    (fun n t => (Ping b m).body true (fun | true => n | false => D) (fun
      | true => t
      | false => fun _ => recUnroll Prog.recBase (fun n' t' =>
          (Ping b m).body false (fun | true => n | false => n') (fun | true => t | false => t')) D))
      D) _ _ .box
  apply RecContract.unroll
  intro n t ih
  refine ping_frame b m n D t _ ?_
  apply RecContract.unroll
  intro n' t' _
  exact pong_frame b m n n' t t' ih

theorem ping_refused (m : Bool → Measure k) :
    ¬ (Ping b m).Decreases ∧ ∀ μ, ¬ (Ping b m).Measured μ :=
  (Ping b m).refused (i := true) (Γ := []) (.val .uint (.user "r") none) (at1 ⟨1, rfl⟩) trivial
    (req := cdlIn![uint n]{ n > 0 }) rfl (ping_never b m)

/-- `hop` and `skip`, both measured by `n`: `hop` lowers it, `skip` keeps it. -/
def Hop : RecGroup Hunted Bool 1 :=
  Two (fun
    | true => rec_frame% hopCall "hop" ["hop" ↦ true, "skip" ↦ false]
    | false => rec_frame% hopCall "skip" ["hop" ↦ true, "skip" ↦ false])
    (fun _ => .cons param .nil) (words 1)

theorem hop_refused : ¬ Hop.Decreases ∧ ∀ μ, ¬ Hop.Measured μ :=
  stuck (i := false) (σ := at1 ⟨0, rfl⟩) trivial rfl (Γ := []) (.val .uint (.user "r") none) rfl

/-! ## (5) A call outside `requires` -/

def Trap : RecGroup Hunted Unit k :=
  One (rec_frame% trapCall "trap" ["trap" ↦ ()]) cdlIn![uint n]{ n != 1 } Anything m b

theorem trap_never (D : Nat) : RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure
    ((Trap m b).callBody D () ()) cdlIn![uint n]{ n > 0 } (.not .tt) .box := by
  change RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure (recUnroll Prog.recBase
    (fun n t => (Trap m b).body () (fun _ => n) (fun _ => t)) D) _ _ .box
  apply RecContract.unroll
  intro n t ih
  dsimp only [Trap, One]
  refine ⟨FunContract.forall_val ?_, ?_, rfl⟩
  · apply FunContract.ofValidCtx [.user "n"]
    sol_symex_rec
    case h₁ => sol_close
    all_goals
      rec_contract ih
      case pre => sol_symex; sol_close
      case post => sol_symex; sol_close
  · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
    rfl

theorem trap_refused : ¬ (Trap m b).Decreases ∧ ∀ μ, ¬ (Trap m b).Measured μ :=
  (Trap m b).refused (i := ()) (Γ := []) (.val .uint (.user "r") none) (at1 ⟨2, rfl⟩) nofun
    (req := cdlIn![uint n]{ n > 0 }) rfl (trap_never m b)

/-! ## (6) A second call, after the first returned -/

def Again : RecGroup Hunted Unit k :=
  One (rec_frame% againCall "again" ["again" ↦ ()]) cdlIn![uint n]{ true } Anything m b

/-- Any frame of `again` keeps the box contract that promises nothing: it never panics. -/
theorem again_quiet (n : Nat) (t : Unit → Prog Hunted [.val .uint, .val .uint] [.val .uint, .val .uint])
    (ih : RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure (t ())
      cdlIn![uint n]{ true } Anything .box) :
    RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure ((Again m b).body () (fun _ => n) (fun _ => t))
      cdlIn![uint n]{ true } Anything .box := by
  dsimp only [Again, One]
  refine ⟨FunContract.forall_val ?_, ?_, rfl⟩
  · apply FunContract.ofValidCtx [.user "n"]
    sol_symex_rec
    case h₁ => sol_close
    case h₂ =>
      rec_contract ih
      case pre => sol_symex; sol_close
      case post =>
        sol_symex_rec
        rec_contract ih
        case pre => sol_symex; sol_close
        case post => sol_symex; sol_close
  · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
    rfl

/-- After any first call that may return, the second one does not. -/
theorem again_frame (n : Nat) (t : Unit → Prog Hunted [.val .uint, .val .uint] [.val .uint, .val .uint])
    (first : RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure (t ())
      cdlIn![uint n]{ true } Anything .box)
    (ih : RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure (t ())
      cdlIn![uint n]{ n > 0 } (.not .tt) .box) :
    RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure ((Again m b).body () (fun _ => n) (fun _ => t))
      cdlIn![uint n]{ n > 0 } (.not .tt) .box := by
  dsimp only [Again, One]
  refine ⟨FunContract.forall_val ?_, ?_, rfl⟩
  · apply FunContract.ofValidCtx [.user "n"]
    sol_symex_rec
    case h₁ => sol_close
    case h₂ =>
      rec_contract first
      case pre => sol_symex; sol_close
      case post =>
        sol_symex_rec
        rec_contract ih
        case pre => sol_symex; sol_close
        case post => sol_symex; sol_close
  · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
    rfl

theorem again_never (D : Nat) : RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure
    ((Again m b).callBody D () ()) cdlIn![uint n]{ n > 0 } (.not .tt) .box := by
  have both := recUnroll_induct (base := (Prog.recBase : (Again m b).Body ()))
    (step := fun n t => (Again m b).body () (fun _ => n) (fun _ => t))
    (fun p => RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure p
        cdlIn![uint n]{ true } Anything .box ∧
      RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure p
        cdlIn![uint n]{ n > 0 } (.not .tt) .box)
    ⟨RecContract.base .., RecContract.base ..⟩
    (fun n t ih => ⟨again_quiet m b _ _ ih.1, again_frame m b _ _ ih.1 ih.2⟩) D
  exact both.2

theorem again_refused : ¬ (Again m b).Decreases ∧ ∀ μ, ¬ (Again m b).Measured μ :=
  (Again m b).refused (i := ()) (Γ := []) (.val .uint (.user "r") none) (at1 ⟨1, rfl⟩) trivial
    (req := cdlIn![uint n]{ n > 0 }) rfl (again_never m b)

def Nest : RecGroup Hunted Unit 1 :=
  One (rec_frame% nestCall "nest" ["nest" ↦ ()]) cdlIn![uint n]{ n <= 100 }
    cdlIn![uint n, old, oldNet, uint r]{ r == 0 } (.cons param .nil)

theorem nest_measured : Nest.Measured fun _ => .pure where
  defined _ σ _ := ⟨_, rfl, inBox_words σ (.cons param .nil) rfl⟩
  frame _ d t r ih := by
    replace ih := ih ()
    dsimp only [Nest, One, below, equals, Val.lower] at ih ⊢
    refine ⟨FunContract.forall_val ?_, ?_, rfl⟩
    · apply FunContract.ofValidCtx [.user "n"]
      at_literals sol_symex_rec
      case h₁ => sol_close
      case h₂ =>
        rec_contract ih
        case pre => at_literals sol_symex; sol_close
        case post =>
          at_literals sol_symex_rec
          rec_contract ih
          case pre => at_literals sol_symex; sol_close
          case post => at_literals sol_symex; sol_close
    · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
      rfl
  unbounded _ d s t h := by
    dsimp only [Nest, One] at h ⊢
    unbounded h

theorem drain_measured : Drain.Measured fun _ => .nonpayable where
  defined _ σ _ := ⟨_, rfl, inBox_words σ (.cons (.read (.root "left" rfl)) .nil) rfl⟩
  frame _ d t r ih := by
    replace ih := ih ()
    dsimp only [Drain, One, below, equals, Val.lower] at ih ⊢
    refine ⟨FunContract.forall_val ?_, ?_, rfl⟩
    · apply FunContract.ofValidCtx [.user "k"]
      at_literals sol_symex_rec
      case h₁ => sol_close
      case h₂ =>
        rec_contract ih
        case pre => at_literals sol_symex; sol_close
        case post => at_literals sol_symex; sol_close
    · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
      rfl
  unbounded _ d s t h := by
    dsimp only [Drain, One] at h ⊢
    unbounded h

end Solidity.HuntRecursiveMeasures
