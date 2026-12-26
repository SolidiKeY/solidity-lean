import Solidity.Examples.TotalRecursion.Mutual
import Solidity.Examples.TotalRecursion.Refused
import Solidity.Examples.TotalRecursion.Sum
import Solidity.Examples.TotalSpecs.Benchmarks

/-!
# Total specification hunt: totality claims that are false

Six attacks on `TotalSpec` (`Calculus/TotalSpec/Basic.lean`) and on `RecGroup.Decreases` and
`RecGroup.Measured` (`Calculus/TotalRecursion/Basic.lean`).  None gets a claim accepted that is
false as those files define it.  One accepted claim is false if "total" is read as "returns":
attack 2, by decision 15, the finding of `RedTeam/Calculus/DiamondRecursion.lean`.

1. **No state satisfies `requires`** (`Unsat`).  The specification says that the body reverts from
   every state (`spec_iff`): refused of a body that returns once (`inc_refused`), true of
   `revert();` with `ensures false` (`reverting_accepted`).  The box contract and the recursive
   obligation are vacuous there (`box_vacuous`, `stay_vacuous`).
2. **Out of gas** (`Gas`).  No gas is modelled: a call past its last unrolled frame is `exhausted`,
   as are a push onto a full array and `assume(false)`.  The diamond says exactly "returns with the
   postcondition, or is exhausted" (`diamond_iff`), so it refuses a revert, a panic and divergence.
   `under` never returns: its source call is exhausted from every state (`source_run`), and
   `requires true; ensures false` is accepted of it (`under_accepted`, `under_diamond`).
   Exhaustion is no revert: a `requires` that fails somewhere is refused (`under_not_revert`).
   The premise `weight < D` of `recursiveDecreases` cannot be `≤`: `one_frame`, at 1 and 1.
3. **A panic or returned data where `requires` fails** (`Halts`).  A panic is refused
   (`guard_refused`); the box refuses it with `requires true` (`guard_box_refused`).  Returned
   revert data is a revert: accepted with the right `requires` (`fail_total`), refused with `true`
   (`fail_refused`).  In the frame of a self-call the same failed `assert` returns `Panic(1)`'s
   data, so there it is accepted (`guardSelf_run`, `guardSelf_total`): a specification is of a
   body, not of a source function.
4. **A measure that falls only modulo `2^256`** (`Gas`).  `under(n)` calls `under(n - 1)` unchecked:
   `n` falls exactly where it is not 0 (`falls_unless_zero`), and with `requires true` every measure
   is refused (`under_refused`).  For one that never falls see `Refused.stay_refused`.
5. **One call of two lowers the measure** (`PingPong`).  `ping(n)` calls `pong(n - 1)`, which calls
   `ping(n + 1)`: where neither reverts, every measure is refused (`ping_refused`).  `down` and
   `step` of `TotalRecursion/Mutual.lean` terminate, yet `n` alone, equal at the call of `step`, is
   refused as their measure (`downN_refused`), at the state `n = 1`.
6. **A frame formula that omits a written location** (`Frame`).  `both` writes `a` and `b`.  A frame
   that keeps `b` is refused (`keeps_refused`).  One that does not mention `b` is accepted
   (`silent_total`), but does not let a caller keep `b`: that claim is false (`caller_false`), and
   the use rule's "post" goal for it is not valid (`post_invalid`).
-/

namespace Solidity.HuntTotalSpecs

open Solidity.TotalRecursion Solidity.Examples.TotalRecursion
open Solidity.Examples.TotalSpecs.Support
open LoopMetrics (NatTuple)
open scoped Scoped

def Attack : Contract := contract!{
  uint a;
  uint b;
  function inc() { a += 1; }
  function guard(uint x) { assert(x > 0); }
  function fail(uint x) { if (x == 0) { revert(string("small")); } }
  function both(uint x) { a = x; b = x; }
  function under(uint n) returns (uint r) { unchecked { return under(n - 1); } }
  function ping(uint n) returns (uint r) { return pong(n - 1); }
  function pong(uint n) returns (uint r) { return ping(n + 1); }
}

local instance : InContract := ⟨Attack⟩

variable {C : Contract} {Γ rs Γ' ps Γf : Ctx}

/-- One parameter, `v`, over the fresh state. -/
def at1 (v : PrimTy.uint.Denote) : State Attack [.val .uint] :=
  (State.init Attack).push (t := .val .uint) v

/-- The call that takes one `uint` result, from no locals. -/
abbrev ret1 : CallRet [] [.val .uint] [] := .val .uint (.user "r") none

/-! ## 1. No state satisfies `requires` -/

namespace Unsat

/-- What the specification says there: the body reverts from every state. -/
theorem spec_iff {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf} {req : Fml C ps}
    {ens frame : Fml C (rs ++ (Olds ++ ps))} (h : ∀ σ, ¬ holds σ req) :
    TotalSpec ret body req ens frame ↔ ∀ σ : State C ps, ∃ e,
      Prog.run (ret.enterT σ).st body = .error e ∧ (e = .revert ∨ ∃ d, e = .revertWith d) :=
  ⟨fun t σ => t.revert σ (h σ), fun t => ⟨fun σ hσ => absurd hσ (h σ), fun σ _ => t σ⟩⟩

def incCall : Fml Attack [] := dl!{ [ inc(); ] true }
abbrev incBody := call_part% 2 incCall

theorem never (σ : State Attack []) : ¬ holds σ cdlIn![]{ a >= 1 ∧ a == 0 } := by
  have h : ⊨ᶠ dl!{ (a >= 1 ∧ a == 0) → false } := by sol_symex; sol_close
  exact fun hσ => h σ hσ trivial

/-- The run: `inc()` returns from the fresh state. -/
theorem inc_refused (ens frame : Fml Attack Olds) :
    ¬ TotalSpec (CallRet.none (Γ := [])) incBody cdlIn![]{ a >= 1 ∧ a == 0 } ens frame :=
  fun h => nomatch ((spec_iff never).1 h (State.init Attack)).choose_spec.1

/-- The box contract is vacuous there, `ensures false` included. -/
theorem box_vacuous : FunContract (CallRet.none (Γ := [])) incBody cdlIn![]{ a >= 1 ∧ a == 0 }
    (.not .tt) .box := fun σ h => absurd h (never σ)

open Solidity.Examples.TotalSpecs.Benchmarks.AlwaysReverts in
theorem reverting_accepted :
    TotalSpec (CallRet.none (Γ := [])) (call_part% 2 decCall) (.not .tt) (.not .tt) .tt :=
  ⟨fun _ h => absurd trivial h, fun _ _ => ⟨.revert, rfl, .inl rfl⟩⟩

/-- `stay` never returns; with `requires false` any measure is accepted. -/
theorem stay_vacuous {k : Nat} (m : LoopMetrics Decreasing [.val .uint] k) (b : NatTuple k) :
    RecGroup.Decreases { Refused.Stay m b with requires := fun _ => .not .tt } :=
  ⟨fun _ _ h => absurd trivial h, fun _ _ _ _ h => absurd trivial h⟩

end Unsat

/-! ## 2 and 4. Exhaustion, and a measure that wraps -/
namespace Gas

/-- What the diamond promises of a run. -/
theorem diamond_iff {α : Type} {p : α → Prop} {r : TRes α} :
    Modality.diamond.afterRunTR p r ↔ (∃ x, r = .ok x ∧ p x) ∨ r = .error .exhausted := by
  cases r with
  | ok x => exact ⟨fun h => .inl ⟨x, rfl, h.1⟩, fun h => by
      rcases h with ⟨_, h, hp⟩ | h <;> cases h; exact ⟨hp, nofun⟩⟩
  | error e => exact ⟨fun h => .inr (congrArg _ h.1), fun h => by
      rcases h with ⟨_, h, _⟩ | h <;> cases h; exact ⟨rfl, nofun⟩⟩

def underCall := sol{ uint z = under(1); }

/-- `under`, `measured_by m`, for any `m`. -/
def Under {k : Nat} (m : LoopMetrics Attack [.val .uint] k) (b : NatTuple k) :
    RecGroup Attack Unit k where
  ps _ := [.val .uint]
  rs _ := [.val .uint]
  body _ := rec_frame% underCall "under" ["under" ↦ ()]
  requires _ := .tt
  ensures _ := .tt
  measure _ := m
  bound := b
  funs := [()]
  complete _ := List.mem_singleton.2 rfl

variable {k : Nat} (m : LoopMetrics Attack [.val .uint] k) (b : NatTuple k)

theorem under_callBody (D : Nat) : (Under m b).callBody D () = fun _ => recUnroll Prog.recBase
    (fun n t => (Under m b).body () (fun _ => n) (fun _ => t)) D := rfl

/-- The calculus proves `ensures false` of every unrolling, at the diamond. -/
theorem under_false (D : Nat) :
    RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure ((Under m b).callBody D () ())
      .tt (.not .tt) .diamond := by
  change RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure (recUnroll Prog.recBase
    (fun n (t : Unit → Prog Attack [.val .uint, .val .uint] [.val .uint, .val .uint]) =>
      (Under m b).body () (fun _ => n) (fun _ => t)) D) _ _ .diamond
  apply RecContract.unroll
  intro n t ih
  dsimp only [Under]
  refine ⟨FunContract.forall_val ?_, ?_, rfl⟩
  · apply FunContract.ofValidCtx [.user "n"]
    sol_symex_rec
    rec_contract ih
    case pre => sol_symex; sol_close
    case post => sol_symex; sol_close
  · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
    rfl

/-- The run: from every state, at every depth, the body is exhausted. -/
theorem under_exhausted (D : Nat) (ret : CallRet Γ [.val .uint] Γ')
    (σ : State Attack [.val .uint]) :
    Prog.run (ret.enterT σ).st ((Under m b).callBody D () ()) = .error .exhausted := by
  rcases diamond_iff.1 ((under_false m b D).1 ret σ trivial) with ⟨_, _, h⟩ | h
  · exact absurd trivial h
  · generalize Prog.run _ _ = r at h
    cases r <;> cases h
    rfl

/-- **Accepted, by decision 15**: `requires true; ensures false`, with any frame formula. -/
theorem under_accepted (D : Nat) (ret : CallRet Γ [.val .uint] Γ')
    (frame : Fml Attack ([.val .uint] ++ (Olds ++ [.val .uint]))) :
    TotalSpec ret ((Under m b).callBody D () ()) .tt (.not .tt) frame :=
  ⟨fun σ _ => by rw [under_exhausted]; exact ⟨rfl, nofun⟩, fun _ h => absurd trivial h⟩

/-- The same at a source call: the calculus proves `false` after `uint z = under(1);`. -/
theorem under_diamond : Fml.Valid (.modal .diamond underCall .nil (.not .tt)) := by
  have h := under_false .nil () recDepth
  rw [under_callBody] at h
  unfold underCall
  sol_symex_rec
  rec_contract h
  case pre => sol_symex; sol_close
  case post => sol_symex; sol_close

/-- So the source call is exhausted from every state. -/
theorem source_run (σ : State Attack []) : Prog.run σ underCall = .error .exhausted := by
  have h := under_diamond σ
  rw [holds_modal_iff] at h
  unfold Prog.runSt at h
  generalize Prog.run σ underCall = r at h ⊢
  rcases diamond_iff.1 h with ⟨_, _, h⟩ | h
  · exact absurd trivial h
  · cases r <;> cases h
    rfl

/-- Exhaustion is no revert: refused where `requires` fails at some state. -/
theorem under_not_revert (D : Nat) (ret : CallRet Γ [.val .uint] Γ')
    {req : Fml Attack [.val .uint]} (σ : State Attack [.val .uint]) (hσ : ¬ holds σ req)
    (ens frame : Fml Attack ([.val .uint] ++ (Olds ++ [.val .uint]))) :
    ¬ TotalSpec ret ((Under m b).callBody D () ()) req ens frame := fun h => by
  obtain ⟨_, he, hr⟩ := h.revert σ hσ
  rw [under_exhausted] at he
  cases he
  rcases hr with h | ⟨_, h⟩ <;> cases h

/-- The arguments of `add(0, 1)`. -/
def add01 : State Decreasing [.val .uint, .val .uint] :=
  ((State.init Decreasing).push (t := .val .uint) ⟨0, rfl⟩).push (t := .val .uint) ⟨1, rfl⟩

/-- `add` is measured (`Sum.add_measured`); `add(0, 1)` weighs 1, and one frame is exhausted. -/
theorem one_frame : holds add01 (Sum.Add.requires ()) ∧
    weight Sum.Add.bound (Sum.Add.rank () add01) = 1 ∧
    Prog.run (ret1.enterT add01).st (Sum.Add.callBody 1 () ()) = .error .exhausted :=
  ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- **No measure**: neither obligation holds of `under`. -/
theorem under_refused : ¬ (Under m b).Decreases ∧ ∀ μ, ¬ (Under m b).Measured μ :=
  (recursive_decreases _ _ _ (Under m b)).2 ⟨(), at1 ⟨1, rfl⟩, trivial, fun D h => by
    obtain ⟨_, h, _⟩ := h ret1
    exact nomatch (under_exhausted m b D _ _).symm.trans h⟩

/-- `n - 1`, unchecked, in the frame of `under`: the argument of its call. -/
def pred : Val Attack [.val .uint, .val .uint] .uint :=
  .binop .subW rfl rfl (.simple (.local (.there .here))) (.simple (.lit 1 rfl))

theorem under_body (d : Unit → Nat) (t : (j : Unit) → Unit → (Under m b).Body j) :
    (Under m b).body () d t = .cons (.block (.cons (.callRec "under" (d ())
      (Args.nil.snoc .uint (.fresh "se" 1) pred) (.val .uint (.fresh "se" 2) (some .here)) (t ()))
      .nil)) .nil := rfl

abbrev ByN := Under (.cons (.simple (.local .here)) .nil) (words 1)

/-- **The measure `n` falls at the call exactly where `n` is not 0**: there it wraps. -/
theorem falls_unless_zero (v : PrimTy.uint.Denote) : ∃ w : PrimTy.uint.Denote,
    pred.evalT ((at1 v).push (t := .val .uint) ⟨0, rfl⟩) = .ok w ∧
      w.1 = (v.1 - 1) % Semantics.uintBound ∧
      (NatTuple.Lt (ByN.rank () (at1 w)) (ByN.rank () (at1 v)) ↔ v.1 ≠ 0) := by
  have h0 : 0 ≤ (v.1 - 1) % Semantics.uintBound := Int.emod_nonneg _ nofun
  have h1 : (v.1 - 1) % Semantics.uintBound < Semantics.uintBound :=
    Int.emod_lt_of_pos _ (by unfold Semantics.uintBound; omega)
  refine ⟨⟨_, Decide.uint_inRange h0 h1⟩,
    congrArg TRes.ofOpt (Decide.uint_ofInt?_eq h0 h1), rfl, ?_⟩
  have key : ∀ w : Int, w = (v.1 - 1) % Semantics.uintBound →
      (w.toNat < v.1.toNat ↔ v.1 ≠ 0) := fun w hw => by
    have hv := uint_bounds v
    unfold Semantics.uintBound at hw
    omega
  show Prod.Lex _ _ (((v.1 - 1) % Semantics.uintBound).toNat, ()) (v.1.toNat, ()) ↔ _
  rw [Prod.lex_def]
  simpa only [NatTuple.Lt, and_false, or_false] using key _ rfl

end Gas

/-! ## 3. Halts where `requires` fails -/

namespace Halts

def guardCall : Fml Attack [] := dl!{ [ guard(0); ] true }
def failCall : Fml Attack [] := dl!{ [ fail(0); ] true }
def guardTry := sol{ try this.guard(0) { } catch { } }
abbrev guardBody := call_part% 2 guardCall
abbrev failBody := call_part% 2 failCall

/-- The runs at `x == 0`: a panic, and a revert with the 100 bytes of `Error("small")`. -/
theorem guard_run : Prog.run (at1 ⟨0, rfl⟩) guardBody = .error .panic := rfl
theorem fail_run : ∃ d, Prog.run (at1 ⟨0, rfl⟩) failBody = .error (.revertWith d) ∧
    d.length = 100 := ⟨_, rfl, by decide +kernel⟩

theorem guard_refused (ens frame : Fml Attack (Olds ++ [.val .uint])) :
    ¬ TotalSpec (CallRet.none (Γ := [])) guardBody cdlIn![uint x]{ x > 0 } ens frame := by
  intro h
  obtain ⟨_, he, hr⟩ := h.revert (at1 ⟨0, rfl⟩) (fun h => nomatch h)
  cases guard_run.symm.trans he
  rcases hr with h | ⟨_, h⟩ <;> cases h

theorem guard_box_refused (ens : Fml Attack (Olds ++ [.val .uint])) :
    ¬ FunContract (CallRet.none (Γ := [])) guardBody .tt ens .box :=
  fun h => (h (at1 ⟨0, rfl⟩) trivial).2 rfl

theorem fail_refused (ens frame : Fml Attack (Olds ++ [.val .uint])) :
    ¬ TotalSpec (CallRet.none (Γ := [])) failBody .tt ens frame :=
  TotalSpec.not_of_reverts (at1 ⟨0, rfl⟩) trivial ⟨_, rfl, .inr ⟨_, rfl⟩⟩

/-- `requires x > 0`, a revert with data at 0 (where it fails, `x` is 0). -/
theorem total_of_zero {args : Args Attack [] [.val .uint]}
    {body : Prog Attack [.val .uint] [.val .uint]}
    (hn : Fml.Valid (Fml.allArgs args (FunContract.obligation (CallRet.none (Γ := [])) body
      cdlIn![uint x]{ x > 0 } (.and .tt .tt) .diamond)))
    (h : ∀ H st hp n s tx, ∃ d, Prog.run (C := Attack) (Γ := [.val .uint])
      ⟨st, H, hp, ((⟨0, rfl⟩ : PrimTy.uint.Denote), ()), n, s, tx⟩ body = .error (.revertWith d)) :
    TotalSpec (CallRet.none (Γ := [])) body cdlIn![uint x]{ x > 0 } .tt .tt := by
  refine ⟨FunContract.ofValid' hn, fun ⟨st, H, hp, ⟨v, _⟩, n, s, tx⟩ hv => ?_⟩
  have hv : ¬ v.1 > 0 := fun h' => hv (congrArg some (decide_eq_true h'))
  have := PrimTy.uint_nonneg v
  cases (Subtype.ext (show v.1 = 0 by omega) : v = ⟨0, rfl⟩)
  obtain ⟨d, h⟩ := h H st hp n s tx
  exact ⟨_, h, .inr ⟨d, rfl⟩⟩

theorem fail_total :
    TotalSpec (CallRet.none (Γ := [])) failBody cdlIn![uint x]{ x > 0 } .tt .tt :=
  total_of_zero (args := call_part% 0 failCall) (by sol_symex; sol_close)
    fun _ _ _ _ _ _ => ⟨_, rfl⟩

/-- The body of `guard` in the frame of a self-call: a failed `assert` returns data. -/
def guardSelf : Prog Attack [.val .uint] [.val .uint] :=
  .cons (.ite (.binop .gt rfl rfl (.simple (.local .here)) (.simple (.lit 0 rfl))) .nil
    (.cons (.revertData [.bytes (Semantics.encodePanic 1)]) .nil)) .nil

/-- It is the one the elaborator writes. -/
theorem guardTry_body : ∃ call, guardTry = .cons (.tryCall call .nil .nil .nil .none .nil .nil
    (Args.nil.snoc .uint (.fresh "se" 1) (.simple (.lit 0 rfl))) guardSelf true) .nil := ⟨_, rfl⟩

theorem guardSelf_run : Prog.run (at1 ⟨0, rfl⟩) guardSelf =
    .error (.revertWith (Semantics.encodePanic 1)) := by rfl

theorem guardSelf_total :
    TotalSpec (CallRet.none (Γ := [])) guardSelf cdlIn![uint x]{ x > 0 } .tt .tt :=
  total_of_zero (args := call_part% 0 guardCall) (by sol_symex; sol_close)
    fun _ _ _ _ _ _ => ⟨_, rfl⟩

end Halts

/-! ## 5. One call of two lowers the measure -/

namespace PingPong

def pingCall := sol{ uint z = ping(1); }

inductive Pair where
  | ping | pong
  deriving DecidableEq
abbrev Word := Prog Attack [.val .uint, .val .uint] [.val .uint, .val .uint]

def frame : Pair → (Pair → Nat) → (Pair → Unit → Word) → Word
  | .ping => rec_frame% pingCall "ping" ["ping" ↦ Pair.ping, "pong" ↦ Pair.pong]
  | .pong => rec_frame% pingCall "pong" ["ping" ↦ Pair.ping, "pong" ↦ Pair.pong]

/-- `ping` and `pong`, `measured_by m`, for any `m`, where neither argument reverts. -/
def Ping {k : Nat} (m : Pair → LoopMetrics Attack [.val .uint] k) (b : NatTuple k) :
    RecGroup Attack Pair k where
  ps _ := [.val .uint]
  rs _ := [.val .uint]
  body := frame
  requires
    | .ping => cdlIn![uint n]{ n > 0 }
    | .pong => cdlIn![uint n]{
        n < 115792089237316195423570985008687907853269984665640564039457584007913129639935 }
  ensures _ := .tt
  measure := m
  bound := b
  funs := [.ping, .pong]
  complete i := by cases i <;> decide

/-- `requires true; ensures false`, at the box: the body does not return. -/
abbrev Never (b : Word) : Prop :=
  RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure b .tt (.not .tt) .box

theorem frame_never (i : Pair) (d) (t : Pair → Unit → Word) (ih : ∀ j, Never (t j ())) :
    Never (frame i d t) := by
  cases i
  replace ih := ih .pong
  rotate_left
  replace ih := ih .ping
  all_goals
    dsimp only [frame]
    refine ⟨FunContract.forall_val ?_, ?_, rfl⟩
    · apply FunContract.ofValidCtx [.user "n"]
      at_literals sol_symex_rec
      rec_contract ih
      case pre => at_literals sol_symex; sol_close
      case post => at_literals sol_symex; sol_close
    · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
      rfl

variable {k : Nat} (m : Pair → LoopMetrics Attack [.val .uint] k) (b : NatTuple k)

theorem never (D : Nat) (i : Pair) : Never ((Ping m b).callBody D i ()) :=
  RecGroup.unroll_induct (F := Ping m b) (base' := fun _ => Prog.recBase)
    (fun _ _ b _ => Never b) (fun _ => RecContract.base ..) (fun _ h => h)
    (fun i _ d t _ ih => frame_never i d t ih) i

/-- **No measure**: neither obligation holds of the pair. -/
theorem ping_refused : ¬ (Ping m b).Decreases ∧ ∀ μ, ¬ (Ping m b).Measured μ :=
  (Ping m b).refused (i := .ping) ret1 (at1 ⟨1, rfl⟩)
    rfl (req := .tt) trivial (fun D => never m b D .ping)

/-- `down` and `step`, both `measured_by n`. -/
def DownN : RecGroup Decreasing Mutual.Pair 1 :=
  { Mutual.Down with measure := fun _ => .cons (param .here) .nil, bound := words 1 }

def one : State Decreasing [.val .uint] := (State.init Decreasing).push (t := .val .uint) ⟨1, rfl⟩

/-- Callees that are right below `n = 1`: `down(0)` returns 0, `step` is never called there. -/
def below1 (base : DownN.Body .step) : (j : Mutual.Pair) → Unit → DownN.Body j
  | .down => fun _ => .nil
  | .step => fun _ => base

theorem lt_one {j : Mutual.Pair} {τ : State Decreasing (DownN.ps j)}
    (h : NatTuple.Lt (DownN.rank j τ) (1, ())) : τ.env.1 = ⟨0, rfl⟩ := by
  have h : τ.env.1.1.toNat < 1 := (Prod.lex_def.1 h).elim id fun h => h.2.elim
  have := PrimTy.uint_nonneg τ.env.1
  exact Subtype.ext (show τ.env.1.1 = 0 by omega)

theorem below1_ok (base) (j : Mutual.Pair) (τ : State Decreasing (DownN.ps j))
    (hj : holds τ (DownN.requires j)) (hlt : NatTuple.Lt (DownN.rank j τ) (1, ())) :
    DownN.Returns j (below1 base j ()) τ := by
  have h0 := lt_one hlt
  cases j with
  | down =>
    intro Γ Γ' ret
    refine ⟨_, rfl, ?_⟩
    obtain ⟨_, _, _, ⟨v, _⟩, _, _, _⟩ := τ
    cases h0
    cases ret with
    | val => rfl
    | rets bs => cases bs with | snoc bs => cases bs; rfl
  | step =>
    have h : (0 : Int) < τ.env.1.1 := of_decide_eq_true (Option.some.inj hj.2)
    rw [h0] at h
    exact (show False from absurd h (by decide)).elim

theorem downN_refused : ¬ DownN.Decreases ∧ ∀ μ, ¬ DownN.Measured μ := by
  have run : ∀ o, Prog.run (ret1.enterT one).st
      (DownN.body .down (fun _ => 0) (below1 Prog.recBase)) ≠ .ok o := fun _ => nofun
  refine ⟨fun h => ?_, fun μ h => ?_⟩
  · obtain ⟨_, h, _⟩ := h.frame .down (fun _ => 0) (below1 Prog.recBase) one rfl
      (below1_ok _) ret1
    exact run _ h
  · have hd := (h.frame .down (fun _ => 0) (below1 diverges) (⟨1, rfl⟩, ()) (fun j =>
      ⟨fun ret τ hτ => by
        obtain ⟨o, ho, he⟩ := below1_ok _ j τ hτ.1 ((holds_below τ _ _ rfl).1 hτ.2) ret
        rw [ho]
        exact ⟨he, nofun⟩, by cases j <;> cases μ _ <;> rfl, by cases j <;> rfl⟩)).1
      ret1 one ⟨rfl, rfl, trivial⟩
    obtain ⟨_, h, _⟩ := (h.unbounded .down (fun _ => 0) (below1 diverges)
      (below1 Prog.recBase) fun
        | .down => .nil
        | .step => .bottom).returns hd
    exact run _ h

end PingPong

/-! ## 6. A frame formula that omits a written location -/

namespace Frame

def bothCall : Fml Attack [] := dl!{ [ both(1); ] true }
abbrev bothArgs := call_part% 0 bothCall
abbrev bothBody := call_part% 2 bothCall

abbrev setsA : Fml Attack (Olds ++ [.val .uint]) :=
  cdlIn![uint x, old, oldNet]{ find(storage, a) = x }

/-- The run: `both(1)` leaves 1 in `b`, which was 0. -/
theorem keeps_refused : ¬ TotalSpec (CallRet.none (Γ := [])) bothBody .tt setsA
    cdlIn![uint x, old, oldNet]{ find(storage, b) = find(old, b) } := fun h =>
  have h : (⟨1, rfl⟩ : PrimTy.uint.Denote) = ⟨0, rfl⟩ :=
    Option.some.inj (h.normal (at1 ⟨1, rfl⟩) trivial).1.2
  absurd h (by decide)

theorem silent_total : TotalSpec (CallRet.none (Γ := [])) bothBody .tt setsA .tt := by
  refine ⟨FunContract.ofValid' (args := bothArgs) ?_, fun _ h => absurd trivial h⟩
  sol_symex; sol_close

/-- From the fresh state, where `b` is 0. -/
theorem caller_false : ¬ (⊨ᶠ dl!{ b == 0 → ⟨ both(1); ⟩ b == 0 }) := fun h => by
  have h := h (State.init Attack) rfl
  rw [holds_modal_iff] at h
  have h : (⟨1, rfl⟩ : PrimTy.uint.Denote) = ⟨0, rfl⟩ := Option.some.inj h.1
  exact absurd h (by decide)

/-- `silent_total` does not prove it: the "post" goal of `useTotalC` is not valid. -/
theorem post_invalid : ¬ Fml.Valid ((Hyps.nil.pre dl!{ b == 0 }).wrap (Fml.callPost .nonpayable
    bothArgs (CallRet.none (Γ := [])) (.and setsA .tt) .nil .nil dl!{ b == 0 } .diamond)) :=
  fun h => caller_false (useTotalC (H := Hyps.nil.pre dl!{ b == 0 }) (f := "both") silent_total
    (by sol_symex; sol_close) h)

end Frame

open Lean Elab Command in
run_elab do
  let mut found : CollectAxioms.State := {}
  for target in [``Unsat.inc_refused, ``Unsat.box_vacuous, ``Unsat.reverting_accepted,
      ``Unsat.stay_vacuous, ``Gas.under_accepted, ``Gas.under_not_revert, ``Gas.one_frame,
      ``Gas.under_refused, ``Gas.under_body, ``Gas.source_run, ``Gas.falls_unless_zero,
      ``Halts.fail_run, ``Halts.guard_refused, ``Halts.guard_box_refused, ``Halts.fail_refused,
      ``Halts.fail_total, ``Halts.guardTry_body, ``Halts.guardSelf_run, ``Halts.guardSelf_total,
      ``PingPong.ping_refused, ``PingPong.downN_refused, ``Frame.keeps_refused,
      ``Frame.post_invalid] do
    found := ((CollectAxioms.collect target).run (← getEnv)).run found |>.2
  unless found.axioms.all [``propext, ``Classical.choice, ``Quot.sound].contains do
    throwError "unexpected logical dependencies: {found.axioms}"

end Solidity.HuntTotalSpecs
