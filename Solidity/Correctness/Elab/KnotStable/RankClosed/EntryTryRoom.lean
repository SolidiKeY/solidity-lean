import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRank
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementCore
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementTry
import Solidity.Correctness.Elab.KnotStable.RankClosed.SelfCallHeads

/-!
# The addition for a `try` at the other arms of the common rank

`EntryStatementTry.tried C` adds to `refined C` the largest `room` of a `try` in a statement. The table
has the requests, read off the production arms, whose child may hold a `try` that the parent does not,
or holds one after a rewrite or in another scope.

| request | the addition | here |
|---|---|---|
| a block, `checked`; a clause of a `try` | does not rise | `nested`; `roomed_lt` |
| a branch of an `if`, the body of a lowered loop | does not rise | `EntryStatementTry.deep_child` |
| `unchecked`, after its rewrite | does not rise | `unchecked_deep` |
| a source loop, prepared and lowered | not compared: the payment drops | `entry_nested` |
| `.callRet` of `#callValue(r.g, …)` or of an external function value | **can rise** (`external_rises` there, at `x.g()`) | `Writes`, `final_writes` |
| the other statements of a dispatch (`SelfCallHeads.dispatch_none`) | none | `added_none` |
| what the hoist of an operand asks for up to its calls (`Requests`) | none | `added_request` |
| any `.callRet` | none | `added` |
| the body of an inlined function | **can rise**: its `.callRet` adds nothing | not compared |
| the body of a recursive function, a frame at a time and with other `funs` | **can rise**, likewise | not compared |

At the last two `ElabScope.callRank`, which is compared before the rank, has to drop; that is not proved
here. `final` has two changes.
* **The room reads the operands as they are written** (`raw`), not ordered by the functions in scope. It
  is no smaller (`room_le`), and neither the scope nor the rewrite of `unchecked` raises it.
* **A component `tally S` stands before the last one**: `value S`, except that a `.callRet` marked
  `selfFrame`, as the self calls of a `try` and of a send are, does not pay its head. It rises at no
  request of a `try` (`tally_try`), and drops where an unmarked `.callRet` writes one, if the head of
  the name is charged (`writes_tally`). `EntryStatementTry.paid` drops there itself where every charge
  that is due is below the head (`writes_paid`).

**The base `t` is a parameter.** `carries`: a drop of `t` stays one if the addition does not rise.
`lift`: so does a comparison at the rank that ends in `t`, if `tally S` does not rise either. `TryBase`
is what a `try` asks of `t` and the room (`tryBounds`); `refined C` and `raw C` meet it (`refined_base`).

**What is left**, besides `Solidity.Goals.elabKernelTotal`, which stays open:
* `entry_nested` has `value` in the first two places. At `paid`, which `final` has there, `nested` asks
  for the comparisons of the self-call charge.
* `final_writes` excludes a parent marked `selfFrame`. Such a `.callRet` of `#callValue` needs a contract
  function of that name; `tally S` can then rise to the call of a function value (`self_dispatch`).
* A dispatch through a name that is not `RaisedEntry.Raised` is not covered.
* The other arms (branches, lowered loops, the hoist of a call and of a builtin among them) have to show
  that `tally S` and the addition do not rise, or that an earlier component drops.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryTryRoom
open Semantics ElabV2 ElabV3 ElabAgree CallArm StatementLexLift
open ElabAgree.HoistCallTailDecreases (Requests)
open ElabAgree.StmtDecreases (LoopPrepared Lowers sourceLoop)
open ElabAgree.TryDecreases (TryBoundsV2)
open EntryStatementTry (makers makers_plain deep deep_le deep_quiet deep_child deep_self due dues paid
  arity arities room ordered tried costs request_le paid_follows paid_self)
open FreshCallValue (refined)
open RankPotential (Within unit bind_ok)
open TryPushPaymentCharges (TryRequest)
open DispatchReserve (Scheme Light Pays value)
open RaisedStatementEffects (Meets)
open StatementStructuralReserve (Kept)
open EntryStatementCore (charged)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc sc' : ElabScope} {i j : Call}
  {S : ElabScope → Scheme} {n : Nat} {e : RawExpr} {g : String} {args as : List RawExpr}
  {rets : List (RawTy × String)} {ok err : List RawStmt} {code : Option String}
  {pnc other : List RawStmt} {s t : RawStmt}
local notation "tryStmt" => RawStmt.tryCall e g args rets ok err code pnc other
local notation "Asked" => TryRequest C R e g args rets ok err code pnc other sc
local notation "front" => StatementLexLift.pair
local infix:50 " ≺ " => WellFoundedRelation.rel

/-! ## The room, read off the operands as they are written -/
/-- What a `try` with the receiver and arguments `es` adds: `EntryStatementTry.room`, without
ordering the operands by the functions in scope first. -/
def raw (C : Contract) (es : List RawExpr) : Nat :=
  4 * ((EntryStatementTry.level C + arities es) * (2112 * ElabCallHeight.heights es + 110) +
    10 * unit C + es.length + 60)
/-- What `ρ` says at a `try`, from its receiver and arguments. -/
def site (ρ : List RawExpr → Nat) : RawStmt → Nat
  | .tryCall e _ args .. => ρ (e :: args)
  | _ => 0
/-- Read private names of `LoopPreparationPeak` and `EntryStatementTry`, instead of copying them. -/
local elab "private_names " file:ident ids:ident* : command =>
  Lean.Elab.Command.modifyScope fun s => { s with openDecls := ids.toList.map (fun id =>
    Lean.OpenDecl.explicit id.getId (Lean.mkPrivateNameCore
      (`Solidity.Correctness.Elab.KnotStable.RankClosed ++ file.getId)
      (`Solidity.ElabKnotLaws.RankClosed ++ file.getId ++ id.getId))) ++ s.openDecls }
private_names LoopPreparationPeak mapMFuel_keep mapM_args
private_names EntryStatementTry args_le constructors request_plain
private theorem heights_le {es : List RawExpr} (h : ∀ a ∈ es, ElabCallHeight.height a ≤ n) :
    ElabCallHeight.heights es ≤ n := by
  induction es <;> simp_all [ElabCallHeight.heights, Nat.max_le]
private theorem arities_le {es : List RawExpr} : arities es ≤ n ↔ ∀ a ∈ es, arity a ≤ n := by
  induction es <;> simp_all [arities, Nat.max_le]
private theorem select_arity (ps ns : List String) (as : List RawExpr) :
    arities (ps.map fun p => (lookupBy p (ns.zip as)).getD (.num 0)) ≤ arities as := by
  refine arities_le.mpr fun x hx => ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  have low := arities_le.mp (Nat.le_refl (arities as))
  cases h : lookupBy p (ns.zip as) with
  | none => exact Nat.zero_le _
  | some y => exact low y (List.of_mem_zip (lookupBy_eq_some_mem h)).2
/-- Ordering named arguments does not raise `arity`: it checks that as many are given as there are. -/
private theorem order_arity (funs : List (Name × FunDecl)) (a b : RawExpr)
    (run : a.orderNamed funs = .ok b) : arity b ≤ arity a := by
  unfold RawExpr.orderNamed at run
  refine mapMFuel_keep constructors (fun a b hb => ?_) _ a b run
  cases a <;> simp only [] at hb
  case named f ns as =>
    split at hb
    case h_2 => cases hb; exact Nat.le_refl _
    case h_1 d _ =>
      have := select_arity (d.params.map (·.1)) ns as
      split at hb <;> try cases hb
      next len =>
        simp only [Bool.and_eq_true, beq_iff_eq, pure_bind] at len hb
        split at hb <;> cases hb
        simp only [arity, List.length_map, len.1] at this ⊢; omega
  all_goals repeat' first | simp only [pure_bind] at hb | split at hb
  all_goals cases hb
  all_goals simp only [arity, arities]; omega
/-- The wrapping rewrite does not raise `arity`. -/
private theorem uncheck_arity (a b : RawExpr) (run : a.uncheck = .ok b) : arity b ≤ arity a := by
  unfold RawExpr.uncheck at run
  refine mapMFuel_keep constructors (fun a b hb => ?_) _ a b run
  obtain ⟨mid, hm, hb⟩ := bind_ok hb
  have fold : arity mid ≤ arity a := by
    rcases ElabHoist.foldConst_same_or_lit a mid hm with rfl | lit
    · exact Nat.le_refl _
    · unfold RawExpr.isLit at lit; split at lit <;> first | exact Nat.zero_le _ | cases lit
  cases mid <;> simp only [] at hb <;> cases hb <;> simpa only [arity] using fold
/-- What both comparisons use of `raw`. -/
private theorem raw_mono {es es' : List RawExpr}
    (high : ElabCallHeight.heights es' ≤ ElabCallHeight.heights es) (many : arities es' ≤ arities es) :
    (EntryStatementTry.level C + arities es') * (2112 * ElabCallHeight.heights es' + 110) ≤
      (EntryStatementTry.level C + arities es) * (2112 * ElabCallHeight.heights es + 110) :=
  Nat.mul_le_mul (by omega) (by omega)
private theorem room_try (funs : List (Name × FunDecl)) : room C funs tryStmt ≤ raw C (e :: args) := by
  have low : ∀ a ∈ ordered funs tryStmt, ElabCallHeight.height a ≤ ElabCallHeight.heights (e :: args) ∧
      arity a ≤ arities (e :: args) := fun a ha => by
    unfold ordered at ha; split at ha
    next t run =>
      obtain ⟨b, hb, rfl | h⟩ := RawStmt.mapExprsM_origin _ _ _ run a ha
      · exact ⟨ElabCallHeight.mem_height_le hb, arities_le.mp (Nat.le_refl _) _ hb⟩
      · exact ⟨Nat.le_trans (orderNamed_height funs b a h) (ElabCallHeight.mem_height_le hb),
          Nat.le_trans (order_arity funs b a h) (arities_le.mp (Nat.le_refl _) _ hb)⟩
    next => cases ha
  have := raw_mono (C := C) (heights_le (low · · |>.1)) (arities_le.mpr (low · · |>.2))
  simp only [room, raw, List.length_cons]; omega
/-- **The room of the ordered operands is at most `raw`**, whatever functions are in scope. -/
theorem room_le (funs : List (Name × FunDecl)) (s : RawStmt) : room C funs s ≤ site (raw C) s := by
  cases s <;> first | exact room_try funs | exact Nat.zero_le _
/-- The wrapping rewrite of the receiver and the arguments does not raise `ρ`. -/
def Keeps (ρ : List RawExpr → Nat) : Prop := ∀ e e' as as', e.uncheck = .ok e' →
  as.mapM RawExpr.uncheck = .ok as' → ρ (e' :: as') ≤ ρ (e :: as)
theorem raw_keeps (C : Contract) : Keeps (raw C) := fun e e' as as' he hs => by
  have run : (e :: as).mapM RawExpr.uncheck = .ok (e' :: as') := by
    rw [List.mapM_cons, he]; simp only [bind, Except.bind, hs]; rfl
  obtain ⟨len, many⟩ := args_le (mapM_args (fun a _ b => uncheck_arity a b) run)
  have high := mapM_potentials v2Weights RawExpr.uncheck (fun a b h => by
    simpa only [exprPotential_v2Weights] using UncheckedNegationEntryV2.uncheck_height_le a b h) _ _ run
  have := raw_mono (C := C) (by simpa only [exprPotentials_v2Weights] using high) many
  simp only [raw, len]; omega
private theorem deep_iff {ρ : List RawExpr → Nat} : deep (site ρ) s ≤ n ↔
    site ρ s ≤ n ∧ ∀ b ∈ s.blocks, ∀ t ∈ b, deep (site ρ) t ≤ n := by
  simp only [deep_le, makers]
  rw [RawStmt.flatMapDeep_eq]
  simp only [List.forall_mem_append, List.mem_flatMap]
  refine and_congr ?_ ⟨fun h b hb t ht m hm => h m ⟨b, hb, t, ht, hm⟩,
    fun h m ⟨b, hb, t, ht, hm⟩ => h b hb t ht m hm⟩
  cases s <;> simp [site]
section Uncheck
attribute [local irreducible] RawExpr.uncheck
private theorem uncheck_deep {ρ : List RawExpr → Nat} (keep : Keeps ρ) (m : Nat) :
    ∀ ss, CalleeKernel.listWeight ss = m → ∀ out, uncheckStmts ss = .ok out →
      (∀ s ∈ ss, deep (site ρ) s ≤ n) → ∀ s ∈ out, deep (site ρ) s ≤ n := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rintro (_ | ⟨s, ss⟩) rfl out h low
    · rw [uncheckStmts.eq_def] at h; cases h; exact low
    obtain ⟨hs, htail⟩ := List.forall_mem_cons.mp low
    have rest {b out : List RawStmt} (h : uncheckStmts b = .ok out)
        (hb : CalleeKernel.listWeight b < CalleeKernel.stmtWeight s + CalleeKernel.listWeight ss) :
        (∀ t ∈ b, deep (site ρ) t ≤ n) → ∀ t ∈ out, deep (site ρ) t ≤ n := ih _ hb b rfl out h
    clear ih low
    have pos := CalleeKernel.stmtWeight_pos s
    obtain ⟨own, blocks⟩ := deep_iff.mp hs
    rw [uncheckStmts.eq_def] at h
    cases s <;> try cases ‹OFMode›
    all_goals first
      | (cases h; done)
      | (obtain ⟨s', head, h⟩ := bind_ok h
         obtain ⟨ss', run, h⟩ := bind_ok h; cases h
         refine List.forall_mem_cons.mpr ⟨deep_iff.mpr
           ⟨?_, RawStmt.mapExprsM_blocks _ _ s' head ▸ blocks⟩, rest run (by omega) htail⟩
         simp only [RawStmt.mapExprsM] at head
         repeat' (obtain ⟨_, _, next⟩ := bind_ok head; clear head
                  have head := next; clear next)
         cases head; exact Nat.zero_le _)
      | (simp only [pure_bind] at h
         repeat' (obtain ⟨_, _, next⟩ := bind_ok h; clear h
                  have h := next; clear next)
         cases h
         refine List.forall_mem_cons.mpr ⟨deep_iff.mpr ?_, rest ‹uncheckStmts ss = .ok _› (by omega) htail⟩
         clear hs htail
         simp only [CalleeKernel.stmtWeight, RawStmt.blocks, site, List.forall_mem_cons,
           List.not_mem_nil, false_implies, implies_true, and_true] at *
         grind [Keeps])
end Uncheck
/-- **The rewrite of `unchecked` does not raise the addition**: a rewritten statement adds at most
what the block does. -/
theorem unchecked_deep {ρ : List RawExpr → Nat} (keep : Keeps ρ) (ss body : List RawStmt)
    (run : uncheckStmts ss = .ok body) : ∀ t ∈ body, deep (site ρ) t ≤ deep (site ρ) (.unchecked ss) :=
  uncheck_deep keep _ ss rfl body run fun _ hs => deep_child (.head _) hs

/-! ## The repaired last components -/
/-- What `ρ` adds to a request: at a statement the largest value at a `try` in it, else nothing. -/
def added (ρ : List RawExpr → Nat) : Call → Nat
  | .stmt s => deep (site ρ) s
  | _ => 0
/-- **The last component** `t` with the addition of `ρ`. -/
def roomed (ρ : List RawExpr → Nat) (t : Call → ElabScope → Nat) (i : Call) (sc : ElabScope) : Nat :=
  t i sc + added ρ i
/-- **The component before it**: `value S`, but the self call of a `try` or a send, the only
`.callRet` that production marks `selfFrame`, does not pay its head. -/
def tally (S : ElabScope → Scheme) : Call → ElabScope → Nat
  | .callRet _ as _ _ _ _ _ true, sc => exprPotentials (S sc).w as
  | i, sc => value S i sc
/-- The rank: two earlier components, `tally S`, then `t` with the addition of `ρ`. -/
abbrev rank (A B : Call → ElabScope → Nat) (S : ElabScope → Scheme) (ρ : List RawExpr → Nat)
    (t : Call → ElabScope → Nat) : Call → ElabScope → ((Nat × Nat) × Nat) × Nat :=
  front (front (front A B) (tally S)) (roomed ρ t)

variable {A B u : Call → ElabScope → Nat} {ρ : List RawExpr → Nat}
theorem tally_le (i : Call) (sc : ElabScope) : tally S i sc ≤ value S i sc := by
  unfold tally; split <;> first | exact Nat.le_refl _ | exact Nat.le_add_left _ _
/-- **A strict drop of `t` stays one** if the addition does not rise. -/
theorem carries (low : u i sc' < u j sc) (keep : added ρ i ≤ added ρ j) :
    roomed ρ u i sc' < roomed ρ u j sc :=
  Nat.add_lt_add_of_lt_of_le low keep
/-- **A comparison at the rank that ends in `t` is one at the repaired rank**, if neither `tally S` nor
the addition rises. -/
theorem lift (low : front (front A B) u i sc' ≺ front (front A B) u j sc)
    (count : tally S i sc' ≤ tally S j sc) (keep : added ρ i ≤ added ρ j) :
    rank A B S ρ u i sc' ≺ rank A B S ρ u j sc := by
  rcases rel_iff.mp low with drop | ⟨tie, drop⟩
  · exact rel_iff.mpr (.first (rel_iff.mpr (.first drop)))
  rcases Nat.lt_or_eq_of_le count with fewer | same
  · exact rel_iff.mpr (.first (rel_iff.mpr (.inr ⟨tie, fewer⟩)))
  · exact rel_iff.mpr (.inr ⟨Prod.ext tie same, carries drop keep⟩)
/-- **A drop of `tally S` is enough** where the earlier two do not rise, whatever `ρ` and `t` are. -/
theorem counted (a : A i sc' ≤ A j sc) (b : B i sc' ≤ B j sc) (low : tally S i sc' < tally S j sc) :
    rank A B S ρ u i sc' ≺ rank A B S ρ u j sc :=
  rel_iff.mpr (.first (rel_iff.mpr (.of_stays
    (NestedOrdinaryOutside.stays_pair_iff.mpr (.inr ⟨a, b⟩)) low)))
/-- Three components that do not rise. -/
private theorem stays (a : A i sc' ≤ A j sc) (b : B i sc' ≤ B j sc) (c : tally S i sc' ≤ tally S j sc) :
    Stays (front (front A B) (tally S)) i sc' (front (front A B) (tally S) j sc) := by
  rcases NestedOrdinaryOutside.stays_pair_iff.mpr (.inr ⟨a, b⟩) with drop | tie
  · exact .inl (rel_iff.mpr (.first drop))
  · exact (Nat.lt_or_eq_of_le c).imp (rel_iff.mpr <| .inr ⟨tie, ·⟩) (Prod.ext tie ·)
/-- A statement that requests no self call has no `try`, so nothing is added. -/
theorem added_none (h : s.flatMapDeep SelfCallHeads.selfRoots = []) : added ρ (.stmt s) = 0 := by
  refine Nat.le_zero.mp ?_
  generalize size : CalleeKernel.stmtWeight s = k
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    rw [RawStmt.flatMapDeep_eq] at h
    obtain ⟨own, blocks⟩ := List.append_eq_nil_iff.mp h
    show deep (site ρ) s ≤ 0
    refine deep_iff.mpr ⟨(by cases s <;> first | exact Nat.le_refl _ | cases own), fun b hb t ht => ?_⟩
    have := (mem_le ht).2.2; have := (block_le hb).2.2
    exact ih _ (by omega) (List.flatMap_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp blocks b hb) t ht) rfl
/-- **The requests of `Requests` hold no `try`**, so nothing is added to them. -/
theorem added_request {a : RawExpr} (h : Requests C R a i) : added ρ i = 0 := by
  cases i <;> first | rfl | exact deep_quiet (request_plain h _ rfl)
/-- **The statements with a `try` that the `.callRet` of `f` writes**: the external call of a member, by
`callValueWith`, and the selector chain of an external function value, by `extDispatchWith`. -/
inductive Writes : String → List RawExpr → RawStmt → Prop
  | member {r r' g as s} : r' = r ∨ r' = .env .selfAddress → GeneratedExtCall r' g as s →
      Writes callValueName (.field r g :: as) s
  | chain {f args r sl as n s} : (∀ a ∈ as, Operand args a) → SelectorChain r sl as n s →
      Writes f args s

variable {f : String} {res : Option (Var × PrimTy)} {w : Nat} {tg c₀ rn sf : Bool}
/-- Such a statement costs at most the arguments. -/
theorem writes_value (L : Light (S sc)) (h : Writes f args s) :
    value S (.stmt s) sc ≤ exprPotentials (S sc).w args := by
  cases h with
  | @member r r' g as s hr h =>
    refine (DispatchReserve.external_le (S := S) L h ?_ (Nat.le_max_right _ _)).value
    refine Nat.le_trans ?_ (Nat.le_max_left _ _)
    rcases hr with rfl | rfl <;> simp only [exprPotential, L.atom] <;> omega
  | chain ha h =>
    refine (DispatchReserve.selectorChain_le (S := S) L h (potentials_le _ _ _ fun e he => ?_)).value
    rcases ha e he with h | ⟨z, rfl⟩
    · exact argument_le _ h
    · rw [exprPotential, L.atom]; exact Nat.zero_le _
/-- A bound on what is due at every name bounds what is due in it. -/
theorem writes_due {funs : List (Name × FunDecl)} {T : Scheme} (h : Writes f args s)
    (all : ∀ g, due C funs T g ≤ n) : deep (dues C funs T) s ≤ n := by
  have one {r g as s} (h : GeneratedExtCall r g as s) : deep (dues C funs T) s ≤ n :=
    deep_le.mpr fun m hm => by
      cases h <;> simp [makers, RawStmt.flatMapDeep] at hm <;> subst hm <;> exact all _
  cases h with
  | member _ h => exact one h
  | chain _ h =>
    induction h with
    | other h => exact one h
    | test _ _ _ h ih =>
      refine deep_le.mpr fun m hm => ?_
      rw [makers, RawStmt.flatMapDeep_eq] at hm
      simp only [RawStmt.blocks, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append] at hm
      exact hm.elim (deep_le.mp (one h) m) (deep_le.mp ih m)
/-- **An earlier component does not rise at a name that pays, and drops where every due is below its
head**, at `EntryStatementTry.paid`. -/
theorem writes_paid [FreshNames] (P : Pays (S sc) sc f) (h : Writes f args s) :
    paid C S (.stmt s) sc ≤ paid C S (.callRet f args res w tg c₀ rn sf) sc ∧
    ((∀ g, due C sc.funs (S sc) g < (S sc).head f) →
      paid C S (.stmt s) sc < paid C S (.callRet f args res w tg c₀ rn sf) sc) := by
  have own := writes_value (S := S) P.light h
  have low (g) : due C sc.funs (S sc) g ≤ (S sc).head f := by
    have := P.head g; unfold due; split <;> omega
  have := writes_due h low
  simp only [paid, EntryStatementTry.paidAt, value] at own ⊢
  refine ⟨by omega, fun small => ?_⟩
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) (small f)
  have := writes_due (C := C) (funs := sc.funs) (T := S sc) (n := (S sc).head f - 1) h
    fun g => by have := small g; omega
  omega
/-- **`tally S` drops there**, if the head of `f` is charged. -/
theorem writes_tally (L : Light (S sc)) (head : 0 < (S sc).head f) (h : Writes f args s) :
    tally S (.stmt s) sc < tally S (.callRet f args res w tg c₀ rn false) sc := by
  have := writes_value L h
  simp only [tally, value] at this ⊢; omega
/-- **The self call of a name `#callValue`** is a step that `tally S` may not cover: it rises to the
call of the function value in its first argument exactly if that name is charged. -/
theorem self_dispatch (L : Light (S sc)) (h : String) : tally S (.callRet h as res w tg false rn false) sc ≤
      tally S (.callRet callValueName (.name h :: as) none 256 tg false false true) sc ↔
      (S sc).head h = 0 := by
  simp only [tally, value, exprPotentials, exprPotential, L.atom]; omega

/-! ## The requests of a `try` -/
/-- **What a `try` asks of the base `t`**: where a request holds no call statement, `try` or send, the
addition covers it; from the statement to those of its clauses `t` drops itself. -/
structure TryBase [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (ρ : List RawExpr → Nat)
    (u : Call → ElabScope → Nat) (e : RawExpr) (g : String) (args : List RawExpr)
    (rets : List (RawTy × String)) (ok err : List RawStmt) (code : Option String)
    (pnc other : List RawStmt) (sc : ElabScope) : Prop where
  quiet : ∀ i sc', TryRequest C R e g args rets ok err code pnc other sc i sc' →
    (∀ t, i = .stmt t → makers t = []) →
      u i sc' < roomed ρ u (.stmt (.tryCall e g args rets ok err code pnc other)) sc
  own : ∀ t, t ∈ ok ∨ (RawStmt.catchBinder? pnc).1 = none ∧ t ∈ pnc →
    u (.stmt t) sc < u (.stmt (.tryCall e g args rets ok err code pnc other)) sc
  clause : ∀ t, t ∈ err ∨ t ∈ pnc ∨ t ∈ other →
    u (.stmt t) {sc with top := false} < u (.stmt (.tryCall e g args rets ok err code pnc other)) sc

variable [FreshNames]
/-- **The last component drops at every request of a `try`.** -/
theorem roomed_lt (base : TryBase C R ρ u e g args rets ok err code pnc other sc)
    (h : Asked i sc') : roomed ρ u i sc' < roomed ρ u (.stmt tryStmt) sc := by
  have free (none : ∀ t, i = .stmt t → makers t = []) :
      roomed ρ u i sc' < roomed ρ u (.stmt tryStmt) sc := by
    have zero : added ρ i = 0 := by cases i <;> first | rfl | exact deep_quiet (none _ rfl)
    rw [roomed, zero, Nat.add_zero]; exact base.quiet i sc' h none
  cases h with
  | operand _ _ hi => exact free (request_plain hi)
  | attempt => exact free nofun
  | check ht => exact free fun t eq => by cases eq; exact makers_plain (R := R) (.check ht)
  | binder => exact free fun t eq => by cases eq; exact makers_plain (R := R) (.binder _ _)
  | own ht =>
    refine carries (base.own _ ht) ?_
    rcases ht with ht | ⟨_, ht⟩ <;> exact deep_child (by simp [RawStmt.blocks]) ht
  | clause ht =>
    refine carries (base.clause _ ht) ?_
    rcases ht with ht | ht | ht <;> exact deep_child (by simp [RawStmt.blocks]) ht
/-- **`refined C` meets it with the room `raw C`.** -/
theorem refined_base (sub : ∀ a b, R a b → Within C a b) :
    TryBase C R (raw C) (refined C) e g args rets ok err code pnc other sc where
  quiet i sc' h none := by
    have low := EntryStatementTry.last_lt sub h
    have same : tried C i sc' = refined C i sc' := by
      cases i <;> first | rfl | rw [tried, deep_quiet (none _ rfl), Nat.add_zero]
    have wide : deep (room C sc.funs) tryStmt ≤ deep (site (raw C)) tryStmt :=
      deep_le.mpr fun m hm => Nat.le_trans (room_le sc.funs m) (deep_le.mp (Nat.le_refl _) m hm)
    rw [same, tried] at low
    exact Nat.lt_of_lt_of_le low (Nat.add_le_add_left wide _)
  own _ ht := RefinedPotential.transfer_stmt rfl (Try.own_field _ ht)
  clause _ ht := RefinedPotential.transfer_stmt rfl (Try.clause_field _ ht)
/-- **`tally S` does not rise at any request of a `try`**, without a condition on the self call. -/
theorem tally_try (M : Meets C R S sc tryStmt) (same : S {sc with top := false} = S sc)
    (h : Asked i sc') : tally S i sc' ≤ tally S (.stmt tryStmt) sc := by
  by_cases self : ∃ raw targets, i = .callRet g raw none 256 targets false false true
  · obtain ⟨raw, targets, rfl⟩ := self
    cases h with
    | operand _ _ hi =>
      have none {a} : ¬ Requests C R a (.callRet g raw none 256 targets false false true) := fun r => by
        generalize eq : Call.callRet .. = i at r; induction r <;> simp_all
      exact (none hi).elim
    | attempt _ _ _ _ simple =>
      have zero := RaisedStatementEffects.attempt_value (g := g)
        (RaisedStatementEffects.value_reads R (RaisedStatementEffects.freed S)) (sc := sc)
        ⟨M.light.atom, M.light.binary⟩ M.unary simple targets
      simp only [value, RaisedStatementEffects.freed, Nat.zero_add] at zero
      exact Nat.le_trans (Nat.le_of_eq zero) (Nat.zero_le _)
  · exact Nat.le_trans (tally_le _ _) (RaisedStatementEffects.other_le
      (RaisedStatementEffects.value_reads R S) M same h fun raw targets eq => self ⟨raw, targets, eq⟩)
/-- **`TryBoundsV2` at the repaired rank**, for two components that no request raises. -/
theorem tryBounds (M : Meets C R S sc tryStmt) (same : S {sc with top := false} = S sc)
    (base : TryBase C R ρ u e g args rets ok err code pnc other sc)
    (low : ∀ i sc', Asked i sc' → A i sc' ≤ A (.stmt tryStmt) sc ∧ B i sc' ≤ B (.stmt tryStmt) sc) :
    TryBoundsV2 C R (rank A B S ρ u) e g args rets ok err code pnc other sc
      (rank A B S ρ u (.stmt tryStmt) sc) := by
  have all (i sc') (h : Asked i sc') : rank A B S ρ u i sc' ≺ rank A B S ρ u (.stmt tryStmt) sc :=
    rel_iff.mpr (.of_stays (stays (low i sc' h).1 (low i sc' h).2 (tally_try M same h)) (roomed_lt base h))
  exact ⟨fun s' Γ prep a ha i hi => all i sc (.operand prep ha hi), fun declared entry raw targets
    len simple => all _ sc (.attempt targets declared entry len simple), fun t ht => all _ sc (.check ht),
    fun t ht => all _ sc (.own ht), fun t ht => all _ _ (.clause ht), fun T x k hk => all _ _ (.binder hk)⟩
/-- **The four comparisons of `StatementClosed.Nested` pass to the repaired rank.** The addition does not
rise at the first three, which come from the rank that ends in `t` (`lift`). At a loop the two earlier
components have to drop (`loop`), whatever the addition does. -/
theorem nested {c k : ElabScope → String → Nat} {p : DispatchReserve.Part}
    (kept : Kept fun sc => DispatchReserve.scheme (c sc) (k sc) p) (keep : Keeps ρ)
    (low : StatementClosed.Nested C (front (front A B) u))
    (loop : ∀ s s' Γ sc ss, sourceLoop s = true → LoopPrepared C sc Γ s s' → Lowers sc s' ss →
      ∀ t ∈ ss, front A B (.stmt t) sc ≺ front A B (.stmt s) sc) :
    StatementClosed.Nested C (rank A B (fun sc => DispatchReserve.scheme (c sc) (k sc) p) ρ u) where
  block ss sc t ht := lift (low.block ss sc t ht) (StatementStructuralReserve.block kept ss sc t ht)
    (deep_child (.head _) ht)
  unchecked ss body sc run t ht := lift (low.unchecked ss body sc run t ht)
    (StatementStructuralReserve.unchecked kept ss body sc run t ht) (unchecked_deep keep ss body run t ht)
  checked o ss sc mode t ht := lift (low.checked o ss sc mode t ht)
    (StatementStructuralReserve.checked kept o ss sc t ht) (deep_child (.head _) ht)
  loop s s' Γ sc ss source prep lower t ht :=
    rel_iff.mpr (.first (rel_iff.mpr (.first (loop s s' Γ sc ss source prep lower t ht))))
/-- **At the entry reserves**: `EntryStatementCore.entry_core` with the repaired components last. The
payment drops at the loops. -/
theorem entry_nested {K : ElabScope → String → Prop}
    (names : ∀ sc sc' : ElabScope, sc'.funs = sc.funs → K sc' = K sc)
    (out : ∀ sc f, TryPushCodings.Written f → ¬ K sc f) (C : Contract) :
    let a := charged K 1 DecodeDeclaredSlice.leadV2
    let b := charged K 3 fun _ => SlicePayment.sliced LoopPayment.hoistWeights.call
    StatementClosed.Nested C (rank (a.value .leading) (b.value .payment)
      (fun sc => DispatchReserve.scheme (a.call sc) (a.head sc) .leading) (raw C) (refined C)) :=
  nested (EntryStatementCore.leading_reads names).kept (raw_keeps C)
    (EntryStatementCore.entry_core names out C) fun s s' Γ sc ss source prep lower t ht => by
      have := EntryStatementCore.loop (a := charged K 1 DecodeDeclaredSlice.leadV2)
        (b := charged K 3 fun _ => SlicePayment.sliced LoopPayment.hoistWeights.call)
        (EntryStatementCore.leading_free (out sc)) (DispatchReserve.reserved_passes (out sc) sc).1
        (fun _ _ => 0) source prep lower t ht
      exact (rel_iff.mp this).resolve_right fun h => Nat.lt_irrefl _ h.2
/-- **The form for the common rank**: `EntryStatementTry.paid` at the two entry schemes, the leading
count that does not charge self calls, and `refined C` with the room of the raw operands. -/
noncomputable def final (C : Contract) : Call → ElabScope → ((Nat × Nat) × Nat) × Nat :=
  rank (paid C EntryRank.leading) (paid C RaisedEntry.payment) EntryRank.leading (raw C) (refined C)
/-- **An external call that a dispatch through a raised name writes is below its parent**, unless the
parent is itself the self call of a `try` or a send. -/
theorem final_writes (raised : RaisedEntry.Raised sc f) (h : Writes f args s) :
    final C (.stmt s) sc ≺ final C (.callRet f args res w tg c₀ rn false) sc :=
  have P := EntryRank.raised_pays raised
  counted (writes_paid P.1 h).1 (writes_paid P.2 h).1 (writes_tally P.1.light (by
    rw [(EntryRank.head_call sc f).1, (EntryRank.raised_reserve raised).1]; exact Nat.one_pos) h)
/-- **The field `tryCall` of `StatementCasesV2.StatementFamilies` at `final`**, from the facts on the output
relation `R`, which are hypotheses: `outputs` admits every hoisted value, and at an admitted one the
weight (`within`), the leading count (`counts`) and the payment (`pays`) do not rise. -/
theorem final_tryCall [DecidableRel (WellFoundedRelation.rel (α := ((Nat × Nat) × Nat) × Nat))]
    (outputs : HoistBuiltinDecreases.OutputsWithin R (knotWith (ElabV3.weightedRank C (final C)) C))
    (within : ∀ e a, R e a → Within C e a)
    (counts : ∀ e a, R e a → ∀ sc, OutputCodings.count (costs RaisedEntry.Raised .leading sc) a ≤
      OutputCodings.count (costs RaisedEntry.Raised .leading sc) e)
    (pays : ∀ e a, R e a → ∀ sc, SlicePayment.cost (costs RaisedEntry.Raised .payment sc) a ≤
      SlicePayment.cost (costs RaisedEntry.Raised .payment sc) e) :
    StatementCasesV2.Always C (final C) tryStmt := by
  have lead (sc f) (h : TryPushCodings.Written f) :=
    (DispatchReserve.scheme_call ..).1.symm.trans (EntryRank.written_free sc h).1
  have pay (sc f) (h : TryPushCodings.Written f) :=
    (DispatchReserve.scheme_call ..).1.symm.trans (EntryRank.written_free sc h).2
  have ⟨top, top'⟩ := EntryRank.kept
  intro sc st memo
  have M := RaisedStatementEffects.leading_meets (C := C) (R := R) (S := EntryRank.leading) (sc := sc) rfl
    (lead sc) (fun e a h => counts e a h sc) tryStmt
  have M' := RaisedStatementEffects.payment_meets (C := C) (R := R) (S := RaisedEntry.payment) (sc := sc)
    rfl (pay sc) (fun e a h => pays e a h sc) tryStmt
  exact TryDecreases.tryCallV2 (tryBounds M (top.top sc) (refined_base within)
    fun _ _ h => ⟨by exact request_le (paid_follows _ _) M (top.top sc) paid_self h,
      by exact request_le (paid_follows _ _) M' (top'.top sc) paid_self h⟩) outputs st memo
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTryRoom.entry_nested' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_nested
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTryRoom.final_writes' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms final_writes
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTryRoom.final_tryCall' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms final_tryCall

end Solidity.ElabKnotLaws.RankClosed.EntryTryRoom
