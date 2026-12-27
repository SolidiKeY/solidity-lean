import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreases

/-! # The inequalities of the call tail are satisfiable

`tailRank` is a concrete syntax potential meeting `CallTailBounds` at every
contract, for hoisted outputs that do not raise the expression potential
`pot`. It is not a degenerate one: a declaration lies above its initializer,
unless that is a byte literal, and a `.callRet` above each argument
(`stmt_above`, `callRet_above`).

`every_output_conflicts`: when *every* output is allowed, the inequalities
exclude `stmt_above` already at `address(…)`, whose declaration does hoist the whole
initializer (`hoistStmtWith`; at an ordinary call it hoists only the
arguments). The two sides are `argument` (the `&&` block declares the hoisted
left operand, whatever it is) and the declaration's place above the conversion. So
`callTailBelow`, which has no premise on the knot, is met only by potentials
without that, such as `flatRank`; a rank that has it uses
`callTailBelow_of_outputs` at a smaller relation.

`pot` is not the landed `ElabKnotLaws.RankPotential.weight`, for which no bound
is proved: it depends on which names a scope declares, so that a dispatch from
an undeclared or reserved callee to declared ones descends, and it counts the
arguments of every call, where `weight` reserves by name and counts them only
at `#callValue`. By `RankPotential.named_redirect_conflict` no potential meets
these inequalities and `BuiltinBounds` at one relation. The counterpart of
`every_output_conflicts` for `BuiltinBounds`, at a memory declaration, is
`HoistBuiltinDecreases.unbounded_outputs_conflict`.

None of this defines `rankV3` or proves `Solidity.Goals.elabKernelTotal`. In
particular `NoHigher` is only a relation for which the inequalities hold. The
elaborator's own knot is not shown to respect it, and by reading the arms it
does not: `NoHigher` compares at every declared set, and `#bytesIndex` returns
nested arithmetic higher than its call at the sets containing that reserved
name, whatever the reader declares. So `tailRank_bounds` is not yet usable for
that knot; a final rank has to weigh the reserved names as
`ElabCallHeight.cost` does. -/
namespace Solidity.ElabAgree.HoistCallTailDecreases.Examples
open Semantics ElabV2 ElabV3.StructLiterals ElabKnotLaws.CallArm

/-- A declared callee is cheap, any other name dear: a dispatch replaces an
undeclared or reserved callee by declared ones. -/
def cost (d : String → Bool) (f : String) : Nat := if d f then 3 else 5

mutual
/-- Weighted maximum height; a call also counts its arguments. -/
def pot (C : Contract) (d : String → Bool) : RawExpr → Nat
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => 1 + pot C d a
  | .index a b | .assign a b | .opAssign _ a b => 1 + max (pot C d a) (pot C d b)
  | .binop op a b => (if op == .pow then 4 else 2) + max (pot C d a) (pot C d b)
  | .ternary c a b | .modular _ c a b => 1 + max (pot C d c) (max (pot C d a) (pot C d b))
  | .call f args => cost d f + args.length + pots C d args
  | .named f _ args => 2 + cost d f + (C.structFields f).length + pots C d args
  | .tuple args => 1 + pots C d args
  | .num _ | .name _ | .bool _ | .env _ => 1
/-- Maximum over a list. -/
def pots (C : Contract) (d : String → Bool) : List RawExpr → Nat
  | [] => 0
  | a :: args => max (pot C d a) (pots C d args)
end

/-- The declared names of a scope. -/
def declared (sc : ElabScope) (g : String) : Bool := sc.funs.any (·.1 == g)

/-- Highest expression of a statement, byte literals aside: a generated revert
carries one longer than the call it guards. Hoisting such a literal does
request statements, which this potential does not rank. -/
def stmtPot (C : Contract) (d : String → Bool) (s : RawStmt) : Nat :=
  pots C d ((s.flatMapDeep RawStmt.exprs).filter (·.bytesLit?.isNone))

/-- The concrete potential: three interleaved levels over one height. -/
def tailRank (C : Contract) (i : Call) (sc : ElabScope) : Nat :=
  match i with
  | .hoist e => 3 * pot C (declared sc) e + 1
  | .stmt s => 3 * stmtPot C (declared sc) s + 2
  | .callRet f args .. => 3 * (cost (declared sc) f + pots C (declared sc) args)

/-- `b` is no higher than `a`, whatever is declared. -/
def NoHigher (C : Contract) (a b : RawExpr) : Prop := ∀ d, pot C d b ≤ pot C d a

variable {C : Contract} {d : String → Bool}

theorem pot_pos (e : RawExpr) : 0 < pot C d e := by
  cases e <;> simp only [pot, cost] <;> (repeat' split) <;> omega

theorem pots_le {args : List RawExpr} {n : Nat} :
    pots C d args ≤ n ↔ ∀ a ∈ args, pot C d a ≤ n := by
  induction args with
  | nil => simp [pots]
  | cons a args ih => simp only [pots, Nat.max_le, ih, List.forall_mem_cons]

theorem pot_le_pots {a : RawExpr} {args : List RawExpr} (h : a ∈ args) :
    pot C d a ≤ pots C d args := pots_le.mp (Nat.le_refl _) a h

theorem stmtPot_lt {s : RawStmt} {n : Nat} (hn : 0 < n)
    (h : ∀ e ∈ s.flatMapDeep RawStmt.exprs, e.bytesLit?.isNone = true → pot C d e < n) :
    stmtPot C d s < n := by
  have : stmtPot C d s ≤ n - 1 := pots_le.mpr fun a ha => by
    have := h a (List.mem_filter.mp ha).1 (List.mem_filter.mp ha).2
    omega
  omega

private theorem cost_bounds (f : String) : 3 ≤ cost d f ∧ cost d f ≤ 5 := by
  unfold cost; split <;> omega

private theorem prepared_pots {args args' : List RawExpr} (h : Prepared (NoHigher C) args args') :
    pots C d args' ≤ pots C d args := by
  refine pots_le.mpr fun b hb => ?_
  rcases h b hb with ha | ⟨a, ha, ⟨x, rfl⟩ | r⟩
  · exact pot_le_pots ha
  · have := pot_le_pots (C := C) (d := d) ha; have := pot_pos (C := C) (d := d) a
    simp only [pot]; omega
  · exact Nat.le_trans (r d) (pot_le_pots ha)

private theorem output_pot {a b : RawExpr} (h : Output (NoHigher C) a b) :
    pot C d b ≤ pot C d a := by
  rcases h with ⟨x, rfl⟩ | r
  · exact pot_pos a
  · exact r d

private theorem bytesLit_some (bs : List Nat) : (RawExpr.bytesLit bs).bytesLit? ≠ none := by
  have h : (bs.map RawExpr.num).mapM (fun | .num n => some n | _ => none) = some bs := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [List.mapM_cons, ih]
  simp only [RawExpr.bytesLit, RawExpr.bytesLit?, beq_self_eq_true, if_true]
  exact fun none => nomatch h.symm.trans none

/-- The expressions of a statement, bounded one by one. -/
local macro "each" : tactic => `(tactic| (
  refine stmtPot_lt (by omega) ?_
  simp [RawStmt.flatMapDeep, RawStmt.exprs, RawLoopSpec.exprs, pot, bytesLit_some] <;> omega))

/-- The statements a node writes stay below the node. -/
theorem generated_lt {e : RawExpr} {s : RawStmt} (g : Generated (NoHigher C) e s) :
    stmtPot C d s < pot C d e := by
  have pos := fun e => pot_pos (C := C) (d := d) e
  cases g with
  | @power a b a' b' _ T r i ha hb hs =>
    have := output_pot (d := d) ha; have := output_pot (d := d) hb; have := pos a
    simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
    simp only [pot, beq_self_eq_true, if_true]
    rcases hs with rfl | rfl <;> each
  | @shortCircuit op a b a' _ x _ ha hs =>
    have := ha d; have := pos a
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    have : 2 + max (pot C d a) (pot C d b) ≤ pot C d (.binop op a b) := by
      simp only [pot]; split <;> omega
    generalize pot C d (.binop op a b) = n at this ⊢
    rcases hs with rfl | rfl
    · each
    · split <;> each
  | @ternary c a b c' _ T x hc hs =>
    have := hc d; have := pos c
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    simp only [pot]
    rcases hs with rfl | rfl | rfl <;> each
  | @assign l r r' hr =>
    have := output_pot (d := d) hr
    simp only [pot]
    each
  | opAssign op l r => simp only [pot]; each

private theorem named_pot (f : String) (ns : List String) (args : List RawExpr) :
    pot C d (.call f (((C.structFields f).map (·.1)).map fun g =>
      (lookupBy g (ns.zip args)).getD (.num 0))) < pot C d (.named f ns args) := by
  have : pots C d (((C.structFields f).map (·.1)).map fun g =>
      (lookupBy g (ns.zip args)).getD (.num 0)) ≤ max 1 (pots C d args) := by
    refine pots_le.mpr fun a ha => ?_
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp ha
    cases h : lookupBy g (ns.zip args) with
    | none => simp only [Option.getD_none, pot]; omega
    | some a =>
      have := pot_le_pots (C := C) (d := d) (List.of_mem_zip (lookupBy_eq_some_mem h)).2
      simp only [Option.getD_some]; omega
  simp only [pot, List.length_map]
  omega

private theorem operand_pot {e a : RawExpr} (h : a ∈ operands e) : pot C d a < pot C d e := by
  cases e <;> simp only [operands, List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals first
    | (subst h; simp only [pot]; omega)
    | (rcases h with rfl | rfl <;> simp only [pot] <;> (try split) <;> omega)
    | (rcases h with rfl | rfl | rfl <;> simp only [pot] <;> omega)

/-- Whatever hoisting an expression requests ranks at most as the expression. -/
theorem request_le {e : RawExpr} {i : Call} (r : Requests C (NoHigher C) e i) (sc : ElabScope) :
    tailRank C i sc ≤ tailRank C (.hoist e) sc := by
  induction r with
  | call => exact Nat.le_refl _
  | named f ns args => have := named_pot (C := C) (d := declared sc) f ns args; simp only [tailRank]; omega
  | operand ha _ ih => have := operand_pot (C := C) (d := declared sc) ha; simp only [tailRank] at ih ⊢; omega
  | generated g => have := generated_lt (d := declared sc) g; simp only [tailRank]; omega

/-- The callee and its arguments are paid for by the call. -/
private theorem callee_pot {sc : ElabScope} {f : String} {args : List RawExpr} {h : RawExpr}
    {rest : List RawExpr} (callee : Callee sc f args h rest) :
    max (pot C (declared sc) h) (pots C (declared sc) rest) + 3 ≤ pot C (declared sc) (.call f args) ∧
      rest.length + 5 ≤ pot C (declared sc) (.call f args) := by
  rcases callee with ⟨rfl, rfl⟩ | ⟨hf, rfl, rfl⟩
  · have := pot_pos (C := C) (d := declared sc) h
    have := (cost_bounds (d := declared sc) callValueName).1
    simp only [pot, pots, List.length_cons]; omega
  · have : declared sc f = false := by
      simpa [declared] using hf
    simp only [pot, cost, this, Bool.false_eq_true, if_false]; omega

private theorem names_pots (ys : List String) : pots C d (ys.map .name) ≤ 1 :=
  pots_le.mpr fun a ha => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha; simp only [pot]; omega

private theorem tree_lt {sc : ElabScope} {tag : RawExpr} {ys : List String} {dst : String}
    {fail : RawStmt} {n : Nat} (ht : pot C (declared sc) tag + 2 < n) (hn : ys.length + 4 < n)
    (hf : fail ∈ [.revert, panicRevert])
    (cands : List (String × Nat)) (hc : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) :
    ∀ e ∈ (memoryChain tag dst (ys.map .name) fail cands).flatMapDeep RawStmt.exprs,
      e.bytesLit?.isNone = true → pot C (declared sc) e < n := by
  induction cands with
  | nil =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;>
      simp [memoryChain, panicRevert, RawStmt.flatMapDeep, RawStmt.exprs, bytesLit_some]
  | cons c cands ih =>
    have ih := ih fun c h => hc c (List.mem_cons_of_mem _ h)
    have hd : declared sc c.1 = true := hc c List.mem_cons_self
    have := names_pots (C := C) (d := declared sc) ys
    have := pot_pos (C := C) (d := declared sc) tag
    intro e he
    simp only [memoryChain, List.foldr_cons, RawStmt.flatMapDeep, RawStmt.exprs, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with rfl | (rfl | rfl) | he
    · intro _; simp only [pot]; split <;> first | contradiction | omega
    · intro _; simp only [pot]; omega
    · intro _; simp only [pot, cost, hd, if_true, List.length_map]; omega
    · exact ih e he

/-- **The inequalities hold** at the concrete potential, for every contract. -/
theorem tailRank_bounds (C : Contract) : CallTailBounds C (NoHigher C) (tailRank C) where
  argument sc f args a i ha r := by
    have := request_le r sc; have := pot_le_pots (C := C) (d := declared sc) ha
    have := (cost_bounds (d := declared sc) f).1
    simp only [tailRank, pot] at this ⊢; simp only [tailRank] at *; omega
  callRet sc f args args' res w resNew h := by
    have := prepared_pots (d := declared sc) h
    simp only [tailRank, pot]; omega
  lateCopy sc f args T y x := by
    have := (cost_bounds (d := declared sc) f).1
    have : stmtPot C (declared sc) (.declMemory T y (some (.name x))) <
      pot C (declared sc) (.call f args) := by simp only [pot]; each
    simp only [tailRank]; omega
  structCapture sc f args a n m y ha := by
    have := (cost_bounds (d := declared sc) f).1
    have := pot_le_pots (C := C) (d := declared sc) ha
    have : stmtPot C (declared sc) (capture n (m, a) y) < pot C (declared sc) (.call f args) := by
      simp only [pot]; unfold capture; split <;> each
    simp only [tailRank]; omega
  structWrite sc f args values x s hv hs := by
    have := (cost_bounds (d := declared sc) f).1
    have hp : pots C (declared sc) values ≤ max 1 (pots C (declared sc) args) := by
      rcases hv with rfl | ⟨ys, rfl⟩
      · omega
      · have := names_pots (C := C) (d := declared sc) ys; omega
    have : stmtPot C (declared sc) s < pot C (declared sc) (.call f args) := by
      simp only [writes, List.mem_cons, List.mem_map] at hs
      simp only [pot]
      rcases hs with rfl | ⟨⟨m, a⟩, hm, rfl⟩
      · each
      · have := pot_le_pots (C := C) (d := declared sc) (List.of_mem_zip hm).2
        each
    simp only [tailRank]; omega
  push sc b b' T x h := by
    have := h (declared sc)
    have := (cost_bounds (d := declared sc) callValueName).1
    have : stmtPot C (declared sc) (.declStoragePush T x b') <
        pot C (declared sc) (.call callValueName [.field b "push"]) := by
      simp only [pot, pots]; each
    simp only [tailRank]; omega
  redirect sc g rest h := by
    have hd : declared sc g = true := h
    have := (cost_bounds (d := declared sc) callValueName).1
    simp only [tailRank, pot, pots, List.length_cons, cost, hd, if_true] at this ⊢; omega
  dispatchCapture sc f args h rest callee T y e s he hs := by
    have := (callee_pot (C := C) callee).1
    have : pot C (declared sc) e < pot C (declared sc) (.call f args) := by
      rcases he with rfl | he | ⟨z, rfl⟩
      · omega
      · have := pot_le_pots (C := C) (d := declared sc) he; omega
      · simp only [pot] at this ⊢; omega
    have : stmtPot C (declared sc) s < pot C (declared sc) (.call f args) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      generalize pot C (declared sc) (.call f args) = n at *
      rcases hs with rfl | rfl | rfl | rfl <;> each
    simp only [tailRank]; omega
  dispatchTree sc f args h rest callee tag dst fail ys cands ht len _ hc hf := by
    obtain ⟨h1, h2⟩ := callee_pot (C := C) callee
    have : pot C (declared sc) tag + 2 < pot C (declared sc) (.call f args) := by
      rcases ht with rfl | ht | ⟨t, rfl⟩
      · omega
      · have := pot_le_pots (C := C) (d := declared sc) ht; omega
      · have : pot C (declared sc) (.name t) = 1 := by simp only [pot]
        omega
    have := stmtPot_lt (pot_pos _) (tree_lt (dst := dst) (ys := ys) this (by omega) hf cands hc)
    simp only [tailRank]; omega

/-- A declaration lies above its initializer's own request. -/
theorem stmt_above (sc : ElabScope) (T : RawTy) (x : String) (e : RawExpr)
    (h : e.bytesLit?.isNone = true) :
    tailRank C (.hoist e) sc < tailRank C (.stmt (.decl T x (some e))) sc := by
  simp [tailRank, stmtPot, RawStmt.flatMapDeep, RawStmt.exprs, h, pots]

/-- A `.callRet` lies above hoisting each argument; that it lies below the call
is `CallTailBounds.callRet`. -/
theorem callRet_above (sc : ElabScope) (f : String) (args : List RawExpr) (a : RawExpr)
    (ha : a ∈ args) (res w b1 b2 b3 b4) :
    tailRank C (.hoist a) sc < tailRank C (.callRet f args res w b1 b2 b3 b4) sc := by
  have := pot_le_pots (C := C) (d := declared sc) ha
  have := (cost_bounds (d := declared sc) f).1
  simp only [tailRank]; omega

/-- **Not for every output.** With every hoisted output allowed, no potential
within the inequalities also puts declaring `address(…)` above hoisting it. -/
theorem every_output_conflicts {p : Call → ElabScope → Nat}
    (bounds : CallTailBounds C (fun _ _ => True) p) (sc : ElabScope) :
    ¬ ∀ T x args, p (.hoist (.call "address" args)) sc <
      p (.stmt (.decl T x (some (.call "address" args)))) sc := fun above =>
  let args : List RawExpr := [.binop .and (.bool true) (.bool true)]
  let e : RawExpr := .call "address" args
  Nat.lt_asymm (above (.named "bool") "x" args)
    (bounds.argument sc "address" args _ _ List.mem_cons_self
      (.generated (.shortCircuit "x" (a' := e) rfl trivial List.mem_cons_self)))

/-- Only expression requests are ranked, every statement is at zero. -/
def flatRank (C : Contract) (i : Call) (sc : ElabScope) : Nat :=
  match i with
  | .hoist e => pot C (declared sc) e
  | _ => 0

private theorem flat_le {e : RawExpr} {i : Call} (r : Requests C (fun _ _ => True) e i)
    (sc : ElabScope) : flatRank C i sc ≤ flatRank C (.hoist e) sc := by
  induction r with
  | call => exact Nat.le_refl _
  | named f ns args => exact Nat.le_of_lt (named_pot f ns args)
  | operand ha _ ih => exact Nat.le_trans ih (Nat.le_of_lt (operand_pot ha))
  | generated => exact Nat.zero_le _

/-- The inequalities of the arbitrary-knot theorem are satisfiable too. -/
theorem flatRank_bounds (C : Contract) : CallTailBounds C (fun _ _ => True) (flatRank C) where
  argument sc f args a i ha r := by
    have := flat_le r sc; have := pot_le_pots (C := C) (d := declared sc) ha
    have := (cost_bounds (d := declared sc) f).1
    simp only [flatRank, pot] at *; omega
  callRet _ _ _ _ _ _ _ _ := pot_pos _
  lateCopy _ _ _ _ _ _ := pot_pos _
  structCapture _ _ _ _ _ _ _ _ := pot_pos _
  structWrite _ _ _ _ _ _ _ _ := pot_pos _
  push _ _ _ _ _ _ := pot_pos _
  redirect sc g rest h := by
    have hd : declared sc g = true := h
    have := (cost_bounds (d := declared sc) callValueName).1
    simp only [flatRank, pot, pots, List.length_cons, cost, hd, if_true] at this ⊢; omega
  dispatchCapture _ _ _ _ _ _ _ _ _ _ _ _ := pot_pos _
  dispatchTree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := pot_pos _

/-- The arbitrary-knot theorem has an instance with no premise left. -/
example [FreshNames] (k : DecodeKnot C) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) :
    HoistConditional.CallTailBelow (ElabV3.weightedRank C (flatRank C))
      (ElabV3.weightedRank C (flatRank C) (.hoist (.call f args)) sc) k f args sc st memo :=
  callTailBelow (flatRank_bounds C) k f args sc st memo

/-- info: 'Solidity.ElabAgree.HoistCallTailDecreases.Examples.tailRank_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms tailRank_bounds
/-- info: 'Solidity.ElabAgree.HoistCallTailDecreases.Examples.every_output_conflicts' depends on axioms: [propext] -/
#guard_msgs in #print axioms every_output_conflicts
/-- info: 'Solidity.ElabAgree.HoistCallTailDecreases.Examples.flatRank_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms flatRank_bounds
end Solidity.ElabAgree.HoistCallTailDecreases.Examples
