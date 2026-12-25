import Solidity.Correctness.Elab.HoistBasicCongruence
import Solidity.Correctness.Elab.HoistWriteCongruence
import Solidity.Correctness.Elab.UncheckedNegationEntryV2
import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Bounds

/-!
# Reached sites from agreement

Every callback site a trace records matters to the run: a producer that keeps
its result over all knots agreeing on a set of requests reaches only requests
of that set (`reached_of_agree`). The landed congruences of the Hoist arms then
confine the structural hoister to any set of requests closed under its steps
(`hoist_agree_closed`), in particular to lower requests (`hoist_agree`).
-/
namespace Solidity.ElabAgree.HoistBuiltinDecreases
open Semantics ElabCaptureProof
variable {C : Contract}

/-- A knot failing off `Φ` makes the run fail with its own error as soon as one
recorded site lies off `Φ`. -/
theorem trace_fails {k : DecodeKnot C} {β : Type} {F : DecodeKnot C → ElabM β}
    {sc st memo sites} (trace : DecodeTrace C k F sc st memo sites)
    (Φ : ElabV2.Call → ElabScope → Prop) (K : DecodeKnot C) (err : String)
    (good : ∀ i sc, Φ i sc → ∀ st m, k i sc st m = K i sc st m)
    (bad : ∀ i sc, ¬Φ i sc → ∀ st m, K i sc st m = .error err)
    (off : ∃ site ∈ sites, ¬Φ site.entry site.scope) : F K sc st memo = .error err := by
  induction trace with
  | constant => simp at off
  | call i sc st memo =>
    obtain ⟨s, h, hs⟩ := off
    cases List.mem_singleton.mp h
    exact bad i sc hs st memo
  | @bindError β γ F G sc st memo es e prior failed ih =>
    change (F K sc st memo >>= fun v => G K v.1.1 sc v.1.2 v.2) = _
    rw [ih off]; rfl
  | @bindOk β γ F G sc st memo es v next nextMemo fs prior returned suffix ih ih' =>
    change (F K sc st memo >>= fun v => G K v.1.1 sc v.1.2 v.2) = _
    by_cases h : ∃ site ∈ es, ¬Φ site.entry site.scope
    · rw [ih h]; rfl
    · rw [← UncheckedNegationEntryV2.trace_agree_sites prior fun s hs =>
          good _ _ (Classical.not_not.mp fun n => h ⟨s, hs, n⟩) _ _,
        returned]
      obtain ⟨s, hs, n⟩ := off
      exact ih' ⟨s, (List.mem_append.mp hs).resolve_left fun hl => h ⟨s, hl, n⟩, n⟩
  | reader f inner ih => exact ih off

open Classical in
/-- Agreement over the requests in `Φ` confines every reached site to `Φ`. -/
theorem reached_of_agree {k : DecodeKnot C} {β : Type} {F : DecodeKnot C → ElabM β}
    {sc st memo} (Φ : ElabV2.Call → ElabScope → Prop)
    (agree : ∀ K : DecodeKnot C, (∀ i sc, Φ i sc → ∀ st m, k i sc st m = K i sc st m) →
      F k sc st memo = F K sc st memo)
    (site : DecodeSite) (reached : DecodeReached k F sc st memo site) :
    Φ site.entry site.scope := by
  obtain ⟨sites, trace, mem⟩ := reached
  refine Classical.byContradiction fun off => ?_
  let K (err : String) : DecodeKnot C := fun i sc st m =>
    if Φ i sc then k i sc st m else .error err
  have good (err i sc) (h : Φ i sc) (st m) : k i sc st m = K err i sc st m := (if_pos h).symm
  have fails (err) := trace_fails trace Φ (K err) err (good err)
    (fun i sc h st m => if_neg h) ⟨site, mem, off⟩
  have same := (agree _ (good "a")).symm.trans (agree _ (good "b"))
  rw [fails, fails] at same
  exact absurd (Except.error.inj same) (by decide)

variable [FreshNames]

/-- Two knots run alike at the requests of scope `sc` whose potential is below `n`. -/
structure SameBelow (p : Potential) (n : Nat) (sc : ElabScope) (k K : DecodeKnot C) : Prop where
  hoist : ∀ e, p (.hoist e) sc < n → Agree sc (k (.hoist e)) (K (.hoist e))
  stmt : ∀ s, p (.stmt s) sc < n → Agree sc (k (.stmt s)) (K (.stmt s))

/-- Forced captures keep the value or replace it by an atom. -/
private theorem forceArg_held (e : RawExpr) :
    ElabControlProof.Obs (forceArg C e) (fun out => out.2 = e ∨ CaptureAtom out.2) := by
  unfold forceArg
  extract_lets tail
  have rest (u) : ElabControlProof.Obs (tail u) (fun out => out.2 = e ∨ CaptureAtom out.2) := by
    dsimp only [tail]
    apply ElabControlProof.obs_any
    intro ⟨Γ, t⟩
    cases t <;> try (rename_i T _; cases T)
    all_goals first
      | (intro sc st m out st' m' h
         exact (ElabCallArgsGood.captureExpr_shape C e sc st m out st' m' h).imp_right .inr)
      | (apply ElabControlProof.obs_any; intro x
         exact ElabControlProof.obs_pure (.inr (.inr ⟨_, rfl⟩)))
  simp only [pure_bind]
  split <;> split <;> first | exact ElabControlProof.obs_pure (.inl rfl) | exact rest ⟨⟩

omit [FreshNames] in
/-- A named argument looked up by member is an argument or the zero default. -/
private theorem lookup_mem (g : String) : ∀ (ns : List String) (args : List RawExpr),
    (lookupBy g (ns.zip args)).getD (.num 0) ∈ args ∨
      (lookupBy g (ns.zip args)).getD (.num 0) = .num 0
  | [], _ | _ :: _, [] => .inr rfl
  | n :: ns, a :: args => by
    simp only [List.zip_cons_cons, lookupBy]
    split
    · exact .inl List.mem_cons_self
    · exact (lookup_mem g ns args).imp_left (List.mem_cons_of_mem _)

/-- Leaves, tuples and refused constants request nothing. -/
private theorem leaf_agree (k K : DecodeKnot C) (sc : ElabScope) (e : RawExpr)
    (leaf : ∀ s, e.foldConst = .ok s → match (generalizing := false) s with
      | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True | _ => False) :
    Agree sc (hoistWith C (callBodyRec C k) e) (hoistWith C (callBodyRec C K) e) := by
  intro st memo
  cases h : e.foldConst with
  | error err =>
    exact UncheckedNegationEntryV2.trace_agree_sites
      (decodeHoistFoldError_trace C k (callBodyRec C) e err h sc st memo) (by simp)
  | ok s =>
    exact UncheckedNegationEntryV2.trace_agree_sites (decodeHoistTerminal_trace C k (callBodyRec C) e s h
      (by have := leaf s h; cases s <;> first | trivial | exact this.elim) sc st memo) (by simp)

omit [FreshNames] in
/-- An operand has fewer nodes. -/
private theorem operand_nodes {e a : RawExpr} (ha : a ∈ operands e) : a.nodes < e.nodes := by
  have := RawExpr.nodes_lt_of_mem ha
  cases e <;> simp only [operands, RawExpr.nodes, RawExpr.nodesList, List.not_mem_nil] at * <;>
    omega

/-- The call production builds from a named one: one argument per struct member. -/
def namedCall (C : Contract) (f : String) (ns : List String) (args : List RawExpr) : RawExpr :=
  .call f (((C.structFields f).map (·.1)).map fun g => (lookupBy g (ns.zip args)).getD (.num 0))

omit [FreshNames] in
/-- That call is among the requests of the named one. -/
theorem Request.namedCall (C : Contract) (f : String) (ns : List String) (args : List RawExpr) :
    Request (.named f ns args) (HoistBuiltinDecreases.namedCall C f ns args) :=
  .named f ns args _ fun a ha => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp ha
    exact lookup_mem g _ _

/-- `Low` is closed under the steps of the structural hoister at an expression
that is no ordinary call: its operands, the call built from a named one, and
the statements generated for it when `R` admits the hoisted values. -/
structure StepClosed (C : Contract) (R : RawExpr → RawExpr → Prop) (Low : ElabV2.Call → Prop) :
    Prop where
  operand : ∀ e, (∀ f args, e ≠ .call f args) → Low (.hoist e) → ∀ a ∈ operands e, Low (.hoist a)
  named : ∀ f ns args, Low (.hoist (.named f ns args)) → Low (.hoist (namedCall C f ns args))
  statement : ∀ e, (∀ f args, e ≠ .call f args) → Low (.hoist e) →
    ∀ s, Generated R e s → Low (.stmt s)

/-- The structural hoister keeps its run over knots alike at the ordinary calls
and statements of a step-closed set of requests. -/
theorem hoist_agree_closed {R : RawExpr → RawExpr → Prop} {Low : ElabV2.Call → Prop}
    (closed : StepClosed C R Low) {k K : DecodeKnot C} (out : OutputsWithin R k) {sc : ElabScope}
    (calls : ∀ f args, Low (.hoist (.call f args)) →
      Agree sc (k (.hoist (.call f args))) (K (.hoist (.call f args))))
    (stmts : ∀ s, Low (.stmt s) → Agree sc (k (.stmt s)) (K (.stmt s)))
    (e : RawExpr) (low : Low (.hoist e)) :
    Agree sc ((callBodyRec C k).hoist e) ((callBodyRec C K).hoist e) := by
  have call (f args) (h : Low (.hoist (.call f args))) :
      Agree sc ((callBodyRec C k).hoist (.call f args))
        ((callBodyRec C K).hoist (.call f args)) := by
    rw [HoistConditional.structural_entry, HoistConditional.structural_entry]
    exact calls _ _ h
  by_cases hc : ∃ f args, e = .call f args
  · obtain ⟨f, args, rfl⟩ := hc; exact call f args low
  have body (K : DecodeKnot C) (e) (hc : ¬∃ f args, e = .call f args) :
      (callBodyRec C K).hoist e = hoistWith C (callBodyRec C K) e := by
    rw [HoistConditional.structural_entry]
    cases e <;> first | rfl | exact (hc ⟨_, _, rfl⟩).elim
  rw [body _ e hc, body _ e hc]
  have noncall (f args) (h : e = .call f args) : False := hc ⟨f, args, h⟩
  have child (a) (ha : a ∈ operands e) :
      Agree sc ((callBodyRec C k).hoist a) ((callBodyRec C K).hoist a) :=
    hoist_agree_closed closed out calls stmts a (closed.operand e noncall low a ha)
  have block (ss) (h : ∀ s ∈ ss, Generated R e s) :=
    elabStmtsPWith_agree C (fun s => k (.stmt s)) (fun s => K (.stmt s)) sc ss fun s hs =>
      stmts s (closed.statement e noncall low s (h s hs))
  cases hf : e.foldConst with
  | error err => exact leaf_agree k K sc e (by simp [hf])
  | ok s =>
  by_cases hs : s = e
  case neg =>
    have lit := (ElabHoist.foldConst_same_or_lit e s hf).resolve_left hs
    unfold RawExpr.isLit at lit
    split at lit
    · exact leaf_agree k K sc e (by simp [hf])
    · refine hoistWith_unop_agree C _ _ sc e _ _ hf ?_
      rw [body _ _ (by simp), body _ _ (by simp)]
      rename_i n
      exact leaf_agree k K sc _ (by
        simp only [RawExpr.foldConst, RawExpr.constRat?]
        simp [show ¬((n : Int) < 0) by omega]
        rintro _ ⟨⟩; trivial)
    · cases lit
  subst s
  cases e with
  | call => exact (hc ⟨_, _, rfl⟩).elim
  | num | name | bool | env | tuple => exact leaf_agree k K sc _ (by simp [hf])
  | field a f => exact hoistWith_field_agree C _ _ sc a f (child a (by simp [operands]))
  | index a b =>
    exact hoistWith_index_agree C _ _ sc a b
      (child a (by simp [operands])) (child b (by simp [operands]))
  | unop op a => exact hoistWith_unop_agree C _ _ sc _ a op hf (child a (by simp [operands]))
  | incDec op a => exact hoistWith_incDec_agree C _ _ sc op a (child a (by simp [operands]))
  | newArr T a => exact hoistWith_newArr_agree C _ _ sc T a (child a (by simp [operands]))
  | named f ns args =>
    exact hoistWith_named_agree C _ _ sc f ns args (call _ _ (closed.named f ns args low))
  | modular op a b c =>
    refine hoistWith_modular_agree C _ _ sc op a b c ?_ (child c (by simp [operands])) ?_ <;>
      exact hoistArgsWith_agree C _ _ sc _ fun x hx => child x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, operands] at hx ⊢; grind)
  | assign l r =>
    refine hoistWith_assign_agree C _ _ sc l r (child r (by simp [operands])) ?_
    rintro rhs ec v hr _ ⟨st, m, st', m', hv⟩
    refine block _ fun s hs => ?_
    cases List.mem_singleton.mp hs
    refine .assign l (out r sc rhs hr) ?_
    split at hv
    · exact forceArg_held rhs.2 sc st m v st' m' hv
    · exact (ElabCallArgsGood.captureExpr_shape C rhs.2 sc st m v st' m' hv).imp_right .inr
  | opAssign op l r =>
    refine hoistWith_opAssign_agree C _ _ sc op l r fun _ => block _ fun s hs => ?_
    cases List.mem_singleton.mp hs
    exact .opAssign op l r
  | ternary c a b =>
    exact hoistWith_conditional_agree C _ _ sc c a b (child c (by simp [operands]))
      (child a (by simp [operands])) (child b (by simp [operands]))
      fun v ss hv hb => block ss fun s hs => .conditional (out c sc v hv) hb hs
  | binop op a b =>
    have ha := child a (by simp [operands])
    have hb := child b (by simp [operands])
    refine hoistWith_binop_agree C _ _ sc _ a b op hf (fun _ => ha) (fun _ => hb)
      (fun _ => hoistBinopWith_agree C _ _ sc op a b ha hb) ?_ ?_
    · rintro rfl v x y ss ⟨st, m, st', m', hv⟩ hxy ordered hb
      have atoms : CaptureAtom x ∧ CaptureAtom y := by
        have h a b := eagerArgs_pair_captureAtoms C (callBodyRec C k).hoist a b .uint .uint
          sc st st' m m' v
        split at hv
        all_goals
          obtain ⟨_, _, e, hx, hy⟩ := h _ _ hv
          rw [hxy] at e; cases e; exact ⟨hx, hy⟩
      refine block ss fun s hs => .power ?_ ?_ hb hs <;> dsimp only [ordered] <;> split <;>
        first | exact atoms.1 | exact atoms.2
    · intro short v x hv _
      refine block _ fun s hs => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      exact hs.elim (· ▸ .shortLeft b _ short (out a sc v hv)) (· ▸ .shortRight a b _ short)
termination_by e.nodes
decreasing_by exact operand_nodes ha

/-- The structural hoister keeps its run over knots alike below `n`. -/
theorem hoist_agree {R : RawExpr → RawExpr → Prop} {p : Potential} (B : BuiltinBounds R p)
    {k K : DecodeKnot C} (out : OutputsWithin R k) {n : Nat} {sc : ElabScope}
    (same : SameBelow p n sc k K) (e : RawExpr) (low : p (.hoist e) sc < n) :
    Agree sc ((callBodyRec C k).hoist e) ((callBodyRec C K).hoist e) :=
  hoist_agree_closed (Low := fun i => p i sc < n)
    { operand := fun _ _ low _ ha => Nat.lt_trans (B.request sc _ _ (.operand ha)) low
      named := fun f ns args low => Nat.lt_trans (B.request sc _ _ (.namedCall C f ns args)) low
      statement := fun _ _ low _ hs => Nat.lt_trans (B.statement sc _ _ hs) low }
    out (fun _ _ => same.hoist _) same.stmt e low

end Solidity.ElabAgree.HoistBuiltinDecreases
