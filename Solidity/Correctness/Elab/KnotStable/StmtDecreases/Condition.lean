import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Certificate
import Solidity.Correctness.Elab.Total

/-! Ordinary-call bounds for quiet expressions and `Hoists` certificates for
general expressions, whose hoists may elaborate generated statements. -/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2 ElabHoist

/-- The ordinary call requests used by `quiet_hoists`. A named construction contributes
its positional call. General hoisting can also invoke generated statements.
The `Hoists` certificate covers those callbacks. -/
def requests (C : Contract) : RawExpr → List RawExpr
  | .call f args => [.call f args]
  | .named f ns args =>
      [.call f (((C.structFields f).map (·.1)).map fun g => (lookupBy g (ns.zip args)).getD (.num 0))]
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => requests C a
  | .index a b | .binop _ a b => requests C a ++ requests C b
  | .modular _ a b n => requests C a ++ (requests C b ++ requests C n)
  | _ => []

/-- No operation the lazy operand of `&&` or `||` would have to guard: no call,
effect, checked arithmetic or negation. -/
def silent : RawExpr → Bool
  | .num _ | .name _ | .bool _ | .env _ => true
  | .field a _ => silent a
  | .unop op a => op != .neg && silent a
  | .index a b => silent a && silent b
  | .binop op a b => !(op matches .add | .sub | .mul | .pow | .div) && silent a && silent b
  | _ => false

/-- Expressions hoisted without elaborating a generated raw statement: no checked power,
conditional or assignment expression, and only silent lazy operands. -/
def quiet : RawExpr → Bool
  | .ternary .. | .assign .. | .opAssign .. => false
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => quiet a
  | .index a b => quiet a && quiet b
  | .binop op a b => op != .pow && quiet a && quiet b && (!op.shortCircuits || silent b)
  | .modular _ a b n => quiet a && quiet b && quiet n
  | _ => true

/-- What `RawExpr.any` looks for when a lazy operand needs a guard. -/
private def guarded : RawExpr → Bool
  | .call .. | .named .. | .incDec .. | .assign .. | .opAssign .. | .unop .neg _ => true
  | .binop op .. => (op matches .add | .sub | .mul | .pow | .div)
  | _ => false

private theorem silent_any (q : RawExpr → Bool) (hq : ∀ e, guarded e = false → q e = false)
    (e : RawExpr) (h : silent e = true) : e.any q = false := by
  fun_induction silent e <;> first | (simp at h; done) | (rw [RawExpr.any]; simp_all [guarded])

private theorem narrow_guarded [FreshNames] (C : Contract) (Γ : ECtx) (e : RawExpr) (h : guarded e = false) :
    (checkedNarrow? C Γ e).isSome = false := by
  unfold checkedNarrow?
  split <;> simp_all [guarded]
  all_goals split at h <;> simp_all

private theorem silent_facts [FreshNames] (C : Contract) (sc : ElabScope) (Γ : ECtx) (e : RawExpr)
    (h : silent e = true) : e.hasCall = false ∧ e.hasIncDec = false ∧
      hasNarrow C Γ e = false ∧ powerDataNeeded C sc Γ e = false := by
  refine ⟨silent_any _ ?_ e h, silent_any _ ?_ e h, silent_any _ (narrow_guarded C Γ) e h, ?_⟩
  · intro e; cases e <;> simp [guarded]
  · intro e; cases e <;> simp [guarded]
  · unfold powerDataNeeded
    rw [silent_any _ ?_ e h, Bool.and_false]
    intro e
    cases e with
    | binop op => cases op <;> simp [guarded]
    | _ => simp

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- Follow production's binds and tests from the certificates given (each a
family over states and memos); a stage that mentions no callback needs none. -/
local syntax "follow" " [" term,* "]" : tactic
local macro_rules
  | `(tactic| follow [$ts,*]) => do
    let ts := ts.getElems
    `(tactic| repeat' first
      | exact Below.const _ _ _ _
      | exact Below.refused _ _ _ _ _
      | refine Below.bind (Below.const _ _ _ _) fun _ _ _ _ => ?_
      $[| exact $ts _ _]*
      $[| refine Below.bind ($ts _ _) fun _ _ _ _ => ?_]*
      | split
      | dsimp only)

omit [FreshNames] in
private theorem fold_lift {e out : RawExpr} (h : e.foldConst = .ok out) :
    (liftM e.foldConst : ElabM RawExpr) = pure out := by rw [h]; rfl

section Step
variable (R : DecodeKnot C → ElabRec C) (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
  (sc : ElabScope)

/-- The certified hoists of one operand, over every later state. -/
private abbrev Operand (k : DecodeKnot C) (B : DecodeSite → Prop) (a : RawExpr) : Prop :=
  ∀ st memo, Below C k B (fun K => H K a) sc st memo

/-- One hoisting step on `e`, its own hoists taken from `H`. -/
private abbrev Step (k : DecodeKnot C) (B : DecodeSite → Prop) (e : RawExpr) : Prop :=
  ∀ st memo, Below C k B (fun K => hoistWith C {R K with hoist := H K, hoistArgs := hoistArgsWith C (H K), hoistBinop := hoistBinopWith C (H K)} e) sc st memo

variable {H sc}

private theorem pair_below {a b} (ha : Operand H sc k B a) (hb : Operand H sc k B b) (st memo) :
    Below C k B (fun K => hoistPairWith C (H K) a b) sc st memo := by
  unfold hoistPairWith
  follow [ha, hb]

/-- A binary operation uses the certificates for both operands in its selected evaluation order. -/
theorem hoistBinopWith_below {a b} (op : BinOp)
    (ha : ∀ st memo, Below C k B (fun K => H K a) sc st memo)
    (hb : ∀ st memo, Below C k B (fun K => H K b) sc st memo)
    (st memo) : Below C k B (fun K => hoistBinopWith C (H K) op a b) sc st memo := by
  unfold hoistBinopWith
  follow [pair_below ha hb, pair_below hb ha]

/-- Hoisting a list uses the certificates for its elements in each later state. -/
theorem hoistArgsWith_below {as : List RawExpr}
    (h : ∀ a ∈ as, ∀ st memo, Below C k B (fun K => H K a) sc st memo) (st memo) :
    Below C k B (fun K => hoistArgsWith C (H K) as) sc st memo := by
  induction as generalizing st memo with
  | nil => exact .const _ sc st memo
  | cons a as ih =>
    unfold hoistArgsWith
    follow [h a (by simp), ih fun a ha => h a (by simp [ha])]

local macro "folded" h:term : tactic => `(tactic|
  (intro st memo; unfold hoistWith; rw [fold_lift $h]; refine Below.start _ _ ?_; dsimp -zeta only))

private theorem index_step {a b} (hf : (RawExpr.index a b).foldConst = .ok (.index a b))
    (ha : Operand H sc k B a) (hb : Operand H sc k B b) : Step R H sc k B (.index a b) := by
  folded hf
  follow [ha, hb]

private theorem binop_step {op a b} (hf : (RawExpr.binop op a b).foldConst = .ok (.binop op a b))
    (pow : (op == .pow) = false) (lazy : op.shortCircuits = true → silent b = true)
    (ha : Operand H sc k B a) (hb : Operand H sc k B b) : Step R H sc k B (.binop op a b) := by
  folded hf
  rw [pow]
  simp -zeta only [Bool.false_and, Bool.false_eq_true, if_false]
  refine .bind (.const _ sc _ _) fun _ st₁ m₁ _ => ?_
  dsimp only
  split <;> rename_i short <;> refine .bind (.const _ sc st₁ m₁) fun _ st₂ m₂ _ => ?_
  · refine .bind (ha st₂ m₂) fun _ st₃ m₃ _ => ?_
    refine .bind (.const _ sc st₃ m₃) fun Γ st₄ m₄ _ => ?_
    refine .bind (.const _ sc st₄ m₄) fun sc' st₅ m₅ _ => ?_
    refine .bind (.const _ sc st₅ m₅) fun Γ' st₆ m₆ _ => ?_
    have facts := silent_facts C sc' Γ b (lazy short)
    rw [facts.1, facts.2.1, facts.2.2.1, (silent_facts C sc' Γ' b (lazy short)).2.2.2]
    exact .const _ sc st₆ m₆
  · exact .bind (hoistBinopWith_below op ha hb st₂ m₂) fun _ st₃ m₃ _ => .const _ sc st₃ m₃

private theorem modular_step {op a b n} (hf : (RawExpr.modular op a b n).foldConst = .ok (.modular op a b n))
    (ha : Operand H sc k B a) (hb : Operand H sc k B b) (hn : Operand H sc k B n) :
    Step R H sc k B (.modular op a b n) := by
  folded hf
  follow [hoistArgsWith_below (as := [a, b, n]) (by simp [ha, hb, hn]),
    hoistArgsWith_below (as := [b, a]) (by simp [ha, hb]), hn]

/-- The certificate of a quiet expression, for any closure `H` of the hoisting
step that hands ordinary calls to the knot. -/
private theorem closure_below (e : RawExpr) (hq : quiet e = true)
    (hoistCall : ∀ K f as, H K (.call f as) = K (.hoist (.call f as)))
    (step : ∀ e, (∀ f as, e ≠ .call f as) → Step R H sc k B e → Operand H sc k B e)
    (h : ∀ r ∈ requests C e, ∀ st memo, B ⟨.hoist r, sc, st, memo⟩) : Operand H sc k B e := by
  have call (f as) (h : ∀ st memo, B ⟨.hoist (.call f as), sc, st, memo⟩) :
      Operand H sc k B (.call f as) := fun st memo => by
    simp only [hoistCall]; exact .call _ sc st memo (h st memo)
  have num (n) : Operand H sc k B (.num n) := step _ (by simp) (by
    have hf : (RawExpr.num n).foldConst = .ok (.num n) := by
      simp [RawExpr.foldConst, RawExpr.constRat?, pure, Except.pure]
    folded hf
    exact .const _ sc _ _)
  induction hn : e.nodes using Nat.strongRecOn generalizing e with
  | _ n ih =>
    subst hn
    by_cases hc : ∃ f as, e = .call f as
    · obtain ⟨f, as, rfl⟩ := hc
      exact call _ _ (h _ (by simp [requests]))
    refine step e (fun f as he => hc ⟨f, as, he⟩) ?_
    have child (a) (lt : a.nodes < e.nodes) (qa : quiet a = true)
        (sub : ∀ r ∈ requests C a, r ∈ requests C e) : Operand H sc k B a :=
      ih _ lt a qa (fun r hr => h r (sub r hr)) rfl
    cases hf : e.foldConst with
    | error err => intro st memo; unfold hoistWith; rw [hf]; exact .refused _ _ sc st memo
    | ok out =>
      rcases foldConst_same_or_lit e out hf with same | lit
      · subst same
        cases out with
        | ternary | assign | opAssign => simp [quiet] at hq
        | call f as => exact absurd ⟨f, as, rfl⟩ hc
        | num | name | bool | env | tuple => folded hf; exact .const _ sc _ _
        | field a _ | unop _ a | incDec _ a | newArr _ a =>
          have ha := child a (by simp [RawExpr.nodes]) hq fun _ h => h
          folded hf
          exact .bind (ha _ _) fun _ _ _ _ => .const _ sc _ _
        | named f ns as =>
          have ha := call _ _ (h _ (by simp only [requests, List.mem_singleton]; rfl))
          folded hf
          follow [ha]
        | index a b =>
          simp only [quiet, Bool.and_eq_true] at hq
          exact index_step R hf (child a (by simp [RawExpr.nodes]; omega) hq.1 (by simp +contextual [requests]))
            (child b (by simp [RawExpr.nodes]; omega) hq.2 (by simp +contextual [requests]))
        | binop op a b =>
          simp only [quiet, Bool.and_eq_true] at hq
          exact binop_step R hf (by simpa using hq.1.1.1) (fun short => by simpa [short] using hq.2)
            (child a (by simp [RawExpr.nodes]; omega) hq.1.1.2 (by simp +contextual [requests]))
            (child b (by simp [RawExpr.nodes]; omega) hq.1.2 (by simp +contextual [requests]))
        | modular op a b n =>
          simp only [quiet, Bool.and_eq_true] at hq
          exact modular_step R hf (child a (by simp [RawExpr.nodes]; omega) hq.1.1 (by simp +contextual [requests]))
            (child b (by simp [RawExpr.nodes]; omega) hq.1.2 (by simp +contextual [requests]))
            (child n (by simp [RawExpr.nodes]; omega) hq.2 (by simp +contextual [requests]))
      · cases out with
        | num => folded hf; exact .const _ sc _ _
        | unop op a =>
          cases op <;> cases a <;> simp [RawExpr.isLit] at lit
          folded hf
          exact .bind (num _ _ _) fun _ _ _ _ => .const _ sc _ _
        | _ => simp [RawExpr.isLit] at lit

end Step

private theorem named_below (R : DecodeKnot C → (RawExpr → ElabM (SProg C × RawExpr)) → ElabRec C)
    (S : DecodeKnot C → List RawStmt → ElabM (SProg C)) {sc : ElabScope}
    (e : RawExpr) (hq : quiet e = true) (h : ∀ r ∈ requests C e, ∀ st memo, B ⟨.hoist r, sc, st, memo⟩) :
    Operand (fun K => namedStructural C (R K) (S K) fun e => K (.hoist e)) sc k B e := by
  refine closure_below (fun K => {R K (namedStructural C (R K) (S K) fun e => K (.hoist e)) with
    elabStmtsP := S K}) e hq (fun K f as => namedStructural_eq ..) (fun e hc s st memo => ?_) h
  refine .transfer (fun K => ?_) (s st memo)
  rw [namedStructural_eq]
  split
  · exact absurd rfl (hc _ _)
  · rfl

/-- **A quiet expression's hoisting issues only its requests**, at its own reader. -/
theorem hoist_below (e : RawExpr) (hq : quiet e = true) (sc : ElabScope) (st memo)
    (h : ∀ r ∈ requests C e, ∀ st memo, B ⟨.hoist r, sc, st, memo⟩) :
    Below C k B (fun K => (callBodyRec C K).hoist e) sc st memo := by
  change Below C k B (fun K => hoistWithCallbacks C (fun e => K (.hoist e)) (fun s => K (.stmt s))
    (fun f args res w targets ctor resNew sf => K (.callRet f args res w targets ctor resNew sf)) e)
    sc st memo
  unfold hoistWithCallbacks
  exact named_below _ _ e hq h st memo

/-- Hoisting `e` at the reader `sc` reaches only admitted sites from every state,
including any statement callbacks introduced by the hoister. -/
abbrev Hoists (k : DecodeKnot C) (B : DecodeSite → Prop) (sc : ElabScope) (e : RawExpr) : Prop :=
  ∀ st memo, Below C k B (fun K => (callBodyRec C K).hoist e) sc st memo

/-- A quiet expression whose requests are admitted. -/
theorem quiet_hoists {e : RawExpr} {sc : ElabScope}
    (h : quiet e = true ∧ ∀ r ∈ requests C e, ∀ st memo, B ⟨.hoist r, sc, st, memo⟩) : Hoists k B sc e :=
  fun st memo => hoist_below e h.1 sc st memo h.2

end Solidity.ElabAgree.StmtDecreases
