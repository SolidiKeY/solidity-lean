import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreasesV2
import Solidity.Syntax.Elab.MeasureV3
/-! # When the call tail does not raise a count of calls

For `g : RawExpr → Nat`, `TailCount D g` lists conditions on `g` and raw syntax alone, where `D`
holds of the declared names, which the tail calls itself. `Keeps g R` is a hypothesis: a value
hoisted under the output relation `R` has no more of `g` than its input. Under both:

* An argument requests no more than it has (`requests_le`). Arguments prepared position by position
  (`Aligned`), as production does (`aligned_of_outputs`), do not raise the sum (`Aligned.total_le`).
* One theorem for each field of `CallTailBoundsV2`, with its name and premises, except `Aligned` for
  `Prepared` in `declaredResult`: the `value` at the request is at most `g` of the call, where the
  field asks for less. A statement has the maximum over its expressions and statements.
* A count of calls by name, summed over subexpressions, meets the conditions exactly when it
  counts neither literals of bytes nor declared names (`count_tail_iff`, `codings_tail`).

**Where a count drops strictly.** For a count that meets both, `Paid.drop` lowers the value by at
least what the name of the call counts, at `conversion`, `argument`, `lateCopy`, `structCapture`,
`structWrite`, `base`, `push`, `redirect`, `dispatchCapture` and `dispatchTree`. The
drop is strict there if that name is counted; otherwise only `≤` is proved. The conditions leave
declared names uncounted. `valueResult` holds by equality, and `declaredResult` does not rise
exactly when the arguments together do not (`declaredResult_iff`).

**Where a count is proved to rise**, each at one call and under the hypothesis of its theorem:
* `declaredResult` as landed, since `Prepared` lets one argument be prepared twice
  (`declaredResult_raised`);
* `redirect` and `dispatchTree`, if the declared name counts more than the call's own
  (`redirect_raised`, `dispatchTree_raised`);
* `dispatchTree` and `argument`, if the bytes of a panic do (`panic_raised`, `power_raised`). A power
  in a conversion or under a `.push()` requests the same bytes; no theorem states those two.

`Keeps` is not proved here for any count, and `Solidity.Goals.elabKernelTotal` is not proved. -/
namespace Solidity.ElabKnotLaws.RankClosed.TailCodings
open Semantics ElabV2 ElabV3 ElabV3.StructLiterals CallArm ElabAgree
  ElabAgree.HoistCallTailDecreases ElabControlProof
/-- The sum of `g` over a list; `most` is the maximum. -/
def total (g : RawExpr → Nat) : List RawExpr → Nat
  | [] => 0
  | e :: es => g e + total g es
def most (g : RawExpr → Nat) : List RawExpr → Nat
  | [] => 0
  | e :: es => max (g e) (most g es)
mutual
/-- The maximum of `g` over the statements nested in one, at any depth. -/
def nested (g : RawExpr → Nat) : RawStmt → Nat
  | .block b | .unchecked b | .checked _ b | .whileLoop _ _ b | .doWhile _ b _ | .loop _ _ b =>
      nestedList g b
  | .ite _ t e => max (nestedList g t) (nestedList g e)
  | .tryCall _ _ _ _ ok err _ pnc other =>
      max (max (nestedList g ok) (nestedList g err)) (max (nestedList g pnc) (nestedList g other))
  | .forLoop _ i _ u b => max (nestedList g i) (max (nestedList g u) (nestedList g b))
  | _ => 0
def nestedList (g : RawExpr → Nat) : List RawStmt → Nat
  | [] => 0
  | s :: ss => max (max (most g (statementCallExprs s)) (nested g s)) (nestedList g ss)
end
/-- The value of a statement: the maximum of `g` over its expressions and nested statements. A call
statement `f(as);` counts the call itself among its expressions (`ElabV3.statementCallExprs`). -/
def statement (g : RawExpr → Nat) (s : RawStmt) : Nat :=
  max (most g (statementCallExprs s)) (nested g s)
/-- The value of a request. A call's result counts the call at the arguments it is given. -/
def value (g : RawExpr → Nat) : Call → Nat
  | .hoist e => g e
  | .stmt s => statement g s
  | .callRet f args .. => g (.call f args)
variable {g : RawExpr → Nat} {R : RawExpr → RawExpr → Prop} {C : Contract} {sc : ElabScope}
  {f : String} {args args' : List RawExpr} {D : String → Prop}
theorem le_total {a : RawExpr} (h : a ∈ args) : g a ≤ total g args := by
  induction h <;> simp only [total] <;> omega
theorem most_le {es : List RawExpr} {n : Nat} : most g es ≤ n ↔ ∀ e ∈ es, g e ≤ n := by
  induction es <;> simp_all [most, Nat.max_le]
theorem nestedList_le {ss : List RawStmt} {n : Nat} :
    nestedList g ss ≤ n ↔ ∀ s ∈ ss, statement g s ≤ n := by
  induction ss <;> simp_all [nestedList, statement, Nat.max_le, and_assoc]
theorem statement_le {s : RawStmt} {n : Nat} : statement g s ≤ n ↔
    (∀ e ∈ statementCallExprs s, g e ≤ n) ∧ ∀ b ∈ s.blocks, ∀ t ∈ b, statement g t ≤ n := by
  rw [statement, Nat.max_le, most_le]; refine and_congr_right fun _ => ?_
  cases s <;> simp [nested, RawStmt.blocks, Nat.max_le, nestedList_le] <;> grind
/-- **Conditions on `g` for the `≤` theorems below**, on raw syntax alone; most need `Keeps` too. `D`
holds of the names of declared functions, which the tail calls itself (`direct`). -/
structure TailCount (D : String → Prop) (g : RawExpr → Nat) : Prop where
  /-- A name, a number, the target of a member write and the test of a captured `||`. -/
  name : ∀ x, g (.name x) = 0
  num : ∀ n, g (.num n) = 0
  member : ∀ x m, g (.field (.name x) m) = 0
  negated : ∀ x, g (.unop .not (.name x)) = 0
  /-- The bytes of any panic; used at `0x51` in a dispatch tree and at `0x11` in a power. -/
  panic : ∀ c, g (.bytesLit ((encodePanic c).map UInt8.toNat)) = 0
  /-- Tests and steps; the loop of a power has an expression with both operands (`power`). -/
  binop : ∀ op a b, g (.binop op a b) ≤ g a + g b
  ternary : ∀ c a b, g (.ternary c a b) ≤ g c + g a + g b
  operand : ∀ e, ∀ a ∈ operands e, g a ≤ g e
  power : ∀ a b, g a + g b ≤ g (.binop .pow a b)
  target : ∀ l r, g l ≤ g (.assign l r)
  compound : ∀ op l r, g l ≤ g (.opAssign op l r) ∧ g r ≤ g (.opAssign op l r)
  /-- A named construction, reordered to distinct members. -/
  named : ∀ f ns args (ms : List String), ms.Nodup →
    g (.call f (ms.map fun m => (lookupBy m (ns.zip args)).getD (.num 0))) ≤ g (.named f ns args)
  /-- A call has at least its arguments together, -/
  arguments : ∀ f args, total g args ≤ g (.call f args)
  /-- no more than another call of its name whose arguments have at least as much, -/
  call : ∀ f args args', total g args' ≤ total g args → g (.call f args') ≤ g (.call f args)
  /-- and nothing else when its name is declared. -/
  direct : ∀ d args, D d → g (.call d args) ≤ total g args
/-- `sc` declares the name `f`. -/
abbrev Declared (sc : ElabScope) (f : String) : Prop := sc.funs.any (·.1 == f) = true
abbrev Keeps (g : RawExpr → Nat) (R : RawExpr → RawExpr → Prop) : Prop :=
  ∀ e e', R e e' → g e' ≤ g e
/-- The arguments of `f(args…)` pay for the request `i`, so it is at most the call. -/
structure Paid (g : RawExpr → Nat) (f : String) (args : List RawExpr) (i : Call) : Prop where
  arguments : value g i ≤ total g args
  call : value g i ≤ g (.call f args)
theorem TailCount.paid (t : TailCount D g) {i : Call} (h : value g i ≤ total g args) :
    Paid g f args i := ⟨h, Nat.le_trans h (t.arguments f args)⟩
theorem output_le (t : TailCount D g) (keeps : Keeps g R) {a b : RawExpr} (h : Output R a b) :
    g b ≤ g a := h.elim (fun ⟨x, e⟩ => by rw [e, t.name]; exact Nat.zero_le _) (keeps _ _)
local macro "statement_values " : tactic => `(tactic|
  simp only [statement, nested, nestedList, most, statementCallExprs, RawStmt.exprs,
    RawLoopSpec.exprs, Option.toList, List.flatMap_nil, List.nil_append, List.append_nil])
private theorem power_le (t : TailCount D g) (r i : String) (a b e : RawExpr) (he : g e = 0) :
    statement g (.ite (.binop .le a (.num 1))
      [.assign (.name r) (.ternary (.binop .eqB b (.num 0)) (.num 1) a)]
      [.ite (.binop .lt b (.num 256)) [] [.revertRaw e], .decl (.named "uint") i (some (.num 0)),
       .whileLoop {} (.binop .lt (.name i) b) [.assign (.name r) (.binop .mul (.name r) a),
         .assign (.name i) (.binop .add (.name i) (.num 1))]]) ≤ g a + g b := by
  have o := t.binop; have := t.ternary (.binop .eqB b (.num 0)) (.num 1) a
  have := o .eqB b (.num 0); have := o .le a (.num 1); have := o .lt b (.num 256)
  have := o .lt (.name i) b; have := o .mul (.name r) a; have := o .add (.name i) (.num 1)
  simp only [t.name, t.num] at *; statement_values; simp only [t.name, t.num, he, Nat.max_le]
  (repeat' apply And.intro) <;> omega
private theorem generated_le (t : TailCount D g) (keeps : Keeps g R) {e : RawExpr} {s : RawStmt}
    (h : Generated R e s) : statement g s ≤ g e := by
  have n := t.name; have u := t.num
  cases h with
  | @power a b a' b' _ T r i ha hb hs =>
    have := output_le t keeps ha; have := output_le t keeps hb; have := t.power a b
    simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> statement_values
    · have := u 1; omega
    · exact Nat.le_trans (power_le t r i a' b' _ (t.panic 0x11)) (by omega)
  | @shortCircuit op a b a' _ x short ha hs =>
    have := keeps _ _ ha; have low := t.operand (.binop op a b); have := t.negated x
    simp only [operands, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hs low
    rcases hs with rfl | rfl <;> statement_values
    · omega
    · split <;> simp only [n] at * <;> omega
  | @ternary c a b c' _ T x hc hs =>
    have := keeps _ _ hc; have low := t.operand (.ternary c a b)
    simp only [operands, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hs low
    rcases hs with rfl | rfl | rfl <;> statement_values
    all_goals (try simp only [n]); omega
  | @assign l r r' hr =>
    have := output_le t keeps hr; have := t.target l r
    have := t.operand (.assign l r) r List.mem_cons_self; statement_values; omega
  | opAssign op l r => have := t.compound op l r; statement_values; omega
private theorem keys_nodup {α : Type} {l : List (String × α)} (h : nodupKeysB l = true) :
    (l.map (·.1)).Nodup := by
  have absent (k : String) (l : List (String × α)) : lookupBy k l = none → k ∉ l.map (·.1) := by
    induction l <;> grind [lookupBy]
  induction l <;> simp_all [nodupKeysB]
/-- The members of a struct are distinct, in every contract (`structDef_nodup`). -/
theorem members_nodup (C : Contract) (f : String) : ((C.structFields f).map (·.1)).Nodup := by
  unfold Contract.structFields
  split <;> first | exact keys_nodup (structDef_nodup _) | exact List.nodup_nil
/-- **Hoisting an argument requests no more than the argument has.** -/
theorem requests_le (t : TailCount D g) (keeps : Keeps g R) {a : RawExpr} {i : Call}
    (h : Requests C R a i) : value g i ≤ g a := by
  induction h with
  | call => exact Nat.le_refl _
  | named f ns args => exact t.named f ns args _ (members_nodup C f)
  | operand ha _ ih => exact Nat.le_trans ih (t.operand _ _ ha)
  | generated h => exact generated_le t keeps h
/-- `args'` prepares `args` position by position: each argument is kept, hoisted or captured.
`Prepared` with a length bound also allows one argument twice (`declaredResult_raised`). -/
inductive Aligned (R : RawExpr → RawExpr → Prop) : List RawExpr → List RawExpr → Prop
  | nil : Aligned R [] []
  | cons {a b as bs} : b = a ∨ Output R a b → Aligned R as bs → Aligned R (a :: as) (b :: bs)
/-- **Prepared arguments do not raise the sum**, position by position. -/
theorem Aligned.total_le (t : TailCount D g) (keeps : Keeps g R) (h : Aligned R args args') :
    total g args' ≤ total g args := by
  induction h with
  | nil => exact Nat.le_refl 0
  | cons hb _ ih =>
    exact Nat.add_le_add (hb.elim (Nat.le_of_eq <| congrArg g ·) (output_le t keeps)) ih
/-! ## The twelve fields -/
/-- What a value call captures is a name or one of its arguments. -/
private theorem callee_mem {h : RawExpr} {rest} (v : ValueCall C sc f args h rest) {e : RawExpr}
    (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) : (∃ z, e = .name z) ∨ e ∈ args := by
  rcases v.callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases he with rfl | he | he <;> simp_all
section Fields
variable (t : TailCount (Declared sc) g)
include t
private theorem names_total (ys : List String) : total g (ys.map .name) = 0 := by
  induction ys <;> simp_all [total, t.name]
private theorem operand_paid {s : RawStmt} (leaf : s.blocks = [])
    (h : ∀ e ∈ statementCallExprs s, g e = 0 ∨ e ∈ args) : Paid g f args (.stmt s) :=
  t.paid (statement_le.mpr ⟨fun e he => (h e he).elim (fun z => z ▸ Nat.zero_le _) le_total,
    by rw [leaf]; exact fun _ h => nomatch h⟩)
theorem conversion (keeps : Keeps g R) (a : RawExpr) (i : Call) (_ : Enters sc f [a])
    (_ : (Conversion.select C sc f [a]).isSome = true) (r : Requests C R a i) : Paid g f [a] i :=
  t.paid (Nat.le_trans (requests_le t keeps r) (le_total List.mem_cons_self))
theorem argument (keeps : Keeps g R) (a : RawExpr) (i : Call) (_ : Dispatched C sc f args)
    (_ : f ≠ callValueName) (ha : a ∈ args) (r : Requests C R a i) : Paid g f args i :=
  t.paid (Nat.le_trans (requests_le t keeps r) (le_total ha))
theorem lateCopy (T y x) (_ : Dispatched C sc f args) (_ : f ≠ callValueName)
    (_ : C.evalOrder.binaryLeftToRight = true)
    (_ : f = "constructor" ∨ sc.funs.any (·.1 == f) = true) : Paid g f args
      (.stmt (.declMemory T y (some (.name x)))) :=
  operand_paid t rfl (by simp [statementCallExprs, RawStmt.exprs, t.name])
/-- `declaredResult`, with `Aligned` in place of `Prepared`: the landed premises do not suffice
(`declaredResult_raised`). The name of the call stays, so the count may stay equal. -/
theorem declaredResult (keeps : Keeps g R) (res w resNew) (_ : Dispatched C sc f args)
    (_ : f ≠ callValueName) (_ : sc.funs.any (·.1 == f) = true) (h : Aligned R args args')
    (_ : args'.length ≤ args.length)
    (_ : res.isSome = true ∧ resNew = true ∨ res = none ∧ w = 256 ∧ resNew = false) :
    value g (.callRet f args' res w false false resNew false) ≤ g (.call f args) :=
  t.call f _ _ (h.total_le t keeps)
omit t in
theorem valueResult (h rest x w) (_ : ValueCall C sc f args h rest) :
    value g (.callRet f args (some x) w false false true false) ≤ g (.call f args) := Nat.le_refl _
theorem structCapture (m n y) (_ : Literal C sc f args) (_ : C.evalOrder.binaryLeftToRight = true)
    (_ : C.structName? f = some n) (hm : m ∈ (C.structFields f).zip args) :
    Paid g f args (.stmt (capture n m y)) := by
  have := (List.of_mem_zip hm).2
  unfold capture; split <;> exact operand_paid t rfl (by
    simp [statementCallExprs, RawStmt.exprs, this])
theorem structWrite (values x s) (_ : Literal C sc f args)
    (hv : C.evalOrder.binaryLeftToRight = false ∧ values = args ∨
      C.evalOrder.binaryLeftToRight = true ∧ ∃ ys : List String, values = ys.map .name)
    (hs : s ∈ writes C f values x) : Paid g f args (.stmt s) := by
  simp only [writes, List.mem_cons, List.mem_map] at hs
  rcases hs with rfl | ⟨⟨m, a⟩, hm, rfl⟩
  · exact operand_paid t rfl (by simp [statementCallExprs, RawStmt.exprs])
  have ha := (List.of_mem_zip hm).2
  have small : g a = 0 ∨ a ∈ args := hv.elim (fun h => .inr (h.2 ▸ ha)) fun ⟨_, ys, e⟩ => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp (e ▸ ha); exact .inl (t.name y)
  exact operand_paid t rfl (by simp [statementCallExprs, RawStmt.exprs, t.member, small])
theorem base (keeps : Keeps g R) (b : RawExpr) (i : Call)
    (_ : Dispatched C sc callValueName [.field b "push"]) (r : Requests C R b i) :
    Paid g callValueName [.field b "push"] i :=
  t.paid (Nat.le_trans (requests_le t keeps r)
    (Nat.le_trans (t.operand (.field b "push") b List.mem_cons_self) (le_total List.mem_cons_self)))
theorem push (keeps : Keeps g R) (b b' : RawExpr) (T x)
    (_ : Dispatched C sc callValueName [.field b "push"]) (r : R b b') :
    Paid g callValueName [.field b "push"] (.stmt (.declStoragePush T x b')) := by
  have := keeps _ _ r; have := t.operand (.field b "push") b List.mem_cons_self
  refine t.paid (show statement g _ ≤ _ from ?_); statement_values; simp only [total]; omega
theorem redirect (d : String) (rest) (_ : Dispatched C sc callValueName (.name d :: rest))
    (known : sc.funs.any (·.1 == d) = true) :
    Paid g callValueName (.name d :: rest) (.hoist (.call d rest)) :=
  t.paid (Nat.le_trans (t.direct d rest known) (Nat.le_add_left ..))
theorem dispatchCapture (h rest) (v : ValueCall C sc f args h rest) (T y e s)
    (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z)
    (hs : s ∈ [.decl T y (some e), .declMemory T y (some e), .declStorage T y (some e),
      .declMemory T y none]) : Paid g f args (.stmt s) := by
  have small : g e = 0 ∨ e ∈ args := (callee_mem v he).imp_left fun ⟨z, h⟩ => h ▸ t.name z
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;>
    exact operand_paid t rfl (by simp [statementCallExprs, RawStmt.exprs, small])
theorem dispatchTree (h rest) (v : ValueCall C sc f args h rest) (tag dst)
    (ys : List String) (cands) (ht : tag = h ∨ tag ∈ rest ∨ ∃ z, tag = .name z)
    (_ : ys.length = rest.length) (_ : cands.length ≤ C.funs.length)
    (known : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) :
    Paid g f args (.stmt (memoryChain tag dst (ys.map .name)
      (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) cands)) := by
  have small : g tag ≤ total g args := (callee_mem v ht).elim
    (fun ⟨z, h⟩ => h ▸ (t.name z).symm ▸ Nat.zero_le _) le_total
  refine t.paid ?_; clear ht v; induction cands with
  | nil =>
    show statement g (if _ then _ else _) ≤ _; split
    · unfold panicRevert; statement_values; rw [t.panic]; omega
    · exact Nat.zero_le _
  | cons c cands ih =>
    have ih := ih (Nat.le_of_succ_le ‹_›) fun c h => known c (.tail _ h)
    have call := t.direct c.1 (ys.map .name) (known c List.mem_cons_self)
    have test := t.binop .eqB tag (.num c.2); have := t.name dst
    rw [names_total t] at call; rw [t.num] at test
    show statement g (.ite (.binop .eqB tag (.num c.2))
      [.assign (.name dst) (.call c.1 (ys.map .name))]
      [memoryChain tag dst (ys.map .name) _ cands]) ≤ _
    rw [statement_le]
    simp only [RawStmt.blocks, statementCallExprs, RawStmt.exprs, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by omega, by statement_values; omega, ih⟩
end Fields
mutual
/-- The calls in an expression, each counted `c` of its name; atoms and operators count nothing.
A named construction counts its name and all its arguments, at least the call it is reordered to. -/
def count (c : String → Nat) : RawExpr → Nat
  | .num _ | .name _ | .bool _ | .env _ => 0
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => count c a
  | .index a b | .binop _ a b | .assign a b | .opAssign _ a b => count c a + count c b
  | .ternary x a b | .modular _ x a b => count c x + count c a + count c b
  | .call f args | .named f _ args => c f + counts c args
  | .tuple args => counts c args
def counts (c : String → Nat) : List RawExpr → Nat
  | [] => 0
  | e :: es => count c e + counts c es
end
theorem counts_total (c : String → Nat) (es : List RawExpr) : counts c es = total (count c) es := by
  induction es <;> simp_all [counts, total]
private theorem lookup_total (zero : g (.num 0) = 0) :
    ∀ (ns : List String) (args : List RawExpr) (ms : List String), ms.Nodup →
      total g (ms.map fun m => (lookupBy m (ns.zip args)).getD (.num 0)) ≤ total g args
  | [], args, ms, _ | _ :: _, [], ms, _ => by induction ms <;> simp_all [total, lookupBy]
  | n :: ns, a :: args, ms, distinct => by
    have low := lookup_total zero ns args ms distinct
    suffices total g (ms.map fun m => (lookupBy m ((n :: ns).zip (a :: args))).getD (.num 0)) ≤
        (if n ∈ ms then g a else 0) +
          total g (ms.map fun m => (lookupBy m (ns.zip args)).getD (.num 0)) by
      simp only [total]; split at this <;> omega
    clear low; induction ms with
    | nil => simp [total]
    | cons m ms ih =>
      obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp distinct; have := ih distinct
      by_cases same : m = n
      · subst same; simp only [List.map_cons, total, List.zip_cons_cons, lookupBy, if_true,
          Option.getD_some, List.mem_cons_self, if_neg fresh] at *; omega
      · simp only [List.map_cons, total, List.zip_cons_cons, lookupBy, if_neg same, List.mem_cons,
          Ne.symm same, false_or] at *; omega
/-- **A count of calls meets the conditions** exactly when neither the literals of bytes nor the
declared names are counted. -/
theorem count_tail_iff (c : String → Nat) :
    TailCount D (count c) ↔ c bytesLitName = 0 ∧ ∀ d, D d → c d = 0 := by
  refine ⟨fun t => ⟨?_, fun d h => ?_⟩, fun ⟨bytes, declared⟩ => ?_⟩
  · have := t.panic 0; simp only [RawExpr.bytesLit, count] at this; omega
  · have := t.direct d [] h; simp only [count, counts, total] at this; omega
  constructor
  case panic =>
    intro code; simp only [RawExpr.bytesLit, count, bytes, counts_total, Nat.zero_add]
    induction (encodePanic code).map UInt8.toNat <;> simp_all [total, count]
  case operand => intro e a h; cases e <;> simp only [operands, List.mem_cons, List.not_mem_nil,
    or_false] at h <;> grind [count]
  case named =>
    intro f ns args ms distinct; simp only [count, counts_total]
    exact Nat.add_le_add_left (lookup_total (by simp [count]) ns args ms distinct) _
  case direct => intro d _ h; simp only [count, counts_total, declared d h]; omega
  all_goals intros; simp only [count, counts_total] <;> omega
/-- **Codings at a scope**: the calls of undeclared names in `codes`, as
`Examples.ElabTotal.MeasuredKnotRepair.codings` chooses them, summed here and not maximised. -/
def codings (codes : String → Bool) (sc : ElabScope) : RawExpr → Nat :=
  count fun f => if codes f && sc.funs.all (·.1 != f) then 1 else 0
theorem codings_tail (codes : String → Bool) (bytes : codes bytesLitName = false) (sc : ElabScope) :
    TailCount (Declared sc) (codings codes sc) :=
  (count_tail_iff _).mpr ⟨by simp [bytes], fun d known => by
    obtain ⟨p, hp, same⟩ := List.any_eq_true.mp known
    have : sc.funs.all (·.1 != d) = false := List.all_eq_false.mpr ⟨p, hp, by simpa using same⟩
    simp [this]⟩
/-- Where the arguments pay, a count drops by at least what the name of the call counts. -/
theorem Paid.drop {c : String → Nat} {i : Call} (h : Paid (count c) f args i) :
    value (count c) i + c f ≤ count c (.call f args) := by
  have := h.arguments; simp only [count, counts_total]; omega
/-! ## Where the landed premises raise a count -/
private abbrev user : List (Name × FunDecl) := [("ecrecover", { params := [], body := [] })]
/-- **`declaredResult` as landed raises every count that counts some name `h`**: `Prepared` lets
`f(0, h())` be prepared as `f(h(), h())`. The production arm, `hoistCallArgsWith` in the declared
call, prepares position by position (`aligned_of_outputs`). -/
theorem declaredResult_raised (c : String → Nat) (h : String) (counted : 0 < c h) :
    ∃ sc args args', Dispatched { vars := [] } sc "f" args ∧ "f" ≠ callValueName ∧
      sc.funs.any (·.1 == "f") = true ∧ Prepared R args args' ∧ args'.length ≤ args.length ∧
      count c (.call "f" args) <
        value (count c) (.callRet "f" args' none 256 false false false false) :=
  ⟨{ funs := [("f", { params := [], body := [] })] }, [.num 0, .call h []],
    [.call h [], .call h []], ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, by decide, rfl,
    fun b hb => .inl (by simp_all), Nat.le_refl _, by
      simp only [value, count, counts]; omega⟩
/-- **The weakest premise of `declaredResult`** for a count: the arguments together do not rise. -/
theorem declaredResult_iff (c : String → Nat) (res w resNew) :
    value (count c) (.callRet f args' res w false false resNew false) ≤ count c (.call f args) ↔
      total (count c) args' ≤ total (count c) args := by
  simp only [value, count, counts_total]; omega
/-- **`redirect` raises a count of `ecrecover` above `#callValue`**, at `#callValue(ecrecover)` where
`ecrecover` is declared. The production arm is the `#callValue` arm of `hoistWith`. -/
theorem redirect_raised (c : String → Nat) (counted : c callValueName < c "ecrecover") :
    ∃ sc, Dispatched { vars := [] } sc callValueName [.name "ecrecover"] ∧
      sc.funs.any (·.1 == "ecrecover") = true ∧
      count c (.call callValueName [.name "ecrecover"]) <
        value (count c) (.hoist (.call "ecrecover" [])) :=
  ⟨{ funs := user }, ⟨⟨rfl, rfl, rfl⟩, by
    unfold Conversion.select castTy? narrowTy?
    rw [HoistConditional.prefix_first_ne_export callValueName "uint" (by decide) (by decide),
      HoistConditional.prefix_first_ne_export callValueName "int" (by decide) (by decide)]
    rfl, rfl⟩, rfl, by simp only [value, count, counts]; omega⟩
/-- **The weakest correction of `redirect`** for a count: a declared name counts no more than
`#callValue`. -/
theorem redirect_iff (c : String → Nat) (d : String) (rest : List RawExpr) :
    value (count c) (.hoist (.call d rest)) ≤ count c (.call callValueName (.name d :: rest)) ↔
      c d ≤ c callValueName := by
  simp only [value, count, counts]; omega
/-- At a call `f()`, one candidate `d` and a plain revert, the dispatch tree is at most the call
exactly when `d` counts no more than `f`: there the weakest correction of `dispatchTree`. -/
theorem dispatchTree_iff (c : String → Nat) (d dst : String) (n : Nat) :
    value (count c) (.stmt (memoryChain (.name f) dst (([] : List String).map .name) .revert
      [(d, n)])) ≤ count c (.call f []) ↔ c d ≤ c f := by
  simp [value, memoryChain, statement, statementCallExprs, RawStmt.exprs, most, nested, nestedList,
    count, counts]
/-- **`dispatchTree` raises a count of `ecrecover` above `h`**, at `h()` with `h` undeclared and
`ecrecover` declared. The arm this field bounds is `fnMemoryDispatchWith`. -/
theorem dispatchTree_raised (c : String → Nat) (counted : c "h" < c "ecrecover") :
    ∃ C sc, ValueCall C sc "h" [] (.name "h") [] ∧ [("ecrecover", 1)].length ≤ C.funs.length ∧
      sc.funs.any (·.1 == "ecrecover") = true ∧ count c (.call "h" []) <
        value (count c) (.stmt (memoryChain (.name "h") "x" (([] : List String).map .name)
          (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert)
          [("ecrecover", 1)])) :=
  ⟨{ vars := [], funs := user }, { funs := user }, ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩,
    .inr ⟨rfl, rfl, rfl⟩, fun _ h => by cases h; rfl⟩, Nat.le_refl _, rfl,
    Nat.not_le.mp fun low => Nat.not_le.mpr counted ((dispatchTree_iff c _ "x" 1).mp low)⟩
/-- **`dispatchTree` raises a count of the panic bytes above `h`**, at `h()` with no candidate in a
self frame. The production arm is `fnMemoryDispatchWith`. -/
theorem panic_raised (c : String → Nat) (counted : c "h" < c bytesLitName) :
    ∃ sc, ValueCall { vars := [] } sc "h" [] (.name "h") [] ∧ count c (.call "h" []) <
      value (count c) (.stmt (memoryChain (.name "h") "x" (([] : List String).map .name)
        (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) [])) :=
  ⟨{ funs := [], selfFrame := true }, ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, .inr ⟨rfl, rfl, rfl⟩,
    fun _ h => by cases h; rfl⟩, by
      show _ < statement _ panicRevert
      unfold panicRevert; statement_values; simp only [RawExpr.bytesLit, count, counts]; omega⟩
/-- **`argument` raises a count of the panic bytes above `f`**, at `f(0 ** 0)`. The production arm is
the checked power of `hoistWith`, in a scope that keeps failure data. -/
theorem power_raised (c : String → Nat) (counted : c "f" < c bytesLitName) :
    ∃ sc a i, Dispatched { vars := [] } sc "f" [a] ∧ "f" ≠ callValueName ∧ Requests C R a i ∧
      count c (.call "f" [a]) < value (count c) i :=
  ⟨{ funs := [], selfFrame := true }, .binop .pow (.num 0) (.num 0), _, ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, by decide,
    .generated (.power (.named "uint") "r" "i" (.inl ⟨"a", rfl⟩) (.inl ⟨"b", rfl⟩) (.tail _ (.head _))),
    by simp only [value]; statement_values; simp only [RawExpr.bytesLit, count, counts]; omega⟩
private theorem Aligned.append {as bs as' bs' : List RawExpr} (h : Aligned R as bs)
    (h' : Aligned R as' bs') : Aligned R (as ++ as') (bs ++ bs') := by
  induction h <;> first | exact h' | exact .cons ‹_› ‹_›
variable [FreshNames]
private theorem args_aligned {H : RawExpr → ElabM (SProg C × RawExpr)}
    (outputs : ∀ e, Obs (H e) (fun out => R e out.2)) (args : List RawExpr) :
    Obs (hoistArgsWith C H args) fun out => Aligned R args out.2 := by
  induction args with
  | nil => exact obs_pure .nil
  | cons a args ih =>
    unfold hoistArgsWith; refine obs_bind (outputs a) fun u hu => ?_
    have rest (v : SProg C × RawExpr) (h : v.2 = u.2 ∨ ∃ x, v.2 = .name x) := obs_bind ih fun w hs =>
      obs_pure (Q := fun out : SProg C × List RawExpr => Aligned R (a :: args) out.2)
        (a := (u.1 ++ v.1 ++ w.1, v.2 :: w.2))
        (.cons (.inr (h.elim (fun e => .inr (e ▸ hu)) .inl)) hs)
    dsimp only
    repeat' first
      | exact obs_bind (ElabCallArgsGood.captureExpr_shape C _) rest
      | exact obs_bind (ElabCallArgsGood.captureBefore_shape C _ _) rest | split
omit [FreshNames] in
private theorem forIn_aligned {α β : Type} (m : β → List RawExpr)
    (f : α × RawExpr → β → ElabM (ForInStep β))
    (step : ∀ a b, Obs (f a b) fun s => ∃ b' e, s = .yield b' ∧ m b' = m b ++ [e] ∧ Output R a.2 e)
    (xs : List (α × RawExpr)) (seen : List RawExpr) (b : β) (hb : Aligned R seen (m b)) :
    Obs (forIn xs b f) fun r => Aligned R (seen ++ xs.map (·.2)) (m r) := by
  induction xs generalizing b seen with
  | nil => simpa only [List.forIn_nil, List.map_nil, List.append_nil] using
      obs_pure (Q := fun r => Aligned R seen (m r)) hb
  | cons a xs ih =>
    rw [List.forIn_cons]
    refine obs_bind (step a b) fun s ⟨b', e, same, he, out⟩ => ?_; subst same
    simpa using ih (seen ++ [a.2]) b' (he ▸ hb.append (.cons (.inr out) .nil))
local notation "branch" => iteInduction (motive := (Obs · _))
/-- **What production prepares is `Aligned`**, for every hoister whose outputs respect `R`. -/
theorem aligned_of_outputs {H : RawExpr → ElabM (SProg C × RawExpr)}
    (outputs : ∀ e, Obs (H e) (fun out => R e out.2)) (stmt : RawStmt → ElabM (SProg C))
    (f : String) (args : List RawExpr) :
    Obs (hoistCallArgsWith C H stmt f args) fun out => Aligned R args out.2 := by
  have same : Aligned R args args := by
    induction args <;> first | exact .nil | exact .cons (.inl rfl) ‹_›
  have all : Obs (do pure (← hoistArgsWith C H args)) (Aligned R args ·.2) :=
    obs_bind (args_aligned outputs args) fun _ h => obs_pure h
  unfold hoistCallArgsWith
  refine obs_any fun _ => obs_any fun _ => branch (fun _ => obs_pure same) fun _ => obs_any fun _ => ?_
  refine obs_any fun _ => branch (fun _ => obs_pure same) fun _ => obs_any fun _ => ?_
  dsimp only; generalize (if (f == "constructor") = true then C.ctor else _) = d
  cases d; · exact all
  refine branch (fun _ => obs_any fun _ => branch (fun len => ?_) nofun) fun _ => all
  have zipped := List.map_snd_zip (Nat.le_of_eq (eq_of_beq len).symm)
  refine obs_any fun _ => obs_bind
    (forIn_aligned (R := R) (fun r => r.2.2) _ (fun x b => ?_) _ [] _ .nil)
    fun r h => obs_any fun _ => obs_pure (by simpa only [List.nil_append, zipped] using h)
  obtain ⟨⟨n, T⟩, a⟩ := x; have hoisted := outputs a
  cases T <;> simp only [pure_bind, if_true, if_false, Bool.false_eq_true]
  repeat' first
    | with_reducible first
      | exact obs_pure ⟨_, _, rfl, rfl, .inl ⟨_, rfl⟩⟩ | exact obs_pure ⟨_, _, rfl, rfl, .inr ‹_›⟩
      | exact obs_pure ⟨_, _, rfl, rfl, ‹_›⟩ | exact obs_throw
      | exact obs_bind (P := fun _ => False) obs_throw fun _ h => h.elim
      | refine obs_bind hoisted fun u hu => ?_
      | refine obs_bind (captureExpr_output (by assumption)) fun _ _ => ?_
      | refine obs_any fun _ => ?_ | refine branch (fun _ => ?_) fun _ => ?_
    | split | dsimp only
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailCodings.codings_tail' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms codings_tail
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailCodings.aligned_of_outputs' depends on
axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms aligned_of_outputs
end Solidity.ElabKnotLaws.RankClosed.TailCodings
