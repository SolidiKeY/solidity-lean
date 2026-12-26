import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EarlyBuiltins
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputCodings

/-!
# Structural and built-in requests do not raise a count of calls

For a measure `g : RawExpr → Nat` that meets `Conditions`, and an output relation `R` under
which a hoisted value has a `g` at most that of its input (always a hypothesis here):

* `member_request`, `early_request`: a requested expression has at most the `g` of its parent,
  at each constructor of `MemberRequest C` and `EarlyRequest`, for every contract. The call
  built from a named construction is `named_request`: it uses that the members of a struct
  have distinct names (`structDef_nodup`), since a sum would count an argument used twice;
* `generated_value`, `early_value`: so has a generated statement, at each constructor of
  `Generated R` and `EarlyGenerated R`. Its value is `LoopCodings.peak g`, the maximum of `g`
  over its expressions and nested statements;
* `member_noRise`, `early_noRise`: both as inequalities on a component `Call → ElabScope → Nat`
  that equals the measure on expressions and is at most `peak` on the generated statements.

The relations of requests and of generated statements are raw syntax and admit more than
production does. For example they admit `ecrecover` at any number of arguments, where production
needs four; a byte prefix of width zero or of a width other than the one in its name; `erc7201` of
a byte literal, which production folds; and a built-in whose name the scope declares, which
production does not treat as the built-in. So the conditions and counterexamples below are about
the relations, not about runs of production.

`Conditions` suffices for these relations; it is not shown to be necessary for them. Its last
three fields assume of `g` the inequality at `named`, `ecrecover` and `erc7201`.
`count u` sums `u f` over the calls of an expression. It meets `Conditions` exactly when `u` meets
`Charges` (`count_conditions_iff`), and so does the nesting depth (`depth_conditions_iff`).
Where `u` charges `ecrecover` or `erc7201` less than the calls in its request, `count u` is raised
(`ecrecover_raises`, `erc7201_raises`). `reserve u` charges both names for them. It meets `Charges`
where casts and byte literals are free (`reserve_charges`), and is then the least that does among
the charges nowhere below `u` (`reserve_least`). The landed `OutputCodings.codings sc` meets
`Conditions` exactly where `sc` declares `abi.encode` (`codings_conditions_iff`); with its charges
reserved it does in every scope (`codings_reserved`).

The statements written by encoders and decoders are not treated, no potential is defined, and
nothing here proves `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.BuiltinCodings
open Semantics ElabAgree ElabAgree.HoistBuiltinDecreases ElabCaptureProof
open LoopCodings (peak peaks most)

/-! ## The conditions -/

/-- The arguments of a named construction in the order of the names `gs`, as `namedCall`. -/
def ordered (gs ns : List String) (args : List RawExpr) : List RawExpr :=
  gs.map fun g => (lookupBy g (ns.zip args)).getD (.num 0)

/-- **Conditions on a measure that suffice** for `MemberRequest`, `EarlyRequest`, `Generated` and
`EarlyGenerated`. -/
structure Conditions (g : RawExpr → Nat) : Prop where
  /-- No constructor is below one of its direct subexpressions. -/
  part : ∀ e a, a ∈ e.parts → g a ≤ g e
  /-- Atoms are zero, and so is an operator, an assignment or a tuple whose parts are zero. -/
  quiet : ∀ e, ElabHoist.structural e = true → (∀ a ∈ e.parts, g a = 0) → g e = 0
  /-- A literal of bytes. -/
  bytes : ∀ bs, g (.bytesLit bs) = 0
  /-- A conversion `uint8`, …, `uint248`, `uint` of a value that is zero, as a byte prefix makes.
  `EarlyRequest` also admits width zero, `uint0`, which production rejects. -/
  cast : ∀ n a, n ≤ 32 → g a = 0 → g (.call (tyName .uint (8 * n)) [a]) = 0
  /-- A named construction pays for the positional call, each argument used once. -/
  named : ∀ f gs ns args, gs.Nodup → g (.call f (ordered gs ns args)) ≤ g (.named f ns args)
  /-- `ecrecover` pays for the encoding of its arguments. -/
  recover : ∀ args, g (.call "abi.encode" args) ≤ g (.call "ecrecover" args)
  /-- `erc7201` pays for the masking expression. -/
  slot : ∀ a, g (erc7201Synth a) ≤ g (.call "erc7201" [a])

variable {g : RawExpr → Nat}

/-! ## Requests -/

/-- An operand of the hoister is a direct subexpression. -/
theorem operand_part {e a : RawExpr} (h : a ∈ operands e) : a ∈ e.parts := by
  cases e <;> simp_all [operands, RawExpr.parts]

private theorem lookup_none {g : String} {fs : List (Name × Ty)}
    (h : (lookupBy g fs).isNone = true) : g ∉ fs.map (·.1) := by
  induction fs with
  | nil => exact List.not_mem_nil
  | cons p fs ih => grind [lookupBy]

/-- The members of a struct have distinct names, in every contract. -/
theorem members_nodup (C : Contract) (f : String) : ((C.structFields f).map (·.1)).Nodup := by
  have keys (fs : List (Name × Ty)) (h : nodupKeysB fs = true) : (fs.map (·.1)).Nodup := by
    induction fs with
    | nil => exact List.nodup_nil
    | cons p fs ih =>
      simp only [nodupKeysB, Bool.and_eq_true] at h
      exact List.nodup_cons.mpr ⟨lookup_none h.1, ih h.2⟩
  unfold Contract.structFields
  split
  · exact keys _ (structDef_nodup _)
  · exact List.nodup_nil

/-- **The positional call built from a named construction**, for every contract. -/
theorem named_request (c : Conditions g) (C : Contract) (f : String) (ns : List String)
    (args : List RawExpr) : g (namedCall C f ns args) ≤ g (.named f ns args) :=
  c.named f _ ns args (members_nodup C f)

/-- **`MemberRequest`**, for every contract. -/
theorem member_request (c : Conditions g) {C : Contract} {e a : RawExpr} :
    MemberRequest C e a → g a ≤ g e
  | .operand h => c.part _ _ (operand_part h)
  | .named f ns args => named_request c C f ns args
  | .ecrecover args => c.recover args

theorem name_zero (c : Conditions g) (x : String) : g (.name x) = 0 := c.quiet _ rfl (nofun)
theorem num_zero (c : Conditions g) (n : Nat) : g (.num n) = 0 := c.quiet _ rfl (nofun)
theorem field_zero (c : Conditions g) {a : RawExpr} (f : String) (h : g a = 0) :
    g (.field a f) = 0 := c.quiet _ rfl (by simpa [RawExpr.parts] using h)
theorem unop_zero (c : Conditions g) {a : RawExpr} (op : UnOp) (h : g a = 0) :
    g (.unop op a) = 0 := c.quiet _ rfl (by simpa [RawExpr.parts] using h)
theorem newArr_zero (c : Conditions g) {a : RawExpr} (T : RawTy) (h : g a = 0) :
    g (.newArr T a) = 0 := c.quiet _ rfl (by simpa [RawExpr.parts] using h)
theorem index_zero (c : Conditions g) {a b : RawExpr} (h : g a = 0) (h' : g b = 0) :
    g (.index a b) = 0 := c.quiet _ rfl (by simp [RawExpr.parts, h, h'])
theorem binop_zero (c : Conditions g) {a b : RawExpr} (op : BinOp) (h : g a = 0) (h' : g b = 0) :
    g (.binop op a b) = 0 := c.quiet _ rfl (by simp [RawExpr.parts, h, h'])
theorem ternary_zero (c : Conditions g) {a b d : RawExpr} (h : g a = 0) (h' : g b = 0)
    (h'' : g d = 0) : g (.ternary a b d) = 0 := c.quiet _ rfl (by simp [RawExpr.parts, h, h', h''])

/-- A captured operand adds nothing. -/
theorem atom_zero (c : Conditions g) {e : RawExpr} (h : CaptureAtom e) : g e = 0 := by
  rcases captureAtom_cases e h with ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨x, rfl⟩ | ⟨bs, rfl⟩
  · exact num_zero c n
  · exact unop_zero c _ (num_zero c n)
  · exact c.quiet _ rfl (nofun)
  · exact name_zero c x
  · exact c.bytes bs

/-- **`EarlyRequest`**, in every contract. -/
theorem early_request (c : Conditions g) {e a : RawExpr} : EarlyRequest e a → g a ≤ g e
  | .erc7201 a => c.slot a
  | .prefixWord _ w _ hn => c.cast _ _ hn (name_zero c w) ▸ Nat.zero_le _

/-! ## Generated statements -/

/-- Reduce the value of a concrete statement to its expressions, those that are zero removed. -/
local macro "value_of " c:term : tactic => `(tactic|
  simp only [peak, peaks, most, RawStmt.exprs, RawLoopSpec.exprs, Option.toList,
    List.flatMap_nil, List.append_nil, List.nil_append, name_zero $c, num_zero $c, field_zero $c,
    unop_zero $c, newArr_zero $c, index_zero $c, binop_zero $c, ternary_zero $c, ($c).bytes,
    Nat.max_self, Nat.max_zero, Nat.zero_max, Nat.max_le, Nat.zero_le, and_true, true_and, *])

variable {R : RawExpr → RawExpr → Prop}

/-- **`Generated R`**: no generated statement is above the expression. -/
theorem generated_value (c : Conditions g) (out : ∀ e e', R e e' → g e' ≤ g e)
    {e : RawExpr} {s : RawStmt} (h : Generated R e s) : peak g s ≤ g e := by
  have sub {e a : RawExpr} (h : a ∈ e.parts) := c.part e a h
  cases h with
  | power hx hy body hs =>
    have hx := atom_zero c hx
    have hy := atom_zero c hy
    cases body
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> value_of c
  | shortLeft b x short h =>
    value_of c
    exact Nat.le_trans (out _ _ h) (sub (by simp [RawExpr.parts]))
  | shortRight a b x short =>
    split <;> value_of c <;> exact sub (by simp [RawExpr.parts])
  | @conditional q q' a b ss s h body hs =>
    have hq := Nat.le_trans (out _ _ h) (sub (e := .ternary q a b) (by simp [RawExpr.parts]))
    have ha : g a ≤ g (.ternary q a b) := sub (by simp [RawExpr.parts])
    have hb : g b ≤ g (.ternary q a b) := sub (by simp [RawExpr.parts])
    cases body <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    all_goals first | (rcases hs with rfl | rfl <;> value_of c) | (subst hs; value_of c)
  | @assign r r' v l h held =>
    have hl : g l ≤ g (.assign l r) := sub (by simp [RawExpr.parts])
    have hr : g r ≤ g (.assign l r) := sub (by simp [RawExpr.parts])
    have hv : g v ≤ g (.assign l r) := by
      rcases held with rfl | atom
      · exact Nat.le_trans (out _ _ h) hr
      · rw [atom_zero c atom]; exact Nat.zero_le _
    value_of c
  | opAssign op l r =>
    value_of c
    exact ⟨sub (by simp [RawExpr.parts]), sub (by simp [RawExpr.parts])⟩
  | @array T args x s hs =>
    simp only [inlineArrayBody, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨a, i⟩, hm, rfl⟩
    all_goals value_of c
    exact sub (List.mem_zipIdx' hm |>.2 ▸ List.getElem_mem _ : a ∈ args)
  | bytes literal hs =>
    simp only [bytesLiteralBody, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨a, i⟩, hm, rfl⟩ <;> value_of c
  | hashBytes _ _ h => value_of c; exact Nat.le_trans (out _ _ h) (sub (by simp [RawExpr.parts]))
  | recoverBytes _ h => value_of c; exact Nat.le_trans (out _ _ h) (c.recover _)
  | hashWord => value_of c

/-- **`EarlyGenerated R`**: no statement of a byte prefix is above the call. -/
theorem early_value (c : Conditions g) (out : ∀ e e', R e e' → g e' ≤ g e)
    {e : RawExpr} {s : RawStmt} (h : EarlyGenerated R e s) : peak g s ≤ g e := by
  cases h with
  | @prefixBytes f a a' x hf h =>
    have arg : g a ≤ g (.call f [a]) := c.part _ _ (by simp [RawExpr.parts])
    have unwrapped : g (HoistBytesPrefix.operand a) ≤ g a := by
      unfold HoistBytesPrefix.operand
      split <;> first | exact Nat.le_refl _ | exact c.part _ _ (by simp [RawExpr.parts])
    value_of c
    exact Nat.le_trans (out _ _ h) (Nat.le_trans unwrapped arg)
  | @prefixStep f w b a n s hf hn hs =>
    simp only [HoistBytesPrefix.stmts, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨i, _, rfl⟩
    · value_of c
    · have byte : g (.call "uint8" [.index (.name b) (.num i)]) = 0 :=
        c.cast 1 _ (by decide) (index_zero c (name_zero c b) (num_zero c i))
      unfold HoistBytesPrefix.step
      value_of c

/-! ## On a first component -/

variable {d : ElabV2.Call → ElabScope → Nat} {m : ElabScope → RawExpr → Nat}

private theorem noRise_of {Q : RawExpr → RawExpr → Prop} {G : RawExpr → RawStmt → Prop}
    (request : ∀ sc e a, Q e a → m sc a ≤ m sc e)
    (statement : ∀ sc e s, G e s → peak (m sc) s ≤ m sc e)
    (hoist : ∀ sc e, d (.hoist e) sc = m sc e)
    (stmt : ∀ sc e s, G e s → d (.stmt s) sc ≤ peak (m sc) s) :
    (∀ sc e a, Q e a → d (.hoist a) sc ≤ d (.hoist e) sc) ∧
      ∀ sc e s, G e s → d (.stmt s) sc ≤ d (.hoist e) sc :=
  ⟨fun sc e a h => by rw [hoist, hoist]; exact request sc e a h,
    fun sc e s h => by rw [hoist]; exact Nat.le_trans (stmt sc e s h) (statement sc e s h)⟩

/-- **The hypotheses on a first component `d` at `MemberRequest C` and `Generated R`**, where
`d` is `m sc` on expressions and at most `peak (m sc)` on the generated statements. -/
theorem member_noRise (C : Contract) (c : ∀ sc, Conditions (m sc))
    (out : ∀ sc e e', R e e' → m sc e' ≤ m sc e) (hoist : ∀ sc e, d (.hoist e) sc = m sc e)
    (stmt : ∀ sc e s, Generated R e s → d (.stmt s) sc ≤ peak (m sc) s) :
    (∀ sc e a, MemberRequest C e a → d (.hoist a) sc ≤ d (.hoist e) sc) ∧
      ∀ sc e s, Generated R e s → d (.stmt s) sc ≤ d (.hoist e) sc :=
  noRise_of (fun sc _ _ => member_request (c sc)) (fun sc _ _ => generated_value (c sc) (out sc)) hoist stmt

/-- **The same at `EarlyRequest` and `EarlyGenerated R`.** -/
theorem early_noRise (c : ∀ sc, Conditions (m sc))
    (out : ∀ sc e e', R e e' → m sc e' ≤ m sc e) (hoist : ∀ sc e, d (.hoist e) sc = m sc e)
    (stmt : ∀ sc e s, EarlyGenerated R e s → d (.stmt s) sc ≤ peak (m sc) s) :
    (∀ sc e a, EarlyRequest e a → d (.hoist a) sc ≤ d (.hoist e) sc) ∧
      ∀ sc e s, EarlyGenerated R e s → d (.stmt s) sc ≤ d (.hoist e) sc :=
  noRise_of (fun sc _ _ => early_request (c sc)) (fun sc _ _ => early_value (c sc) (out sc)) hoist stmt

/-! ## Counts of calls -/

mutual
/-- The calls of an expression, each charged `u` at its name, summed over all subexpressions.
`LoopCodings.calls` is the same sum where every charge is zero or one. -/
def count (u : String → Nat) : RawExpr → Nat
  | .num _ | .name _ | .bool _ | .env _ => 0
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => count u a
  | .index a b | .binop _ a b | .assign a b | .opAssign _ a b => count u a + count u b
  | .ternary a b c | .modular _ a b c => count u a + count u b + count u c
  | .call f args | .named f _ args => u f + counts u args
  | .tuple args => counts u args
/-- The sum over a list. -/
def counts (u : String → Nat) : List RawExpr → Nat
  | [] => 0
  | a :: args => count u a + counts u args
end

/-- **The charges at which a count of calls meets `Conditions`** (`count_conditions_iff`). -/
structure Charges (u : String → Nat) : Prop where
  bytes : u bytesLitName = 0
  cast : ∀ n, n ≤ 32 → u (tyName .uint (8 * n)) = 0
  recover : u "abi.encode" ≤ u "ecrecover"
  slot : 2 * u "uint256" + 2 * u "keccak256" + u "abi.encode" ≤ u "erc7201"

variable {u : String → Nat}

theorem count_le_counts {a : RawExpr} {args : List RawExpr} (h : a ∈ args) :
    count u a ≤ counts u args := by
  induction args with
  | nil => cases h
  | cons b args ih => grind [counts]

/-- Distinct names use each argument at most once, so the sum over them does not grow. -/
theorem ordered_counts : ∀ (ns : List String) (args : List RawExpr) (gs : List String), gs.Nodup →
    counts u (ordered gs ns args) ≤ counts u args
  | [], _, gs, _ | _ :: _, [], gs, _ => by
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.zero_le _)
    induction gs with
    | nil => rfl
    | cons g gs ih => simpa [ordered, counts, count, lookupBy] using ih (by simp_all)
  | n :: ns, a :: args, gs, nd => by
    have split : ∀ gs : List String, counts u (ordered gs (n :: ns) (a :: args)) ≤
        gs.count n * count u a + counts u (ordered gs ns args) := by
      intro gs
      induction gs with
      | nil => exact Nat.zero_le _
      | cons g gs ih =>
        simp only [ordered, List.map_cons, counts, List.zip_cons_cons, lookupBy,
          List.count_cons, beq_iff_eq] at *
        split
        · simp only [Option.getD_some, Nat.add_mul, Nat.one_mul]; omega
        · simp only [Nat.add_zero]; omega
    have once := Nat.mul_le_mul_right (count u a) (List.nodup_iff_count.mp nd n)
    have := split gs
    have := ordered_counts ns args gs nd
    simp only [counts]
    omega

private theorem slot_count (a : RawExpr) : count u (erc7201Synth a) =
    2 * u "uint256" + 2 * u "keccak256" + u "abi.encode" + count u a := by
  simp only [erc7201Synth, count, counts]; omega

/-- **A count of calls meets the conditions** where the requested names are charged. -/
theorem count_conditions (h : Charges u) : Conditions (count u) where
  part e a ha := by
    cases e <;> simp only [RawExpr.parts, List.mem_cons, List.not_mem_nil, or_false] at ha
    case call | named | tuple =>
      have := count_le_counts (u := u) ha
      simp only [count]; omega
    all_goals simp only [count]; grind
  quiet e st hz := by
    cases e <;> simp only [RawExpr.parts, List.forall_mem_cons] at hz <;> simp only [count]
    case tuple args =>
      induction args with
      | nil => rfl
      | cons a args ih => simpa [counts, hz a] using ih rfl fun b hb => hz b (by simp [hb])
    all_goals first | simp only [hz] | cases st
  bytes bs := by
    simp only [RawExpr.bytesLit, count, h.bytes, Nat.zero_add]
    induction bs with
    | nil => rfl
    | cons b bs ih => simpa only [List.map_cons, counts, count, Nat.zero_add] using ih
  cast n a hn ha := by simp only [count, counts, h.cast n hn, ha]
  named f gs ns args nd := Nat.add_le_add_left (ordered_counts ns args gs nd) _
  recover args := Nat.add_le_add_right h.recover _
  slot a := by
    have := h.slot
    rw [slot_count]; simp only [count, counts]; omega

/-- **A count of calls meets `Conditions` exactly when its charges meet `Charges`.** -/
theorem count_conditions_iff : Conditions (count u) ↔ Charges u where
  mpr := count_conditions
  mp c :=
    { bytes := c.bytes []
      cast := fun n hn => c.cast n (.num 0) hn rfl
      recover := c.recover []
      slot := by
        have := c.slot (.num 0)
        rw [slot_count] at this; simpa only [count, counts, Nat.add_zero] using this }

/-! ## The least correction -/

/-- `MemberRequest` relates `ecrecover(…)` to `abi.encode(…)` at any arguments, none included, so
a count that charges it less is raised. Production makes the request at four arguments only. -/
theorem ecrecover_raises (C : Contract) (h : u "ecrecover" < u "abi.encode") (args : List RawExpr) :
    MemberRequest C (.call "ecrecover" args) (.call "abi.encode" args) ∧
      count u (.call "ecrecover" args) < count u (.call "abi.encode" args) :=
  ⟨.ecrecover args, Nat.add_lt_add_right h _⟩

/-- `EarlyRequest` relates `erc7201(a)` to an expression with an `abi.encode` and four more calls. -/
theorem erc7201_raises (a : RawExpr)
    (h : u "erc7201" < 2 * u "uint256" + 2 * u "keccak256" + u "abi.encode") :
    EarlyRequest (.call "erc7201" [a]) (erc7201Synth a) ∧
      count u (.call "erc7201" [a]) < count u (erc7201Synth a) :=
  ⟨.erc7201 a, by rw [slot_count]; simp only [count, counts]; omega⟩

/-- `u` with `ecrecover` and `erc7201` charged for what they request. -/
def reserve (u : String → Nat) (f : String) : Nat :=
  if f = "ecrecover" then max (u f) (u "abi.encode")
  else if f = "erc7201" then
    max (u f) (2 * u "uint256" + 2 * u "keccak256" + u "abi.encode")
  else u f

/-- The corrected charges suffice, where casts and byte literals are free. -/
theorem reserve_charges (bytes : u bytesLitName = 0)
    (cast : ∀ n, n ≤ 32 → u (tyName .uint (8 * n)) = 0) : Charges (reserve u) where
  bytes := bytes
  cast n hn := by
    have : ∀ n, n < 33 → tyName .uint (8 * n) ≠ "ecrecover" ∧ tyName .uint (8 * n) ≠ "erc7201" := by
      decide
    have := this n (Nat.lt_succ_of_le hn)
    simp only [reserve, this, if_false, cast n hn]
  recover := Nat.le_max_right _ _
  slot := Nat.le_max_right _ _

/-- **No smaller correction meets `Charges`**: charges that do, and are at least `u` at every name,
are at least `reserve u`. That `reserve u` itself meets them is `reserve_charges`. -/
theorem reserve_least {v : String → Nat} (h : Charges v) (above : ∀ f, u f ≤ v f) (f : String) :
    reserve u f ≤ v f := by
  have := h.recover
  have := h.slot
  have := above "abi.encode"
  have := above "uint256"
  have := above "keccak256"
  have := above f
  unfold reserve
  repeat' split
  all_goals first | assumption | (subst f; omega)

/-! ## The nesting depth -/

open OutputCodings (callWeights codingCost)

private theorem at_weights : (callWeights u).atom = 0 ∧ (callWeights u).unary = 0 ∧
    (∀ op, (callWeights u).binary op = 0) ∧ (callWeights u).ternary = 0 ∧
    (callWeights u).assignment = 0 ∧ (∀ op, (callWeights u).compound op = 0) ∧
    (callWeights u).named = 0 ∧ (callWeights u).tuple = 0 ∧ ∀ f, (callWeights u).call f = u f :=
  ⟨rfl, rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, rfl, fun _ => rfl⟩

/-- **The nesting depth of calls meets the conditions** at the same charges. -/
theorem depth_conditions (h : Charges u) : Conditions (OutputCodings.count u) where
  part e a ha := by
    cases e <;> simp only [RawExpr.parts, List.mem_cons, List.not_mem_nil, or_false] at ha
    case call | named | tuple =>
      have := ElabV3.argument_le (callWeights u) ha
      simp only [OutputCodings.count, ElabV3.exprPotential, at_weights]; omega
    all_goals simp only [OutputCodings.count, ElabV3.exprPotential, at_weights]; grind
  quiet e st hz := by
    cases e <;> simp only [RawExpr.parts, List.forall_mem_cons] at hz <;>
      simp only [OutputCodings.count, ElabV3.exprPotential, at_weights, Nat.zero_add] at *
    case tuple args => exact Nat.le_zero.mp (ElabV3.potentials_le _ _ _ fun a ha => Nat.le_of_eq (hz a ha))
    all_goals first | simp only [hz, Nat.max_self] | cases st
  bytes bs := by
    have := ElabV3.bytesLit_potential_le (callWeights u) bs
    simp only [at_weights, h.bytes] at this
    exact Nat.le_zero.mp this
  cast n a hn ha := by
    simp only [OutputCodings.count, ElabV3.exprPotential, at_weights, ElabV3.exprPotentials, h.cast n hn] at *; omega
  named f gs ns args _ := by
    have := ElabV3.named_selection_potential (callWeights u) gs ns args
    simp only [OutputCodings.count, ElabV3.exprPotential, at_weights, ordered] at this ⊢; omega
  recover args := Nat.add_le_add_right h.recover _
  slot a := by
    have := h.slot
    simp only [erc7201Synth, OutputCodings.count, ElabV3.exprPotential, at_weights,
      ElabV3.exprPotentials]; omega

/-- **The nesting depth meets `Conditions` exactly when its charges meet `Charges`.** -/
theorem depth_conditions_iff : Conditions (OutputCodings.count u) ↔ Charges u where
  mpr := depth_conditions
  mp c :=
    { bytes := c.bytes []
      cast := fun n hn => c.cast n (.num 0) hn rfl
      recover := c.recover []
      slot := by
        have := c.slot (.num 0)
        simp only [erc7201Synth, OutputCodings.count, ElabV3.exprPotential, at_weights,
          ElabV3.exprPotentials] at this; omega }

private theorem coding_casts (sc : ElabScope) (n : Nat) (hn : n ≤ 32) :
    codingCost sc (tyName .uint (8 * n)) = 0 := by
  have : ∀ n < 33, OutputCodings.coders.contains (tyName .uint (8 * n)) = false := by decide
  simp only [codingCost, this n (Nat.lt_succ_of_le hn), Bool.false_and, Bool.false_eq_true, if_false]

/-- **The landed `codings` meets the conditions exactly where the scope declares `abi.encode`**,
which then costs nothing. Elsewhere the charges need the correction. -/
theorem codings_conditions_iff (sc : ElabScope) :
    Conditions (OutputCodings.codings sc) ↔ sc.funs.any (·.1 == "abi.encode") = true := by
  have free : codingCost sc "ecrecover" = 0 ∧ codingCost sc "erc7201" = 0 ∧
      codingCost sc "uint256" = 0 ∧ codingCost sc "keccak256" = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have encode : codingCost sc "abi.encode" = 0 ↔ sc.funs.any (·.1 == "abi.encode") = true := by
    have : codingCost sc "abi.encode" = if sc.funs.all (·.1 != "abi.encode") then 1 else 0 := rfl
    rw [this]
    split <;> simp_all
    rename_i none; exact fun x h => none _ x h rfl
  rw [OutputCodings.codings, depth_conditions_iff, ← encode]
  exact ⟨fun h => by have := h.recover; omega,
    fun h => ⟨rfl, coding_casts sc, by omega, by omega⟩⟩

/-- **With reserved charges it meets them in every scope.** -/
theorem codings_reserved (sc : ElabScope) :
    Conditions (OutputCodings.count (reserve (codingCost sc))) :=
  depth_conditions (reserve_charges rfl (coding_casts sc))

/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinCodings.member_noRise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms member_noRise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinCodings.early_noRise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms early_noRise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinCodings.count_conditions_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms count_conditions_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinCodings.codings_conditions_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms codings_conditions_iff

end Solidity.ElabKnotLaws.RankClosed.BuiltinCodings
