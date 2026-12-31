import Solidity.Correctness.Elab.KnotStable.RankClosed.BuiltinCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.ScopedEntryRoute
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLexLift

/-!
# Scoped entry bounds at the nested rank

`member_scoped` and `early_scoped` lift the member and early requests and generated statements
to `pair (pair leading payment) q`. The leading component is compared through the local
expression measure and statement peaks. Payment is compared at a leading tie, and `q` must
drop when both earlier components tie. The charge conditions for a common rank remain open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.ScopedEntryAssembly
open Semantics ElabV2 ElabAgree ElabAgree.HoistBuiltinDecreases ElabCaptureProof
open BuiltinCodings (operand_part ordered)
open LoopCodings (peak peaks most_le)
open ScopedEntryRoute (EarlyScoped MemberScoped ScopedGenerated ScopedRequest Undeclared)
open StatementLexLift (pair rel_iff)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}
  {m : ElabScope → RawExpr → Nat} {leading payment q : Call → ElabScope → Nat}

/-- The structural fields of `BuiltinCodings.Conditions` hold throughout the reader. The two
built-in rewrites use the same comparisons only where dispatch can select them. -/
structure Conditions (m : ElabScope → RawExpr → Nat) : Prop where
  part : ∀ sc e a, a ∈ e.parts → m sc a ≤ m sc e
  quiet : ∀ sc e, ElabHoist.structural e = true →
    (∀ a ∈ e.parts, m sc a = 0) → m sc e = 0
  bytes : ∀ sc bs, m sc (.bytesLit bs) = 0
  cast : ∀ sc n a, n ≤ 32 → m sc a = 0 → m sc (.call (tyName .uint (8 * n)) [a]) = 0
  named : ∀ sc f gs ns args, gs.Nodup →
    m sc (.call f (ordered gs ns args)) ≤ m sc (.named f ns args)
  recover : ∀ sc args, sc.funs.all (·.1 != "ecrecover") = true →
    m sc (.call "abi.encode" args) ≤ m sc (.call "ecrecover" args)
  slot : ∀ sc a, sc.funs.all (·.1 != "erc7201") = true →
    m sc (erc7201Synth a) ≤ m sc (.call "erc7201" [a])

/-- An unscoped measure satisfying the landed conditions also satisfies the scoped ones. -/
theorem Conditions.of_builtin (h : ∀ sc, BuiltinCodings.Conditions (m sc)) : Conditions m :=
  ⟨fun sc => (h sc).part, fun sc => (h sc).quiet, fun sc => (h sc).bytes,
    fun sc => (h sc).cast, fun sc => (h sc).named, fun sc args _ => (h sc).recover args,
    fun sc a _ => (h sc).slot a⟩

private theorem name_zero (h : Conditions m) (x : String) : m sc (.name x) = 0 :=
  h.quiet _ _ rfl nofun

private theorem num_zero (h : Conditions m) (n : Nat) : m sc (.num n) = 0 :=
  h.quiet _ _ rfl nofun

private theorem atom_zero (h : Conditions m) {e : RawExpr} (he : CaptureAtom e) : m sc e = 0 := by
  rcases captureAtom_cases e he with ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨x, rfl⟩ | ⟨bs, rfl⟩
  · exact num_zero h n
  · exact h.quiet _ _ rfl (by simp [RawExpr.parts, num_zero h])
  · exact h.quiet _ _ rfl nofun
  · exact name_zero h x
  · exact h.bytes _ bs

private theorem field_zero (h : Conditions m) {a : RawExpr} (f : String) (ha : m sc a = 0) :
    m sc (.field a f) = 0 := h.quiet _ _ rfl (by simpa [RawExpr.parts] using ha)
private theorem unop_zero (h : Conditions m) {a : RawExpr} (op : UnOp) (ha : m sc a = 0) :
    m sc (.unop op a) = 0 := h.quiet _ _ rfl (by simpa [RawExpr.parts] using ha)
private theorem newArr_zero (h : Conditions m) {a : RawExpr} (T : RawTy) (ha : m sc a = 0) :
    m sc (.newArr T a) = 0 := h.quiet _ _ rfl (by simpa [RawExpr.parts] using ha)
private theorem index_zero (h : Conditions m) {a b : RawExpr} (ha : m sc a = 0) (hb : m sc b = 0) :
    m sc (.index a b) = 0 := h.quiet _ _ rfl (by simp [RawExpr.parts, ha, hb])
private theorem binop_zero (h : Conditions m) {a b : RawExpr} (op : BinOp)
    (ha : m sc a = 0) (hb : m sc b = 0) :
    m sc (.binop op a b) = 0 := h.quiet _ _ rfl (by simp [RawExpr.parts, ha, hb])
private theorem ternary_zero (h : Conditions m) {a b c : RawExpr}
    (ha : m sc a = 0) (hb : m sc b = 0) (hc : m sc c = 0) :
    m sc (.ternary a b c) = 0 := h.quiet _ _ rfl (by simp [RawExpr.parts, ha, hb, hc])

-- Expand the concrete generated blocks, then use membership to bound their expression lists.
local macro "generated_peak " c:term : tactic => `(tactic|
  simp only [peak, peaks, RawStmt.exprs, RawLoopSpec.exprs, Option.toList,
    List.flatMap_nil, List.append_nil, List.nil_append, Nat.max_le, Nat.zero_le]
  <;> simp only [most_le, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    name_zero $c, num_zero $c, field_zero $c, unop_zero $c, newArr_zero $c, index_zero $c,
    binop_zero $c, ternary_zero $c, ($c).bytes, Nat.zero_le, and_true, true_and, *])

private theorem member_request (h : Conditions m) {e a : RawExpr} :
    ScopedRequest C sc e a → m sc a ≤ m sc e
  | .operand ha => h.part _ _ _ (operand_part ha)
  | .named f ns args => h.named _ f _ ns args (TailCodings.members_nodup C f)
  | .ecrecover args free => h.recover _ args free

private theorem early_request (h : Conditions m) {e a : RawExpr}
    (free : Undeclared (fun _ => true) sc e) (hr : EarlyRequest e a) : m sc a ≤ m sc e := by
  cases hr with
  | erc7201 a => exact h.slot _ a (free rfl)
  | prefixWord _ w _ hn => rw [h.cast _ _ _ hn (name_zero h w)]; exact Nat.zero_le _

private theorem member_peak (c : Conditions m) (out : ∀ e e', R e e' → m sc e' ≤ m sc e)
    {e : RawExpr} {s : RawStmt} (free : Undeclared isHashName sc e) (h : Generated R e s) :
    peak (m sc) s ≤ m sc e := by
  have sub {e a : RawExpr} (h : a ∈ e.parts) := c.part sc e a h
  cases h with
  | power hx hy body hs =>
    have hx := atom_zero (sc := sc) c hx
    have hy := atom_zero (sc := sc) c hy
    cases body
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> generated_peak c
  | shortLeft b x short h =>
    generated_peak c
    exact Nat.le_trans (out _ _ h) (sub (by simp [RawExpr.parts]))
  | shortRight a b x short =>
    split <;> generated_peak c <;> exact sub (by simp [RawExpr.parts])
  | @conditional q q' a b ss s h body hs =>
    have hq := Nat.le_trans (out _ _ h) (sub (e := .ternary q a b) (by simp [RawExpr.parts]))
    have ha : m sc a ≤ m sc (.ternary q a b) := sub (by simp [RawExpr.parts])
    have hb : m sc b ≤ m sc (.ternary q a b) := sub (by simp [RawExpr.parts])
    cases body <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    all_goals first | (rcases hs with rfl | rfl <;> generated_peak c) | (subst hs; generated_peak c)
  | @assign r r' v l h held =>
    have hl : m sc l ≤ m sc (.assign l r) := sub (by simp [RawExpr.parts])
    have hr : m sc r ≤ m sc (.assign l r) := sub (by simp [RawExpr.parts])
    have hv : m sc v ≤ m sc (.assign l r) := by
      rcases held with rfl | atom
      · exact Nat.le_trans (out _ _ h) hr
      · rw [atom_zero c atom]; exact Nat.zero_le _
    generated_peak c
  | opAssign op l r =>
    generated_peak c
    exact ⟨sub (by simp [RawExpr.parts]), sub (by simp [RawExpr.parts])⟩
  | @array T args x s hs =>
    simp only [inlineArrayBody, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨a, i⟩, hm, rfl⟩
    all_goals generated_peak c
    exact sub (List.fst_mem_of_mem_zipIdx hm : a ∈ args)
  | bytes literal hs =>
    simp only [bytesLiteralBody, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨a, i⟩, hm, rfl⟩ <;> generated_peak c
  | hashBytes _ _ h => generated_peak c; exact Nat.le_trans (out _ _ h) (sub (by simp [RawExpr.parts]))
  | recoverBytes _ h => generated_peak c; exact Nat.le_trans (out _ _ h) (c.recover _ _ (free (by decide)))
  | hashWord => generated_peak c

/-- **`EarlyGenerated R`**: no statement of a byte prefix is above the call. -/
private theorem early_peak (c : Conditions m) (out : ∀ e e', R e e' → m sc e' ≤ m sc e)
    {e : RawExpr} {s : RawStmt} (h : EarlyGenerated R e s) : peak (m sc) s ≤ m sc e := by
  cases h with
  | @prefixBytes f a a' x hf h =>
    have arg : m sc a ≤ m sc (.call f [a]) := c.part _ _ _ (by simp [RawExpr.parts])
    have unwrapped : m sc (HoistBytesPrefix.operand a) ≤ m sc a := by
      unfold HoistBytesPrefix.operand
      split <;> first | exact Nat.le_refl _ | exact c.part _ _ _ (by simp [RawExpr.parts])
    generated_peak c
    exact Nat.le_trans (out _ _ h) (Nat.le_trans unwrapped arg)
  | @prefixStep f w b a n s hf hn hs =>
    simp only [HoistBytesPrefix.stmts, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨i, _, rfl⟩
    · generated_peak c
    · have byte : m sc (.call "uint8" [.index (.name b) (.num i)]) = 0 :=
        c.cast _ 1 _ (by decide) (index_zero c (name_zero c b) (num_zero c i))
      unfold HoistBytesPrefix.step
      generated_peak c

/-- The comparison paid at a tie in the leading component. Payment cannot rise, and a
payment tie requires a strict drop in the last component. -/
def PaymentAt (leading payment q : Call → ElabScope → Nat) (sc : ElabScope)
    (parent child : Call) : Prop :=
  leading child sc = leading parent sc →
    payment child sc ≤ payment parent sc ∧
      (payment child sc = payment parent sc → q child sc < q parent sc)

/-- Payment at the actual member sites. Operands and positional calls from named
arguments are compared in every scope. -/
structure MemberPayment (C : Contract) (R : RawExpr → RawExpr → Prop)
    (leading payment q : Call → ElabScope → Nat) : Prop where
  operand : ∀ sc e a, a ∈ operands e → PaymentAt leading payment q sc (.hoist e) (.hoist a)
  named : ∀ sc f ns args, PaymentAt leading payment q sc
    (.hoist (.named f ns args)) (.hoist (namedCall C f ns args))
  recover : ∀ sc args, sc.funs.all (·.1 != "ecrecover") = true →
    PaymentAt leading payment q sc (.hoist (.call "ecrecover" args)) (.hoist (.call "abi.encode" args))
  statement : ∀ sc e s, ScopedGenerated R sc e s →
    PaymentAt leading payment q sc (.hoist e) (.stmt s)

/-- Payment at the early requests and generated statements, with the scope and
statement guards of `EarlyScoped`. -/
structure EarlyPayment (R : RawExpr → RawExpr → Prop)
    (leading payment q : Call → ElabScope → Nat) : Prop where
  slot : ∀ sc a, sc.funs.all (·.1 != "erc7201") = true →
    PaymentAt leading payment q sc (.hoist (.call "erc7201" [a])) (.hoist (erc7201Synth a))
  prefixWord : ∀ sc f a n w, sc.funs.all (·.1 != f) = true →
    f.startsWith "#bytesPrefix" = true → n ≤ 32 →
    PaymentAt leading payment q sc (.hoist (.call f [a]))
      (.hoist (.call (tyName .uint (8 * n)) [.name w]))
  statement : ∀ sc e s, Undeclared (fun _ => true) sc e → EarlyGenerated R e s →
    PaymentAt leading payment q sc (.hoist e) (.stmt s)

private theorem entry_drop {parent child : Call}
    (low : leading child sc ≤ leading parent sc)
    (paid : PaymentAt leading payment q sc parent child) :
    WellFoundedRelation.rel (pair (pair leading payment) q child sc)
      (pair (pair leading payment) q parent sc) := by
  rcases Nat.lt_or_eq_of_le low with drop | tie
  · exact rel_iff.mpr (.first (rel_iff.mpr (.first drop)))
  obtain ⟨le, tail⟩ := paid tie
  rcases Nat.lt_or_eq_of_le le with drop | same
  · exact rel_iff.mpr (.first (rel_iff.mpr (.inr ⟨tie, drop⟩)))
  · exact rel_iff.mpr (.inr ⟨Prod.ext tie same, tail same⟩)

/-- The scoped member bounds at the nested rank. The leading value of a generated
statement is bounded by the peak at the reader in which that statement is requested. -/
theorem member_scoped (h : Conditions m) (out : ∀ sc e a, R e a → m sc a ≤ m sc e)
    (hoist : ∀ sc e, leading (.hoist e) sc = m sc e)
    (stmt : ∀ sc e s, ScopedGenerated R sc e s → leading (.stmt s) sc ≤ peak (m sc) s)
    (paid : MemberPayment C R leading payment q) :
    MemberScoped C R (pair (pair leading payment) q) where
  request sc e a hr := by
    refine entry_drop (by rw [hoist, hoist]; exact member_request h hr) ?_
    cases hr with
    | operand ha => exact paid.operand _ _ _ ha
    | named f ns args => exact paid.named _ f ns args
    | ecrecover args free => exact paid.recover _ args free
  statement sc e s hs :=
    entry_drop (by rw [hoist]; exact Nat.le_trans (stmt _ _ _ hs) (member_peak h (out sc) hs.1 hs.2))
      (paid.statement _ _ _ hs)

/-- The scoped early bounds at the nested rank, for the slot expression and the
byte-prefix requests and generated statements. -/
theorem early_scoped (h : Conditions m) (out : ∀ sc e a, R e a → m sc a ≤ m sc e)
    (hoist : ∀ sc e, leading (.hoist e) sc = m sc e)
    (stmt : ∀ sc e s, Undeclared (fun _ => true) sc e → EarlyGenerated R e s →
      leading (.stmt s) sc ≤ peak (m sc) s)
    (paid : EarlyPayment R leading payment q) :
    EarlyScoped R (pair (pair leading payment) q) where
  request sc e a := by
    rintro ⟨free, hr⟩
    refine entry_drop (by rw [hoist, hoist]; exact early_request h free hr) ?_
    cases hr with
    | erc7201 a => exact paid.slot _ a (free rfl)
    | prefixWord a w hf hn => exact paid.prefixWord _ _ a _ w (free rfl) hf hn
  statement sc e s := fun ⟨free, hs⟩ =>
    entry_drop (by rw [hoist]; exact Nat.le_trans (stmt _ _ _ free hs) (early_peak h (out sc) hs))
      (paid.statement _ _ _ free hs)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedEntryAssembly.member_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms member_scoped
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedEntryAssembly.early_scoped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms early_scoped

end Solidity.ElabKnotLaws.RankClosed.ScopedEntryAssembly
