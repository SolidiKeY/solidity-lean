import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryScoped
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementValue

/-!
# Added statement charges on scoped hoists

The member and early generated statements have no dispatch, error or push-power roots, including
inside their blocks. The power panic is a raw revert, and the generated operator assignment is an
statement form `.opAssign`. This carries the existing scoped statement comparisons to
the entry value and to the loop payment given its transfer equality.
-/
namespace Solidity.ElabKnotLaws.RankClosed.ScopedGeneratedValue
open ElabV2 ElabV3 ElabAgree ElabAgree.HoistConditional ElabAgree.HoistBuiltinDecreases
open DispatchReserve (Scheme value)
open EntryStatementValue (Base entryValue errorRoots)
open ScopedEntryRoute (ScopedGenerated Undeclared)

variable {R : RawExpr → RawExpr → Prop} {sc : ElabScope} {e : RawExpr} {s : RawStmt}
  {S : ElabScope → Scheme} {r p : RawStmt → List RawExpr} {loops : Call → ElabScope → Nat}

/-- A root function for the added power charge can only read push operator assignments of `**`. -/
def PowerBase (p : RawStmt → List RawExpr) : Prop :=
  ∀ t, (t matches .pushOpAssign .pow ..) = false → p t = []

private theorem generated_none {q : RawStmt → List RawExpr}
    (none : ∀ t, (t matches .call .. | .tryCall .. | .send .. | .revertErr .. | .requireErr ..
      | .pushOpAssign .pow ..) = false → q t = [])
    (h : Generated R e s ∨ EarlyGenerated R e s) : s.flatMapDeep q = [] := by
  rcases h with h | h <;> cases h
  case' inl.power body hs =>
    cases body
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
  case' inl.conditional body hs =>
    cases body <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    all_goals first | (rcases hs with rfl | rfl) | subst hs
  case' inl.array hs | inl.bytes hs =>
    simp only [inlineArrayBody, bytesLiteralBody, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨_, _⟩, _, rfl⟩
  case' inr.prefixStep hs =>
    simp only [HoistBytesPrefix.stmts, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨_, _, rfl⟩
  all_goals simp (disch := rfl) only [HoistBytesPrefix.step, RawStmt.flatMapDeep_eq,
    RawStmt.blocks, List.flatMap_cons, List.flatMap_nil, none, List.append_nil]

/-- At every depth, generated statements contribute neither base nor error roots. -/
theorem entry_none (base : Base r) (h : Generated R e s ∨ EarlyGenerated R e s) :
    s.flatMapDeep r = [] ∧ s.flatMapDeep errorRoots = [] := by
  constructor
  · exact generated_none (fun t ht => base t (by cases t <;> first | rfl | cases ht)) h
  · exact generated_none (fun t ht => by cases t <;> first | rfl | cases ht) h

/-- At every depth, generated statements contribute no push-power root. -/
theorem power_none (base : PowerBase p) (h : Generated R e s ∨ EarlyGenerated R e s) :
    s.flatMapDeep p = [] :=
  generated_none (fun t ht => base t (by
    cases t <;> try rfl
    rename_i op _ _
    cases op <;> first | rfl | cases ht)) h

private theorem entry_le (base : Base r) (M : EntryScoped.Meets (S sc) sc)
    (keep : ∀ e a, R e a → exprPotential (S sc).w a ≤ exprPotential (S sc).w e)
    (h : ScopedGenerated R sc e s ∨ EarlyGenerated R e s) :
    entryValue r S (.stmt s) sc ≤ entryValue r S (.hoist e) sc := by
  have ⟨dispatch, errors⟩ := entry_none base (h.imp_left And.right)
  rw [EntryStatementValue.entryValue_eq (r := r) (S := S) (i := .stmt s) (sc := sc)
    (by intro t eq; cases eq; exact errors)]
  have plain := EntryScoped.statement_le M keep h
  have landed := (entry_none EntryStatementValue.base_roots.2.1 (h.imp_left And.right)).1
  simpa only [EntryStatementValue.valueAt, value, Scheme.weight, dispatch, landed] using plain

private theorem payment_le (base : PowerBase p)
    (loops_transfer : ∀ i sc, (∀ t, i = .stmt t → t.flatMapDeep p = []) →
      loops i sc = value S i sc)
    (M : EntryScoped.Meets (S sc) sc)
    (keep : ∀ e a, R e a → exprPotential (S sc).w a ≤ exprPotential (S sc).w e)
    (h : ScopedGenerated R sc e s ∨ EarlyGenerated R e s) :
    loops (.stmt s) sc ≤ loops (.hoist e) sc := by
  rw [loops_transfer (.stmt s) sc (by intro t eq; cases eq; exact power_none base (h.imp_left And.right)),
    loops_transfer (.hoist e) sc nofun]
  exact EntryScoped.statement_le M keep h

/-- The entry-value comparison for the statement field of `MemberScoped`. -/
theorem member_entry_le (base : Base r) (M : EntryScoped.Meets (S sc) sc)
    (keep : ∀ e a, R e a → exprPotential (S sc).w a ≤ exprPotential (S sc).w e)
    (h : ScopedGenerated R sc e s) :
    entryValue r S (.stmt s) sc ≤ entryValue r S (.hoist e) sc :=
  entry_le base M keep (.inl h)

/-- The entry-value comparison for the statement field of `EarlyScoped`. -/
theorem early_entry_le (base : Base r) (M : EntryScoped.Meets (S sc) sc)
    (keep : ∀ e a, R e a → exprPotential (S sc).w a ≤ exprPotential (S sc).w e)
    (h : Undeclared (fun _ => true) sc e ∧ EarlyGenerated R e s) :
    entryValue r S (.stmt s) sc ≤ entryValue r S (.hoist e) sc :=
  entry_le base M keep (.inr h.2)

/-- The payment comparison for the statement field of `MemberScoped`.
The equality premise is the second projection of `EntryWritesCharge.loops_transfer`
at the power roots and the landed payment with free calls. -/
theorem member_payment_le (base : PowerBase p)
    (loops_transfer : ∀ i sc, (∀ t, i = .stmt t → t.flatMapDeep p = []) →
      loops i sc = value S i sc)
    (M : EntryScoped.Meets (S sc) sc)
    (keep : ∀ e a, R e a → exprPotential (S sc).w a ≤ exprPotential (S sc).w e)
    (h : ScopedGenerated R sc e s) :
    loops (.stmt s) sc ≤ loops (.hoist e) sc :=
  payment_le base loops_transfer M keep (.inl h)

/-- The payment comparison for the statement field of `EarlyScoped`. -/
theorem early_payment_le (base : PowerBase p)
    (loops_transfer : ∀ i sc, (∀ t, i = .stmt t → t.flatMapDeep p = []) →
      loops i sc = value S i sc)
    (M : EntryScoped.Meets (S sc) sc)
    (keep : ∀ e a, R e a → exprPotential (S sc).w a ≤ exprPotential (S sc).w e)
    (h : Undeclared (fun _ => true) sc e ∧ EarlyGenerated R e s) :
    loops (.stmt s) sc ≤ loops (.hoist e) sc :=
  payment_le base loops_transfer M keep (.inr h.2)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedGeneratedValue.entry_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_none
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedGeneratedValue.power_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms power_none
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedGeneratedValue.member_entry_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms member_entry_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedGeneratedValue.early_entry_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms early_entry_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedGeneratedValue.member_payment_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms member_payment_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedGeneratedValue.early_payment_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms early_payment_le

end Solidity.ElabKnotLaws.RankClosed.ScopedGeneratedValue
