import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryLastComponent
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTailDispatch

/-! # Depth at the original call-tail requests

The prepared dispatch chain retains the actual tag and candidates of its reader.
A struct write counts the field on the left of the emitted assignment as well
as its right-hand side. The comparisons below expose the earlier-component
drop needed when the depth rises at either request.

`FinalTail` can pass the actual `Reached` witness from
`EntryTailDispatch.memory_below` to `close_dispatch`, and the actual
evaluation order and write membership from `struct_belowV2` to
`close_struct_write`. These comparisons use expression depth.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryLastTail
open Semantics ElabV2 ElabAgree.HoistCallTailDecreases
open EntryLastComponent
open CallArm (panicRevert)
open ElabV3.StructLiterals (writes)
open TailLexLift (TailRequest)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}
  {f : String} {args : List RawExpr} {i : Call}

private theorem zero_le (p : Nat × Nat) : Le (0, 0) p := by
  unfold Le
  omega

private theorem eq_of_enc {p q : Nat × Nat} (h : ∀ B, enc B p = enc B q) : p = q := by
  have pq := le_iff.mpr fun B => Nat.le_of_eq (h B)
  have qp := le_iff.mpr fun B => Nat.le_of_eq (h B).symm
  apply Prod.ext <;> unfold Le at pq qp <;> omega

private theorem sup_le {p q r : Nat × Nat} : Le (sup p q) r ↔ Le p r ∧ Le q r := by
  simp only [le_iff, enc_sup, Nat.max_le]
  exact ⟨fun h => ⟨fun B => (h B).1, fun B => (h B).2⟩, fun h B => ⟨h.1 B, h.2 B⟩⟩

private theorem captured_depths (ys : List String) : depths (ys.map RawExpr.name) = (0, 0) := by
  induction ys <;> simp_all only [List.map_nil, List.map_cons, depths, depth, zero_sup]

private theorem literal_depth (ns : List Nat) : depth (.bytesLit ns) = (0, 0) := by
  have h : depths (ns.map RawExpr.num) = (0, 0) := by
    induction ns <;> simp_all only [List.map_nil, List.map_cons, depths, depth, zero_sup]
  rw [RawExpr.bytesLit, depth, h]
  have free : counted bytesLitName = false := by
    have chars : String.mk ['#', 'b', 'y', 't', 'e', 's'] = bytesLitName := by decide
    rw [← chars, counted, bytesTy?,
      Correctness.Lowering.Total.FunctionTypeParserLaws.startsWith_lit,
      Correctness.Lowering.Total.FunctionTypeParserLaws.startsWith_lit]
    decide
  simp [toll, free]

private theorem candidate_depth (g : String) (ys : List String) :
    depth (.call g (ys.map .name)) = if counted g then (1, 0) else (0, 0) := by
  rw [depth, captured_depths, toll]
  by_cases h : counted g = true <;> simp [h, EntryLastComponent.up]

/-- Every test counts its tag, and every candidate contributes the depth of its
call on the emitted capture names. Failure contributes no expression depth. -/
def chainDepth (tag : RawExpr) (cands : List (String × Nat)) : Nat × Nat :=
  sup (if cands.isEmpty then (0, 0) else depth tag)
    (if cands.any (fun c => counted c.1) then (1, 0) else (0, 0))

private theorem chain_step (p : Nat × Nat) (head tail : Bool) :
    sup p (sup (if head then (1, 0) else (0, 0)) (sup p (if tail then (1, 0) else (0, 0)))) =
      sup p (if head || tail then (1, 0) else (0, 0)) := by
  cases head <;> cases tail <;> apply eq_of_enc <;> intro B <;>
    simp only [Bool.false_or, Bool.true_or, Bool.false_eq_true,
      ↓reduceIte, enc_sup, enc_zero] <;> omega

private theorem chain_deep (tag : RawExpr) (dst : String) (ys : List String)
    (cands : List (String × Nat)) {fail : RawStmt} (failure : fail = .revert ∨ fail = panicRevert) :
    deep (CallArm.memoryChain tag dst (ys.map .name) fail cands) = chainDepth tag cands := by
  induction cands with
  | nil =>
    rcases failure with rfl | rfl <;>
      simp [CallArm.memoryChain, chainDepth, deep, panicRevert, RawStmt.flatMapDeep_eq,
        RawStmt.blocks, asks, RawStmt.exprs, depths, literal_depth, zero_sup]
  | cons c cs ih =>
    have traversal : (CallArm.memoryChain tag dst (ys.map .name) fail (c :: cs)).flatMapDeep asks =
        .binop .eqB tag (.num c.2) :: .name dst :: .call c.1 (ys.map .name) ::
          (CallArm.memoryChain tag dst (ys.map .name) fail cs).flatMapDeep asks := by
      rw [CallArm.memoryChain, List.foldr_cons, ← CallArm.memoryChain, RawStmt.flatMapDeep_eq]
      have one : (RawStmt.assign (.name dst) (.call c.1 (ys.map .name))).flatMapDeep asks =
          [.name dst, .call c.1 (ys.map .name)] := by
        rw [RawStmt.flatMapDeep_eq]
        rfl
      simp only [RawStmt.blocks, one, asks, RawStmt.exprs, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, List.nil_append]
    unfold deep at ih ⊢
    rw [traversal]
    have test : depth (.binop .eqB tag (.num c.2)) = depth tag := by
      simp only [depth, step_eq, id, sup_zero]
    simp only [depths, test, depth.eq_2, zero_sup, candidate_depth, ih]
    cases cs with
    | nil =>
      simp only [chainDepth, List.isEmpty_cons, List.isEmpty_nil, List.any_cons, List.any_nil,
        Bool.or_false, Bool.false_eq_true, sup_zero, ↓reduceIte]
    | cons d ds =>
      simp only [chainDepth, List.isEmpty_cons, Bool.false_eq_true, if_false, List.any_cons]
      exact chain_step (depth tag) (counted c.1) (counted d.1 || ds.any (fun k => counted k.1))

private theorem chain_joined (tag : RawExpr) (dst : String) (ys : List String)
    (cands : List (String × Nat)) {fail : RawStmt} (failure : fail = .revert ∨ fail = panicRevert) :
    joined (CallArm.memoryChain tag dst (ys.map .name) fail cands) = 0 := by
  let loops : RawStmt → List RawExpr := fun
    | .loop a .. | .whileLoop a .. | .doWhile a .. | .forLoop a .. => [.tuple a.inv]
    | _ => []
  have empty : (CallArm.memoryChain tag dst (ys.map .name) fail cands).flatMapDeep loops = [] := by
    induction cands with
    | nil =>
      rcases failure with rfl | rfl <;>
        simp [CallArm.memoryChain, panicRevert, RawStmt.flatMapDeep_eq, RawStmt.blocks, loops]
    | cons c cs ih =>
      rw [CallArm.memoryChain, List.foldr_cons, ← CallArm.memoryChain, RawStmt.flatMapDeep_eq]
      have one : (RawStmt.assign (.name dst) (.call c.1 (ys.map .name))).flatMapDeep loops = [] := by
        rw [RawStmt.flatMapDeep_eq]
        rfl
      simp [RawStmt.blocks, one, loops, ih]
  change LoopCodings.most _ ((CallArm.memoryChain tag dst (ys.map .name) fail cands).flatMapDeep loops) = 0
  rw [empty]
  rfl

theorem dispatchTree_level (tag : RawExpr) (dst : String) (ys : List String)
    (cands : List (String × Nat)) :
    level (.stmt (CallArm.memoryChain tag dst (ys.map .name)
      (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) cands)) =
      raise 1 (chainDepth tag cands) := by
  have failure : (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) = .revert ∨
      (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) = panicRevert := by
    split <;> simp
  rw [level, chain_deep tag dst ys cands failure, chain_joined tag dst ys cands failure]
  cases cands with
  | nil => rcases failure with h | h <;> rw [CallArm.memoryChain, List.foldr_nil, h] <;> rfl
  | cons c cs => rfl

open EntryTailDispatch (Reached candidates) in
/-- The comparison at the chain actually obtained by the preparation, with
no global restriction on candidate names and with either way of calling a value. -/
theorem dispatch_reached_depth {h : RawExpr} {ty : String} {rest : List RawExpr}
    (value : ValueCall C sc f args h rest) (reached : Reached C sc h ty rest i) :
    TailRequest C R sc f args i ∧
      ∃ tag, (tag = h ∨ ∃ x, tag = .name x) ∧
        level i = raise 1 (chainDepth tag (candidates C sc ty)) := by
  refine ⟨reached.request value, ?_⟩
  obtain ⟨tag, dst, ys, _, _, ht, rfl⟩ := reached
  exact ⟨tag, ht, dispatchTree_level tag dst ys _⟩

/-- At a call by name the actual tag is itself a name. The second coordinate
still counts the statement, including when a counted candidate gives the
chain first coordinate one. -/
theorem named_dispatch_level {ty : String} {rest : List RawExpr}
    (reached : EntryTailDispatch.Reached C sc (.name f) ty rest i) :
    level i = (if (EntryTailDispatch.candidates C sc ty).any (fun c => counted c.1)
      then (1, 1) else (0, 1)) := by
  obtain ⟨tag, dst, ys, _, _, ht, rfl⟩ := reached
  change level (.stmt (CallArm.memoryChain _ _ _ _ _)) = _
  rw [dispatchTree_level]
  obtain ⟨x, rfl⟩ : ∃ x, tag = .name x := ht.elim (fun h => ⟨f, h⟩) id
  simp only [chainDepth, depth, ite_self, zero_sup]
  split <;> rfl

private theorem literal_not_encoder (literal : Literal C sc f args) : encoder f = false := by
  have earlier := literal.enters.later
  rw [literal.undeclared, Bool.true_and] at earlier
  apply Bool.eq_false_iff.mpr
  intro encoded
  simp only [encoder, encodeBuiltin, Bool.or_eq_true, List.contains_iff_mem, List.mem_cons,
    List.not_mem_nil, or_false, beq_iff_eq] at encoded
  rcases encoded with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ElabAgree.Conversion.earlierBuiltin] at earlier

open EntryTailDispatch (Reached candidates) in
/-- The reserved spelling pays for the tag. A counted candidate ties its
first coordinate only when the original arguments have first coordinate zero. -/
theorem reserved_dispatch_depth_iff {h : RawExpr} {ty : String} {rest : List RawExpr}
    (reached : Reached C sc h ty rest i) :
    Le (level i) (depth (.call callValueName (h :: rest))) ↔
      0 < (depths (h :: rest)).1 ∨ (candidates C sc ty).any (fun c => counted c.1) = false := by
  obtain ⟨tag, dst, ys, _, _, ht, rfl⟩ := reached
  change Le (level (.stmt (CallArm.memoryChain _ _ _ _ _))) _ ↔ _
  rw [dispatchTree_level]
  have tag_le : (depth tag).1 ≤ (depths (h :: rest)).1 := by
    rcases ht with rfl | ⟨_, rfl⟩
    · exact (le_iff.mpr fun _ => depth_mem (List.Mem.head _)).fst
    · exact Nat.zero_le _
  have listed : (if (candidates C sc ty).isEmpty then (0, 0) else depth tag).1 ≤
      (depths (h :: rest)).1 := by
    split <;> first | exact Nat.zero_le _ | exact tag_le
  have named : counted callValueName = true := by simp [counted]
  rw [depth, toll, if_pos named]
  simp only [Le, raise, chainDepth, sup_fst, EntryLastComponent.up]
  cases (candidates C sc ty).any (fun c => counted c.1) <;> simp only [Bool.false_eq_true, if_false, if_true,
    Bool.true_eq_false, or_false, or_true, iff_true] <;> omega

/-- The left of a struct write is counted precisely for these two spellings. -/
def fieldDepth (m : String) : Nat × Nat :=
  if m = "selector" ∨ m = "address" then (1, 0) else (0, 0)

theorem assignment_level (x m : String) (a : RawExpr) :
    level (.stmt (.assign (.field (.name x) m) a)) = sup (fieldDepth m) (depth a) := by
  simp only [level, word, quiet, Bool.false_eq_true, if_false, if_true, deep, RawStmt.flatMapDeep_eq,
    RawStmt.blocks, asks, RawStmt.exprs, List.flatMap_nil, List.append_nil, depths, sup_zero, depth]
  rfl

/-- At the final struct-literal round, allocation is at depth zero. For a
write, the exact test uses the member and value of the production zip. -/
theorem struct_write_depth {values : List RawExpr} {x : String} {s : RawStmt}
    (literal : Literal C sc f args)
    (order : C.evalOrder.binaryLeftToRight = false ∧ values = args ∨
      C.evalOrder.binaryLeftToRight = true ∧ ∃ ys : List String, values = ys.map .name)
    (emitted : s ∈ writes C f values x) :
    TailRequest C R sc f args (.stmt s) ∧
      (Le (level (.stmt s)) (depth (.call f args)) ∨
        ∃ m a, (m, a) ∈ (C.structFields f).zip values ∧ s = .assign (.field (.name x) m.1) a ∧
          (m.1 = "selector" ∨ m.1 = "address") ∧
          ¬ (Le (fieldDepth m.1) (depth (.call f args)) ∧ Le (depth a) (depth (.call f args)))) := by
  refine ⟨.structWrite literal order emitted, ?_⟩
  simp only [writes, List.mem_cons, List.mem_map] at emitted
  rcases emitted with rfl | ⟨⟨m, a⟩, hm, rfl⟩
  · have empty : level (.stmt (.declMemory (.named f) x none)) = (0, 0) := by
      simp [level, word, quiet, deep, RawStmt.flatMapDeep_eq, RawStmt.blocks, asks, RawStmt.exprs, depths]
    rw [empty]
    exact .inl (zero_le _)
  rw [assignment_level, sup_le]
  by_cases low : Le (fieldDepth m.1) (depth (.call f args)) ∧ Le (depth a) (depth (.call f args))
  · exact .inl low
  refine .inr ⟨m, a, hm, rfl, ?_, low⟩
  by_cases countedField : m.1 = "selector" ∨ m.1 = "address"
  · exact countedField
  exfalso
  apply low
  refine ⟨?_, ?_⟩
  · rw [fieldDepth, if_neg countedField]
    exact zero_le _
  · rcases order with ⟨_, rfl⟩ | ⟨_, ys, rfl⟩
    · exact part_level (List.of_mem_zip hm).2 (by intro g bs eq; cases eq; exact literal_not_encoder literal)
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.of_mem_zip hm).2
      exact zero_le _

section Closing
attribute [local irreducible] depth depths
variable {α : Type} [WellFoundedRelation α] {d : Call → ElabScope → α} {q : Call → ElabScope → Nat}

/-- A depth rise requires a strict earlier-component drop, independent of the
last component. The earlier drop also suffices at the original reader. -/
theorem closing_iff_of_rise (rise : ¬ Le (level i) (depth (.call f args))) :
    Lowers (closing d q) sc f args i ↔ Lowers d sc f args i := by
  constructor
  · intro h
    rcases StatementLexLift.rel_iff.1 h with h | ⟨h, _⟩
    · rcases Prod.lex_def.1 h with h | ⟨_, h⟩
      · exact h
      · exact (rise ((Prod.lex_def.1 h).imp_right fun h => ⟨h.1, Nat.le_of_lt h.2⟩)).elim
    · have eq := congrArg (fun p : α × (Nat × Nat) => p.2) h
      have le : Le (level i) (level (.hoist (.call f args))) :=
        .inr ⟨congrArg Prod.fst eq, Nat.le_of_eq (congrArg Prod.snd eq)⟩
      exact (rise le).elim
  · intro charge_drop
    exact StatementLexLift.rel_iff.2 (.inl (Prod.lex_def.2 (.inl charge_drop)))

private theorem close_le
    (stay : StatementLexLift.Stays d i sc (d (.hoist (.call f args)) sc))
    (le : Le (level i) (depth (.call f args)))
    (last : d i sc = d (.hoist (.call f args)) sc → level i = depth (.call f args) → Lowers q sc f args i) :
    Lowers (closing d q) sc f args i := by
  rcases stay with charge | tie
  · exact StatementLexLift.rel_iff.2 (.inl (Prod.lex_def.2 (.inl charge)))
  rcases le with strict | ⟨first, second⟩
  · exact falls (.inr tie) (Prod.lex_def.2 (.inl strict))
  rcases Nat.lt_or_eq_of_le second with strict | eq
  · exact falls (.inr tie) (Prod.lex_def.2 (.inr ⟨first, strict⟩))
  · exact keeps (.inr tie) (.inr ⟨first, second⟩) (last tie (Prod.ext first eq))

/-- The guards for the landed call-tail depth comparison. -/
def TailGuards (C : Contract) (sc : ElabScope) (f : String) (i : Call) : Prop :=
  encoder f = false ∧
    (∀ g, sc.funs.any (·.1 == g) = true → counted g = false) ∧
    (∀ m ∈ C.structFields f, m.1 ≠ "selector" ∧ m.1 ≠ "address") ∧
    (∀ tag dst ys fail cands, i = .stmt (CallArm.memoryChain tag dst ys fail cands) → f = callValueName)

/-- Use the landed depth comparison when its guards hold. At the remaining
requests, a strict earlier-component drop is needed if the depth rises. -/
theorem close_request (out : Shallow R) (request : TailRequest C R sc f args i)
    (stay : StatementLexLift.Stays d i sc (d (.hoist (.call f args)) sc))
    (last : d i sc = d (.hoist (.call f args)) sc → level i = depth (.call f args) → Lowers q sc f args i)
    (charge_drop : ¬ TailGuards C sc f i → ¬ Le (level i) (depth (.call f args)) → Lowers d sc f args i) :
    Lowers (closing d q) sc f args i := by
  classical
  by_cases guards : TailGuards C sc f i
  · exact close_le stay (tail_level out request guards.1 guards.2.1 guards.2.2.1 guards.2.2.2) last
  · by_cases le : Le (level i) (depth (.call f args))
    · exact close_le stay le last
    · exact (closing_iff_of_rise le).mpr (charge_drop guards le)

open EntryTailDispatch (Reached candidates) in
/-- The extra charge comparison, when needed, is on the whole prepared
chain at the original call and reader. -/
theorem close_dispatch (out : Shallow R) {h : RawExpr} {ty : String} {rest : List RawExpr}
    (value : ValueCall C sc f args h rest) (reached : Reached C sc h ty rest i)
    (stay : StatementLexLift.Stays d i sc (d (.hoist (.call f args)) sc))
    (last : d i sc = d (.hoist (.call f args)) sc → level i = depth (.call f args) → Lowers q sc f args i)
    (charge_drop : ∀ tag, (tag = h ∨ ∃ x, tag = .name x) →
      level i = raise 1 (chainDepth tag (candidates C sc ty)) →
      ¬ Le (raise 1 (chainDepth tag (candidates C sc ty))) (depth (.call f args)) → Lowers d sc f args i) :
    Lowers (closing d q) sc f args i := by
  obtain ⟨request, tag, ht, eq⟩ := dispatch_reached_depth (R := R) value reached
  exact close_request out request stay last fun _ rise =>
    charge_drop tag ht eq (by simpa only [eq] using rise)

/-- The extra charge comparison is asked only for a failing emitted field
assignment, with its member and right-hand value from the actual zip. -/
theorem close_struct_write (out : Shallow R) {values : List RawExpr} {x : String} {s : RawStmt}
    (literal : Literal C sc f args)
    (order : C.evalOrder.binaryLeftToRight = false ∧ values = args ∨
      C.evalOrder.binaryLeftToRight = true ∧ ∃ ys : List String, values = ys.map .name)
    (emitted : s ∈ writes C f values x)
    (stay : StatementLexLift.Stays d (.stmt s) sc (d (.hoist (.call f args)) sc))
    (last : d (.stmt s) sc = d (.hoist (.call f args)) sc →
      level (.stmt s) = depth (.call f args) → Lowers q sc f args (.stmt s))
    (charge_drop : ∀ m a, (m, a) ∈ (C.structFields f).zip values → s = .assign (.field (.name x) m.1) a →
      (m.1 = "selector" ∨ m.1 = "address") →
      ¬ (Le (fieldDepth m.1) (depth (.call f args)) ∧ Le (depth a) (depth (.call f args))) →
      Lowers d sc f args (.stmt s)) :
    Lowers (closing d q) sc f args (.stmt s) := by
  obtain ⟨request, le | ⟨m, a, hm, hs, counted, rise⟩⟩ := struct_write_depth (R := R) literal order emitted
  · exact close_request out request stay last fun _ contrary => (contrary le).elim
  · exact close_request out request stay last fun _ _ => charge_drop m a hm hs counted rise

end Closing

section Checks
#guard chainDepth (.name "tag") [] == (0, 0)
#guard chainDepth (.name "tag") [(callValueName, 1)] == (1, 0)
#guard level (.stmt (.assign (.field (.name "dst") "selector") (.name "src"))) == (1, 0)
#guard level (.stmt (.assign (.field (.name "dst") "address") (.name "src"))) == (1, 0)
#guard level (.stmt (.assign (.field (.name "dst") "ordinary") (.name "src"))) == (0, 0)
end Checks

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastTail.dispatchTree_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatchTree_level
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastTail.dispatch_reached_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatch_reached_depth
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastTail.named_dispatch_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms named_dispatch_level
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastTail.reserved_dispatch_depth_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reserved_dispatch_depth_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastTail.struct_write_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms struct_write_depth
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastTail.closing_iff_of_rise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms closing_iff_of_rise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastTail.close_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms close_dispatch
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastTail.close_struct_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms close_struct_write
end Solidity.ElabKnotLaws.RankClosed.EntryLastTail
