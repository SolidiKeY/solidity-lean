import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Encode

/-! What the standard encoder writes: declarations, assignments and loops only. So an
inequality at `ErrorData` compares a revert with none of its own kind. -/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabControlProof
open HoistEncodeConditional (EncodingM)

/-- A declaration, an assignment or a loop. -/
def written : RawStmt → Bool
  | .decl .. | .declMemory .. | .assign .. | .whileLoop .. => true
  | _ => false

/-- Every statement of the list is `written`. -/
def Written (ss : List RawStmt) : Prop := ∀ s ∈ ss, written s = true

theorem written_nil : Written [] := nofun
theorem written_cons {s ss} : Written (s :: ss) ↔ written s = true ∧ Written ss := List.forall_mem_cons
theorem written_append {ss ts} : Written (ss ++ ts) ↔ Written ss ∧ Written ts := List.forall_mem_append

theorem written_bytes (r o w m) : Written (abiBytes r o w m) := fun s h => by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl

theorem written_litBytes (r o w m) : Written (abiLitBytes r o w m) := fun s h => by
  obtain ⟨_, _, eq⟩ := List.mem_filterMap.mp h
  dsimp only at eq
  split at eq <;> cases eq
  rfl

theorem written_static (r o k w) : Written (abiEncodeStaticE r o k w) := by
  unfold abiEncodeStaticE; split <;> exact written_bytes _ _ _ _

theorem written_write (r o x m) : Written (abiWrite r o x m) := by
  unfold abiWrite; split
  · exact written_litBytes _ _ _ _
  · exact written_bytes _ _ _ _

theorem written_word (r o k x) : Written (abiStatic r o k x) := by
  unfold abiStatic abiEncodeStatic
  split
  · dsimp only; split <;> exact written_litBytes _ _ _ _
  · split <;> exact written_bytes _ _ _ _

theorem written_literal (r : String) (p : RawExpr) (bs : List Nat) :
    Written (bs.zipIdx.filterMap fun (b, j) =>
      if b == 0 then none else some (.assign (.index (.name r) (p.addN j)) (.num b))) := fun s h => by
  obtain ⟨_, _, eq⟩ := List.mem_filterMap.mp h
  dsimp only at eq
  split at eq <;> cases eq
  rfl

theorem written_copy (r x j L o) : Written (abiCopy r x j L o) := by simp [Written, abiCopy, written]

/-- Lists built from the pieces above. -/
macro "written_list" : tactic => `(tactic|
  (simp only [written_append, written_cons, written, written_nil, written_bytes, written_litBytes, written_static,
    written_write, written_word, written_literal, written_copy, and_true, true_and, and_self] <;> try trivial))

section Generators
variable [FreshNames]

private theorem tuple_size (ms : List (AbiTy × RawExpr))
    (h : ∀ m ∈ ms, ∀ v, Obs (abiSizeGen m.1 v) fun r => Written r.1) :
    Obs (abiTupleSizeGen ms) fun r => Written r.1 := by
  rw [abiTupleSizeGen.eq_def]
  refine obs_bind (obs_loop (fun b => Written b.fst) _ _ (fun m hm b inv => ?_) _ written_nil) fun _ h => obs_pure h
  dsimp only
  split
  · exact obs_bind (h m hm _) fun r hr => obs_pure (by
      simp only [ForInStep.value]; exact written_append.mpr ⟨inv, hr⟩)
  · exact obs_pure inv

/-- Every outcome of a generator is `Written`. -/
abbrev Writes (x : ElabM (List RawStmt)) : Prop := Obs x Written

theorem size_written (t : AbiTy) (v : RawExpr) : Obs (abiSizeGen t v) fun r => Written r.1 := by
  have seq (e L elem) (h : ∀ v, Obs (abiSizeGen e v) fun r => Written r.1) :
      Obs (abiSeqSizeGen e L elem) fun r => Written r.1 := by
    rw [abiSeqSizeGen.eq_def]
    exact obs_any fun _ => obs_any fun _ => obs_any fun _ => obs_pure (by written_list)
  rw [abiSizeGen.eq_def]
  cases t <;> dsimp only <;> (split; · exact obs_pure written_nil) <;> refine obs_any fun _ => ?_
  case bytes => exact obs_pure written_nil
  case val => exact obs_pure written_nil
  case arr e _ _ =>
    split
    · exact obs_pure written_nil
    · exact obs_bind (seq _ _ _ fun v => size_written e v) fun _ h => obs_pure h
  case fixed e n _ _ => exact seq _ _ _ fun v => size_written e v
  case tuple s ms _ _ =>
    refine tuple_size _ fun m hm v => ?_
    obtain ⟨⟨g, u⟩, hx, rfl⟩ := List.mem_map.mp hm
    exact size_written u v
termination_by sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem hx; simp at this; omega)

theorem tuple_written (r : String) (ms : List (AbiTy × RawExpr)) (p : String)
    (h : ∀ m ∈ ms, ∀ v p, Writes (abiWriteGen r m.1 v p)) : Writes (abiTupleWriteGen r ms p) := by
  rw [abiTupleWriteGen.eq_def]
  refine obs_any fun _ => ?_
  dsimp only
  refine obs_bind (obs_loop (fun b => Written b.snd) _ _ (fun m hm b inv => ?_) _ (by written_list))
    fun _ h => obs_pure h
  refine obs_any fun _ => ?_
  split
  · refine obs_any fun _ => obs_bind (size_written _ _) fun _ hs => obs_bind (h m hm _ _) fun _ hw => ?_
    exact obs_any fun _ => obs_any fun _ => obs_pure (by
      dsimp only [ForInStep.value]
      simp only [written_append]
      exact ⟨⟨⟨⟨⟨⟨inv, by written_list⟩, by written_list⟩, written_bytes _ _ _ _⟩, hw⟩, hs⟩,
        by written_list⟩)
  · exact obs_bind (h m hm _ _) fun _ hw => obs_any fun _ => obs_any fun _ => obs_pure (by
      dsimp only [ForInStep.value]
      simp only [written_append]
      exact ⟨⟨inv, by written_list⟩, hw⟩)

theorem write_written (r : String) (t : AbiTy) (v : RawExpr) (p : String) : Writes (abiWriteGen r t v p) := by
  have seq (e L elem q) : Writes (abiSeqWriteGen r e L elem q) := by
    rw [abiSeqWriteGen.eq_def]
    refine obs_any fun _ => obs_any fun _ => ?_
    dsimp only
    split
    · exact obs_any fun _ => obs_pure (by written_list)
    · exact obs_any fun _ => obs_any fun _ => obs_any fun _ => obs_any fun _ => obs_any fun _ =>
        obs_pure (by written_list)
  rw [abiWriteGen.eq_def]
  cases t with
  | val k => exact obs_any fun _ => obs_pure (by written_list)
  | bytes => exact obs_any fun _ => obs_any fun _ => obs_pure (by written_list)
  | arr e =>
    exact obs_any fun _ => obs_any fun _ => obs_bind (seq _ _ _ _) fun _ h => obs_pure (by
      simp only [written_append]
      exact ⟨⟨⟨by written_list, written_bytes _ _ _ _⟩, by written_list⟩, h⟩)
  | fixed e n => exact seq _ _ _ _
  | tuple s ms =>
    refine tuple_written r _ p fun m hm v p => ?_
    obtain ⟨⟨g, u⟩, hx, rfl⟩ := List.mem_map.mp hm
    exact write_written r u v p
termination_by sizeOf t
decreasing_by
  simp_wf
  have := List.sizeOf_lt_of_mem hx
  simp at this
  omega

theorem tuple_sizes (ms : List (AbiTy × RawExpr)) : Obs (abiTupleSizeGen ms) fun r => Written r.1 :=
  tuple_size ms fun m _ v => size_written m.1 v

theorem tuple_writes (r : String) (ms : List (AbiTy × RawExpr)) (p : String) : Obs (abiTupleWriteGen r ms p) Written :=
  tuple_written r ms p fun m _ v p => write_written r m.1 v p

end Generators

variable {C : Contract} {β γ : Type}

/-- Every statement the computation issues is `written`, and its outcomes satisfy `P`. -/
def Issues (x : EncodingM C β) (P : β → Prop) : Prop := ∀ f sc st memo,
  (∀ tag s sc' st' memo', x.reaches f sc st memo tag s sc' st' memo' → written s = true) ∧
    ∀ v st' memo', x.run f sc st memo = .ok ((v, st'), memo') → P v

namespace Issues

theorem lift {x : ElabM β} {P : β → Prop} (h : Obs x P) : Issues (EncodingM.lift (C := C) x) P :=
  fun _ sc st memo => ⟨fun _ _ _ _ _ m => m.elim, fun v st' memo' run => h sc st memo v st' memo' run⟩

theorem lifted {x : ElabM β} {P : β → Prop} (h : Obs x P) : Issues (liftM x : EncodingM C β) P := lift h
theorem untracked (x : ElabM β) : Issues (EncodingM.lift (C := C) x) fun _ => True := lift fun _ _ _ _ _ _ _ => trivial
theorem unlifted (x : ElabM β) : Issues (liftM x : EncodingM C β) fun _ => True := untracked x
theorem pure {v : β} {P : β → Prop} (h : P v) : Issues (Pure.pure v : EncodingM C β) P := lift (obs_pure h)
theorem raw {v : β} {P : β → Prop} (h : P v) : Issues (EncodingM.pure (C := C) v) P := lift (obs_pure h)

theorem bind {x : EncodingM C β} {next : β → EncodingM C γ} {P : β → Prop} {Q : γ → Prop}
    (first : Issues x P) (rest : ∀ v, P v → Issues (next v) Q) : Issues (x >>= next) Q := fun f sc st memo => by
  refine ⟨fun tag s sc' st' memo' m => ?_, fun v st' memo' run => ?_⟩
  · rcases m with m | ⟨v, st₁, memo₁, run, m⟩
    · exact (first f sc st memo).1 _ _ _ _ _ m
    · exact (rest v ((first f sc st memo).2 _ _ _ run) f sc st₁ memo₁).1 _ _ _ _ _ m
  · change (EncodingM.bind x next).run f sc st memo = _ at run
    rw [EncodingM.run_bind] at run
    obtain ⟨w, st₁, memo₁, one, last⟩ := stage_ok run
    exact (rest w ((first f sc st memo).2 _ _ _ one) f sc st₁ memo₁).2 _ _ _ last

/-- A stage whose outcome is not tracked. -/
theorem any {x : EncodingM C β} {next : β → EncodingM C γ} {Q : γ → Prop}
    (first : Issues x fun _ => True) (rest : ∀ v, Issues (next v) Q) : Issues (x >>= next) Q :=
  bind first fun v _ => rest v

theorem statements (tag) {ss : List RawStmt} (h : Written ss) :
    Issues (EncodingM.statements (C := C) tag ss) fun _ => True := by
  induction ss with
  | nil => exact pure trivial
  | cons s ss ih =>
    refine any (fun _ _ _ _ => ⟨fun _ _ _ _ _ m => ?_, fun _ _ _ _ => trivial⟩) fun _ =>
      any (ih fun t m => h t (.tail _ m)) fun _ => pure trivial
    obtain ⟨_, rfl, _⟩ := m
    exact h _ (.head _)

theorem forIn {δ : Type} (I : β → Prop) (xs : List δ) {step : δ → β → EncodingM C (ForInStep β)}
    (h : ∀ a b, I b → Issues (step a b) fun r => I r.value) (init : β) (start : I init) :
    Issues (forIn xs init step) I := by
  induction xs generalizing init with
  | nil => exact pure start
  | cons a xs ih =>
    rw [List.forIn_cons]
    exact bind (h _ _ start) fun
      | .done _, here => pure here
      | .yield _, here => ih _ here

/-- Stages whose outcomes are not tracked. -/
local macro "issue_step" : tactic => `(tactic|
  first
    | with_reducible exact pure trivial
    | with_reducible exact raw trivial
    | with_reducible exact unlifted _
    | with_reducible exact untracked _
    | with_reducible exact statements _ (by written_list)
    | (with_reducible refine any ?_ fun _ => ?_)
    | (with_reducible refine forIn (fun _ => True) _ (fun _ _ _ => ?_) _ trivial)
    | split
    | dsimp only)

variable [FreshNames]

theorem bytes (tag) (a : RawExpr) : Issues (EncodingM.bytes (C := C) tag a) fun _ => True := by
  unfold EncodingM.bytes
  repeat' issue_step

/-- As `issue_step`, with every list of statements `Written`. -/
local macro "list_step" : tactic => `(tactic|
  first
    | with_reducible exact bytes _ _
    | with_reducible exact pure trivial
    | with_reducible exact raw trivial
    | with_reducible exact unlifted _
    | with_reducible exact untracked _
    | with_reducible exact tuple_sizes _
    | with_reducible exact tuple_writes _ _ _
    | (with_reducible refine statements _ ?_)
    | (with_reducible refine bind (β := List RawStmt) (P := Written) ?_ fun _ _ => ?_)
    | (with_reducible refine bind (β := List RawStmt × RawExpr) (P := fun r => Written r.1) ?_ fun _ _ => ?_)
    | (with_reducible refine bind (β := MProd (List RawStmt) Nat) (P := fun r => Written r.fst) ?_ fun _ _ => ?_)
    | (with_reducible refine any ?_ fun _ => ?_)
    | (with_reducible refine forIn (β := MProd (List RawStmt) Nat) (fun r => Written r.fst) _ (fun _ _ _ => ?_) _ ?_)
    | (with_reducible refine forIn (β := List RawStmt) Written _ (fun _ _ _ => ?_) _ ?_)
    | (with_reducible refine forIn (fun _ => True) _ (fun _ _ _ => ?_) _ trivial)
    | rw [Std.Range.forIn_eq_forIn_range']
    | (with_reducible refine lifted ?_)
    | (with_reducible refine lift ?_)
    | (with_reducible refine pure ?_)
    | (with_reducible refine raw ?_)
    | (with_reducible refine obs_pure ?_)
    | (with_reducible refine obs_any fun _ => ?_)
    | split
    | (dsimp only [ForInStep.value]
       simp_all only [written_append, written_cons, written, written_nil, written_bytes, written_litBytes,
         written_static, written_write, written_word, written_literal, written_copy, and_true, true_and, and_self]; done)
    | dsimp only)

theorem nested (args marks sel) : Issues (EncodingM.nested (C := C) args marks sel) fun _ => True := by
  unfold EncodingM.nested
  repeat' list_step

theorem standard (strs args marks sel) : Issues (EncodingM.standard (C := C) strs args marks sel) fun _ => True := by
  unfold EncodingM.standard
  refine any (nested _ _ _) fun out => ?_
  rcases out with _ | v
  case some => exact pure (P := fun _ => True) (v := v) trivial
  dsimp -zeta only
  extract_lets P base parts len pad words hpos tail start
  have rest P selW : Issues (tail P selW) fun _ => True := by
    dsimp -zeta only [tail]
    clear_value base parts len pad words hpos
    clear start tail
    refine any ?_ fun acc => ?_
    · repeat' list_step
    · repeat' list_step
  clear_value tail
  dsimp only [start]
  clear start
  repeat' first
    | exact rest _ _
    | list_step

end Issues

/-- The failure data of `e(args)` is encoded by declarations, assignments and loops. -/
theorem errorData_written [FreshNames] {S : (RawStmt → ElabM (SProg C)) → Prop} {e : String} {args : List RawExpr} {sc : ElabScope} {s : RawStmt}
    (h : ErrorData C S e args sc s) : written s = true := by
  cases h with
  | issued _ _ h => exact (Issues.standard _ _ _ _ _ _ _ _).1 _ _ _ _ _ h
  | held => rfl

end Solidity.ElabAgree.StmtDecreases
