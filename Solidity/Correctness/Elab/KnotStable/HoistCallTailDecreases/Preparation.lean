import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreases.Hoisting
import Solidity.Correctness.Elab.KnotStable.CallDispatchConditional
import Solidity.Correctness.Elab.CallDispatchCaptures

/-! What the call tail prepares before its result: the requests of argument
preparation, the prepared arguments, and the statements, tag and candidates of
a memory dispatch. -/
namespace Solidity.ElabAgree.HoistCallTailDecreases
open Semantics ElabV2 HoistSlice ElabControlProof
variable {C : Contract} [FreshNames] {R : RawExpr → RawExpr → Prop}

section Arguments
variable {k : DecodeKnot C} {sc : ElabScope} {P : DecodeSite → Prop}

omit [FreshNames] in
private theorem forIn_covered {δ β : Type} (xs : List δ) (b : β)
    (F : DecodeKnot C → δ → β → ElabM (ForInStep β)) (st : ECtx × Nat) (memo : CallMemo)
    (body : ∀ x ∈ xs, ∀ b st memo, Covered C k (fun K => F K x b) sc st memo P) :
    Covered C k (fun K => forIn xs b (F K)) sc st memo P := by
  induction xs generalizing b st memo with
  | nil => exact .const (pure b)
  | cons x xs ih =>
    simp only [List.forIn_cons]
    refine .bind (body x List.mem_cons_self b st memo) fun step next nextMemo _ => ?_
    cases step with
    | done b => exact .const (pure b)
    | yield b => exact ih b next nextMemo fun y hy => body y (List.mem_cons_of_mem _ hy)

/-- Preparing the arguments requests what hoisting each requests, and the late
copies, each of a captured alias. -/
theorem arguments_covered (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (f : String) (args : List RawExpr) (st : ECtx × Nat) (memo : CallMemo)
    (child : ∀ a ∈ args, ∀ st memo, Covered C k (fun K => H K a) sc st memo P)
    (late : ∀ T y x st memo, P ⟨.stmt (.declMemory T y (some (.name x))), sc, st, memo⟩) :
    Covered C k (fun K => hoistCallArgsWith C (H K) (fun s => K (.stmt s)) f args) sc st memo P := by
  have all (st memo) : Covered C k (fun K => do pure (← hoistArgsWith C (H K) args)) sc st memo P :=
    .bind (args_covered H args st memo child) fun _ _ _ _ => .const _
  unfold hoistCallArgsWith
  refine .bind (.const _) fun _ _ _ _ => .bind (.const _) fun _ _ _ _ => ?_
  refine .ite (fun _ => .const _) fun _ => .bind (.const _) fun _ _ _ _ => ?_
  refine .bind (.const _) fun _ _ _ _ => .ite (fun _ => .const _) fun _ => ?_
  refine .bind (.const _) fun _ _ _ _ => ?_
  dsimp only
  generalize (if (f == "constructor") = true then C.ctor else _) = d
  cases d with
  | none =>
    dsimp only
    exact all _ _
  | some d =>
    dsimp only
    refine .ite (fun _ => ?_) fun _ => all _ _
    refine .bind (.const _) fun _ _ _ _ => .ite (fun _ => ?_) fun _ => ?_
    · refine .bind (.const _) fun _ _ _ _ => ?_
      refine .bind (forIn_covered _ _ _ _ _ fun x hx b st memo => ?_) fun r _ _ _ => ?_
      · have ha := child x.2 (List.of_mem_zip hx).2
        repeat' first
          | with_reducible exact .bind (ha _ _) fun _ _ _ _ => .const _
          | with_reducible refine .ite (fun _ => ?_) fun _ => ?_
          | with_reducible refine .bind (.const _) fun _ _ _ _ => ?_
      · refine .bind (forIn_covered _ _ _ _ _ fun x _ b st memo => ?_) fun _ _ _ _ => .const _
        refine .bind (.bind ⟨_, .call _ sc _ _, fun _ hs => List.mem_singleton.mp hs ▸ late _ _ _ _ _⟩
          fun _ _ _ _ => .bind (.const (pure [])) fun _ _ _ _ => .const _) fun _ _ _ _ => .const _
    · refine .bind (.const _) fun _ _ _ run => ?_
      cases run
end Arguments

/-- Prepared arguments are source arguments or captures of them. -/
theorem prepared_of_outputs {H : RawExpr → ElabM (SProg C × RawExpr)}
    (outputs : ∀ e, Obs (H e) (fun out => R e out.2)) (stmt : RawStmt → ElabM (SProg C))
    (f : String) (args : List RawExpr) :
    Obs (hoistCallArgsWith C H stmt f args) (fun out => Prepared R args out.2) := by
  intro sc st m out st' m' run
  cases args with
  | nil => rw [ElabCallArgsGood.hoistCallArgsWith_nil C H stmt f sc st st' m m' out run]; nofun
  | cons a args =>
    exact ElabCallArgsGood.hoistCallArgsWith_preserves C
      (fun b => b ∈ a :: args ∨ ∃ s ∈ a :: args, Output R s b)
      (fun x => .inr ⟨a, List.mem_cons_self, .inl ⟨x, rfl⟩⟩) H stmt f _ (fun _ h => .inl h)
      (fun s hs sc st m out st' m' run => .inr ⟨s, hs, .inr (outputs s sc st m out st' m' run)⟩)
      sc st m out st' m' run

/-- A postcondition of every successful run at one reader scope. -/
private def At {β : Type} (sc : ElabScope) (x : ElabM β) (Q : β → Prop) : Prop :=
  ∀ a, Out sc x a → Q a

omit [FreshNames] in
private theorem at_bind {β γ : Type} {sc : ElabScope} {x : ElabM β} {f : β → ElabM γ}
    {Q : β → Prop} {T : γ → Prop} (hx : At sc x Q) (hf : ∀ a, Q a → At sc (f a) T) :
    At sc (x >>= f) T := fun b hb =>
  let ⟨a, ha, hb⟩ := hb.bind
  hf a (hx a ha) b hb

omit [FreshNames] in
private theorem at_any {β γ : Type} {sc : ElabScope} {x : ElabM β} {f : β → ElabM γ}
    {T : γ → Prop} (hf : ∀ a, At sc (f a) T) : At sc (x >>= f) T :=
  at_bind (Q := fun _ => True) (fun _ _ => trivial) fun a _ => hf a

omit [FreshNames] in
private theorem at_pure {β : Type} {sc : ElabScope} {a : β} {Q : β → Prop} (h : Q a) :
    At sc (pure a) Q := fun _ hb => hb.pure_value ▸ h

omit [FreshNames] in
private theorem at_refuse {β γ : Type} {sc : ElabScope} {e : String} {f : β → ElabM γ}
    {Q : γ → Prop} : At sc (throw e >>= f) Q := by
  rintro _ ⟨_, _, _, _, run⟩; cases run

omit [FreshNames] in
private theorem at_forIn {δ β : Type} {sc : ElabScope} (Inv : Nat → β → Prop) (xs : List δ)
    (F : δ → β → ElabM (ForInStep β)) (n : Nat) (b : β) (h : Inv n b)
    (body : ∀ x ∈ xs, ∀ n b, Inv n b →
      At sc (F x b) (fun step => ∃ b', step = .yield b' ∧ Inv (n + 1) b')) :
    At sc (forIn xs b F) (Inv (n + xs.length)) := by
  induction xs generalizing n b with
  | nil => exact at_pure h
  | cons x xs ih =>
    simp only [List.forIn_cons]
    refine at_bind (body x List.mem_cons_self n b h) ?_
    rintro _ ⟨b', rfl, h'⟩
    have := ih (n + 1) b' h' fun y hy => body y (List.mem_cons_of_mem _ hy)
    simpa only [List.length_cons, Nat.add_comm, Nat.add_left_comm] using this

/-- A capture before a dispatch: of the callee, an argument or an alias. -/
def Captured (h : RawExpr) (args : List RawExpr) (s : RawStmt) : Prop :=
  ∃ T y e, (e = h ∨ e ∈ args ∨ ∃ z, e = .name z) ∧
    s ∈ [.decl T y (some e), .declMemory T y (some e), .declStorage T y (some e),
      .declMemory T y none]

omit [FreshNames] in
private theorem at_ite {β : Type} {sc : ElabScope} {c : Prop} [Decidable c] {x y : ElabM β}
    {Q : β → Prop} (hx : At sc x Q) (hy : At sc y Q) : At sc (if c then x else y) Q := by
  split
  · exact hx
  · exact hy

omit [FreshNames] in
private theorem trace_captured {late rows pre post actuals} (h : RawExpr) (args : List RawExpr)
    (trace : DispatchTrace C late rows pre post actuals) (hr : ∀ row ∈ rows, row.1 ∈ args) :
    (∀ s ∈ pre ++ post, Captured h args s) ∧
      ∃ ys : List String, actuals = ys.map .name ∧ ys.length = rows.length := by
  induction trace with
  | nil => exact ⟨nofun, [], rfl, rfl⟩
  | @direct rows pre post actuals a c y s _ typed ih =>
    obtain ⟨hs, ys, names, len⟩ := ih fun row h => hr row (List.mem_append_left _ h)
    refine ⟨fun t ht => ?_, ys ++ [y], by simp [names], by simp [len]⟩
    have ha : a ∈ args := hr (a, c) (by simp)
    simp only [List.mem_append, List.mem_singleton] at ht hs
    rcases ht with (ht | rfl) | ht
    · exact hs t (.inl ht)
    · cases typed <;> exact ⟨_, y, a, .inr (.inl ha), by simp; rfl⟩
    · exact hs t (.inr ht)
  | @deferred rows pre post actuals a c y z T _ _ _ ih =>
    obtain ⟨hs, ys, names, len⟩ := ih fun row h => hr row (List.mem_append_left _ h)
    refine ⟨fun t ht => ?_, ys ++ [y], by simp [names], by simp [len]⟩
    have ha : a ∈ args := hr (a, c) (by simp)
    simp only [List.mem_append, List.mem_singleton] at ht hs
    rcases ht with (ht | rfl) | (ht | rfl)
    · exact hs t (.inl ht)
    · exact ⟨T, z, a, .inr (.inl ha), by simp⟩
    · exact hs t (.inr ht)
    · exact ⟨T, y, .name z, .inr (.inr ⟨z, rfl⟩), by simp⟩

private theorem captures_at (sc : ElabScope) (h : RawExpr) (ty : String)
    (ps : List String) (args : List RawExpr) (hlen : ps.length = args.length) :
    At sc (dispatchCaptures C h ty ps args) (fun out =>
      (∀ s ∈ out.1, Captured h args s) ∧ (out.2.1 = h ∨ ∃ t, out.2.1 = .name t) ∧
      ∃ ys : List String, out.2.2 = ys.map .name ∧ ys.length = args.length) := by
  intro out run
  obtain ⟨tagPre, argPre, post, tag, trace, pre⟩ := dispatchCaptures_shape C sc h ty ps args out run
  obtain ⟨hs, ys, names, len⟩ := trace_captured h args trace fun _ hr => (List.of_mem_zip hr).1
  have tags : (∀ s ∈ tagPre, Captured h args s) ∧ (out.2.1 = h ∨ ∃ t, out.2.1 = .name t) := by
    unfold DispatchTag at tag
    split at tag
    · obtain ⟨t, rfl, ht⟩ := tag
      exact ⟨fun s hs => List.mem_singleton.mp hs ▸ ⟨.named ty, t, h, .inl rfl, by simp⟩, .inr ⟨t, ht⟩⟩
    · obtain ⟨rfl, ht⟩ := tag
      exact ⟨nofun, .inl ht⟩
  refine ⟨fun s h => ?_, tags.2, ys, names, by simpa [List.length_zip, hlen] using len⟩
  rw [pre, List.append_assoc] at h
  exact (List.mem_append.mp h).elim (tags.1 s) (hs s)

/-- The shape of a memory dispatch: captures, tag, captured actuals and
candidates declared in the reader's scope, at most one per function. -/
def Dispatch (C : Contract) (sc : ElabScope) (h : RawExpr) (args : List RawExpr)
    (d : MemoryDispatchInput) : Prop :=
  (∀ s ∈ d.pre, Captured h args s) ∧ (d.tag = h ∨ ∃ t, d.tag = .name t) ∧
  (∃ ys : List String, d.actuals = ys.map .name ∧ ys.length = args.length) ∧
  d.cands.length ≤ C.funs.length ∧ ∀ c ∈ d.cands, sc.funs.any (·.1 == c.1) = true

/-- Every successful memory-dispatch preparation has that shape. -/
theorem memoryPrefix_shape (sc : ElabScope) (h : RawExpr) (ty : String) (args : List RawExpr)
    (st st' : ECtx × Nat) (m m' : CallMemo) (d : MemoryDispatchInput)
    (run : memoryDispatchPrefix C h ty args sc st m = .ok ((d, st'), m')) :
    Dispatch C sc h args d := by
  have key : At sc (memoryDispatchPrefix C h ty args) (Dispatch C sc h args) := by
    unfold memoryDispatchPrefix
    split
    · rename_i ps r _
      extract_lets taken cands typed
      have ht (T) : At sc (typed T) (Dispatch C sc h args) := by
        dsimp only [typed]
        by_cases hl : (ps.length == args.length) = true
        · rw [if_pos hl]
          refine at_any fun u => ?_
          split
          · exact at_refuse
          · refine at_any fun u => at_bind (Q := (· = sc)) (fun _ ⟨_, _, _, _, run⟩ => by cases run; rfl) ?_
            rintro scope rfl
            refine at_bind (at_forIn (fun n (r : List (String × Nat)) => r.length ≤ n ∧
              ∀ c ∈ r, scope.funs.any (·.1 == c.1) = true) _ _ 0 _
                ⟨Nat.le_refl _, fun _ h => (List.not_mem_nil h).elim⟩ ?_) ?_
            · rintro ⟨⟨g, d⟩, i⟩ _ n r ⟨hr, hs⟩
              have keep : ∃ b', ForInStep.yield r = .yield b' ∧ b'.length ≤ n + 1 ∧
                  ∀ c ∈ b', scope.funs.any (·.1 == c.1) = true := ⟨r, rfl, by omega, hs⟩
              dsimp only
              refine at_ite ?_ (at_any fun _ => at_pure keep)
              split
              · rename_i declared
                refine at_any fun _ => at_pure ⟨_, rfl, by simp [hr], fun c hc => ?_⟩
                rcases List.mem_append.mp hc with hc | hc
                · exact hs c hc
                · cases List.mem_singleton.mp hc
                  exact declared
              · exact at_ite at_refuse (at_any fun _ => at_pure keep)
            · rintro r ⟨hr, hs⟩
              have count : r.length ≤ C.funs.length := by simpa using hr
              split
              · rename_i empty
                refine at_any fun t => at_bind (Q := (· = _)) (at_pure rfl) ?_
                rintro _ rfl
                refine at_any fun _ => at_pure ⟨fun s hs => ?_, .inr ⟨_, rfl⟩, ⟨[], rfl, ?_⟩, count, hs⟩
                · exact List.mem_singleton.mp hs ▸ ⟨_, _, h, .inl rfl, List.mem_cons_self⟩
                · simp [List.isEmpty_iff.mp empty]
              · exact at_bind (captures_at _ h ty ps args (eq_of_beq hl)) fun out ho =>
                  at_any fun _ => at_pure ⟨ho.1, ho.2.1, ho.2.2, count, hs⟩
        · rw [if_neg hl]
          exact at_refuse
      repeat' first
        | with_reducible exact at_refuse
        | with_reducible exact at_any ht
        | split
    · rintro _ ⟨_, _, _, _, run⟩
      cases run
  exact key _ ⟨_, _, _, _, run⟩
end Solidity.ElabAgree.HoistCallTailDecreases
