import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EncoderStatements

/-!
# The statements the packed encoder requests

Every statement `abi.encodePacked`, `string.concat` and `bytes.concat` elaborate over
their hoisted arguments is `Encoded` over them (`packed_covered`). This proves no
decrease and no part of `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabAgree.HoistBuiltinDecreases.EncoderStatements
open Semantics ElabControlProof
open Packed (Plan)
variable {C : Contract} {β γ : Type} {V : RawExpr → Prop}

/-- `Covered` for the packed plan: every request satisfies `Φ`, every result `Q`. -/
def PlanCovered (Φ : RawStmt → Prop) {β : Type} (p : Plan C β) (Q : β → Prop) : Prop :=
  match p with
  | .pure v => Q v
  | .effect x next => ∀ v, (∃ sc st m st' m', x sc st m = .ok ((v, st'), m')) →
      PlanCovered Φ (next v) Q
  | .stmt s next => Φ s ∧ ∀ v, PlanCovered Φ (next v) Q

variable {Φ : RawStmt → Prop}

theorem PlanCovered.bind {x : Plan C β} {next : β → Plan C γ}
    {P : β → Prop} {Q : γ → Prop} (hx : PlanCovered Φ x P)
    (hf : ∀ v, P v → PlanCovered Φ (next v) Q) : PlanCovered Φ (x >>= next) Q := by
  change PlanCovered Φ (Plan.bind x next) Q
  induction x with
  | pure v => exact hf v hx
  | effect y k ih => exact fun v h => ih v (hx v h)
  | stmt s k ih => exact ⟨hx.1, fun v => ih v (hx.2 v)⟩

theorem PlanCovered.lift {x : ElabM β} {Q : β → Prop} (h : Obs x Q) :
    PlanCovered Φ (liftM x : Plan C β) Q :=
  fun v ⟨_, _, _, _, _, run⟩ => h _ _ _ v _ _ run

theorem PlanCovered.any {x : ElabM β} {next : β → Plan C γ} {Q : γ → Prop}
    (hf : ∀ v, PlanCovered Φ (next v) Q) : PlanCovered Φ (liftM x >>= next) Q :=
  .bind (P := fun _ => True) (.lift fun _ _ _ _ _ _ _ => trivial) fun v _ => hf v

theorem PlanCovered.skip {v : β} {next : β → Plan C γ}
    {Q : γ → Prop} (h : PlanCovered Φ (next v) Q) : PlanCovered Φ (Pure.pure v >>= next) Q := h

theorem PlanCovered.yield {I : γ → Prop} {s : γ} (h : I s) :
    PlanCovered Φ (Pure.pure (ForInStep.yield s) : Plan C (ForInStep γ)) (Keeps I) :=
  Keeps.yield h

theorem PlanCovered.statements : ∀ {ss : List RawStmt}, (∀ s ∈ ss, Φ s) → PlanCovered Φ (Packed.stmts C ss) fun _ => True
  | [], _ => trivial
  | _ :: _, h => .bind (P := fun _ => True) ⟨h _ List.mem_cons_self, fun _ => trivial⟩
      fun _ _ => .bind (PlanCovered.statements fun s hs => h s (List.mem_cons_of_mem _ hs))
        fun _ _ => trivial

theorem PlanCovered.forIn {I : γ → Prop} {f : β → γ → Plan C (ForInStep γ)} :
    ∀ (xs : List β) (init : γ), I init →
      (∀ x ∈ xs, ∀ s, I s → PlanCovered Φ (f x s) (Keeps I)) →
      PlanCovered Φ (forIn xs init f) I
  | [], _, h, _ => h
  | x :: xs, init, h, step => by
    rw [List.forIn_cons]
    refine .bind (step x List.mem_cons_self init h) fun r hr => ?_
    cases r with
    | done s => exact hr s (.inr rfl)
    | yield s =>
      exact PlanCovered.forIn xs s (hr s (.inl rfl))
        (fun y hy => step y (List.mem_cons_of_mem _ hy))

variable [FreshNames]

theorem PlanCovered.bytes {a : RawExpr} (h : V a) :
    PlanCovered (Encoded V) (Packed.memBytes C a) fun _ => True := by
  unfold Packed.memBytes
  split
  · refine .any fun Γ => ?_
    split
    · trivial
    · exact .skip (.any fun x => .bind (.statements
        (all_cons (.memory _ _ (.input h)) all_nil)) fun _ _ => trivial)
  · exact .skip (.any fun x => .bind (.statements
      (all_cons (.memory _ _ (.input h)) all_nil)) fun _ _ => trivial)

/-- The packed and string encoders request `Encoded` statements over their arguments. -/
theorem packed_covered (strs : Bool) (args : List RawExpr) (marks : List (Option AbiKind))
    (ha : ∀ a ∈ args, V a) :
    PlanCovered (Encoded V) (Packed.encode C strs args marks none) fun _ => True := by
  unfold Packed.encode
  extract_lets toBytes toStmts kind P base parts len pad words start select
  refine .skip ?_
  dsimp only [start]
  refine .bind (P := fun s => ∀ q ∈ s.2, V q.2.2.2.2) (.forIn _ _ (fun _ h => nomatch h) ?_)
    fun s hparts => ?_
  · parts_step V ha
  · have hlen (L : String) (lit) : Word V (len L lit) := by
      dsimp only [len]; split
      · exact .num _
      · exact .name _
    have hwords (L : String) : Word V (words L) := .mul (.num _) (.name _)
    clear_value len
    refine .any fun r => .any fun tot => .any fun o => .skip ?_
    have ho : Word V (.name (toString o)) := .name _
    have hw (p : RawExpr) (hp : Word V p) := word_encoded (toString r) hp
    refine .bind (P := fun s => AllEncoded V s.1) (.forIn _ _ (all_append (all_cons (.decl _ _
      (foldl_word (fun acc q h => ?_) _ _ (.num _))) (all_cons (.memory _ _
      (.newArr _ (.name _))) all_nil)) (all_cons (.decl _ _ (.num _)) all_nil)) ?_)
      fun _ h => .bind (.statements h) fun _ _ => trivial
    · obtain ⟨k, _, L, lit, _⟩ := q
      dsimp only; split
      · exact h.add (hlen _ _)
      · exact h.add (hwords _)
      · exact h
      · exact h.addN _
    rintro ⟨k, x, L, lit, a⟩ hq s hs
    have va : Word V a := .input (hparts _ hq)
    dsimp only
    split
    · refine .bind (P := AllEncoded V) (.lift ?_) fun T hT => .skip (.skip (.yield
        (all_append (all_append hs hT) (all_cons (.assign ho (.add ho (hlen _ _))) all_nil))))
      split
      · exact obs_pure (literal_encoded _ (ho.addN _) _)
      · exact obs_any fun j => obs_pure (copy_encoded _ _ _ _ (ho.addN _))
    · exact .bind (P := AllEncoded V) (.lift (elements_encoded _ _ (ho.addN _) va _))
        fun T hT => .skip (.skip (.yield
          (all_append (all_append hs hT) (all_cons (.assign ho (.add ho (hwords _))) all_nil))))
    · rw [Std.Range.forIn_eq_forIn_range']
      exact .bind (.forIn (I := AllEncoded V) _ _ hs fun j _ S hS => .bind (P := AllEncoded V)
        (.lift (hw _ (ho.addN _) _ _ (.item _ va))) fun T hT =>
        .skip (.yield (all_append hS hT))) fun S hS => .skip (.skip (.yield
          (all_append hS (all_cons (.assign ho (ho.addN _)) all_nil))))
    · exact .skip (.skip (.yield (all_append (all_append hs (write_encoded _ _ _ (ho.addN _)))
        (all_cons (.assign ho (ho.addN _)) all_nil))))

/-- info: 'Solidity.ElabAgree.HoistBuiltinDecreases.EncoderStatements.packed_covered' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms packed_covered

end Solidity.ElabAgree.HoistBuiltinDecreases.EncoderStatements
