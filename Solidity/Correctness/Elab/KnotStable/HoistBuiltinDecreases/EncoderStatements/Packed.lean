import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EncoderStatements

/-!
# The statements the packed encoder requests

Every statement `abi.encodePacked`, `string.concat` and `bytes.concat` elaborate over
their hoisted arguments is `Encoded` over them (`packed_covered`). This proves no
decrease and no part of `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabAgree.HoistBuiltinDecreases.EncoderStatements
open Semantics ElabControlProof Packed (Plan)
variable {C : Contract} {β γ : Type} {V : RawExpr → Prop} [FreshNames]

omit [FreshNames] in
/-- `Covered` for the packed plan. -/
def Within (Φ : RawStmt → Prop) {β : Type} (p : Plan C β) (Q : β → Prop) : Prop :=
  match p with
  | .pure v => Q v
  | .effect x next => ∀ v, (∃ sc st m st' m', x sc st m = .ok ((v, st'), m')) →
      Within Φ (next v) Q
  | .stmt s next => Φ s ∧ ∀ v, Within Φ (next v) Q

omit [FreshNames] in
theorem Within.bind {Φ : RawStmt → Prop} {x : Plan C β} {next : β → Plan C γ}
    {P : β → Prop} {Q : γ → Prop} (hx : Within Φ x P)
    (hf : ∀ v, P v → Within Φ (next v) Q) : Within Φ (x >>= next) Q := by
  change Within Φ (Plan.bind x next) Q
  induction x with
  | pure v => exact hf v hx
  | effect y k ih => exact fun v h => ih v (hx v h)
  | stmt s k ih => exact ⟨hx.1, fun v => ih v (hx.2 v)⟩

omit [FreshNames] in
theorem Within.pure {Φ : RawStmt → Prop} {v : β} {Q : β → Prop} (h : Q v) :
    Within Φ (Pure.pure v : Plan C β) Q := h

omit [FreshNames] in
theorem Within.lift {Φ : RawStmt → Prop} {x : ElabM β} {Q : β → Prop} (h : Obs x Q) :
    Within Φ (liftM x : Plan C β) Q :=
  fun v ⟨_, _, _, _, _, run⟩ => h _ _ _ v _ _ run

omit [FreshNames] in
theorem Within.any {Φ : RawStmt → Prop} {x : ElabM β} {next : β → Plan C γ}
    {Q : γ → Prop} (hf : ∀ v, Within Φ (next v) Q) : Within Φ (liftM x >>= next) Q :=
  .bind (P := fun _ => True) (.lift fun _ _ _ _ _ _ _ => trivial) fun v _ => hf v

omit [FreshNames] in
theorem Within.skip {Φ : RawStmt → Prop} {v : β} {next : β → Plan C γ}
    {Q : γ → Prop} (h : Within Φ (next v) Q) : Within Φ (Pure.pure v >>= next) Q := h

omit [FreshNames] in
theorem Within.yield {Φ : RawStmt → Prop} {I : γ → Prop} {s : γ} (h : I s) :
    Within Φ (Pure.pure (ForInStep.yield s) : Plan C (ForInStep γ))
      fun r => ∀ s', r = .yield s' ∨ r = .done s' → I s' :=
  .pure fun s' e => by rcases e with e | e <;> cases e; exact h

omit [FreshNames] in
theorem Within.statements {Φ : RawStmt → Prop} :
    ∀ {ss : List RawStmt}, (∀ s ∈ ss, Φ s) → Within Φ (Packed.stmts C ss) fun _ => True
  | [], _ => trivial
  | _ :: _, h => .bind (P := fun _ => True) ⟨h _ List.mem_cons_self, fun _ => trivial⟩
      fun _ _ => .bind (Within.statements fun s hs => h s (List.mem_cons_of_mem _ hs))
        fun _ _ => trivial

omit [FreshNames] in
theorem Within.forIn {Φ : RawStmt → Prop} {I : γ → Prop}
    {f : β → γ → Plan C (ForInStep γ)} : ∀ (xs : List β) (init : γ), I init →
      (∀ x ∈ xs, ∀ s, I s →
        Within Φ (f x s) (fun r => ∀ s', r = .yield s' ∨ r = .done s' → I s')) →
      Within Φ (forIn xs init f) I
  | [], _, h, _ => h
  | x :: xs, init, h, step => by
    rw [List.forIn_cons]
    refine .bind (step x List.mem_cons_self init h) fun r hr => ?_
    cases r with
    | done s => exact hr s (.inr rfl)
    | yield s =>
      exact Within.forIn xs s (hr s (.inl rfl))
        (fun y hy => step y (List.mem_cons_of_mem _ hy))

theorem Within.bytes {a : RawExpr} (h : V a) :
    Within (Encoded V) (Packed.memBytes C a) fun _ => True := by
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
    Within (Encoded V) (Packed.encode C strs args marks none) fun _ => True := by
  unfold Packed.encode
  extract_lets toBytes toStmts kind P base parts len pad words start select
  refine .skip ?_
  dsimp only [start]
  refine .bind (P := fun s => ∀ q ∈ s.2, V q.2.2.2.2) (.forIn _ _ (fun _ h => nomatch h) ?_)
    fun s hparts => ?_
  · parts_step ha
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
      fun _ h => .bind (.statements h) fun _ _ => .pure trivial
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
