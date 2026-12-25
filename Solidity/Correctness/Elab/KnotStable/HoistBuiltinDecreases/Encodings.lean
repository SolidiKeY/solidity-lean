import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EncodingSites

/-!
# Encodings below the call

The seven encoding routes of `GenericCallBelow` stay below the weighted rank of
their call, for every `AbiTy`. Beside the structural bounds a potential owes two
inequalities on raw syntax: `EncodeInput`, the expressions an encoder hoists, and
`EncodeGenerated`, its statements, whose loops nest to any depth. The order must be
transitive and the knot's hoisted outputs lie in `R` (`OutputsWithin`). This
defines no `rankV3` and proves no part of `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabAgree.HoistBuiltinDecreases
open Semantics ElabCaptureProof ElabControlProof HoistConditional
variable {C : Contract} {α : Type} [WellFoundedRelation α]
  {R : RawExpr → RawExpr → Prop} {p : ElabV2.Call → ElabScope → α}

/-- The calls the encoding routes cover. -/
def isEncoder (f : String) : Bool :=
  f == "abi.encodeWithSelector" || f == "abi.encodeWithSignature" || f == "abi.encodeCall" ||
    (f == "abi.encode" || f == "abi.encodePacked" || f == "string.concat" || f == "bytes.concat")

/-- The expressions an encoding call hoists: arguments (of `abi.encodeCall`, its
tuple's), a `bytesN` marker's operand, the zero in place of a byte literal, the
receiver of a member, and the selectors encoders build. -/
inductive EncodeInput : RawExpr → RawExpr → Prop
  | argument {f : String} {args : List RawExpr} {a : RawExpr} (h : a ∈ args) :
      EncodeInput (.call f args) a
  | marked {f g : String} {args : List RawExpr} {a : RawExpr} (h : .call g [a] ∈ args) :
      EncodeInput (.call f args) a
  | member {f : String} {t : RawExpr} {as : List RawExpr} {a : RawExpr} (h : a ∈ as) :
      EncodeInput (.call f [t, .tuple as]) a
  | markedMember {f g : String} {t : RawExpr} {as : List RawExpr} {a : RawExpr}
      (h : .call g [a] ∈ as) : EncodeInput (.call f [t, .tuple as]) a
  | number {f : String} (hf : isEncoder f = true) (a : RawExpr) (as : List RawExpr) (n : Nat) :
      EncodeInput (.call f (a :: as)) (.num n)
  | receiver (f m : String) (r t : RawExpr) : EncodeInput (.call f [.field r m, t]) r
  | signature (s : RawExpr) (rest : List RawExpr) :
      EncodeInput (.call "abi.encodeWithSignature" (s :: rest))
        (.binop .shr (.call "keccak256" [s]) (.num 224))
  | functionValue (g : String) (t : RawExpr) :
      EncodeInput (.call "abi.encodeCall" [.name g, t]) (.binop .sub (.name g)
        (.binop .mul (.binop .div (.name g) (.num selShift)) (.num selShift)))

/-- A value an encoder writes: a byte literal, a hoisted input or its capture. -/
inductive EncodeValue (R : RawExpr → RawExpr → Prop) (e : RawExpr) : RawExpr → Prop
  | literal {v : RawExpr} (h : EncodeInput e v) (lit : v.bytesLit?.isSome = true) :
      EncodeValue R e v
  | hoisted {a v : RawExpr} (h : EncodeInput e a) (r : R a v) : EncodeValue R e v
  | atom {v : RawExpr} (h : CaptureAtom v) : EncodeValue R e v

/-- The statements an encoding call elaborates. -/
inductive EncodeGenerated (R : RawExpr → RawExpr → Prop) : RawExpr → RawStmt → Prop
  | intro {f : String} {args : List RawExpr} {s : RawStmt} (hf : isEncoder f = true)
      (h : Encoded (EncodeValue R (.call f args)) s) : EncodeGenerated R (.call f args) s

/-- An output of a bind has an output of its first stage. -/
theorem out_bind {β γ : Type} {sc : ElabScope} {x : ElabM β} {f : β → ElabM γ} {v : γ}
    (h : Out sc (x >>= f) v) : ∃ a, Out sc x a ∧ Out sc (f a) v := by
  obtain ⟨st, m, st', m', run⟩ := h
  change (x sc st m >>= fun r => f r.1.1 sc r.1.2 r.2) = _ at run
  cases hx : x sc st m with
  | error e => rw [hx] at run; cases run
  | ok r => rw [hx] at run; exact ⟨r.1.1, ⟨st, m, _, _, hx⟩, ⟨_, _, _, _, run⟩⟩

/-- An output of a lifted check is its result. -/
theorem lift_out {β : Type} {sc : ElabScope} {x : Except String β} {v : β}
    (h : Out sc (ElabM.lift x) v) : x = .ok v := by
  obtain ⟨_, _, _, _, run⟩ := h
  cases x <;> cases run; rfl

variable [FreshNames]

/-- An argument's value is its hoisted value or a captured atom. -/
theorem args_out {H : RawExpr → ElabM (SProg C × RawExpr)} {sc : ElabScope} :
    ∀ (xs : List RawExpr) (v : SProg C × List RawExpr), Out sc (hoistArgsWith C H xs) v →
      ∀ q ∈ xs.zip v.2, (∃ w, Out sc (H q.1) w ∧ q.2 = w.2) ∨ CaptureAtom q.2
  | [], _, _, _, hq => by simp at hq
  | a :: as, v, h, q, hq => by
    obtain ⟨w, hw, h⟩ := out_bind h
    have rest {F : ElabM (SProg C × RawExpr)} (h : Out sc (F >>= fun c => do
        let (Q, vs) ← hoistArgsWith C H as
        pure (w.1 ++ c.1 ++ Q, c.2 :: vs)) v) :
        ∃ c, Out sc F c ∧ ∃ vs, Out sc (hoistArgsWith C H as) vs ∧ v.2 = c.2 :: vs.2 := by
      obtain ⟨c, hc, h⟩ := out_bind h
      obtain ⟨vs, hvs, _, _, _, _, h⟩ := out_bind h
      cases h; exact ⟨c, hc, vs, hvs, rfl⟩
    have cap (st m c st' m') (hc : captureExpr C w.2 sc st m = .ok ((c, st'), m')) :
        c.2 = w.2 ∨ CaptureAtom c.2 :=
      (ElabCallArgsGood.captureExpr_shape C w.2 sc st m c st' m' hc).imp_right .inr
    obtain ⟨c, vs, hvs, e, held⟩ : ∃ c : SProg C × RawExpr, ∃ vs,
        Out sc (hoistArgsWith C H as) vs ∧ v.2 = c.2 :: vs.2 ∧
          (c.2 = w.2 ∨ CaptureAtom c.2) := by
      have pick {b : Bool} {x y : ElabM (SProg C × List RawExpr)} {P : Prop}
          (h : Out sc (if b = true then x else y) v) (hx : Out sc x v → P)
          (hy : Out sc y v → P) : P := by cases b <;> first | exact hx h | exact hy h
      refine pick h (fun h => ?_) fun h => ?_
      · obtain ⟨c, ⟨_, _, _, _, hc⟩, vs, hvs, e⟩ := rest h
        exact ⟨c, vs, hvs, e, cap _ _ _ _ _ hc⟩
      · obtain ⟨c, hc, vs, hvs, e⟩ := rest h
        refine ⟨c, vs, hvs, e, ?_⟩
        unfold captureBefore at hc
        obtain ⟨_, -, hc⟩ := out_bind hc
        obtain ⟨_, -, _, _, _, _, hc⟩ := out_bind hc
        dsimp only at hc
        split at hc
        · exact cap _ _ _ _ _ hc
        · cases hc; exact .inl rfl
    rw [e, List.zip_cons_cons] at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact held.imp_left fun e => ⟨w, hw, e⟩
    · exact args_out as vs hvs q hq

omit [FreshNames] in
/-- An encoder's argument is an argument or a marker's operand. -/
theorem encodeInputs_mem {args : List RawExpr} {a : RawExpr} (h : a ∈ encodeInputs args) :
    a ∈ args ∨ ∃ g, .call g [a] ∈ args := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
  split
  · split
    · exact .inr ⟨_, hb⟩
    · exact .inl hb
  · exact .inl hb

/-- An encoder's selector and remaining arguments are among its inputs. -/
theorem selection_inputs {Γ : ECtx} {f : String} {args rest : List RawExpr} {sel : RawExpr}
    (h : encodeSelector? C Γ f args = .ok (some (sel, rest))) :
    EncodeInput (.call f args) (stripEncodeSelector sel) ∧
      (∀ a ∈ encodeInputs rest, EncodeInput (.call f args) a) ∧
      ∀ n, EncodeInput (.call f args) (.num n) := by
  have tail {s : RawExpr} {rest : List RawExpr} {f : String} (a) (h : a ∈ encodeInputs rest) :
      EncodeInput (.call f (s :: rest)) a :=
    (encodeInputs_mem h).elim (fun h => .argument (List.mem_cons_of_mem _ h))
      fun ⟨_, h⟩ => .marked (List.mem_cons_of_mem _ h)
  have inside {t : RawExpr} {as : List RawExpr} {f : String} (a) (h : a ∈ encodeInputs as) :
      EncodeInput (.call f [t, .tuple as]) a :=
    (encodeInputs_mem h).elim .member fun ⟨_, h⟩ => .markedMember h
  have members {t u : RawExpr} {f : String} (a) (h : a ∈ encodeInputs (match u with
      | .tuple as => as | a => [a])) : EncodeInput (.call f [t, u]) a := by
    split at h
    · exact inside a h
    · exact tail a h
  unfold encodeSelector? at h
  split at h
  · cases h
    refine ⟨?_, tail, .number rfl _ _⟩
    unfold stripEncodeSelector
    split
    · split
      · exact .marked List.mem_cons_self
      · exact .argument List.mem_cons_self
    · exact .argument List.mem_cons_self
  · split at h <;> cases h
    · exact ⟨.number rfl _ _ _, tail, .number rfl _ _⟩
    · exact ⟨.signature _ _, tail, .number rfl _ _⟩
  · dsimp only at h
    split at h
    · split at h
      · split at h <;> cases h
        exact ⟨.number rfl _ _ _, members, .number rfl _ _⟩
      · cases h
    · repeat' split at h
      all_goals cases h
      all_goals refine ⟨by first | exact .number rfl _ _ _ | exact .functionValue _ _, ?_,
        .number rfl _ _⟩
      all_goals first | exact members | exact tail | exact inside
    · cases h
  · cases h

/-- The values an encoder receives once its arguments are hoisted. -/
theorem restored_values {e : RawExpr} {H : RawExpr → ElabM (SProg C × RawExpr)}
    {sc : ElabScope} (out : ∀ a w, Out sc (H a) w → R a w.2) {ins : List RawExpr}
    (inputs : ∀ a ∈ ins, EncodeInput e a)
    {v : SProg C × List RawExpr} (run : Out sc (hoistArgsWith C H
      (ins.map fun (a : RawExpr) => if a.bytesLit?.isSome then .num 0 else a)) v) :
    ∀ b ∈ encodeRestored ins v.2, EncodeValue R e b := by
  intro b hb
  obtain ⟨⟨a, a'⟩, h, rfl⟩ := List.mem_map.mp hb
  have ha := inputs a (List.of_mem_zip h).1
  dsimp only
  split
  · exact .literal ha ‹_›
  · have h' : ((if a.bytesLit?.isSome then .num 0 else a : RawExpr), a') ∈
        (ins.map fun (a : RawExpr) => if a.bytesLit?.isSome then .num 0 else a).zip v.2 := by
      rw [List.zip_map_left]; exact List.mem_map.mpr ⟨_, h, rfl⟩
    rw [if_neg ‹_›] at h'
    rcases args_out _ v run _ h' with ⟨w, hw, eq⟩ | atom
    · dsimp only at eq; exact .hoisted ha (eq ▸ out _ _ hw)
    · exact .atom atom

/-- Sites reached by a producer that hoists only an encoder's inputs. -/
theorem inputs_reached (trans : Transitive α)
    (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p)
    (E : BuiltinBoundsV2 EncodeInput (EncodeGenerated R) p) {k : DecodeKnot C}
    (out : OutputsWithin R k) {β : Type} {F : DecodeKnot C → ElabM β} {e : RawExpr}
    {sc : ElabScope}
    (agree : ∀ K, (∀ a, EncodeInput e a →
      Agree sc ((callBodyRec C k).hoist a) ((callBodyRec C K).hoist a)) → Agree sc (F k) (F K))
    (st : ECtx × Nat) (memo : CallMemo) (site : DecodeSite)
    (reached : DecodeReached k F sc st memo site) :
    LowerV2 C p e sc site.entry site.scope :=
  reached_of_agree (LowerV2 C p e sc) (fun K same => agree K (fun _ ha =>
    hoist_agreeV2 trans B out (E.request _ _ _ ha) same) st memo) site reached

/-- A covered statement list of the standard encoder is below the call. -/
theorem standard_below (E : BuiltinBoundsV2 EncodeInput (EncodeGenerated R) p)
    (k : DecodeKnot C) {f : String} (hf : isEncoder f = true) (args vals : List RawExpr)
    (marks : List (Option AbiKind)) (sel : Option RawExpr) (sc : ElabScope)
    (hv : ∀ a ∈ vals, EncodeValue R (.call f args) a)
    (hs : ∀ a, sel = some a → EncodeValue R (.call f args) a)
    (st : ECtx × Nat) (memo : CallMemo) (site : HoistEncodeConditional.Site) :
    HoistEncodeConditional.EncodingM.StandardBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k false vals marks sel sc st memo
      site := by
  intro s sc' st' memo' h
  obtain ⟨rfl, hs⟩ := (standard_covered false vals marks sel hv hs _ sc st memo).1 _ _ _ _ _ h
  exact lowerV2_stmt (E.statement _ _ _ (.intro hf hs))

omit [FreshNames] in
/-- A covered packed plan is below the call. -/
theorem within_below {μ : ElabV2.Call → ElabScope → α} {level : α} {k : DecodeKnot C}
    {Φ : RawStmt → Prop} {sc : ElabScope}
    (low : ∀ s, Φ s → WellFoundedRelation.rel (μ (.stmt s) sc) level) {β : Type}
    (x : Packed.Plan C β) {Q : β → Prop} (h : Within Φ x Q) (st : ECtx × Nat)
    (memo : CallMemo) : Packed.Below μ level k x sc st memo := by
  induction x generalizing st memo with
  | pure => trivial
  | effect y next ih => exact fun v st' m' run => ih v (h v ⟨_, _, _, _, _, run⟩) _ _
  | stmt s next ih => exact ⟨low s h.1, fun v st' m' _ => ih v (h.2 v) _ _⟩

/-- The argument hoister of the call body is the structural one. -/
theorem hoistArgs_eq (k : DecodeKnot C) :
    (callBodyRec C k).hoistArgs = hoistArgsWith C (callBodyRec C k).hoist := rfl

/-- Selector preparation hoists only inputs. -/
theorem selectorPreparation_agree {k K : DecodeKnot C} (f : String) (args : List RawExpr)
    (sc : ElabScope) (same : ∀ a, EncodeInput (.call f args) a →
      Agree sc ((callBodyRec C k).hoist a) ((callBodyRec C K).hoist a)) :
    Agree sc (selectorPreparation k f args) (selectorPreparation K f args) := by
  unfold selectorPreparation selectorReceiver
  rw [hoistArgs_eq, hoistArgs_eq]
  generalize (callBodyRec C k).hoist = H at *
  generalize (callBodyRec C K).hoist = H' at *
  refine agree_bind (agree_refl _ _) fun Γ _ => agree_bind (agree_refl _ _) fun sel hsel => ?_
  split
  · have hsel := lift_out hsel
    obtain ⟨hs, hr, hn⟩ := selection_inputs hsel
    refine agree_bind ?_ fun _ _ => agree_bind (same _ hs) fun _ _ =>
      agree_bind (agree_refl _ _) fun _ _ => agree_bind
        (hoistArgsWith_agree C _ _ sc _ fun x hx => ?_) fun _ _ => agree_refl _ _
    · split
      · split
        · exact agree_refl _ _
        · exact agree_bind (same _ (.receiver _ _ _ _)) fun _ _ => agree_refl _ _
      · exact agree_refl _ _
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      split
      · exact same _ (hn 0)
      · exact same _ (hr a ha)
  · exact agree_refl _ _

/-- The selector and arguments it returns are values of inputs. -/
theorem selectorPreparation_values {k : DecodeKnot C} (f : String) (args : List RawExpr)
    (sc : ElabScope) (out : ∀ a w, Out sc ((callBodyRec C k).hoist a) w → R a w.2)
    {P : SProg C} {sel : RawExpr} {rest : List RawExpr} {marks : List (Option AbiKind)}
    (h : Out sc (selectorPreparation k f args) (P, sel, rest, marks)) :
    EncodeValue R (.call f args) sel ∧ ∀ b ∈ rest, EncodeValue R (.call f args) b := by
  unfold selectorPreparation at h
  rw [hoistArgs_eq] at h
  generalize (callBodyRec C k).hoist = H at *
  obtain ⟨Γ, -, h⟩ := out_bind h
  obtain ⟨found, hsel, h⟩ := out_bind h
  split at h
  · have hsel := lift_out hsel
    obtain ⟨hs, hr, hn⟩ := selection_inputs hsel
    obtain ⟨_, -, h⟩ := out_bind h
    obtain ⟨_, hsel', h⟩ := out_bind h
    obtain ⟨_, -, h⟩ := out_bind h
    obtain ⟨v, hv, _, _, _, _, h⟩ := out_bind h
    cases h
    exact ⟨.hoisted hs (out _ _ hsel'), restored_values out hr hv⟩
  · obtain ⟨_, _, _, _, h⟩ := h
    cases h

/-- **The encodings**: argument, selector and receiver preparation, and every
statement of the standard and packed encoders, at every `AbiTy`. -/
theorem encoding_below (trans : Transitive α)
    (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p)
    (E : BuiltinBoundsV2 EncodeInput (EncodeGenerated R) p) {k : DecodeKnot C}
    (out : OutputsWithin R k) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (builtin : sc.funs.all (·.1 != f) = true)
    (selected : isEncoder f = true) :
    EncodingEntryBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo := by
  have outs a w (h : Out sc ((callBodyRec C k).hoist a) w) : R a w.2 := out a sc w h
  unfold EncodingEntryBelow
  rw [if_pos builtin]
  split
  · refine ⟨inputs_reached trans B E out (fun K same => ?_) st memo, ?_⟩
    · exact selectorPreparation_agree f args sc same
    · intro P sel rest marks s m run
      obtain ⟨hs, vals⟩ := selectorPreparation_values (R := R) f args sc outs
        ⟨st, memo, s, m, run⟩
      exact standard_below E k selected args _ _ _ sc vals
        (fun a h => by cases h; exact hs) s m
  split
  case isFalse h' h => exact absurd selected (by simp_all [isEncoder])
  have inputs a (h : a ∈ encodeInputs args) : EncodeInput (.call f args) a :=
    (encodeInputs_mem h).elim .argument fun ⟨_, h⟩ => .marked h
  have zero (h : encodeInputs args ≠ []) : EncodeInput (.call f args) (.num 0) := by
    cases args with
    | nil => exact (h rfl).elim
    | cons a as => exact .number selected _ _ _
  constructor
  · intro marks s m _
    refine inputs_reached trans B E out (fun K same => hoistArgsWith_agree C _ _ sc _ ?_) s m
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    split
    · exact same _ (zero (List.ne_nil_of_mem ha))
    · exact same _ (inputs a ha)
  · intro marks s m _ P args' s' m' run
    rw [hoistArgs_eq] at run
    have vals := restored_values (R := R) outs inputs
      (v := (P, args')) ⟨s, m, s', m', run⟩
    split
    · exact standard_below E k selected args _ marks none sc vals (fun _ h => nomatch h) s' m'
    · exact within_below (fun s hs => lowerV2_stmt (E.statement _ _ _ (.intro selected hs))) _
        (packed_covered _ _ marks vals) s' m'

/-- The generic call obligation at an encoding. -/
theorem genericCall_encoding (trans : Transitive α)
    (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p)
    (E : BuiltinBoundsV2 EncodeInput (EncodeGenerated R) p) {k : DecodeKnot C}
    (out : OutputsWithin R k) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (builtin : sc.funs.all (·.1 != f) = true)
    (selected : isEncoder f = true) :
    GenericCallBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo := by
  have below := encoding_below trans B E out f args sc st memo builtin selected
  unfold GenericCallBelow
  rw [if_pos builtin]
  have other : (f.startsWith "#bytesPrefix" || f == "erc7201") = false ∧
      HashKind.ofName? f = none := by
    have names := selected
    simp only [isEncoder, Bool.or_eq_true, beq_iff_eq] at names
    rcases names with ((rfl | rfl) | rfl) | ((rfl | rfl) | rfl) | rfl <;>
      exact ⟨by rw [prefix_first_ne_export _ _ (by decide) (by decide)]; decide, rfl⟩
  rw [other.1, if_neg Bool.false_ne_true, other.2]
  dsimp only
  rw [if_pos (by simpa only [isEncoder, Bool.or_assoc] using selected)]
  exact below

end Solidity.ElabAgree.HoistBuiltinDecreases
