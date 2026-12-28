import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EncoderStatements.Packed

/-!
# Encodings below the call

`EncodingEntryBelow` at `ElabV3.weightedRank C p` with the call's own rank as cutoff,
for the seven calls of `isEncoder` (`encoding_below`). Beside the structural bounds a
potential owes two inequalities on raw syntax, in any transitive well-founded order:

* `EncodeInput` includes the expressions an encoder hoists. New beside `MemberRequest` are the
  members of `abi.encodeCall`'s tuple, a number, the shifted hash of a signature and the
  masked function value. The remaining input inequalities follow by transitivity from
  those and `MemberRequest`.
* `EncodeGenerated` includes its statements and admits loops and sums of any depth. On naturals
  the sums, with the structural bounds, exclude a descent from a declaration to its
  initializer (`nat_conflict`).

The knot's hoisted outputs must lie in `R` (`OutputsWithin`). An `R` that admits every output
leaves no room for a descent to initializers, in any order: the statements of `abi.encode(a)`
then include one that declares `abi.encode(a)` itself.

`height_bounds` shows that the bounds are consistent, at a potential that is zero on every
statement; which potential also serves the statement arm is not decided here. No `rankV3` is
defined and `Solidity.Goals.elabKernelTotal` is not proved.
-/
namespace Solidity.ElabAgree.HoistBuiltinDecreases.Encodings
open Semantics ElabControlProof HoistConditional EncoderStatements
open Solidity.ElabKnotLaws.RankClosed.EncoderCodings (planHolds)
variable {C : Contract} {α : Type} [WellFoundedRelation α]
  {R : RawExpr → RawExpr → Prop} {p : ElabV2.Call → ElabScope → α}

/-- The seven calls the encoding routes cover, spelled as `OpenRoutes.encoding` asks. -/
def isEncoder (f : String) : Bool :=
  f == "abi.encodeWithSelector" || f == "abi.encodeWithSignature" || f == "abi.encodeCall" ||
    f == "abi.encode" || f == "abi.encodePacked" || f == "string.concat" || f == "bytes.concat"

/-- Contains the expressions an encoding call hoists: arguments (of `abi.encodeCall`, its
tuple's), a `bytesN` marker's operand, the zero in place of a byte literal, the
receiver of a member, and the selectors encoders build. -/
inductive EncodeInput : RawExpr → RawExpr → Prop
  | argument {f : String} {args : List RawExpr} {a : RawExpr} (h : a ∈ args) :
      EncodeInput (.call f args) a
  | marked {f g : String} {args : List RawExpr} {a : RawExpr} (h : .call g [a] ∈ args) :
      EncodeInput (.call f args) a
  | member {t : RawExpr} {as : List RawExpr} {a : RawExpr} (h : a ∈ as) :
      EncodeInput (.call "abi.encodeCall" [t, .tuple as]) a
  | markedMember {g : String} {t : RawExpr} {as : List RawExpr} {a : RawExpr}
      (h : .call g [a] ∈ as) : EncodeInput (.call "abi.encodeCall" [t, .tuple as]) a
  | number {f : String} (hf : isEncoder f = true) (a : RawExpr) (as : List RawExpr) (n : Nat) :
      EncodeInput (.call f (a :: as)) (.num n)
  | receiver (f m : String) (r t : RawExpr) : EncodeInput (.call f [.field r m, t]) r
  | signature (s : RawExpr) (rest : List RawExpr) :
      EncodeInput (.call "abi.encodeWithSignature" (s :: rest))
        (.binop .shr (.call "keccak256" [s]) (.num 224))
  | functionValue (g : String) (t : RawExpr) :
      EncodeInput (.call "abi.encodeCall" [.name g, t]) (.binop .sub (.name g)
        (.binop .mul (.binop .div (.name g) (.num selShift)) (.num selShift)))

/-- Contains the values an encoder writes: a byte literal, a hoisted input, a capture. -/
inductive EncodeValue (R : RawExpr → RawExpr → Prop) (e : RawExpr) : RawExpr → Prop
  | literal {v : RawExpr} (h : EncodeInput e v) (lit : v.bytesLit?.isSome = true) :
      EncodeValue R e v
  | hoisted {a v : RawExpr} (h : EncodeInput e a) (r : R a v) : EncodeValue R e v
  | name (x : String) : EncodeValue R e (.name x)

/-- Contains the statements an encoding call elaborates, over its values. -/
inductive EncodeGenerated (R : RawExpr → RawExpr → Prop) : RawExpr → RawStmt → Prop
  | intro {f : String} {args : List RawExpr} {s : RawStmt} (hf : isEncoder f = true)
      (h : Encoded (EncodeValue R (.call f args)) s) : EncodeGenerated R (.call f args) s

/-- **No potential on natural numbers meets both bounds** and descends from a declaration
to its initializer (`init`, which the bounds do not ask): `Encoded` admits sums of any
length, each above its operands. This speaks of the bounds, not of a run of production. -/
theorem nat_conflict {p : Potential} (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p)
    (E : BuiltinBoundsV2 EncodeInput (EncodeGenerated R) p) {sc : ElabScope}
    (init : ∀ T x e, p (.hoist e) sc < p (.stmt (.decl T x (some e))) sc) : False := by
  let sum : Nat → RawExpr := fun n => n.rec (.num 0) fun _ e => .binop .add e (.num 0)
  have grows (n) : n ≤ p (.hoist (sum n)) sc := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      exact Nat.lt_of_le_of_lt ih (B.request sc _ _ (.operand (by simp [sum, operands])))
  have plain (n) : Word (EncodeValue R (.call "abi.encode" [])) (sum n) := by
    induction n with
    | zero => exact .num 0
    | succ n ih => exact ih.add (.num 0)
  have low (n) := E.statement sc _ _ (.intro (R := R) (f := "abi.encode") (args := []) rfl
    (.decl (.named "uint") "x" (plain n)))
  exact Nat.lt_irrefl _ (Nat.lt_trans (Nat.lt_of_le_of_lt (grows _) (init _ _ _)) (low _))

/-- The premises are consistent for every contract and every `R`: expression height, and zero
on every other call, meets them. It pays for no statement's own requests. -/
theorem height_bounds (C : Contract) (R : RawExpr → RawExpr → Prop) :
    let p : Potential := fun | .hoist e, _ => ElabCallHeight.height e | _, _ => 0
    BuiltinBoundsV2 (MemberRequest C) (Generated R) p ∧
      BuiltinBoundsV2 EncodeInput (EncodeGenerated R) p := by
  open ElabCallHeight in
  refine ⟨⟨fun _ _ _ h => request_height h.request, fun _ e _ _ => height_pos e⟩,
    ⟨fun _ _ _ h => ?_, fun _ e _ _ => height_pos e⟩⟩
  change height _ < height _
  have tuple (t : RawExpr) {as : List RawExpr} {b : RawExpr} (h : b ∈ as) :
      height b < height (.call "abi.encodeCall" [t, .tuple as]) := by
    refine Nat.lt_of_le_of_lt ?_ (argument_lt_call _ (a := .tuple as) (by simp))
    have := mem_height_le h
    simp only [height]; omega
  cases h with
  | argument h => exact argument_lt_call _ h
  | marked h => exact Nat.lt_trans (argument_lt_call _ (.head _)) (argument_lt_call _ h)
  | member h => exact tuple _ h
  | markedMember h => exact Nat.lt_trans (argument_lt_call _ (.head _)) (tuple _ h)
  | @number f _ a as n =>
    have := argument_lt_call f (List.mem_cons_self (a := a) (l := as))
    have := height_pos a
    simp only [height] at *; omega
  | receiver f m _ t =>
    exact Nat.lt_trans (request_height (.operand (e := .field _ m) (by simp [operands])))
      (argument_lt_call _ (.head _))
  | signature s rest => exact signature_selector_lt s rest
  | functionValue g t => exact function_selector_lt g t

/-- An output of a lifted check is its result. -/
private theorem lift_out {β : Type} {sc : ElabScope} {x : Except String β} {v : β}
    (h : Out sc (ElabM.lift x) v) : x = .ok v := by
  obtain ⟨_, _, _, _, run⟩ := h
  exact obs_lift (x := x) (Q := fun v => x = .ok v) (fun _ hx => hx) _ _ _ _ _ _ run

variable [FreshNames]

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
  have inside {t : RawExpr} {as : List RawExpr} (a) (h : a ∈ encodeInputs as) :
      EncodeInput (.call "abi.encodeCall" [t, .tuple as]) a :=
    (encodeInputs_mem h).elim .member fun ⟨_, h⟩ => .markedMember h
  have members {t u : RawExpr} (a) (h : a ∈ encodeInputs (match u with
      | .tuple as => as | a => [a])) : EncodeInput (.call "abi.encodeCall" [t, u]) a := by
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

/-- The premise on hoisted outputs, one input at a time. -/
theorem outputs_obs {k : DecodeKnot C} (out : OutputsWithin R k) (a : RawExpr) :
    Obs ((callBodyRec C k).hoist a) fun w => R a w.2 :=
  fun sc st m w st' m' run => out a sc w ⟨st, m, st', m', run⟩

/-- The values an encoder receives once its arguments are hoisted. -/
theorem restored_values {e : RawExpr} {H : RawExpr → ElabM (SProg C × RawExpr)}
    (out : ∀ a, Obs (H a) fun w => R a w.2) {ins : List RawExpr}
    (inputs : ∀ a ∈ ins, EncodeInput e a) (zero : ins ≠ [] → EncodeInput e (.num 0)) :
    Obs (hoistArgsWith C H
      (ins.map fun (a : RawExpr) => if a.bytesLit?.isSome then .num 0 else a))
      fun v => ∀ b ∈ encodeRestored ins v.2, EncodeValue R e b := by
  intro sc st m v st' m' run b hb
  have kept := ElabCallArgsGood.ordinary_good C (EncodeValue R e) .name H _ (fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have input : EncodeInput e (if a.bytesLit?.isSome then .num 0 else a) := by
      split
      · exact zero (List.ne_nil_of_mem ha)
      · exact inputs a ha
    exact fun sc st m w st' m' h => .hoisted input (out _ sc st m w st' m' h))
    sc st m v st' m' run
  obtain ⟨⟨a, a'⟩, h, rfl⟩ := List.mem_map.mp hb
  dsimp only
  split
  · exact .literal (inputs a (List.of_mem_zip h).1) ‹_›
  · exact kept _ (List.of_mem_zip h).2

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

/-- Every statement the standard encoder requests is below the call. -/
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
theorem packed_below {μ : ElabV2.Call → ElabScope → α} {level : α} {k : DecodeKnot C}
    {Φ : RawStmt → Prop} {sc : ElabScope}
    (low : ∀ s, Φ s → WellFoundedRelation.rel (μ (.stmt s) sc) level) {β : Type}
    (x : Packed.Plan C β) {Q : β → Prop} (h : planHolds Φ x Q) (st : ECtx × Nat)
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
    (sc : ElabScope) (out : OutputsWithin R k)
    {P : SProg C} {sel : RawExpr} {rest : List RawExpr} {marks : List (Option AbiKind)}
    (h : Out sc (selectorPreparation k f args) (P, sel, rest, marks)) :
    EncodeValue R (.call f args) sel ∧ ∀ b ∈ rest, EncodeValue R (.call f args) b := by
  unfold selectorPreparation at h
  rw [hoistArgs_eq] at h
  obtain ⟨Γ, -, h⟩ := h.bind
  obtain ⟨found, hsel, h⟩ := h.bind
  split at h
  · have hsel := lift_out hsel
    obtain ⟨hs, hr, hn⟩ := selection_inputs hsel
    obtain ⟨_, -, h⟩ := h.bind
    obtain ⟨_, hsel', h⟩ := h.bind
    obtain ⟨_, -, h⟩ := h.bind
    obtain ⟨v, ⟨_, _, _, _, hv⟩, _, _, _, _, h⟩ := h.bind
    cases h
    exact ⟨.hoisted hs (out _ _ _ hsel'),
      restored_values (outputs_obs out) hr (fun _ => hn 0) _ _ _ _ _ _ hv⟩
  · obtain ⟨_, _, _, _, h⟩ := h
    cases h

/-- **The encodings**: argument, selector and receiver preparation, and every
statement of the standard and packed encoders. -/
theorem encoding_below (trans : Transitive α)
    (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p)
    (E : BuiltinBoundsV2 EncodeInput (EncodeGenerated R) p) {k : DecodeKnot C}
    (out : OutputsWithin R k) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (builtin : sc.funs.all (·.1 != f) = true)
    (selected : isEncoder f = true) :
    EncodingEntryBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo := by
  unfold EncodingEntryBelow
  rw [if_pos builtin]
  split
  · refine ⟨inputs_reached trans B E out (fun K same => ?_) st memo, ?_⟩
    · exact selectorPreparation_agree f args sc same
    · intro P sel rest marks s m run
      obtain ⟨hs, vals⟩ := selectorPreparation_values f args sc out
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
    have vals := restored_values (outputs_obs out) inputs zero _ _ _ _ _ _ run
    split
    · exact standard_below E k selected args _ marks none sc vals (fun _ h => nomatch h) s' m'
    · exact packed_below (fun s hs => lowerV2_stmt (E.statement _ _ _ (.intro selected hs))) _
        (packed_covered _ _ marks vals) s' m'

/-- info: 'Solidity.ElabAgree.HoistBuiltinDecreases.Encodings.encoding_below' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms encoding_below
/-- info: 'Solidity.ElabAgree.HoistBuiltinDecreases.Encodings.nat_conflict' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in #print axioms nat_conflict

end Solidity.ElabAgree.HoistBuiltinDecreases.Encodings
