import Solidity.Correctness.Elab.KnotStable.HoistEncodeConditional
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Assign
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.CustomError
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Data
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Tuple

/-! `revert E(args);` with a reference parameter where failure data is kept: the arguments'
hoists, the statements the standard encoder issues, and the holder of the encoded bytes.
The encoder's loops nest as its types do, so the statements are read off its tracked form
(`EncodingM.standard`, equal to production by `run_standard`), started where the arm's checks
hold, with any admitted callback in the place of the knot. The types are read by `AbiTy.of`,
which is `partial`: how deep they nest is not decided here (`EncodingNesting`).
`anyRevertData` assumes that the outputs of the measured knot are `Within` a chosen relation and
that a set `S` admits its calls. -/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2 ElabControlProof StmtArmConditional
open HoistEncodeConditional (EncodingM)

variable {C : Contract}

/-- The footprint of a tracked computation is a certificate of it. -/
def Tracked {β : Type} (x : EncodingM C β) : Prop :=
  ∀ (k : DecodeKnot C) (B : DecodeSite → Prop) sc st memo,
    (∀ site s st' memo', x.reaches (fun s => k (.stmt s)) sc st memo site s sc st' memo' →
      B ⟨.stmt s, sc, st', memo'⟩) →
    Below C k B (fun K => x.run fun s => K (.stmt s)) sc st memo

namespace Tracked
variable {β γ : Type}

theorem lift (x : ElabM β) : Tracked (EncodingM.lift (C := C) x) := fun _ _ _ _ _ _ => .const x _ _ _
theorem lifted (x : ElabM β) : Tracked (liftM x : EncodingM C β) := lift x
theorem pure (v : β) : Tracked (Pure.pure v : EncodingM C β) := lift (Pure.pure v)

theorem raw (v : β) : Tracked (EncodingM.pure (C := C) v) := lift (Pure.pure v)

theorem request (tag) (t : RawStmt) : Tracked (EncodingM.request (C := C) tag t) :=
  fun _ _ sc st memo h => .call _ sc st memo (h tag t st memo ⟨rfl, rfl, rfl, rfl, rfl⟩)

theorem bind {x : EncodingM C β} {next : β → EncodingM C γ} (first : Tracked x)
    (rest : ∀ v, Tracked (next v)) : Tracked (x >>= next) := fun k B sc st memo h => by
  change Below C k B (fun K => (EncodingM.bind x next).run fun s => K (.stmt s)) sc st memo
  simp only [EncodingM.run_bind]
  exact .bind (first k B sc st memo fun site s st' memo' m => h site s st' memo' (.inl m))
    fun v st₁ memo₁ run => rest v k B sc st₁ memo₁ fun site s st' memo' m =>
      h site s st' memo' (.inr ⟨v, st₁, memo₁, run, m⟩)

theorem statements (tag) (ss : List RawStmt) : Tracked (EncodingM.statements (C := C) tag ss) := by
  induction ss with
  | nil => exact pure _
  | cons s ss ih => exact bind (request _ _) fun _ => bind ih fun _ => pure _

theorem forIn {δ : Type} (xs : List δ) (init : β) (step : δ → β → EncodingM C (ForInStep β))
    (h : ∀ a b, Tracked (step a b)) : Tracked (forIn xs init step) := by
  induction xs generalizing init with
  | nil => exact pure _
  | cons a xs ih =>
    rw [List.forIn_cons]
    exact bind (h _ _) fun
      | .done _ => pure _
      | .yield _ => ih _

/-- A stage or a branch of a tracked computation. -/
local macro "tracked_step" : tactic => `(tactic|
  first
    | with_reducible exact pure _
    | with_reducible exact raw _
    | with_reducible exact lifted _
    | with_reducible exact lift _
    | with_reducible exact statements _ _
    | (with_reducible refine bind ?_ fun _ => ?_)
    | (with_reducible refine forIn _ _ _ fun _ _ => ?_)
    | rw [Std.Range.forIn_eq_forIn_range']
    | split
    | dsimp only)

variable [FreshNames]

theorem bytes (tag) (a : RawExpr) : Tracked (EncodingM.bytes (C := C) tag a) := by
  unfold EncodingM.bytes
  repeat' tracked_step

theorem nested (args marks sel) : Tracked (EncodingM.nested (C := C) args marks sel) := by
  unfold EncodingM.nested
  repeat' first
    | with_reducible exact bytes _ _
    | tracked_step

theorem standard (strs args marks sel) : Tracked (EncodingM.standard (C := C) strs args marks sel) := by
  unfold EncodingM.standard
  repeat' first
    | with_reducible exact bytes _ _
    | with_reducible exact nested _ _ _
    | tracked_step

end Tracked

variable [FreshNames]

/-- Production's encoder, whose certificate is its footprint. -/
theorem encode_below {k : DecodeKnot C} {B : DecodeSite → Prop} (args : List RawExpr) (marks sel) (sc st memo)
    (h : ∀ tag s st' memo', (EncodingM.standard (C := C) false args marks sel).reaches (fun s => k (.stmt s))
      sc st memo tag s sc st' memo' → B ⟨.stmt s, sc, st', memo'⟩) :
    Below C k B (fun K => (callBodyRec C K).abiEncode true false args marks sel) sc st memo := by
  refine .transfer (fun K => ?_) (Tracked.standard false args marks sel k B sc st memo h)
  exact (congrFun (congrFun (congrFun (EncodingM.run_standard K false args marks sel) sc) st) memo).symm

/-- The marks at which an error's arguments are encoded: a value's kind, none at a reference. -/
def errorMarks (d : FunDecl) (args : List RawExpr) : List (Option AbiKind) :=
  (d.params.zip args).map fun ((n, T), _) => match T with
    | .prim p => some (AbiKind.ofValue p d.widths n)
    | .ref _ => none

/-- What the arm checks of `e(args)` before encoding it: the arity, that each reference
parameter has an ABI type without enums, and that its argument is a byte literal at bytes, or
a place of the declared type and width rows. -/
def Accepts (C : Contract) (Γ : ECtx) (d : FunDecl) (args : List RawExpr) : Prop :=
  d.params.length = args.length ∧ ∀ n R a, ((n, Ty.ref R), a) ∈ d.params.zip args →
    let ws := shapeUnder d.widths n
    (!errorAbiHasEnum (.ref R) ws "" && (AbiTy.of (.ref R) ws "").isSome) = true ∧
      ((a.bytesLit?.isSome = true ∧ (R == bytesR && lookupBy (n ++ "[]#bytes") d.widths == some 1) = true) ∨
        ((∃ p, synth C Γ.toNCtx a = .ok (.mpath (.ref R) p)) ∨ ∃ p, synth C Γ.toNCtx a = .ok (.path (.ref R) p)) ∧
          ∃ u, shapeCheck C Γ ws a = .ok u)

/-- The encoder of the failure data of `e(args)`, where `e` is `d` of signature `sig`. -/
abbrev errorEncoder (C : Contract) [FreshNames] (d : FunDecl) (sig : String) (args : List RawExpr) :
    EncodingM C (SProg C × RawExpr) :=
  .standard false args (errorMarks d args) (some (.num (Semantics.customSelector sig).toNat))

/-- The arm encodes `e(args)`: failure data is kept, and `e` is `d` with a reference
parameter, at arguments the arm accepts. -/
structure Encodes (C : Contract) (e : String) (args : List RawExpr) (sc : ElabScope) (Γ : ECtx) (d : FunDecl)
    (sig : String) : Prop where
  kept : (sc.selfFrame || sc.retainFailureData) = true
  found : errorSignature? C e = some (d, sig)
  reference : d.params.any (fun (_, T) => T matches .ref _) = true
  accepts : Accepts C Γ d args

/-- The statements that encoding `e(args)` issues, and the holder of the bytes it returns,
when the statements run by a callback that `S` admits. This speaks of runs of the encoder, not
only of pure passes, but at any callback in the place of the knot, any start the arm accepts
and any counter. A callback may change the context, from which the kinds of later arguments
are read again, so an `S` that admits every callback asks for more than production needs. -/
inductive ErrorData (C : Contract) [FreshNames] (S : (RawStmt → ElabM (SProg C)) → Prop) (e : String)
    (args : List RawExpr) (sc : ElabScope) : RawStmt → Prop
  | issued {d sig Γ n memo f tag s st' memo'} (admitted : S f) (here : Encodes C e args sc Γ d sig)
      (h : (errorEncoder C d sig args).reaches f sc (Γ, n) memo tag s sc st' memo') : ErrorData C S e args sc s
  | held {d sig Γ n memo f v st' memo'} (x : String) (admitted : S f) (here : Encodes C e args sc Γ d sig)
      (run : (errorEncoder C d sig args).run f sc (Γ, n) memo = .ok ((v, st'), memo')) :
      ErrorData C S e args sc (holder "bytes" x v.2)

omit [FreshNames] in
/-- The two runs of a composed stage that succeeds. -/
theorem stage_ok {β γ : Type} {F : ElabM β} {G : β → ElabM γ} {sc st memo v st' memo'}
    (run : (F >>= G) sc st memo = .ok ((v, st'), memo')) :
    ∃ w st₁ memo₁, F sc st memo = .ok ((w, st₁), memo₁) ∧ G w sc st₁ memo₁ = .ok ((v, st'), memo') :=
  let ⟨((w, st₁), memo₁), one, rest⟩ := bind_ok (x := F sc st memo) run
  ⟨w, st₁, memo₁, one, rest⟩

omit [FreshNames] in
/-- A loop of checks returns a function of its list, and every check held. -/
theorem mapM_checked {α β : Type} {f : α → ElabM β} {g : α → β} {P : ECtx × Nat → α → Prop}
    {sc : ElabScope} (one : ∀ a st memo v st' memo', f a sc st memo = .ok ((v, st'), memo') → v = g a ∧ st' = st ∧ P st a)
    (xs : List α) {st memo out st' memo'} (run : xs.mapM f sc st memo = .ok ((out, st'), memo')) :
    out = xs.map g ∧ st' = st ∧ ∀ a ∈ xs, P st a := by
  induction xs generalizing st memo out st' memo' with
  | nil => cases run; exact ⟨rfl, rfl, nofun⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨v, st₁, memo₁, first, rest⟩ := stage_ok run
    obtain ⟨vs, st₂, memo₂, more, last⟩ := stage_ok rest
    obtain ⟨rfl, rfl, here⟩ := one _ _ _ _ _ _ first
    obtain ⟨rfl, rfl, all⟩ := ih more
    cases last
    exact ⟨rfl, rfl, fun a m => (List.mem_cons.mp m).elim (· ▸ here) (all a)⟩

variable {k : DecodeKnot C} {B : DecodeSite → Prop} {S : (RawStmt → ElabM (SProg C)) → Prop}

/-- The final arm hoists the arguments, then encodes what the hoists return. -/
theorem revertErr_data (e : String) (args : List RawExpr) (sc st memo)
    (admitted : S fun s => k (.stmt s)) (own : ∀ a ∈ args, Hoists k B sc a)
    (data : ∀ expected st memo v st' memo', eagerArgsWith C (callBodyRec C k).hoist args false expected sc st memo =
      .ok ((v, st'), memo') → ∀ s, ErrorData C S e v.2 sc s → ∀ st memo, B ⟨.stmt s, sc, st, memo⟩) :
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (.revertErr e args)) sc st memo := by
  refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
  unfold elabStmt1With
  refine .bind (eager_hoists _ _ _ sc own _ _) fun v _ _ eager => .bind (.const _ _ _ _) fun _ _ _ _ => ?_
  refine .bind (.const _ _ _ _) fun sc' _ _ here => .bind (.const _ _ _ _) fun sc'' _ _ here' => ?_
  cases here; cases here'
  have data := data _ _ _ _ _ _ eager
  refine .ite (fun kept => ?_) fun _ => .const _ _ _ _
  split
  · rename_i d sig found
    refine .ite (fun reference => ?_) fun _ => .const _ _ _ _
    dsimp only
    refine .ite (fun arity => ?_) fun _ => .refused _ _ _ _ _
    refine .known rfl (.bind (.const _ _ _ _) fun marks _ _ run => ?_)
    obtain ⟨rfl, rfl, typed⟩ := mapM_checked
      (g := fun x : (String × Ty) × RawExpr => match x.1.2 with
        | .prim p => some (AbiKind.ofValue p d.widths x.1.1)
        | .ref _ => none)
      (P := fun st x => ∀ R, x.1.2 = .ref R →
        let ws := shapeUnder d.widths x.1.1
        (!errorAbiHasEnum (.ref R) ws "" && (AbiTy.of (.ref R) ws "").isSome) = true ∧
          ((x.2.bytesLit?.isSome = true ∧ (R == bytesR && lookupBy (x.1.1 ++ "[]#bytes") d.widths == some 1) = true) ∨
            ((∃ p, synth C st.1.toNCtx x.2 = .ok (.mpath (.ref R) p)) ∨
              ∃ p, synth C st.1.toNCtx x.2 = .ok (.path (.ref R) p)) ∧ ∃ u, shapeCheck C st.1 ws x.2 = .ok u))
      (fun x st memo v st' memo' run => by
        obtain ⟨⟨n, T⟩, a⟩ := x
        cases T with
        | prim => cases run; exact ⟨rfl, rfl, nofun⟩
        | ref R =>
          dsimp only at run
          split at run
          case isFalse => cases run
          rename_i abi
          simp only [pure_bind] at run
          split at run
          · rename_i lit
            split at run
            case isFalse => cases run
            rename_i bytes
            cases run
            exact ⟨rfl, rfl, fun _ eq => by cases eq; exact ⟨abi, .inl ⟨lit, bytes⟩⟩⟩
          · obtain ⟨Γ, st₁, memo₁, read, rest⟩ := stage_ok run
            cases read
            generalize place : synth C st.1.toNCtx a = found at rest
            rcases found with _ | found
            · cases rest
            rcases found with ⟨T, _⟩ | ⟨T, _⟩ | _ <;> try (cases T)
            all_goals try (cases rest; done)
            all_goals
              dsimp only at rest
              split at rest
              case isFalse => cases rest
              rename_i same
              cases eq_of_beq same
              obtain ⟨_, _, _, read, rest⟩ := stage_ok rest
              cases read
              obtain ⟨_, _, _, checked, last⟩ := stage_ok rest
              obtain ⟨shape, rfl⟩ := lift_ok checked
              cases last
              refine ⟨rfl, rfl, fun _ eq => ?_⟩
              cases eq
              first
                | exact ⟨abi, .inr ⟨.inl ⟨_, place⟩, _, shape⟩⟩
                | exact ⟨abi, .inr ⟨.inr ⟨_, place⟩, _, shape⟩⟩) _ run
    have here : Encodes C e v.2 sc _ d sig :=
      ⟨kept, found, reference, eq_of_beq arity, fun n R a m => typed _ m R rfl⟩
    refine .bind (encode_below _ _ _ _ _ _ fun tag s st' memo' m => data s (.issued admitted here m) _ _)
      fun out _ _ run => ?_
    rw [show (callBodyRec C k).abiEncode true false v.2 _ _ = _ from (EncodingM.run_standard k false _ _ _).symm] at run
    have copy x := data _ (.held x admitted here run)
    refine .bind (.bind (.const _ _ _ _) fun _ _ _ _ => .bind (.const _ _ _ _) fun _ _ _ _ =>
      .bind (abiMem_below _ _ _ _ copy) fun _ _ _ _ => ?_)
      fun _ _ _ _ => .const _ _ _ _
    exact .const _ _ _ _
  · exact .const _ _ _ _

section Potential
open HoistCallTailDecreases (Requests Output forceArg_output)
variable {R : RawExpr → RawExpr → Prop} {p : Call → ElabScope → Nat}
  {S : (RawStmt → ElabM (SProg C)) → Prop}

/-- `values` are what holding the hoisted `args` leaves: a name or a returned expression
for each, and no more of them than arguments. -/
def HeldArgs (R : RawExpr → RawExpr → Prop) (args values : List RawExpr) : Prop :=
  (∀ v ∈ values, ∃ a ∈ args, Output R a v) ∧ values.length ≤ args.length

theorem eager_held (out : Within C R p) (args : List RawExpr) (expected : List (Option PrimTy)) :
    Obs (eagerArgsWith C (callBodyRec C (knotWith (ElabV3.weightedRank C p) C)).hoist args false expected)
      fun v => HeldArgs R args v.2 := by
  have both {β : Type} {x : ElabM β} {P Q : β → Prop} (h : Obs x P) (h' : Obs x Q) : Obs x fun v => P v ∧ Q v :=
    fun sc st m a st' m' run => ⟨h sc st m a st' m' run, h' sc st m a st' m' run⟩
  unfold eagerArgsWith
  refine obs_bind (both (obs_loop (fun b => ∀ v ∈ b.snd, ∃ a ∈ args, Output R a v) _ _
    (fun a m b inv => ?_) _ (by simp)) (obs_count (fun b => b.snd.length) _ _ (fun a b => ?_) _))
    fun r h => obs_pure ⟨h.1, by simpa using h.2⟩
  · refine obs_bind (outputs_of out a.1) fun v here => ?_
    refine obs_any fun _ => ?_
    simp only [Bool.false_and, Bool.false_eq_true, if_false]
    refine obs_bind (forceArg_output here _) fun w held => obs_pure fun x m' => ?_
    rcases List.mem_append.mp m' with m' | m'
    · exact inv x m'
    · exact ⟨_, List.fst_mem_of_mem_zipIdx m, List.mem_singleton.mp m' ▸ held⟩
  · refine obs_any fun v => obs_any fun _ => ?_
    simp only [Bool.false_and, Bool.false_eq_true, if_false]
    exact obs_any fun w => obs_pure (by simp [ForInStep.value])

/-- **`revert e(args);`**, whatever its data needs: beyond the arguments' requests, the
statements that encoding what is left of them issues. The callbacks `S` admits are chosen as
`R` is: it must hold of the knot's own (`calls`), and may be always true. -/
theorem anyRevertData (out : Within C R p) (calls : S fun s => knotWith (ElabV3.weightedRank C p) C (.stmt s))
    (e : String) (args : List RawExpr) (sc st memo)
    (low : ∀ Γ args', ErrorArgs C sc Γ e args args' →
      (∀ a ∈ args', ∀ i, Requests C R a i → p i sc < p (.stmt (.revertErr e args)) sc) ∧
      ∀ values, HeldArgs R args' values → ∀ s, ErrorData C S e values sc s →
        p (.stmt s) sc < p (.stmt (.revertErr e args)) sc) :
    StmtSelectedDecreasesAt C p (.revertErr e args) sc st memo :=
  revertErr_route e args sc st memo fun args' prep st memo =>
    revertErr_data e args' sc st memo calls (fun a m => low_hoists out ((low _ args' prep).1 a m))
      fun expected _ _ _ _ _ run s h _ _ => Prod.Lex.right _
        ((low _ args' prep).2 _ (eager_held out args' expected _ _ _ _ _ _ run) s h)

end Potential
end Solidity.ElabAgree.StmtDecreases
