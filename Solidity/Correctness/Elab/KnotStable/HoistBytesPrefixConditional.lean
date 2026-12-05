import Solidity.Correctness.Elab.KnotStable.HoistHashConditional
import Solidity.Correctness.Elab.KnotStable.HoistDecodeConditional
import Solidity.Correctness.Elab.KnotStable.HoistEncodeConditional
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings

/-! Conditional cut agreement for the builtin `#bytesPrefix<n>` arm of
`hoistWith`. The measure, knot, cutoff, width, argument, reader scope and
initial state are arbitrary; no stability or blanket callback agreement is
assumed. Each knot callback the arm reaches carries its own strict decrease,
stated at the actual input, scope and state that the preceding stages produce.
A refusal reaches no later callback and needs no decrease. -/
namespace Solidity.ElabAgree.HoistBytesPrefix
open Semantics

variable (C : Contract) [FreshNames]
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- The operand the arm hoists: `bytes(v)` is unwrapped to `v`. -/
def operand (a : RawExpr) : RawExpr :=
  match a with
  | .call "bytes" [v] => v
  | _ => a

/-- One conditional byte step of the generated block, into the word `w`. -/
def step (w b : String) (i : Nat) : RawStmt :=
  .ite (.binop .lt (.num i) (.field (.name b) "length"))
    [.assign (.name w) (.binop .add (.binop .mul (.name w) (.num 256))
      (.call "uint8" [.index (.name b) (.num i)]))]
    [.assign (.name w) (.binop .mul (.name w) (.num 256))]

/-- The generated block: the word's declaration, then `n` conditional steps. -/
def stmts (w b : String) (n : Nat) : List RawStmt :=
  .decl (.named "uint") w (some (.num 0)) :: (List.range n).map (step w b)

/-- The arm's guards all pass at the initial context: the width parses to
`n` with `0 < n ≤ 32`, there is one argument `a`, and it is dynamic bytes. -/
def Accepted (f : String) (args : List RawExpr) (Γ : ECtx) (n : Nat) (a : RawExpr) : Prop :=
  (f.drop 12).toNat? = some n ∧ (0 < n && n ≤ 32) = true ∧ args = [a] ∧
    dynamicBytesExpr C Γ a = true

omit [FreshNames] in
/-- `String.startsWith` by its characters; core's loop does not reduce. -/
private theorem not_prefix (g : String)
    (h : decide (g.data.take "#bytesPrefix".data.length = "#bytesPrefix".data) = false) :
    g.startsWith "#bytesPrefix" = false :=
  (Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk
    g.data "#bytesPrefix".data).trans h

omit [FreshNames] in
private theorem prefix_ne {f g : String} (hf : f = g)
    (hp : f.startsWith "#bytesPrefix" = true)
    (hg : g.startsWith "#bytesPrefix" = false) : False := by
  subst hf
  rw [hp] at hg
  cases hg

omit [FreshNames] in
private theorem read_run {β : Type} (g : ElabScope → ElabM β) (sc : ElabScope) :
    ReaderT.run (read >>= g) sc = ReaderT.run (g sc) sc := rfl

omit [FreshNames] in
private theorem bytesLit_none (f : String) (args : List RawExpr)
    (h_prefix : f.startsWith "#bytesPrefix" = true) :
    (RawExpr.call f args).bytesLit? = none := by
  simp only [RawExpr.bytesLit?]
  split
  · next h => exact (prefix_ne (beq_iff_eq.mp h) h_prefix (not_prefix _ (by decide))).elim
  · rfl

/-- The `#bytesPrefix<n>` arm of `hoistWith`, over its three callbacks: the
width parse and its range, the arity, the dynamic-bytes check, the `bytes(v)`
unwrapping, the operand's hoist, `shapeCheck`, the byte capture, the fresh
word, the generated block and the final `uintN` conversion's hoist. It is the
production text; `hoistWith_bytesPrefix` proves it is the arm. -/
def armRun (hoist : RawExpr → ElabM (SProg C × RawExpr))
    (abiMemBytes : RawExpr → ElabM (SProg C × String))
    (elabStmtsP : List RawStmt → ElabM (SProg C))
    (f : String) (args : List RawExpr) : ElabM (SProg C × RawExpr) := do
  let some n := (f.drop 12).toNat? | throw "a fixed byte prefix needs its width"
  unless 0 < n && n ≤ 32 do throw "a fixed byte prefix needs one through 32 bytes"
  let [a] := args | throw "a fixed byte prefix takes one bytes argument"
  unless dynamicBytesExpr C (← ctx) a do
    throw "a fixed byte prefix takes bytes, not another reference type"
  let (P, a) ← hoist (operand a)
  ElabM.lift (shapeCheck C (← ctx) dynBytesRows a)
  let (Q, b) ← abiMemBytes a
  let w := toString (← freshCapture "se")
  let R ← elabStmtsP (stmts w b n)
  let (S, value) ← hoist (.call (tyName .uint (8 * n)) [.name w])
  pure (P ++ Q ++ R ++ S, value)

/-- The arm of `hoistWith` at a builtin `#bytesPrefix…` call, at its scope:
any record's run is `armRun` over the record's own callbacks. -/
theorem hoistWith_bytesPrefix (rc : ElabRec C) (f : String) (args : List RawExpr)
    (sc : ElabScope) (h_prefix : f.startsWith "#bytesPrefix" = true)
    (h_builtin : sc.funs.all (·.1 != f) = true) :
    (hoistWith C rc (.call f args)).run sc =
      (armRun C rc.hoist rc.abiMemBytes rc.elabStmtsP f args).run sc := by
  have hfold : (liftM (RawExpr.call f args).foldConst : ElabM RawExpr) =
      pure (.call f args) := rfl
  unfold hoistWith
  extract_lets
  rw [hfold]
  simp -zeta only [pure_bind]
  split
  all_goals try (rename_i heq; exact RawExpr.noConfusion heq)
  all_goals try (rename_i heq; exact (prefix_ne (RawExpr.call.inj heq).1 h_prefix (not_prefix _ (by decide))).elim)
  case h_21 => rename_i h _ _ _; exact (h f args rfl).elim
  rename_i heq
  obtain ⟨rfl, rfl⟩ := RawExpr.call.inj heq
  rw [bytesLit_none f args h_prefix]
  dsimp only
  rw [read_run]
  rw [h_builtin, h_prefix]
  rfl

omit [FreshNames] in
/-- Bind agreement at one actual state; the continuations are compared only at
the actual successful result, with its complete state and memo. -/
private theorem bind_run {β γ : Type} {x y : ElabM β} {f g : β → ElabM γ}
    {sc : ElabScope} {st : ECtx × Nat} {memo : CallMemo}
    (hx : x sc st memo = y sc st memo)
    (hf : ∀ v st' memo', y sc st memo = .ok ((v, st'), memo') →
      f v sc st' memo' = g v sc st' memo') :
    (x >>= f) sc st memo = (y >>= g) sc st memo := by
  change (do let ((v, st'), memo') ← x sc st memo; f v sc st' memo') =
    (do let ((v, st'), memo') ← y sc st memo; g v sc st' memo')
  rw [hx]
  cases h : y sc st memo with
  | error e => rfl
  | ok r =>
    rcases r with ⟨⟨v, st'⟩, memo'⟩
    exact hf v st' memo' h

omit [FreshNames] in
private theorem ctx_bind {β : Type} (g : ECtx → ElabM β)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (ctx >>= g) sc st memo = g st.1 sc st memo := rfl

omit [FreshNames] in
private theorem fresh_bind {β : Type} (base : String) (g : Var → ElabM β)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (freshCapture base >>= g) sc st memo = g (Var.fresh base st.2) sc (st.1, st.2 + 1) memo :=
  rfl

omit [FreshNames] in
private theorem throw_bind {β γ : Type} (err : String) (g : β → ElabM γ)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ((throw err : ElabM β) >>= g) sc st memo = .error err := rfl

omit [FreshNames] in
private theorem lift_bind {β γ : Type} (e : Except String β) (g : β → ElabM γ)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (ElabM.lift e >>= g) sc st memo =
      (match e with
        | .ok v => g v sc st memo
        | .error err => .error err) := by
  cases e <;> rfl

/-- A reached call hoist is the knot's own entry, below the cut. -/
theorem callHoist_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (g : String) (as : List RawExpr)
    (h_decrease : WellFoundedRelation.rel (μ (.hoist (.call g as)) sc) level) :
    (callBodyRec C (ElabV2.cut μ level k)).hoist (.call g as) sc st memo =
      (callBodyRec C k).hoist (.call g as) sc st memo := by
  change hoistWithCallbacks C _ _ _ _ sc st memo = hoistWithCallbacks C _ _ _ _ sc st memo
  simp only [hoistWithCallbacks, ElabHoist.namedStructural_call, ElabV2.cut, if_pos h_decrease]
  rfl

/-- The arm agrees for two callback triples that agree at each reached stage,
at its actual input and state, after every guard and every earlier stage. -/
theorem armRun_agree
    (H H' : RawExpr → ElabM (SProg C × RawExpr))
    (B B' : RawExpr → ElabM (SProg C × String))
    (S S' : List RawStmt → ElabM (SProg C))
    (f : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (h_operand : ∀ n a, Accepted C f args st.1 n a →
      H' (operand a) sc st memo = H (operand a) sc st memo)
    (h_bytes : ∀ n a, Accepted C f args st.1 n a →
      ∀ out stP memoP, H (operand a) sc st memo = .ok ((out, stP), memoP) →
      shapeCheck C stP.1 dynBytesRows out.2 = .ok () →
      B' out.2 sc stP memoP = B out.2 sc stP memoP)
    (h_stmts : ∀ n a, Accepted C f args st.1 n a →
      ∀ out stP memoP, H (operand a) sc st memo = .ok ((out, stP), memoP) →
      shapeCheck C stP.1 dynBytesRows out.2 = .ok () →
      ∀ bytes stB memoB, B out.2 sc stP memoP = .ok ((bytes, stB), memoB) →
      S' (stmts (toString (Var.fresh "se" stB.2)) bytes.2 n) sc (stB.1, stB.2 + 1) memoB =
        S (stmts (toString (Var.fresh "se" stB.2)) bytes.2 n) sc (stB.1, stB.2 + 1) memoB)
    (h_value : ∀ n a, Accepted C f args st.1 n a →
      ∀ out stP memoP, H (operand a) sc st memo = .ok ((out, stP), memoP) →
      shapeCheck C stP.1 dynBytesRows out.2 = .ok () →
      ∀ bytes stB memoB, B out.2 sc stP memoP = .ok ((bytes, stB), memoB) →
      ∀ R stR memoR,
      S (stmts (toString (Var.fresh "se" stB.2)) bytes.2 n) sc (stB.1, stB.2 + 1) memoB =
        .ok ((R, stR), memoR) →
      H' (.call (tyName .uint (8 * n)) [.name (toString (Var.fresh "se" stB.2))]) sc stR memoR =
        H (.call (tyName .uint (8 * n)) [.name (toString (Var.fresh "se" stB.2))]) sc stR memoR) :
    armRun C H' B' S' f args sc st memo = armRun C H B S f args sc st memo := by
  unfold armRun
  cases hn : (f.drop 12).toNat? with
  | none => rfl
  | some n =>
    by_cases hw : (decide (0 < n) && decide (n ≤ 32)) = true
    · simp only [hw, ↓reduceIte, pure_bind]
      rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · dsimp only
      · dsimp only
        rw [ctx_bind, ctx_bind]
        by_cases hd : dynamicBytesExpr C st.1 a = true
        · have acc : Accepted C f [a] st.1 n a := ⟨hn, hw, rfl, hd⟩
          simp only [hd, ↓reduceIte]
          apply bind_run (h_operand n a acc)
          intro out stP memoP hP
          rw [ctx_bind, ctx_bind, lift_bind, lift_bind]
          cases hs : shapeCheck C stP.1 dynBytesRows out.2 with
          | error err => rfl
          | ok u =>
            cases u
            apply bind_run (h_bytes n a acc out stP memoP hP hs)
            intro bytes stB memoB hB
            rw [fresh_bind, fresh_bind]
            apply bind_run (h_stmts n a acc out stP memoP hP hs bytes stB memoB hB)
            intro R stR memoR hR
            apply bind_run (h_value n a acc out stP memoP hP hs bytes stB memoB hB R stR memoR hR)
            intro _ _ _ _
            rfl
        · simp only [hd, Bool.false_eq_true, ↓reduceIte]
          rw [throw_bind, throw_bind]
      · dsimp only
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      rw [throw_bind, throw_bind]

/-- The strict decreases the arm needs after its operand: the byte capture,
when the actual hoisted operand needs one; each executed statement of the
generated block, at its actual counter; and the final `uintN` conversion.
Each is required only after every guard passed and every earlier stage
succeeded, at that stage's actual output, state and memo. -/
structure StagesBelow (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (f : String) (args : List RawExpr) : Prop where
  bytes_lt : ∀ n a, Accepted C f args st.1 n a →
    ∀ out stP memoP,
    (callBodyRec C k).hoist (operand a) sc st memo = .ok ((out, stP), memoP) →
    shapeCheck C stP.1 dynBytesRows out.2 = .ok () →
    hashBytesNeedsCapture C out.2 stP →
    WellFoundedRelation.rel (μ (.stmt (.declMemory (.named "bytes")
      (toString (Var.fresh "mv" stP.2)) (some out.2))) sc) level
  stmts_lt : ∀ n a, Accepted C f args st.1 n a →
    ∀ out stP memoP,
    (callBodyRec C k).hoist (operand a) sc st memo = .ok ((out, stP), memoP) →
    shapeCheck C stP.1 dynBytesRows out.2 = .ok () →
    ∀ bytes stB memoB,
    abiMemBytesWith C (fun s => k (.stmt s)) out.2 sc stP memoP =
      .ok ((bytes, stB), memoB) →
    HoistEncodeConditional.StmtsBelow μ level k sc
      (stmts (toString (Var.fresh "se" stB.2)) bytes.2 n) (stB.1, stB.2 + 1) memoB
  value_lt : ∀ n a, Accepted C f args st.1 n a →
    ∀ out stP memoP,
    (callBodyRec C k).hoist (operand a) sc st memo = .ok ((out, stP), memoP) →
    shapeCheck C stP.1 dynBytesRows out.2 = .ok () →
    ∀ bytes stB memoB,
    abiMemBytesWith C (fun s => k (.stmt s)) out.2 sc stP memoP =
      .ok ((bytes, stB), memoB) →
    ∀ R stR memoR,
    elabStmtsPWith C (fun s => k (.stmt s))
      (stmts (toString (Var.fresh "se" stB.2)) bytes.2 n) sc (stB.1, stB.2 + 1) memoB =
      .ok ((R, stR), memoR) →
    WellFoundedRelation.rel (μ (.hoist (.call (tyName .uint (8 * n))
      [.name (toString (Var.fresh "se" stB.2))])) sc) level

/-- The arm's agreement, once the operand's own hoist agrees at the actual
initial state; every later callback agreement is derived from `StagesBelow`. -/
private theorem cut_run_of_operand (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (f : String) (args : List RawExpr)
    (h_prefix : f.startsWith "#bytesPrefix" = true)
    (h_builtin : sc.funs.all (·.1 != f) = true)
    (h_operand : ∀ n a, Accepted C f args st.1 n a →
      (callBodyRec C (ElabV2.cut μ level k)).hoist (operand a) sc st memo =
        (callBodyRec C k).hoist (operand a) sc st memo)
    (h_stages : StagesBelow C μ level k sc st memo f args) :
    hoistWith C (callBodyRec C (ElabV2.cut μ level k)) (.call f args) sc st memo =
      hoistWith C (callBodyRec C k) (.call f args) sc st memo := by
  change ReaderT.run (hoistWith C _ (.call f args)) sc st memo =
    ReaderT.run (hoistWith C _ (.call f args)) sc st memo
  rw [hoistWith_bytesPrefix C _ f args sc h_prefix h_builtin,
    hoistWith_bytesPrefix C _ f args sc h_prefix h_builtin]
  apply armRun_agree
  · exact h_operand
  · intro n a acc out stP memoP hP hs
    exact hashBytes_cut_run C μ level k sc stP memoP out.2
      (h_stages.bytes_lt n a acc out stP memoP hP hs)
  · intro n a acc out stP memoP hP hs bytes stB memoB hB
    exact HoistEncodeConditional.stmts_cut_run μ level k sc _ _ _
      (h_stages.stmts_lt n a acc out stP memoP hP hs bytes stB memoB hB)
  · intro n a acc out stP memoP hP hs bytes stB memoB hB R stR memoR hR
    exact callHoist_cut_run C μ level k sc stR memoR _ _
      (h_stages.value_lt n a acc out stP memoP hP hs bytes stB memoB hB R stR memoR hR)

/-- **Cut agreement for the `#bytesPrefix<n>` arm.** The cut and full knots
give the same complete result (error, program, value, fresh names, context,
counter and memo) at any reader scope and complete state, given strict
decreases only at the reached callbacks: every site the operand's own
structural hoist reaches from the actual initial state, and `StagesBelow`.
A refusal (width, range, arity or dynamic-bytes check) reaches no callback. -/
theorem bytesPrefixHoist_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (f : String) (args : List RawExpr)
    (h_prefix : f.startsWith "#bytesPrefix" = true)
    (h_builtin : sc.funs.all (·.1 != f) = true)
    (h_operand_decrease : ∀ n a, Accepted C f args st.1 n a → ∀ site,
      DecodeReached k (fun K => (callBodyRec C K).hoist (operand a)) sc st memo site →
      WellFoundedRelation.rel (μ site.entry site.scope) level)
    (h_stages : StagesBelow C μ level k sc st memo f args) :
    hoistWith C (callBodyRec C (ElabV2.cut μ level k)) (.call f args) sc st memo =
      hoistWith C (callBodyRec C k) (.call f args) sc st memo :=
  cut_run_of_operand C μ level k sc st memo f args h_prefix h_builtin
    (fun n a acc => (decodeActualHoist_cut_run C μ level k (operand a) sc st memo
      (h_operand_decrease n a acc)).symm) h_stages

/-- When the operand is itself a call, its hoist is one direct knot entry:
its single strict decrease replaces the reached-site premise. -/
theorem bytesPrefixHoist_callOperand_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (f : String) (args : List RawExpr)
    (h_prefix : f.startsWith "#bytesPrefix" = true)
    (h_builtin : sc.funs.all (·.1 != f) = true)
    (h_operand_decrease : ∀ n a, Accepted C f args st.1 n a →
      ∃ g as, operand a = .call g as ∧
        WellFoundedRelation.rel (μ (.hoist (.call g as)) sc) level)
    (h_stages : StagesBelow C μ level k sc st memo f args) :
    hoistWith C (callBodyRec C (ElabV2.cut μ level k)) (.call f args) sc st memo =
      hoistWith C (callBodyRec C k) (.call f args) sc st memo := by
  apply cut_run_of_operand C μ level k sc st memo f args h_prefix h_builtin _ h_stages
  intro n a acc
  obtain ⟨g, as, hop, hlt⟩ := h_operand_decrease n a acc
  rw [hop]
  exact callHoist_cut_run C μ level k sc st memo g as hlt

/-- A refused prefix (unparsed width, width outside `1..32`, other arity, or
an argument that is not dynamic bytes) agrees with no decrease at all, even
at the empty cut, and keeps its exact error. -/
theorem bytesPrefixHoist_refusal_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (f : String) (args : List RawExpr)
    (h_prefix : f.startsWith "#bytesPrefix" = true)
    (h_builtin : sc.funs.all (·.1 != f) = true)
    (h_refused : ∀ n a, ¬Accepted C f args st.1 n a) :
    hoistWith C (callBodyRec C (ElabV2.cut μ level k)) (.call f args) sc st memo =
      hoistWith C (callBodyRec C k) (.call f args) sc st memo :=
  cut_run_of_operand C μ level k sc st memo f args h_prefix h_builtin
    (fun n a acc => (h_refused n a acc).elim)
    ⟨fun n a acc => (h_refused n a acc).elim, fun n a acc => (h_refused n a acc).elim,
      fun n a acc => (h_refused n a acc).elim⟩

/-- An accepted prefix whose operand hoist fails returns that exact error:
no later callback is reached. -/
theorem armRun_operand_error
    (H : RawExpr → ElabM (SProg C × RawExpr))
    (B : RawExpr → ElabM (SProg C × String))
    (S : List RawStmt → ElabM (SProg C))
    (f : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (n : Nat) (a : RawExpr) (err : String)
    (acc : Accepted C f args st.1 n a)
    (h : H (operand a) sc st memo = .error err) :
    armRun C H B S f args sc st memo = .error err := by
  obtain ⟨hn, hw, rfl, hd⟩ := acc
  unfold armRun
  simp only [hn, hw, ↓reduceIte, pure_bind]
  rw [ctx_bind]
  simp only [hd, ↓reduceIte]
  change (do
    let ((v, st'), memo') ← H (operand a) sc st memo
    _) = _
  rw [h]
  rfl

end Solidity.ElabAgree.HoistBytesPrefix
