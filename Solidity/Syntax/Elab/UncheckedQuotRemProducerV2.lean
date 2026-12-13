import Solidity.Syntax.Elab.UncheckedEntryV2
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws
import Solidity.Correctness.Elab.KnotStable.HoistConversionConditional

/-!
Unchecked quotient/remainder producer v2 — candidate under review.
This additive prerequisite is unapproved and unfrozen. Adoption is separate; existing bodies, Source semantics, accepted-input
obligations and goals remain unchanged.
`callbackRecord` reuses closed bodies. `hoistDepth` exposes call layers, retaining
public v1 at depth zero; the ordinary call-return boundary also remains v1.
`hoistDepth_conversion` retains complete results but its LOCAL selector hypothesis
and sufficient depth must be derived for every reached generated cast, including
enum precedence. No unavailable partial-v1 equation or parent premise is asserted.
`step` selects same-typed plain integer locals by raw ECtx lookup, widths 8..256 divisible by 8,
both signs and all aliases. Production must relate raw lookup to intrinsic
NCtx lookup, including distinct spellings parsed to the same variable.
Arithmetic.quotientBlock's three identity conversions
are the intended conversion family; mixed-width promotion needs separate laws.
Selected unchecked assignments use closed bodies and divisor guards. Nonselected
arms retain public hoisting; statement callbacks recurse only at smaller ranks.
Coverage remains to prove for blocks, branches, loops, generated callbacks and
nested checked/unchecked regions, retaining both unchecked and overflow fields.
The entry keeps prepareEntry and caller-mode wrapping for this partial delivery. Its inherited signed
loop admission mismatch remains a separate prerequisite and original parent
obligation, with no exclusion. Fallback proves neither acceptance nor coverage.
`Receipt` requires the actual public full run (program, locals/counter, CallMemo)
and actual SProg.chain/final context. `receipt_uint_quotrem` derives unsigned
existence and exact chaining from actual raw/intrinsic lookups at every supported
common width, permitting coincident slots. Their Source/placement correspondence
remains open. `receipt_int_rem` similarly derives signed remainder production.
Signed division must still derive captures and assignment without assumed emission,
Source success, nonzero divisors, distinct destinations, producer agreement or
knot stability. Mapping preserves full elaboration results relative to the closed
action, not execution correctness. Signed captures require actual embeddings,
capture values, original-variable/frame preservation and complete failure states.
Frozen same-context simulations cannot erase captures. Frozen Checker receipt and
ProductionV2 linkage retaining Accepted/SameInput remains separate consumer work.
`guardStmt` is nonrecursive and retains 0x12 order; dropping 0x11 touches still
requires generated-family safety. Use existing divPG/panicStmt, not wholesale
withPanics. Prove exact zero payloads, successes, signed minimum divided by -1 including width256,
operand order, aliases and complete states/results, separating both memo fields
from execution state. Unsigned public controls cover both operators at every
supported width, including zero and destination/divisor aliases, on fixed initial
frames. General runtime laws, signed division/minimum-quotient controls and nesting remain unfinished,
as do renewed owner review, unconditional preservation, unchanged gates, launch authorization
and a validated handoff.
Preserve diagnostic 8aa48110c80e292dbbc6ef8fcf50f65af6dc3775: external uint256
quotient/remainder at17/0 yields empty target revert versus Source divZero panic.
Quoted execution is checked, not public receipt or goal refutation. Missing historical
evidence is UNVERIFIABLE, nonblocking; no goal completion is claimed.
-/

namespace Solidity.UncheckedQuotRemProducerV2

variable (C : Contract) [FreshNames]

/-- The actual raw-name width query, including all source metadata rows. -/
theorem raw_name_type (Γ : ECtx) (x : String) (p : PrimTy) (n : Nat)
    (rows : List (String × Nat)) (found : Semantics.lookupBy x Γ = some (.val p n rows)) :
    intTyOf C Γ (.name x) = some (p, n) := by
  change (match Semantics.lookupBy x Γ with
    | some (.val p n _) => some (p, n)
    | some _ => some (.uint, 256)
    | none => match C.rootType x with
      | some (.prim p) => some (p, (Semantics.lookupBy x C.widths).getD 256)
      | _ => some (.uint, 256)) = _
  rw [found]

/-- Named unsigned quotient/remainder survives the real narrowing pass at
any common width. These are raw width-lookup facts, not intrinsic slot facts. -/
theorem narrow_uint_quotrem (unc : Bool) (Γ : ECtx) (rem : Bool) (a b : String) (n : Nat)
    (ha : Semantics.lookupBy a Γ = some (.val .uint n))
    (hb : Semantics.lookupBy b Γ = some (.val .uint n)) :
    narrowPure C unc Γ (.binop (if rem then .mod else .div) (.name a) (.name b)) =
      .ok (.binop (if rem then .mod else .div) (.name a) (.name b)) := by
  have ta := raw_name_type C Γ a .uint n [] ha
  have tb := raw_name_type C Γ b .uint n [] hb
  have ty : intTyOf C Γ (.binop (if rem then .mod else .div) (.name a) (.name b)) =
      some (.uint, n) := by
    cases rem <;>
      change joinIT (intTyOf C Γ (.name a)) (intTyOf C Γ (.name b)) = _
    all_goals simp only [ta, tb, joinIT, Nat.max_self]
  have la : (RawExpr.name a).litVal? = none := rfl
  have lb : (RawExpr.name b).litVal? = none := rfl
  simp only [narrowPure_binop, narrowPure_other, pure_bind]
  unfold narrowWrapNode
  simp only [ty]
  cases rem <;> by_cases hn : 256 ≤ n <;>
    simp [hn, la, lb] <;> rfl

/-- Exact existing signed narrowing output, for both modes and operators.
This derives raw casts, not their selection, captures, execution or public receipt. -/
theorem narrow_int_quotrem (unc rem : Bool) (Γ : ECtx) (a b : String) (n : Nat)
    (ha : Semantics.lookupBy a Γ = some (.val .int n))
    (hb : Semantics.lookupBy b Γ = some (.val .int n)) :
    narrowPure C unc Γ (.binop (if rem then .mod else .div) (.name a) (.name b)) =
      .ok (if unc && !rem then
        if n < 256 then
          .call (tyName .int n) [.binop .div (.call "int" [.name a]) (.call "int" [.name b])]
        else
          .call "int" [.binop .mulW
            (.call "uint" [.binop .div (.name a)
              (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
                (.unop .neg (.name b)) (.name b))])
            (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
              (.num (2 ^ 256 - 1)) (.num 1))]
        else .binop (if rem then .mod else .div) (.name a) (.name b)) := by
  have ta := raw_name_type C Γ a .int n [] ha
  have tb := raw_name_type C Γ b .int n [] hb
  have ty : intTyOf C Γ (.binop (if rem then .mod else .div) (.name a) (.name b)) =
      some (.int, n) := by
    cases rem <;> change joinIT (intTyOf C Γ (.name a)) (intTyOf C Γ (.name b)) = _
    all_goals simp only [ta, tb, joinIT, Nat.max_self]
  simp only [narrowPure_binop, narrowPure_other, pure_bind]
  unfold narrowWrapNode
  simp only [ty]
  cases unc <;> cases rem <;> by_cases hn : n < 256
  all_goals first
    | have hg : ¬256 ≤ n := by omega
    | have hg : 256 ≤ n := by omega
  all_goals simp [hn, hg, RawExpr.litVal?, RawExpr.hasIncDec, RawExpr.any] <;> rfl

/-- Unsigned quotient/remainder has no post-narrowing code and retains the full elaboration state. -/
theorem narrowPost_uint_quotrem (Γ : ECtx) (d a b : String) (n k : Nat) (rem : Bool)
    (rd ra rb : List (String × Nat))
    (hd : Semantics.lookupBy d Γ = some (.val .uint n rd))
    (ha : Semantics.lookupBy a Γ = some (.val .uint n ra))
    (hb : Semantics.lookupBy b Γ = some (.val .uint n rb)) (sc : ElabScope) (memo : CallMemo) :
    narrowPost C (.name d) (.binop (if rem then .mod else .div) (.name a) (.name b))
      sc (Γ, k) memo = .ok (([], (Γ, k)), memo) := by
  have tr : intTyOf C Γ (.binop (if rem then .mod else .div) (.name a) (.name b)) =
      some (.uint, n) := by
    cases rem <;> change joinIT (intTyOf C Γ (.name a)) (intTyOf C Γ (.name b)) = _
    all_goals simp only [raw_name_type C Γ a .uint n ra ha,
      raw_name_type C Γ b .uint n rb hb, joinIT, Nat.max_self]
  have lit : (RawExpr.binop (if rem then .mod else .div) (.name a) (.name b)).litVal? = none := rfl
  have fit : fitCheck C Γ .uint n (.binop (if rem then .mod else .div) (.name a) (.name b)) =
      .ok () := by
    simp [fitCheck, lit, tr, Nat.lt_irrefl]; rfl
  have cn : checkedNarrow? C Γ (.binop (if rem then .mod else .div) (.name a) (.name b)) =
      none := by
    simp only [checkedNarrow?, tr]
    cases rem <;> simp
  have hc {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) sc (Γ, k) memo = f Γ sc (Γ, k) memo := rfl
  unfold narrowPost
  simp only [hc, raw_name_type C Γ d .uint n rd hd, fit, cn, tr]
  rfl

/-- Signed remainder has no postlude, retaining complete elaboration state.
This does not assert the same for signed division. -/
theorem narrowPost_int_rem (Γ : ECtx) (d a b : String) (n k : Nat)
    (rd ra rb : List (String × Nat))
    (hd : Semantics.lookupBy d Γ = some (.val .int n rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra))
    (hb : Semantics.lookupBy b Γ = some (.val .int n rb)) (sc : ElabScope) (memo : CallMemo) :
    narrowPost C (.name d) (.binop .mod (.name a) (.name b))
      sc (Γ, k) memo = .ok (([], (Γ, k)), memo) := by
  have tr : intTyOf C Γ (.binop .mod (.name a) (.name b)) =
      some (.int, n) := by
    change joinIT (intTyOf C Γ (.name a)) (intTyOf C Γ (.name b)) = _
    all_goals simp only [raw_name_type C Γ a .int n ra ha,
      raw_name_type C Γ b .int n rb hb, joinIT, Nat.max_self]
  have lit : (RawExpr.binop .mod (.name a) (.name b)).litVal? = none := rfl
  have fit : fitCheck C Γ .int n (.binop .mod (.name a) (.name b)) =
      .ok () := by
    simp [fitCheck, lit, tr, Nat.lt_irrefl]; rfl
  have cn : checkedNarrow? C Γ (.binop .mod (.name a) (.name b)) =
      none := by
    simp only [checkedNarrow?, tr]
    simp
  have hc {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) sc (Γ, k) memo = f Γ sc (Γ, k) memo := rfl
  unfold narrowPost
  simp only [hc, raw_name_type C Γ d .int n rd hd, fit, cn, tr]
  rfl

/-- Intrinsic name synthesis follows its actual typed slot, without a
spelling-injectivity or destination/operand-distinctness requirement. -/
theorem name_synth (Γ : NCtx) (x : String) (p : PrimTy) (i : Idx Γ.ctx (.val p))
    (ht : Γ.lookupTy (Var.ofName x) = some (.val p))
    (hi : Γ.idx (Var.ofName x) (.val p) = .ok i) :
    synth C Γ (.name x) = .ok (.val p (.simple (.local i))) := by
  rw [synth]
  simp only [ht, hi, bind, Except.bind]
  rfl

/-- Name checking retains the selected intrinsic slot and primitive type. -/
theorem name_check (Γ : NCtx) (x : String) (p : PrimTy) (i : Idx Γ.ctx (.val p))
    (ht : Γ.lookupTy (Var.ofName x) = some (.val p))
    (hi : Γ.idx (Var.ofName x) (.val p) = .ok i) :
    check C Γ p (.name x) = .ok (.simple (.local i)) := by
  rw [check, checkVia, name_synth C Γ x p i ht hi]
  simp only [bind, Except.bind, TExpr.toVal?, ↓reduceDIte]
  rfl
  all_goals intros; contradiction

/-- The actual checker emits unsigned quotient/remainder on the selected
intrinsic operand slots. The slots may coincide. Raw width facts are separate. -/
theorem uint_quotrem_check (Γ : NCtx) (rem : Bool) (a b : String)
    (ia ib : Idx Γ.ctx (.val .uint))
    (hta : Γ.lookupTy (Var.ofName a) = some (.val .uint))
    (hia : Γ.idx (Var.ofName a) (.val .uint) = .ok ia)
    (htb : Γ.lookupTy (Var.ofName b) = some (.val .uint))
    (hib : Γ.idx (Var.ofName b) (.val .uint) = .ok ib) :
    check C Γ .uint (.binop (if rem then .mod else .div) (.name a) (.name b)) =
      .ok (.binop (if rem then .mod else .div) (by cases rem <;> rfl)
        (by cases rem <;> rfl) (.simple (.local ia)) (.simple (.local ib))) := by
  have sa := name_synth C Γ a .uint ia hta hia
  have ca := name_check C Γ a .uint ia hta hia
  have cb := name_check C Γ b .uint ib htb hib
  have hc (op : BinOp) : (RawExpr.binop op (.name a) (.name b)).constRat? = none := rfl
  cases rem <;> rw [check]
  all_goals first
    | change checkVia C Γ .uint (.binop .div (.name a) (.name b)) = _
    | change checkVia C Γ .uint (.binop .mod (.name a) (.name b)) = _
  all_goals
    rw [checkVia, synth]
    simp only [hc, RawExpr.isLit, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      pure_bind, bind, Except.bind, sa, TExpr.toVal?]
    simp only [ca, cb]
    rfl
  all_goals intros; contradiction

/-- Intrinsic signed quotient/remainder checking on the actual local slots.
This checks the value; signed quotient rewriting and capture placement are separate. -/
theorem int_quotrem_check (Γ : NCtx) (rem : Bool) (a b : String)
    (ia ib : Idx Γ.ctx (.val .int))
    (hta : Γ.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.idx (Var.ofName a) (.val .int) = .ok ia)
    (htb : Γ.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.idx (Var.ofName b) (.val .int) = .ok ib) :
    check C Γ .int (.binop (if rem then .mod else .div) (.name a) (.name b)) =
      .ok (.binop (if rem then .mod else .div) (by cases rem <;> rfl)
        (by cases rem <;> rfl) (.simple (.local ia)) (.simple (.local ib))) := by
  have sa := name_synth C Γ a .int ia hta hia
  have ca := name_check C Γ a .int ia hta hia
  have cb := name_check C Γ b .int ib htb hib
  have hc (op : BinOp) : (RawExpr.binop op (.name a) (.name b)).constRat? = none := rfl
  cases rem <;> rw [check]
  all_goals first
    | change checkVia C Γ .int (.binop .div (.name a) (.name b)) = _
    | change checkVia C Γ .int (.binop .mod (.name a) (.name b)) = _
  all_goals
    rw [checkVia, synth]
    simp only [hc, RawExpr.isLit, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      pure_bind, bind, Except.bind, sa, TExpr.toVal?]
    simp only [ca, cb]
    rfl
  all_goals intros; contradiction

/-- Actual unsigned assignment-arm emission, retaining every elaboration state field.
Raw width and intrinsic slot facts remain separate obligations of public placement. -/
theorem uint_quotrem_assignment (Γ : ECtx) (d a b : String) (n k : Nat) (rem : Bool)
    (rd ra rb : List (String × Nat))
    (hd : Semantics.lookupBy d Γ = some (.val .uint n rd))
    (ha : Semantics.lookupBy a Γ = some (.val .uint n ra))
    (hb : Semantics.lookupBy b Γ = some (.val .uint n rb))
    (id ia ib : Idx Γ.toNCtx.ctx (.val .uint))
    (htd : Γ.toNCtx.lookupTy (Var.ofName d) = some (.val .uint))
    (hid : Γ.toNCtx.idx (Var.ofName d) (.val .uint) = .ok id)
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .uint))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .uint) = .ok ia)
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .uint))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .uint) = .ok ib)
    (rc : ElabRec C) (sc : ElabScope) (memo : CallMemo) :
    elabStmt1With C rc (.assign (.name d)
      (.binop (if rem then .mod else .div) (.name a) (.name b))) sc (Γ, k) memo =
      .ok (([SStmt.of Γ.toNCtx (.assignLocal id
        (.binop (if rem then .mod else .div) (by cases rem <;> rfl)
          (by cases rem <;> rfl) (.simple (.local ia)) (.simple (.local ib))))],
        (Γ, k)), memo) := by
  have run_bind {α β : Type} (x : ElabM α) (f : α → ElabM β) :
      (x >>= f) sc (Γ, k) memo =
        (do let ((v, st), m) ← x sc (Γ, k) memo; f v sc st m) := rfl
  have bind_ok {α β : Type} (x : α) (f : α → Except String β) :
      (Except.ok x >>= f) = f x := rfl
  have hg : (get : ElabM (ECtx × Nat)) sc (Γ, k) memo =
      .ok (((Γ, k), (Γ, k)), memo) := rfl
  have hp {α : Type} (x : α) :
      (pure x : ElabM α) sc (Γ, k) memo = .ok ((x, (Γ, k)), memo) := rfl
  have lift_ok {α : Type} (x : α) : ElabM.lift (.ok x) = (pure x : ElabM α) := rfl
  have post := narrowPost_uint_quotrem C Γ d a b n k rem rd ra rb hd ha hb sc memo
  have hs := name_synth C Γ.toNCtx d .uint id htd hid
  have hq := uint_quotrem_check C Γ.toNCtx rem a b ia ib hta hia htb hib
  unfold elabStmt1With
  simp only [run_bind, post, bind_ok]
  simp only [synthM, nctx, pure_bind, run_bind, hg, bind_ok, hs,
    lift_ok, hp, checkIn, hq]
  rfl

/-- Assemble existing bodies around explicit expression and statement callbacks.
The ordinary call-return boundary remains the unchanged public producer. -/
def callbackRecord (h : RawExpr → ElabM (SProg C × RawExpr))
    (stmt : RawStmt → ElabM (SProg C)) : ElabRec C :=
  elabRecWithProducers C
    (elabRecWithCallbacks C h stmt (@Solidity.elabCallRet C _))
    (panicProducerWithCallbacks C stmt (@Solidity.elabCallRet C _))

/-- Transparent call layers around the existing structural hoister. Exhaustion
uses the existing producer at depth zero; this is not an acceptance theorem
for the whole route. No equality with partial v1
is asserted; selected-kernel proofs must show that its fallback is not used. -/
def hoistDepth (stmt : RawStmt → ElabM (SProg C)) :
    Nat → RawExpr → ElabM (SProg C × RawExpr)
  | 0 => Solidity.hoist C
  | n + 1 => hoistWithCallbacks C
      (hoistWith C (callbackRecord C (hoistDepth stmt n) stmt))
      stmt (@Solidity.elabCallRet C _)

/-- The budget is read after the existing preprocessing, from the expression
actually passed to hoisting. Primitive casts still use the original arm. -/
def hoist (stmt : RawStmt → ElabM (SProg C)) (e : RawExpr) :
    ElabM (SProg C × RawExpr) := hoistDepth C stmt (e.nodes + 1) e

theorem hoist_name (stmt : RawStmt → ElabM (SProg C)) (x : String) :
    hoist C stmt (.name x) = pure ([], .name x) := rfl

theorem hoistTop_quotrem (stmt : RawStmt → ElabM (SProg C))
    (Γ : ECtx) (a b : String) (rem : Bool) (sc : ElabScope) (k : Nat) (memo : CallMemo) :
    hoistTopWith C (hoist C stmt) (.binop (if rem then .mod else .div) (.name a) (.name b))
      sc (Γ, k) memo =
      .ok ((([], .binop (if rem then .mod else .div) (.name a) (.name b)), (Γ, k)), memo) := by
  have read_run {α : Type} (f : ElabScope → ElabM α) :
      ((read : ElabM ElabScope) >>= f) sc (Γ, k) memo = f sc sc (Γ, k) memo := rfl
  have ctx_run {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) sc (Γ, k) memo = f Γ sc (Γ, k) memo := rfl
  have hn (x : String) : hasNarrow C Γ (.name x) = false := by
    simp [hasNarrow, RawExpr.any, checkedNarrow?]
  have hf : (liftM (RawExpr.binop (if rem then .mod else .div) (.name a) (.name b)).foldConst :
      ElabM RawExpr) = pure (.binop (if rem then .mod else .div) (.name a) (.name b)) := by
    cases rem <;> rfl
  simp only [hoistTopWith, hf, pure_bind]
  cases rem
  all_goals
    simp only [read_run, ctx_run, BinOp.shortCircuits, Bool.false_eq_true, ↓reduceIte]
    cases order : C.evalOrder.binaryLeftToRight <;>
      simp only [hoistBinopWith, hoistPairWith, order, Bool.false_eq_true, ↓reduceIte,
        hoist_name, pure_bind]
    all_goals
      simp [powerDataNeeded, captureBefore, hn, read_run, ctx_run,
        RawExpr.hasIncDec, RawExpr.any]
      rfl

/-- Actual assignment hoisting for named quotient/remainder, with no captures.
Only destination synthesis is inspected by the assignment-shape callback. -/
theorem hoistStmt_quotrem (stmt : RawStmt → ElabM (SProg C))
    (Γ : ECtx) (d a b : String) (rem : Bool) (p : PrimTy)
    (id : Idx Γ.toNCtx.ctx (.val p))
    (htd : Γ.toNCtx.lookupTy (Var.ofName d) = some (.val p))
    (hid : Γ.toNCtx.idx (Var.ofName d) (.val p) = .ok id)
    (sc : ElabScope) (k : Nat) (memo : CallMemo) :
    (callbackRecord C (hoist C stmt) stmt).hoistStmt
      (.assign (.name d) (.binop (if rem then .mod else .div) (.name a) (.name b)))
      sc (Γ, k) memo = .ok ((([], .assign (.name d)
        (.binop (if rem then .mod else .div) (.name a) (.name b))), (Γ, k)), memo) := by
  change (do let _ ← nctx
             hoistAssignWith C (hoist C stmt) (.name d)
               (.binop (if rem then .mod else .div) (.name a) (.name b))) _ _ _ = _
  simp only [nctx, bind_assoc, pure_bind]
  unfold hoistAssignWith
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let type ← Lean.Meta.deltaExpand (← goal.getType)
      (fun n => n.toString.endsWith ".hoistAssignPartsWith")
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
  simp only [RawExpr.hasIncDec, RawExpr.any, ↓reduceIte, pure_bind, bind_assoc, hoist_name]
  have run_bind {α β : Type} (x : ElabM α) (f : α → ElabM β) sc st m :
      (x >>= f) sc st m = (do let ((v, st'), m') ← x sc st m; f v sc st' m') := rfl
  have hg (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
      (get : ElabM (ECtx × Nat)) sc st m = .ok ((st, st), m) := rfl
  have hn (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
      nctx sc st m = .ok ((st.1.toNCtx, st), m) := rfl
  have bind_ok {α β : Type} (x : α) (f : α → Except String β) :
      (Except.ok x >>= f) = f x := rfl
  have hs := name_synth C Γ.toNCtx d p id htd hid
  simp only [run_bind, hg, hoistTop_quotrem, hn, bind_ok, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let type ← Lean.Meta.deltaExpand (← goal.getType)
      (fun n => n.toString.endsWith ".hoistAssignPartsWith.shape")
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
  simp only [hs]
  rfl

/-- Internal preprocessing factorization. The hoist premise is discharged by
`hoistStmt_quotrem` for the actual candidate callbacks; it is not a receipt premise. -/
theorem preprocess_uint_quotrem (rc : ElabRec C) (Γ : ECtx) (d a b : String)
    (n k : Nat) (rem : Bool) (sc : ElabScope) (memo : CallMemo)
    (hd : Semantics.lookupBy d Γ = some (.val .uint n))
    (ha : Semantics.lookupBy a Γ = some (.val .uint n))
    (hb : Semantics.lookupBy b Γ = some (.val .uint n))
    (hh : rc.hoistStmt (.assign (.name d)
      (.binop (if rem then .mod else .div) (.name a) (.name b))) sc (Γ, k) memo =
      .ok ((([], .assign (.name d)
        (.binop (if rem then .mod else .div) (.name a) (.name b))), (Γ, k)), memo)) :
    elabStmtPWith C rc (.assign (.name d)
      (.binop (if rem then .mod else .div) (.name a) (.name b))) sc (Γ, k) memo =
      rc.elabStmt1 (.assign (.name d)
        (.binop (if rem then .mod else .div) (.name a) (.name b))) sc (Γ, k) memo := by
  let raw := RawStmt.assign (.name d)
    (.binop (if rem then .mod else .div) (.name a) (.name b))
  have fuel (e : RawExpr) : ∃ q, RawExpr.mapMSlack + e.fuel = (q + 1) + 1 := by
    refine ⟨RawExpr.mapMSlack + e.fuel - 2, ?_⟩
    unfold RawExpr.mapMSlack
    omega
  have on (fs : List (Name × FunDecl)) (x : String) :
      RawExpr.orderNamed fs (.name x) = .ok (.name x) := by
    unfold RawExpr.orderNamed RawExpr.mapM
    obtain ⟨q, hq⟩ := fuel (.name x)
    rw [hq]; rfl
  have ob (fs : List (Name × FunDecl)) (op : BinOp) :
      RawExpr.orderNamed fs (.binop op (.name a) (.name b)) =
        .ok (.binop op (.name a) (.name b)) := by
    unfold RawExpr.orderNamed RawExpr.mapM
    obtain ⟨q, hq⟩ := fuel (.binop op (.name a) (.name b))
    rw [hq]; rfl
  have ordered (fs : List (Name × FunDecl)) : raw.mapExprsM (RawExpr.orderNamed fs) = .ok raw := by
    simp only [raw, RawStmt.mapExprsM, on, ob]
    rfl
  have functions : raw.mapExprsM (fnPure C Γ) = .ok raw := by
    simp [raw, RawStmt.mapExprsM, fnPure_binop, fnPure_other]
    rfl
  have bd : bytesOf? C Γ (.name d) = none := by
    simp [bytesOf?_name, hd, localBytes?, LocalTy.shape, Semantics.lookupBy]
  have bytes : bytesStmt C Γ raw = .ok raw := by
    cases rem <;> simp [bytesStmt, raw, RawStmt.mapExprsM, bytesPure_binop,
      bytesPure_other, bd, toBytesAt?] <;> rfl
  have narrowed (unc : Bool) : raw.mapExprsM (narrowPure C unc Γ) = .ok raw := by
    simp only [raw, RawStmt.mapExprsM, narrowPure_other,
      narrow_uint_quotrem C unc Γ rem a b n ha hb, pure_bind]
    rfl
  have wp (x : String) (hx : Semantics.lookupBy x Γ = some (.val .uint n)) :
      widthPath? C Γ (.name x) = none := by simp [widthPath?, hx]
  have wd := wp d hd
  have ua : narrowWhole C Γ (.name a) = false := by simp [narrowWhole, placeShape, wp a ha]
  have ub : narrowWhole C Γ (.name b) = false := by simp [narrowWhole, placeShape, wp b hb]
  have ud : narrowWhole C Γ (.name d) = false := by simp [narrowWhole, placeShape, wd]
  have read_run {α : Type} (f : ElabScope → ElabM α) :
      ((read : ElabM ElabScope) >>= f) sc (Γ, k) memo = f sc sc (Γ, k) memo := rfl
  have ctx_run {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) sc (Γ, k) memo = f Γ sc (Γ, k) memo := rfl
  have ctx_value : ctx sc (Γ, k) memo = .ok ((Γ, (Γ, k)), memo) := rfl
  have lift_ok {α : Type} (x : α) : ElabM.lift (.ok x) = (pure x : ElabM α) := rfl
  have bind_ok {α β : Type} (x : α) (f : α → Except String β) :
      (Except.ok x >>= f) = f x := rfl
  have run_bind {α β : Type} (x : ElabM α) (f : α → ElabM β) sc st m :
      (x >>= f) sc st m = (do let ((v, st'), m') ← x sc st m; f v sc st' m') := rfl
  change elabStmtPWith C rc raw sc (Γ, k) memo = rc.elabStmt1 raw sc (Γ, k) memo
  unfold elabStmtPWith
  simp only [raw, pure_bind, Bool.false_eq_true, ↓reduceIte]
  dsimp only [raw] at ordered functions bytes narrowed
  simp only [read_run, ordered, lift_ok, pure_bind]
  simp only [read_run, ctx_run, pure_bind, functions, bytes, lift_ok, ite_self]
  simp only [Bool.false_eq_true, ↓reduceIte, ctx_run, wd, Option.any]
  simp only [RawStmt.exprs, List.map_cons, List.map_nil, List.forIn_cons,
    List.forIn_nil, Bool.false_eq_true, ↓reduceIte, narrowWholeUse?_name,
    narrowWholeUse?_binop, ud, ua, ub, Option.orElse, pure_bind,
    read_run, ctx_run, narrowed, lift_ok, bind_pure_comp]
  simp only [run_bind, hh, bind_ok]
  simp only [ctx_value, bind_ok, wd, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, bind_pure]

/-- A transparent selected statement body. Recursive statement callbacks are
explicit; this helper takes the recursive dispatcher as a callback. -/
def closedStmtPWith (stmt : RawStmt → ElabM (SProg C)) (s : RawStmt) :
    ElabM (SProg C) :=
  elabStmtPClosedWith C (callbackRecord C (hoist C stmt) stmt) s

/-- Full-action linkage to the existing closed body, with no output premise. -/
theorem closedStmtPWith_eq (stmt : RawStmt → ElabM (SProg C)) (s : RawStmt) :
    closedStmtPWith C stmt s =
      elabStmtPClosedWith C (callbackRecord C (hoist C stmt) stmt) s := rfl

/-- The selected closed body reaches its real assignment arm, without
unfolding the recursive statement callback or assuming an emitted program. -/
theorem closed_uint_quotrem (stmt : RawStmt → ElabM (SProg C))
    (Γ : ECtx) (d a b : String) (n k : Nat) (rem : Bool) (sc : ElabScope) (memo : CallMemo)
    (hd : Semantics.lookupBy d Γ = some (.val .uint n))
    (ha : Semantics.lookupBy a Γ = some (.val .uint n))
    (hb : Semantics.lookupBy b Γ = some (.val .uint n))
    (id : Idx Γ.toNCtx.ctx (.val .uint))
    (htd : Γ.toNCtx.lookupTy (Var.ofName d) = some (.val .uint))
    (hid : Γ.toNCtx.idx (Var.ofName d) (.val .uint) = .ok id) :
    closedStmtPWith C stmt (.assign (.name d)
      (.binop (if rem then .mod else .div) (.name a) (.name b))) sc (Γ, k) memo =
      (callbackRecord C (hoist C stmt) stmt).elabStmt1 (.assign (.name d)
        (.binop (if rem then .mod else .div) (.name a) (.name b))) sc (Γ, k) memo := by
  rw [closedStmtPWith_eq]
  exact preprocess_uint_quotrem C _ Γ d a b n k rem sc memo hd ha hb
    (hoistStmt_quotrem C stmt Γ d a b rem .uint id htd hid sc k memo)

/-- A call-layer successor is the original structural wrapper and hoist body,
with the shallower expression callback and identical statement/call hooks. -/
theorem hoistDepth_succ (stmt : RawStmt → ElabM (SProg C)) (n : Nat) :
    hoistDepth C stmt (n + 1) = hoistWithCallbacks C
      (hoistWith C (callbackRecord C (hoistDepth C stmt n) stmt))
      stmt (@Solidity.elabCallRet C _) := rfl

/-- A raw call reaches the transparent original hoist body at the next layer,
not the private partial fallback used by the public v1 hoister. -/
theorem hoistDepth_succ_call (stmt : RawStmt → ElabM (SProg C)) (n : Nat)
    (f : String) (args : List RawExpr) :
    hoistDepth C stmt (n + 1) (.call f args) =
      hoistWith C (callbackRecord C (hoistDepth C stmt n) stmt) (.call f args) := by
  simp only [hoistDepth_succ, hoistWithCallbacks, ElabHoist.namedStructural,
    ElabHoist.hoistStructural, RawExpr.nodes]
  rw [Nat.add_comm 1 (RawExpr.nodesList args), ElabHoist.hoistFuel]
  rfl

/-- Exact conversion callback equation, retaining the complete result. Selection
is explicit here and must be derived for generated casts in the final receipt;
this helper neither supplies a cast-selection premise to that receipt nor
establishes sufficient depth or independence from the depth-zero fallback. -/
theorem hoistDepth_conversion (stmt : RawStmt → ElabM (SProg C)) (n : Nat)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (f : String) (a : RawExpr) (arm : ElabAgree.Conversion.Arm)
    (hsel : ElabAgree.Conversion.select C sc f [a] = some arm) :
    hoistDepth C stmt (n + 1) (.call f [a]) sc st memo = (do
      let (P, a) ← hoistDepth C stmt n a
      let (Q, e) ← arm.capture C f a
      pure (P ++ Q, e)) sc st memo := by
  rw [hoistDepth_succ_call]
  exact ElabAgree.Conversion.hoistWith_conversion_single C
    (callbackRecord C (hoistDepth C stmt n) stmt) sc st memo f a arm hsel

/-- Transform only the returned program. The transformation is a parameter;
no panic insertion or arithmetic contract is selected by this helper. -/
def mapProgram (f : SProg C → SProg C) (action : ElabM (SProg C)) :
    ElabM (SProg C) := f <$> action

omit [FreshNames] in
/-- Exact preservation of the error or the entire success-state tuple,
including locals, fresh counter and both fields of the elaboration memo. -/
theorem mapProgram_run (f : SProg C → SProg C) (action : ElabM (SProg C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    mapProgram C f action sc st memo =
      (action sc st memo).map
        (fun ((P, after), memoAfter) => ((f P, after), memoAfter)) := by
  change (do
    let ((P, after), memoAfter) ← action sc st memo
    pure ((f P, after), memoAfter)) = _
  cases action sc st memo with
  | error err => rfl
  | ok out =>
    rcases out with ⟨⟨P, after⟩, memoAfter⟩
    rfl

/-- Candidate divisor-only instrumentation in original guard order. Its safety
for the generated family remains a semantic proof obligation, not a general
filtering theorem. Container contents are handled by their own callbacks. -/
def guardStmt (s : SStmt C) : SProg C :=
  (s.s.panics.filter (fun kg => kg.1 == 0x12)).map
    (fun (code, condition) => SStmt.of s.Γ (panicStmt code condition)) ++ [s]

def guardProg (P : SProg C) : SProg C := P.flatMap (guardStmt C)

/-- Actual chaining of the generated unsigned divisor guard and assignment.
The context and all slots are arbitrary, including coincident destination/operands. -/
theorem uint_quotrem_chain (Γ : NCtx) (rem : Bool) (id ia ib : Idx Γ.ctx (.val .uint)) :
    SProg.chain Γ.names Γ.ctx (guardProg C [SStmt.of Γ (.assignLocal id
      (.binop (if rem then .mod else .div) (by cases rem <;> rfl)
        (by cases rem <;> rfl) (.simple (.local ia)) (.simple (.local ib))))]) =
      .ok ⟨Γ.ctx, .cons
        (panicStmt 0x12 (.binop .neB rfl rfl (.simple (.local ib)) (.simple (.lit 0 (by decide)))))
        (.cons (.assignLocal id (.binop (if rem then .mod else .div)
          (by cases rem <;> rfl) (by cases rem <;> rfl)
          (.simple (.local ia)) (.simple (.local ib)))) .nil)⟩ := by
  have ng (g : Val C Γ.ctx .bool) : (panicStmt 0x12 g).outNames Γ.names = Γ.names := rfl
  have chain (v : Val C Γ.ctx .uint) (g : Val C Γ.ctx .bool) :
      SProg.chain Γ.names Γ.ctx
        [SStmt.of Γ (panicStmt 0x12 g), SStmt.of Γ (.assignLocal id v)] =
        .ok ⟨Γ.ctx, .cons (panicStmt 0x12 g) (.cons (.assignLocal id v) .nil)⟩ := by
    simp [SProg.chain, SStmt.place, ng]
    rfl
  cases rem <;> exact chain _ _

/-- Membership in the plain supported integer-local family, not a refusal.
Other local kinds and widths enter the nonselected body with its original hoister. -/
def integerLocal (Γ : ECtx) (x : String) : Option (PrimTy × Nat) :=
  match Semantics.lookupBy x Γ with
  | some (.val p n []) =>
    if (p = .uint ∨ p = .int) ∧ n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256 then some (p, n)
    else none
  | _ => none

/-- Select actual same-type locals, not names that may resolve to storage.
Aliases of the destination with either operand remain selected. -/
def selected (sc : ElabScope) (Γ : ECtx) : RawStmt → Bool
  | .assign (.name d) (.binop .div (.name a) (.name b))
  | .assign (.name d) (.binop .mod (.name a) (.name b)) =>
    match integerLocal Γ d, integerLocal Γ a, integerLocal Γ b with
    | some t, some u, some v => sc.unchecked && decide (t = u ∧ u = v)
    | _, _, _ => false
  | _ => false

/-- Candidate one-step public body. Only selected arithmetic uses transparent
cast hoisting and divisor guards. All other arms retain the public hoister. -/
def step (stmt : RawStmt → ElabM (SProg C)) (s : RawStmt) : ElabM (SProg C) := do
  if selected (← read) (← ctx) s then
    mapProgram C (guardProg C) (closedStmtPWith C stmt s)
  else
    Solidity.elabStmtPClosedWith C (callbackRecord C (Solidity.hoist C) stmt) s

/-- Candidate recursive entry, not an approved semantic interface. Smaller
structural/lowered-loop callbacks recurse; other requests retain the old
producer. Coverage must prove the selected family never escapes this route. -/
def elabStmtP (s : RawStmt) : ElabM (SProg C) :=
  step C (fun t =>
    if _h : WellFoundedRelation.rel (ElabLoopMeasure.stmtRank t)
        (ElabLoopMeasure.stmtRank s) then elabStmtP t
    else Solidity.elabStmtP C t) s
termination_by ElabLoopMeasure.stmtRank s
decreasing_by exact _h

/-- Candidate public list entry with the existing caller-mode prepass.
Its known v1 acceptance gap remains unresolved; it is not a new exclusion. -/
def elabStmtsP (ss : List RawStmt) : ElabM (SProg C) := do
  let sc ← read
  elabStmtsPWith C (elabStmtP C) (UncheckedEntryV2.prepareEntry sc.unchecked ss)

omit [FreshNames] in
private theorem prepareExpr_name (x : String) :
    UncheckedEntryV2.prepareExpr (.name x) = .name x := by
  unfold UncheckedEntryV2.prepareExpr RawExpr.mapM
  have hp : 0 < RawExpr.mapMSlack + (RawExpr.name x).fuel := by
    unfold RawExpr.mapMSlack
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  rw [hn, RawExpr.mapMFuel]
  rfl

omit [FreshNames] in
/-- The existing caller prepass leaves named quotient/remainder inputs intact. -/
theorem prepareEntry_quotrem (unc rem : Bool) (d a b : String) :
    UncheckedEntryV2.prepareEntry unc
      [.assign (.name d) (.binop (if rem then .mod else .div) (.name a) (.name b))] =
      [.assign (.name d) (.binop (if rem then .mod else .div) (.name a) (.name b))] := by
  have hd := UncheckedEntryV2.prepareExpr_binop .div (.name a) (.name b) (by rfl)
  have hm := UncheckedEntryV2.prepareExpr_binop .mod (.name a) (.name b) (by rfl)
  cases unc <;> cases rem <;>
    simp only [UncheckedEntryV2.prepareEntry, Bool.false_eq_true, ↓reduceIte,
      UncheckedEntryV2.prepareList, UncheckedEntryV2.prepareStmt, Bool.not_true,
      RawStmt.mapExprsM, Function.comp_apply, hd, hm, prepareExpr_name,
      UncheckedEntryV2.wrapOp] <;> rfl

omit [FreshNames] in
/-- Selection supplies prepass stability, never a receipt premise. -/
theorem prepareEntry_selected (sc : ElabScope) (Γ : ECtx) (s : RawStmt)
    (hs : selected sc Γ s = true) :
    UncheckedEntryV2.prepareEntry sc.unchecked [s] = [s] := by
  unfold selected at hs
  split at hs
  · rename_i d a b
    exact prepareEntry_quotrem sc.unchecked false d a b
  · rename_i d a b
    exact prepareEntry_quotrem sc.unchecked true d a b
  · contradiction

/-- Exact one-step dispatch, retaining the complete result on both branches.
This is not an equality to the partial public v1 producer. -/
theorem step_run (stmt : RawStmt → ElabM (SProg C)) (s : RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    step C stmt s sc st memo =
      if selected sc st.1 s then
        (closedStmtPWith C stmt s sc st memo).map
          (fun ((P, after), memoAfter) => ((guardProg C P, after), memoAfter))
      else Solidity.elabStmtPClosedWith C
        (callbackRecord C (Solidity.hoist C) stmt) s sc st memo := by
  change ((if selected sc st.1 s then mapProgram C (guardProg C)
    (closedStmtPWith C stmt s) else Solidity.elabStmtPClosedWith C
      (callbackRecord C (Solidity.hoist C) stmt) s) sc st memo) = _
  split
  · exact mapProgram_run C _ _ sc st memo
  · rfl

omit [FreshNames] in
/-- Success exposes an actual input run and its mapped output; no expected
emission is a premise, and both state layers are retained. -/
theorem mapProgram_success (f : SProg C → SProg C) (action : ElabM (SProg C))
    (sc : ElabScope) (st after : ECtx × Nat) (memo memoAfter : CallMemo)
    (out : SProg C) :
    mapProgram C f action sc st memo = .ok ((out, after), memoAfter) ↔
      ∃ P, action sc st memo = .ok ((P, after), memoAfter) ∧ f P = out := by
  rw [mapProgram_run]
  cases h : action sc st memo with
  | error err => simp [Except.map]
  | ok result =>
    rcases result with ⟨⟨P, st'⟩, m'⟩
    simp [Except.map, Prod.mk.injEq, and_assoc, and_comm]

/-- The exact callback selected by the recursive public entry. -/
def next (s t : RawStmt) : ElabM (SProg C) :=
  if WellFoundedRelation.rel (ElabLoopMeasure.stmtRank t) (ElabLoopMeasure.stmtRank s)
  then elabStmtP C t else Solidity.elabStmtP C t

/-- Full-action equation of the actual candidate public entry. -/
theorem elabStmtP_eq (s : RawStmt) :
    elabStmtP C s = step C (next C s) s := by
  rw [elabStmtP]
  rfl

theorem elabStmtsP_single (s : RawStmt) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo)
    (hp : UncheckedEntryV2.prepareEntry sc.unchecked [s] = [s]) :
    elabStmtsP C [s] sc st memo = elabStmtP C s sc st memo := by
  change elabStmtsPWith C (elabStmtP C)
    (UncheckedEntryV2.prepareEntry sc.unchecked [s]) sc st memo = _
  rw [hp]
  simp [elabStmtsPWith]

/-- Actual public success yields the closed run and its emitted guards, with
both complete state layers. Determining that closed program remains separate. -/
theorem public_single_selected (s : RawStmt) (sc : ElabScope)
    (st after : ECtx × Nat) (memo memoAfter : CallMemo) (out : SProg C)
    (hs : selected sc st.1 s = true) :
    elabStmtsP C [s] sc st memo = .ok ((out, after), memoAfter) ↔
      ∃ P, closedStmtPWith C (next C s) s sc st memo =
        .ok ((P, after), memoAfter) ∧ guardProg C P = out := by
  rw [elabStmtsP_single C s sc st memo (prepareEntry_selected sc st.1 s hs),
    elabStmtP_eq, step_run, if_pos hs]
  simpa only [mapProgram_run] using
    mapProgram_success C (guardProg C) (closedStmtPWith C (next C s) s)
      sc st after memo memoAfter out

/-- Candidate versioned receipt at the actual entry and placement boundary.
It is not the frozen goal-side receipt and does not assert its own existence. -/
def Receipt (names : List Var) (initial : Ctx) (raw : List RawStmt)
    (sc : ElabScope) (before after : ECtx × Nat) (memoBefore memoAfter : CallMemo)
    (emitted : SProg C) (program : Blk C initial) : Prop :=
  elabStmtsP C raw sc before memoBefore = .ok ((emitted, after), memoAfter) ∧
    SProg.chain names initial emitted = .ok program

/-- The real singleton receipt exposes actual guard production and placement.
No expected assignment or successful source execution is assumed. -/
theorem receipt_single_selected (names : List Var) (initial : Ctx)
    (s : RawStmt) (sc : ElabScope) (before after : ECtx × Nat)
    (memoBefore memoAfter : CallMemo) (emitted : SProg C) (program : Blk C initial)
    (hs : selected sc before.1 s = true) :
    Receipt C names initial [s] sc before after memoBefore memoAfter emitted program ↔
      ∃ P, closedStmtPWith C (next C s) s sc before memoBefore =
        .ok ((P, after), memoAfter) ∧ guardProg C P = emitted ∧
        SProg.chain names initial (guardProg C P) = .ok program := by
  unfold Receipt
  rw [public_single_selected C s sc before after memoBefore memoAfter emitted hs]
  constructor
  · rintro ⟨⟨P, hp, he⟩, hc⟩
    exact ⟨P, hp, he, by simpa only [he] using hc⟩
  · rintro ⟨P, hp, he, hc⟩
    exact ⟨⟨P, hp, he⟩, by simpa only [he] using hc⟩

/-- Actual public production and chaining for the supported plain unsigned family.
All lookup facts refer to the real context; their Source/placement linkage remains
separate. No emitted-program, hoist agreement or nonzero-divisor premise is used. -/
theorem receipt_uint_quotrem (Γ : ECtx) (d a b : String) (n k : Nat) (rem : Bool)
    (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256)
    (hd : Semantics.lookupBy d Γ = some (.val .uint n))
    (ha : Semantics.lookupBy a Γ = some (.val .uint n))
    (hb : Semantics.lookupBy b Γ = some (.val .uint n))
    (id ia ib : Idx Γ.toNCtx.ctx (.val .uint))
    (htd : Γ.toNCtx.lookupTy (Var.ofName d) = some (.val .uint))
    (hid : Γ.toNCtx.idx (Var.ofName d) (.val .uint) = .ok id)
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .uint))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .uint) = .ok ia)
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .uint))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .uint) = .ok ib)
    (sc : ElabScope) (hu : sc.unchecked = true) (memo : CallMemo) :
    Receipt C Γ.toNCtx.names Γ.toNCtx.ctx
      [.assign (.name d) (.binop (if rem then .mod else .div) (.name a) (.name b))]
      sc (Γ, k) (Γ, k) memo memo
      (guardProg C [SStmt.of Γ.toNCtx (.assignLocal id
        (.binop (if rem then .mod else .div) (by cases rem <;> rfl)
          (by cases rem <;> rfl) (.simple (.local ia)) (.simple (.local ib))))])
      ⟨Γ.toNCtx.ctx, .cons
        (panicStmt 0x12 (.binop .neB rfl rfl (.simple (.local ib)) (.simple (.lit 0 (by decide)))))
        (.cons (.assignLocal id (.binop (if rem then .mod else .div)
          (by cases rem <;> rfl) (by cases rem <;> rfl)
          (.simple (.local ia)) (.simple (.local ib)))) .nil)⟩ := by
  have sel : selected sc Γ (.assign (.name d)
      (.binop (if rem then .mod else .div) (.name a) (.name b))) = true := by
    cases rem <;> simp [selected, integerLocal, hd, ha, hb, valid, hu]
  constructor
  · apply (public_single_selected C _ sc (Γ, k) (Γ, k) memo memo _ sel).2
    refine ⟨[SStmt.of Γ.toNCtx (.assignLocal id
      (.binop (if rem then .mod else .div) (by cases rem <;> rfl)
        (by cases rem <;> rfl) (.simple (.local ia)) (.simple (.local ib))))], ?_, rfl⟩
    rw [closed_uint_quotrem C _ Γ d a b n k rem sc memo hd ha hb id htd hid]
    simp only [callbackRecord, elabRecWithProducers, elabRecWithCallbacks, elabStmt1ClosedWith]
    exact uint_quotrem_assignment C Γ d a b n k rem [] [] [] hd ha hb
      id ia ib htd hid hta hia htb hib _ sc memo
  · exact uint_quotrem_chain C Γ.toNCtx rem id ia ib

/-- Actual signed remainder assignment, preserving the complete elaboration tuple. -/
theorem int_rem_assignment (Γ : ECtx) (d a b : String) (n k : Nat)
    (rd ra rb : List (String × Nat))
    (hd : Semantics.lookupBy d Γ = some (.val .int n rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra))
    (hb : Semantics.lookupBy b Γ = some (.val .int n rb))
    (id ia ib : Idx Γ.toNCtx.ctx (.val .int))
    (htd : Γ.toNCtx.lookupTy (Var.ofName d) = some (.val .int))
    (hid : Γ.toNCtx.idx (Var.ofName d) (.val .int) = .ok id)
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib)
    (rc : ElabRec C) (sc : ElabScope) (memo : CallMemo) :
    elabStmt1With C rc (.assign (.name d)
      (.binop .mod (.name a) (.name b))) sc (Γ, k) memo =
      .ok (([SStmt.of Γ.toNCtx (.assignLocal id
        (.binop .mod rfl
          rfl (.simple (.local ia)) (.simple (.local ib))))],
        (Γ, k)), memo) := by
  have run_bind {α β : Type} (x : ElabM α) (f : α → ElabM β) :
      (x >>= f) sc (Γ, k) memo =
        (do let ((v, st), m) ← x sc (Γ, k) memo; f v sc st m) := rfl
  have bind_ok {α β : Type} (x : α) (f : α → Except String β) :
      (Except.ok x >>= f) = f x := rfl
  have hg : (get : ElabM (ECtx × Nat)) sc (Γ, k) memo =
      .ok (((Γ, k), (Γ, k)), memo) := rfl
  have hp {α : Type} (x : α) :
      (pure x : ElabM α) sc (Γ, k) memo = .ok ((x, (Γ, k)), memo) := rfl
  have lift_ok {α : Type} (x : α) : ElabM.lift (.ok x) = (pure x : ElabM α) := rfl
  have post := narrowPost_int_rem C Γ d a b n k rd ra rb hd ha hb sc memo
  have hs := name_synth C Γ.toNCtx d .int id htd hid
  have hq := int_quotrem_check C Γ.toNCtx true a b ia ib hta hia htb hib
  simp only [ite_true] at hq
  unfold elabStmt1With
  simp only [run_bind, post, bind_ok]
  simp only [synthM, nctx, pure_bind, run_bind, hg, bind_ok, hs,
    lift_ok, hp, checkIn, hq]
  rfl

/-- Real signed remainder preprocessing; the internal hoist factor is discharged below. -/
theorem preprocess_int_rem (rc : ElabRec C) (Γ : ECtx) (d a b : String)
    (n k : Nat)  (sc : ElabScope) (memo : CallMemo)
    (hd : Semantics.lookupBy d Γ = some (.val .int n))
    (ha : Semantics.lookupBy a Γ = some (.val .int n))
    (hb : Semantics.lookupBy b Γ = some (.val .int n))
    (hh : rc.hoistStmt (.assign (.name d)
      (.binop .mod (.name a) (.name b))) sc (Γ, k) memo =
      .ok ((([], .assign (.name d)
        (.binop .mod (.name a) (.name b))), (Γ, k)), memo)) :
    elabStmtPWith C rc (.assign (.name d)
      (.binop .mod (.name a) (.name b))) sc (Γ, k) memo =
      rc.elabStmt1 (.assign (.name d)
        (.binop .mod (.name a) (.name b))) sc (Γ, k) memo := by
  let raw := RawStmt.assign (.name d)
    (.binop .mod (.name a) (.name b))
  have fuel (e : RawExpr) : ∃ q, RawExpr.mapMSlack + e.fuel = (q + 1) + 1 := by
    refine ⟨RawExpr.mapMSlack + e.fuel - 2, ?_⟩
    unfold RawExpr.mapMSlack
    omega
  have on (fs : List (Name × FunDecl)) (x : String) :
      RawExpr.orderNamed fs (.name x) = .ok (.name x) := by
    unfold RawExpr.orderNamed RawExpr.mapM
    obtain ⟨q, hq⟩ := fuel (.name x)
    rw [hq]; rfl
  have ob (fs : List (Name × FunDecl)) (op : BinOp) :
      RawExpr.orderNamed fs (.binop op (.name a) (.name b)) =
        .ok (.binop op (.name a) (.name b)) := by
    unfold RawExpr.orderNamed RawExpr.mapM
    obtain ⟨q, hq⟩ := fuel (.binop op (.name a) (.name b))
    rw [hq]; rfl
  have ordered (fs : List (Name × FunDecl)) : raw.mapExprsM (RawExpr.orderNamed fs) = .ok raw := by
    simp only [raw, RawStmt.mapExprsM, on, ob]
    rfl
  have functions : raw.mapExprsM (fnPure C Γ) = .ok raw := by
    simp [raw, RawStmt.mapExprsM, fnPure_binop, fnPure_other]
    rfl
  have bd : bytesOf? C Γ (.name d) = none := by
    simp [bytesOf?_name, hd, localBytes?, LocalTy.shape, Semantics.lookupBy]
  have bytes : bytesStmt C Γ raw = .ok raw := by
    simp [bytesStmt, raw, RawStmt.mapExprsM, bytesPure_binop,
      bytesPure_other, bd, toBytesAt?]; rfl
  have narrowed (unc : Bool) : raw.mapExprsM (narrowPure C unc Γ) = .ok raw := by
    have hn := narrow_int_quotrem C unc true Γ a b n ha hb
    simp only [ite_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hn
    simp only [raw, RawStmt.mapExprsM, narrowPure_other, hn, pure_bind]
    rfl
  have wp (x : String) (hx : Semantics.lookupBy x Γ = some (.val .int n)) :
      widthPath? C Γ (.name x) = none := by simp [widthPath?, hx]
  have wd := wp d hd
  have ua : narrowWhole C Γ (.name a) = false := by simp [narrowWhole, placeShape, wp a ha]
  have ub : narrowWhole C Γ (.name b) = false := by simp [narrowWhole, placeShape, wp b hb]
  have ud : narrowWhole C Γ (.name d) = false := by simp [narrowWhole, placeShape, wd]
  have read_run {α : Type} (f : ElabScope → ElabM α) :
      ((read : ElabM ElabScope) >>= f) sc (Γ, k) memo = f sc sc (Γ, k) memo := rfl
  have ctx_run {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) sc (Γ, k) memo = f Γ sc (Γ, k) memo := rfl
  have ctx_value : ctx sc (Γ, k) memo = .ok ((Γ, (Γ, k)), memo) := rfl
  have lift_ok {α : Type} (x : α) : ElabM.lift (.ok x) = (pure x : ElabM α) := rfl
  have bind_ok {α β : Type} (x : α) (f : α → Except String β) :
      (Except.ok x >>= f) = f x := rfl
  have run_bind {α β : Type} (x : ElabM α) (f : α → ElabM β) sc st m :
      (x >>= f) sc st m = (do let ((v, st'), m') ← x sc st m; f v sc st' m') := rfl
  change elabStmtPWith C rc raw sc (Γ, k) memo = rc.elabStmt1 raw sc (Γ, k) memo
  unfold elabStmtPWith
  simp only [raw, pure_bind, Bool.false_eq_true, ↓reduceIte]
  dsimp only [raw] at ordered functions bytes narrowed
  simp only [read_run, ordered, lift_ok, pure_bind]
  simp only [read_run, ctx_run, pure_bind, functions, bytes, lift_ok, ite_self]
  simp only [Bool.false_eq_true, ↓reduceIte, ctx_run, wd, Option.any]
  simp only [RawStmt.exprs, List.map_cons, List.map_nil, List.forIn_cons,
    List.forIn_nil, Bool.false_eq_true, ↓reduceIte, narrowWholeUse?_name,
    narrowWholeUse?_binop, ud, ua, ub, Option.orElse, pure_bind,
    read_run, ctx_run, narrowed, lift_ok, bind_pure_comp]
  simp only [run_bind, hh, bind_ok]
  simp only [ctx_value, bind_ok, wd, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, bind_pure]

/-- Signed remainder reaches its actual assignment without a callback-agreement premise. -/
theorem closed_int_rem (stmt : RawStmt → ElabM (SProg C))
    (Γ : ECtx) (d a b : String) (n k : Nat)  (sc : ElabScope) (memo : CallMemo)
    (hd : Semantics.lookupBy d Γ = some (.val .int n))
    (ha : Semantics.lookupBy a Γ = some (.val .int n))
    (hb : Semantics.lookupBy b Γ = some (.val .int n))
    (id : Idx Γ.toNCtx.ctx (.val .int))
    (htd : Γ.toNCtx.lookupTy (Var.ofName d) = some (.val .int))
    (hid : Γ.toNCtx.idx (Var.ofName d) (.val .int) = .ok id) :
    closedStmtPWith C stmt (.assign (.name d)
      (.binop .mod (.name a) (.name b))) sc (Γ, k) memo =
      (callbackRecord C (hoist C stmt) stmt).elabStmt1 (.assign (.name d)
        (.binop .mod (.name a) (.name b))) sc (Γ, k) memo := by
  rw [closedStmtPWith_eq]
  exact preprocess_int_rem C _ Γ d a b n k sc memo hd ha hb
    (hoistStmt_quotrem C stmt Γ d a b true .int id htd hid sc k memo)

/-- Actual signed divisor guard followed by assignment, including coincident slots. -/
theorem int_rem_chain (Γ : NCtx)  (id ia ib : Idx Γ.ctx (.val .int)) :
    SProg.chain Γ.names Γ.ctx (guardProg C [SStmt.of Γ (.assignLocal id
      (.binop .mod rfl
        rfl (.simple (.local ia)) (.simple (.local ib))))]) =
      .ok ⟨Γ.ctx, .cons
        (panicStmt 0x12 (.binop .neB rfl rfl (.simple (.local ib)) (.simple (.lit 0 (by decide)))))
        (.cons (.assignLocal id (.binop .mod
          rfl rfl
          (.simple (.local ia)) (.simple (.local ib)))) .nil)⟩ := by
  have ng (g : Val C Γ.ctx .bool) : (panicStmt 0x12 g).outNames Γ.names = Γ.names := rfl
  have chain (v : Val C Γ.ctx .int) (g : Val C Γ.ctx .bool) :
      SProg.chain Γ.names Γ.ctx
        [SStmt.of Γ (panicStmt 0x12 g), SStmt.of Γ (.assignLocal id v)] =
        .ok ⟨Γ.ctx, .cons (panicStmt 0x12 g) (.cons (.assignLocal id v) .nil)⟩ := by
    simp [SProg.chain, SStmt.place, ng]
    rfl
  exact chain _ _

/-- Supported-width signed remainder public production and chaining. Raw and intrinsic
lookup facts remain separate from Source/context correspondence. -/
theorem receipt_int_rem (Γ : ECtx) (d a b : String) (n k : Nat)
    (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256)
    (hd : Semantics.lookupBy d Γ = some (.val .int n))
    (ha : Semantics.lookupBy a Γ = some (.val .int n))
    (hb : Semantics.lookupBy b Γ = some (.val .int n))
    (id ia ib : Idx Γ.toNCtx.ctx (.val .int))
    (htd : Γ.toNCtx.lookupTy (Var.ofName d) = some (.val .int))
    (hid : Γ.toNCtx.idx (Var.ofName d) (.val .int) = .ok id)
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib)
    (sc : ElabScope) (hu : sc.unchecked = true) (memo : CallMemo) :
    Receipt C Γ.toNCtx.names Γ.toNCtx.ctx
      [.assign (.name d) (.binop .mod (.name a) (.name b))]
      sc (Γ, k) (Γ, k) memo memo
      (guardProg C [SStmt.of Γ.toNCtx (.assignLocal id
        (.binop .mod rfl
          rfl (.simple (.local ia)) (.simple (.local ib))))])
      ⟨Γ.toNCtx.ctx, .cons
        (panicStmt 0x12 (.binop .neB rfl rfl (.simple (.local ib)) (.simple (.lit 0 (by decide)))))
        (.cons (.assignLocal id (.binop .mod
          rfl rfl
          (.simple (.local ia)) (.simple (.local ib)))) .nil)⟩ := by
  have sel : selected sc Γ (.assign (.name d)
      (.binop .mod (.name a) (.name b))) = true := by
    simp [selected, integerLocal, hd, ha, hb, valid, hu]
  constructor
  · apply (public_single_selected C _ sc (Γ, k) (Γ, k) memo memo _ sel).2
    refine ⟨[SStmt.of Γ.toNCtx (.assignLocal id
      (.binop .mod rfl
        rfl (.simple (.local ia)) (.simple (.local ib))))], ?_, rfl⟩
    rw [closed_int_rem C _ Γ d a b n k sc memo hd ha hb id htd hid]
    simp only [callbackRecord, elabRecWithProducers, elabRecWithCallbacks, elabStmt1ClosedWith]
    exact int_rem_assignment C Γ d a b n k [] [] [] hd ha hb
      id ia ib htd hid hta hia htb hib _ sc memo
  · exact int_rem_chain C Γ.toNCtx id ia ib


private def narrowChars (l : List Char) : Option (PrimTy × Nat) :=
  let (p, ds) := if l.take 4 = "uint".data then (PrimTy.uint, l.drop 4)
    else if l.take 3 = "int".data then (PrimTy.int, l.drop 3) else (PrimTy.bool, [])
  match Correctness.Lowering.Total.FunctionTypeRoundTrip.natL ds with
  | some n => if p != .bool && 8 ≤ n && n < 256 && n % 8 == 0 &&
      toString n == String.mk ds then some (p, n) else none
  | none => none

/-- Local parser factorization uses only the string laws, avoiding the full
function-decoding dependency. -/
private theorem narrow_chars (l : List Char) : narrowTy? ⟨l⟩ = narrowChars l := by
  have u : "uint".length = 4 := rfl
  have i : "int".length = 3 := rfl
  have e : ("" : String) = ⟨[]⟩ := rfl
  unfold narrowTy? narrowChars
  simp only [Correctness.Lowering.Total.FunctionTypeParserLaws.startsWith_lit, u, i,
    Correctness.Lowering.Total.FunctionTypeParserLaws.Str.drop_mk]
  by_cases h4 : l.take 4 = "uint".data
  · simp only [h4, decide_true, if_true,
      Correctness.Lowering.Total.FunctionTypeRoundTrip.toNat?_mk]
    rfl
  · by_cases h3 : l.take 3 = "int".data
    · simp only [h4, h3, decide_true, decide_false, if_true,
        Correctness.Lowering.Total.FunctionTypeRoundTrip.toNat?_mk,
        Bool.false_eq_true, if_false]
      rfl
    · simp only [h4, h3, decide_false, Bool.false_eq_true, if_false, e,
        Correctness.Lowering.Total.FunctionTypeRoundTrip.toNat?_mk]
      rfl

/-- Finite enumeration of the unchanged supported-width predicate. -/
private theorem supported_width_cases (n : Nat)
    (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256) :
      n = 8 ∨ n = 16 ∨ n = 24 ∨ n = 32 ∨ n = 40 ∨ n = 48 ∨ n = 56 ∨ n = 64 ∨
      n = 72 ∨ n = 80 ∨ n = 88 ∨ n = 96 ∨ n = 104 ∨ n = 112 ∨ n = 120 ∨ n = 128 ∨
      n = 136 ∨ n = 144 ∨ n = 152 ∨ n = 160 ∨ n = 168 ∨ n = 176 ∨ n = 184 ∨ n = 192 ∨
      n = 200 ∨ n = 208 ∨ n = 216 ∨ n = 224 ∨ n = 232 ∨ n = 240 ∨ n = 248 ∨ n = 256 := by
  by_cases h : n ≤ 128
  · by_cases h' : n ≤ 64 <;> omega
  · by_cases h' : n ≤ 192 <;> omega

private theorem signed_spelling (n : Nat)
    (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256) (e : RawExpr) :
    ElabAgree.Conversion.dedicated (tyName .int n) [e] = false ∧
    (RawExpr.call (tyName .int n) [e]).bytesLit?.isSome = false ∧
    ElabAgree.Conversion.earlierBuiltin (tyName .int n) = false ∧
    ((tyName .int n) == "address") = false ∧
    castTy? (tyName .int n) = some (.int, n) := by
  rcases supported_width_cases n valid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  all_goals
    unfold tyName
    try simp only [↓reduceIte]
    unfold castTy?
    rw [narrow_chars]
    decide +kernel

/-- Every generated supported signed type spelling has its actual cast type. -/
theorem signed_cast_type (n : Nat) (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256) :
    castTy? (tyName .int n) = some (.int, n) :=
  (signed_spelling n valid (.num 0)).2.2.2.2

/-- Actual generated signed conversion selection, retaining enum precedence.
No absence-of-enum or desired-selector premise is imposed. -/
theorem select_signed_width (sc : ElabScope) (n : Nat)
    (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256) (e : RawExpr) :
    ElabAgree.Conversion.select C sc (tyName .int n) [e] =
      match Semantics.lookupBy (tyName .int n) C.enums with
      | some members => some (.enum members.length)
      | none => some .cast := by
  obtain ⟨hd, hb, he, ha, hc⟩ := signed_spelling n valid e
  unfold ElabAgree.Conversion.select
  cases h : Semantics.lookupBy (tyName .int n) C.enums <;>
    simp only [hd, hb, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      he, ha, Bool.and_false, h, hc, Option.isSome_some] <;> rfl

/-- The generated widening spelling follows the same enum-before-cast rule. -/
theorem select_int (sc : ElabScope) (e : RawExpr) :
    ElabAgree.Conversion.select C sc "int" [e] =
      match Semantics.lookupBy "int" C.enums with
      | some members => some (.enum members.length)
      | none => some .cast :=
  select_signed_width C sc 256 (by decide) e

/-- The full-width word conversion also retains the existing enum priority. -/
theorem select_uint (sc : ElabScope) (e : RawExpr) :
    ElabAgree.Conversion.select C sc "uint" [e] =
      match Semantics.lookupBy "uint" C.enums with
      | some members => some (.enum members.length)
      | none => some .cast := by
  have hd : ElabAgree.Conversion.dedicated "uint" [e] = false := rfl
  have hb : (RawExpr.call "uint" [e]).bytesLit?.isSome = false := rfl
  have he : ElabAgree.Conversion.earlierBuiltin "uint" = false := rfl
  have ha : ("uint" == "address") = false := rfl
  have hc : castTy? "uint" = some (.uint, 256) := by
    unfold castTy?
    rw [narrow_chars]
    decide +kernel
  unfold ElabAgree.Conversion.select
  cases h : Semantics.lookupBy "uint" C.enums <;>
    simp only [hd, hb, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      he, ha, Bool.and_false, h, hc, Option.isSome_some] <;> rfl

/-- Complete actual cast-capture transition. Earlier rewrite/check failures
precede freshness refusal; success declares in the original intrinsic context,
extends raw locals, increments the counter once and preserves the full memo. -/
theorem castCapture_run (f : String) (e : RawExpr) (sc : ElabScope)
    (Γ : ECtx) (k : Nat) (memo : CallMemo) :
    castCapture C f e sc (Γ, k) memo = (do
      let some (p, n) := castTy? f | throw s!"{f} is not a type"
      let word (q : PrimTy) (e : RawExpr) : RawExpr :=
        if q == .int then .unop .toUint e else e
      let r ← match intTyOf C Γ e, e.litVal? with
        | _, some _ => do fitCheck C Γ p n e; pure e
        | some (q, m), none =>
          if q == p && m ≤ n then pure e
          else if p == .int then pure (signedAt n (word q e))
          else pure (lowBits n (word q e))
        | none, none =>
          if 256 ≤ n then pure e
          else if p == .int then
            throw s!"{f}({e.toStr}): a cast of arithmetic on literals alone to a narrow int; write the literal"
          else pure (.binop .mod e (.num (2 ^ n)))
      let v ← check C Γ.toNCtx p r
      let x := Var.fresh "se" k
      checkFresh C Γ (toString x)
      pure ((([SStmt.of Γ.toNCtx (.declLocal p x (some v))], .name (toString x)),
        ((toString x, .val p n) :: Γ, k + 1)), memo)) := by
  have lift_bind {α β : Type} (x : Except String α) (g : α → ElabM β) :
      (ElabM.lift x >>= g) sc (Γ, k) memo =
        (x >>= fun v => g v sc (Γ, k) memo) := by cases x <;> rfl
  have get_bind {α : Type} (g : (ECtx × Nat) → ElabM α) :
      (get >>= g) sc (Γ, k) memo = g (Γ, k) sc (Γ, k) memo := rfl
  have capture_bind {α : Type} (p : PrimTy) (n : Nat) (g : Var → ElabM α) :
      (captureAs C "se" (.val p n) >>= g) sc (Γ, k) memo =
        (checkFresh C Γ (toString (Var.fresh "se" k)) >>= fun _ =>
          g (.fresh "se" k) sc (((toString (Var.fresh "se" k), .val p n) :: Γ), k + 1) memo) := by
    cases hf : checkFresh C Γ (toString (Var.fresh "se" k)) <;>
      simp only [captureAs, freshCapture, declare, bind, pure, get, set, liftM,
        ReaderT.bind, StateT.bind, StateT.get, StateT.set, ReaderT.pure,
        StateT.pure, StateT.lift, Except.bind, Except.pure, getThe,
        MonadStateOf.get, monadLift, MonadLift.monadLift, hf]
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let type ← Lean.Meta.deltaExpand (← goal.getType) (· == ``Solidity.castCapture)
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
  cases hc : castTy? f with
  | none => rfl
  | some pn =>
    rcases pn with ⟨p, n⟩
    simp only [ctx, nctx, checkIn, bind_assoc, pure_bind, get_bind, lift_bind, capture_bind]
    cases hi : intTyOf C Γ e <;> cases hl : e.litVal?
    all_goals simp only [hi, hl, bind_assoc, pure_bind, get_bind, lift_bind, capture_bind]
    all_goals repeat' first
      | rfl
      | (split <;> try simp_all only [bind_assoc, pure_bind, get_bind, lift_bind, capture_bind])

/-- The existing cast action reads no scope field. This local equation does
not assert anything about enclosing checked-region instrumentation. -/
theorem castCapture_scope (f : String) (e : RawExpr) (sc sc' : ElabScope)
    (Γ : ECtx) (k : Nat) (memo : CallMemo) :
    castCapture C f e sc (Γ, k) memo = castCapture C f e sc' (Γ, k) memo := by
  rw [castCapture_run, castCapture_run]

end Solidity.UncheckedQuotRemProducerV2

/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistDepth_succ_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.hoistDepth_succ_call

/-- info: 'Solidity.UncheckedQuotRemProducerV2.mapProgram_run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.mapProgram_run

/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistDepth_conversion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.hoistDepth_conversion

/-- info: 'Solidity.UncheckedQuotRemProducerV2.receipt_single_selected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.receipt_single_selected
/-- info: 'Solidity.UncheckedQuotRemProducerV2.step_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.step_run

/-- info: 'Solidity.UncheckedQuotRemProducerV2.narrow_uint_quotrem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.narrow_uint_quotrem

/-- info: 'Solidity.UncheckedQuotRemProducerV2.uint_quotrem_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.uint_quotrem_check

/-- info: 'Solidity.UncheckedQuotRemProducerV2.narrowPost_uint_quotrem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.narrowPost_uint_quotrem

/-- info: 'Solidity.UncheckedQuotRemProducerV2.uint_quotrem_assignment' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.uint_quotrem_assignment

/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistTop_quotrem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.hoistTop_quotrem

/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistStmt_quotrem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.hoistStmt_quotrem

/-- info: 'Solidity.UncheckedQuotRemProducerV2.preprocess_uint_quotrem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.preprocess_uint_quotrem

/-- info: 'Solidity.UncheckedQuotRemProducerV2.closed_uint_quotrem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.closed_uint_quotrem

/-- info: 'Solidity.UncheckedQuotRemProducerV2.uint_quotrem_chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.uint_quotrem_chain

/-- info: 'Solidity.UncheckedQuotRemProducerV2.receipt_uint_quotrem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.receipt_uint_quotrem

/-- info: 'Solidity.UncheckedQuotRemProducerV2.narrow_int_quotrem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.narrow_int_quotrem

/-- info: 'Solidity.UncheckedQuotRemProducerV2.int_quotrem_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.int_quotrem_check

/-- info: 'Solidity.UncheckedQuotRemProducerV2.narrowPost_int_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.narrowPost_int_rem

/-- info: 'Solidity.UncheckedQuotRemProducerV2.int_rem_assignment' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.int_rem_assignment

/-- info: 'Solidity.UncheckedQuotRemProducerV2.preprocess_int_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.preprocess_int_rem

/-- info: 'Solidity.UncheckedQuotRemProducerV2.closed_int_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.closed_int_rem

/-- info: 'Solidity.UncheckedQuotRemProducerV2.int_rem_chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.int_rem_chain

/-- info: 'Solidity.UncheckedQuotRemProducerV2.receipt_int_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.receipt_int_rem

/-- info: 'Solidity.UncheckedQuotRemProducerV2.signed_cast_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.signed_cast_type

/-- info: 'Solidity.UncheckedQuotRemProducerV2.select_signed_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.select_signed_width

/-- info: 'Solidity.UncheckedQuotRemProducerV2.select_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.select_int

/-- info: 'Solidity.UncheckedQuotRemProducerV2.select_uint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.select_uint

/-- info: 'Solidity.UncheckedQuotRemProducerV2.castCapture_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.castCapture_run

/-- info: 'Solidity.UncheckedQuotRemProducerV2.castCapture_scope' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.castCapture_scope
