import Solidity.Syntax.Elab.UncheckedEntryV2
import Solidity.Correctness.Elab.KnotStable.HoistConversionConditional

/-!
Unchecked quotient/remainder producer v2 — candidate under review.
H8184/H8210 additive prerequisite: unapproved and unfrozen. Adoption is separate; existing bodies, Source semantics, accepted-input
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
The entry keeps prepareEntry and caller wrapping under H8248. Its inherited signed
loop admission mismatch remains a separate prerequisite and original parent
obligation, with no exclusion. Fallback proves neither acceptance nor coverage.
`Receipt` requires the actual public full run (program, locals/counter, CallMemo)
and actual SProg.chain/final context. Inversion is not existence: production must
derive guards, captures and assignment from typed lookups, without assumed emission,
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
from execution state. General all-width laws and actual-public controls at 8/256
for both operations/signs, zeros, minimum divided by -1, aliases and nesting remain unfinished,
as do renewed owner review, unconditional preservation, unchanged gates and H71.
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

/-- A transparent selected statement body. Recursive statement callbacks are
explicit; this helper takes the recursive dispatcher as a callback. -/
def closedStmtPWith (stmt : RawStmt → ElabM (SProg C)) (s : RawStmt) :
    ElabM (SProg C) :=
  elabStmtPClosedWith C (callbackRecord C (hoist C stmt) stmt) s

/-- Full-action linkage to the existing closed body, with no output premise. -/
theorem closedStmtPWith_eq (stmt : RawStmt → ElabM (SProg C)) (s : RawStmt) :
    closedStmtPWith C stmt s =
      elabStmtPClosedWith C (callbackRecord C (hoist C stmt) stmt) s := rfl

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
