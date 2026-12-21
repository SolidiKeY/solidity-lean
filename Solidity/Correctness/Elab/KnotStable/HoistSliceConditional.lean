import Solidity.Correctness.Elab.KnotStable.HoistDecodeConditional
import Solidity.Correctness.Elab.HoistViewCongruence
import Solidity.Correctness.Elab.HoistSliceCopyCongruence
import Solidity.Correctness.Elab.HoistSliceIndexCongruence

/-! Conditional cut agreement for the Hoist slice family and byte indexing,
at one complete initial state. No stability or concrete rank is asserted. -/
namespace Solidity.ElabAgree.HoistSlice
open Solidity Semantics ElabCallHeight
variable (C : Contract) [FreshNames]
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- The producer has a trace from this exact state whose every reached
callback site meets `P`. Unreached callbacks carry no obligation. -/
def Covered (k : DecodeKnot C) {β : Type} (F : DecodeKnot C → ElabM β)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (P : DecodeSite → Prop) : Prop :=
  ∃ sites, DecodeTrace C k F sc st memo sites ∧ ∀ site ∈ sites, P site

variable {C}

omit [FreshNames] in
/-- Strict decreases at the reached sites give the complete run under the cut. -/
theorem Covered.cut_run {k : DecodeKnot C} {β : Type} {F : DecodeKnot C → ElabM β}
    {sc : ElabScope} {st : ECtx × Nat} {memo : CallMemo}
    (μ : ElabV2.Call → ElabScope → α) (a : α)
    (h : Covered C k F sc st memo fun site =>
      WellFoundedRelation.rel (μ site.entry site.scope) a) :
    F k sc st memo = F (ElabV2.cut μ a k) sc st memo :=
  let ⟨_, trace, below⟩ := h
  trace.cut_run μ a below

omit [FreshNames] in
/-- Coverage transfers along an implication between site predicates. -/
theorem Covered.mono {k : DecodeKnot C} {β : Type} {F : DecodeKnot C → ElabM β}
    {sc : ElabScope} {st : ECtx × Nat} {memo : CallMemo} {P Q : DecodeSite → Prop}
    (h : Covered C k F sc st memo P) (imp : ∀ site, P site → Q site) :
    Covered C k F sc st memo Q :=
  let ⟨sites, trace, hp⟩ := h
  ⟨sites, trace, fun site hs => imp site (hp site hs)⟩

omit [FreshNames] in
/-- A stage that ignores the knot reaches no callback. -/
theorem Covered.const {k : DecodeKnot C} {β : Type} (op : ElabM β)
    {sc : ElabScope} {st : ECtx × Nat} {memo : CallMemo} {P : DecodeSite → Prop} :
    Covered C k (fun _ => op) sc st memo P :=
  ⟨[], .constant op sc st memo, fun _ h => nomatch h⟩

omit [FreshNames] in
/-- The continuation is covered only at the actual successful output and state. -/
theorem Covered.bind {k : DecodeKnot C} {β γ : Type} {F : DecodeKnot C → ElabM β}
    {G : DecodeKnot C → β → ElabM γ} {sc : ElabScope} {st : ECtx × Nat} {memo : CallMemo}
    {P : DecodeSite → Prop} (prior : Covered C k F sc st memo P)
    (suffix : ∀ v next nextMemo, F k sc st memo = .ok ((v, next), nextMemo) →
      Covered C k (fun K => G K v) sc next nextMemo P) :
    Covered C k (fun K => F K >>= G K) sc st memo P := by
  obtain ⟨es, tp, hp⟩ := prior
  cases h : F k sc st memo with
  | error err => exact ⟨es, .bindError tp h, hp⟩
  | ok result =>
    rcases result with ⟨⟨v, next⟩, nextMemo⟩
    obtain ⟨fs, tq, hq⟩ := suffix v next nextMemo h
    exact ⟨es ++ fs, .bindOk tp h tq, fun site hs => (List.mem_append.mp hs).elim (hp site) (hq site)⟩

omit [FreshNames] in
/-- A block is covered by its reached statements, each at its incoming state. -/
theorem Covered.stmts {k : DecodeKnot C} {sc : ElabScope} (ss : List RawStmt)
    {st : ECtx × Nat} {memo : CallMemo} {P : DecodeSite → Prop}
    (h : ∀ s st' memo', DecodeStmtReached C k sc ss st memo s st' memo' →
      P ⟨.stmt s, sc, st', memo'⟩) :
    Covered C k (fun K => elabStmtsPWith C (fun s => K (.stmt s)) ss) sc st memo P := by
  induction ss generalizing st memo with
  | nil => exact .const (pure [])
  | cons s ss ih =>
    refine .bind ⟨_, .call (.stmt s) sc st memo, fun site hs => ?_⟩ fun Q next nextMemo run =>
      .bind (ih fun t st' memo' reached => h t st' memo' (.inr ⟨Q, next, nextMemo, run, reached⟩))
        fun _ _ _ _ => .const _
    cases List.mem_singleton.mp hs
    exact h s st memo (.inl ⟨rfl, rfl, rfl⟩)

/-- The structural child is covered by the sites of its landed trace. -/
theorem Covered.hoist {k : DecodeKnot C} (e : RawExpr) {sc : ElabScope}
    {st : ECtx × Nat} {memo : CallMemo} {P : DecodeSite → Prop}
    (h : ∀ site, DecodeReached k (fun K => (callBodyRec C K).hoist e) sc st memo site → P site) :
    Covered C k (fun K => (callBodyRec C K).hoist e) sc st memo P :=
  let ⟨sites, trace⟩ := decodeActualHoist_trace C k e sc st memo
  ⟨sites, trace, fun site hs => h site ⟨sites, trace, hs⟩⟩

omit [FreshNames] in
private theorem run_bind {β γ : Type} {x : ElabM β} {f : β → ElabM γ} {sc : ElabScope}
    {st next : ECtx × Nat} {memo nextMemo : CallMemo} {v : β}
    (h : x sc st memo = .ok ((v, next), nextMemo)) :
    (x >>= f) sc st memo = f v sc next nextMemo := by
  change (do let ((a, s), n) ← x sc st memo; f a sc s n) = _
  rw [h]
  rfl

/-- Enter the arm of a call that constant folding leaves unchanged. -/
local macro "open_arm " e:term : tactic => `(tactic|
  (unfold hoistWith
   rw [show (liftM (RawExpr.foldConst $e) : ElabM RawExpr) = pure $e from rfl]
   simp -zeta only [pure_bind]))

omit [FreshNames] in
private theorem run_lift {β : Type} {x : Except String β} {sc : ElabScope}
    {st next : ECtx × Nat} {memo nextMemo : CallMemo} {v : β}
    (h : ElabM.lift x sc st memo = .ok ((v, next), nextMemo)) :
    x = .ok v ∧ next = st ∧ nextMemo = memo := by
  cases he : x with
  | error err => simp only [he] at h; cases h
  | ok w => simp only [he] at h; cases h; exact ⟨rfl, rfl, rfl⟩

omit [FreshNames] in
/-- Only the branch selected at this state is covered. -/
theorem Covered.ite {k : DecodeKnot C} {β : Type} {c : Prop} [Decidable c]
    {F G : DecodeKnot C → ElabM β} {sc : ElabScope} {st : ECtx × Nat} {memo : CallMemo}
    {P : DecodeSite → Prop} (taken : c → Covered C k F sc st memo P)
    (skipped : ¬c → Covered C k G sc st memo P) :
    Covered C k (fun K => if c then F K else G K) sc st memo P := by
  by_cases h : c
  · simpa only [if_pos h] using taken h
  · simpa only [if_neg h] using skipped h

/-- Equality that closing tactics do not solve by unifying an unknown side. -/
private def Opened {β : Type} (x y : β) : Prop := x = y

variable (C)

/-- The shared opening: the prelude block is covered at the state after the
actual opening, the resumed request at the state after the actual prelude. -/
private theorem afterSlice_covered (k : DecodeKnot C) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (view : RawExpr) (next : SliceView → RawExpr) (P : DecodeSite → Prop)
    (prelude : ∀ opened st1 memo1, sliceDecodeOpen view sc st memo = .ok ((opened, st1), memo1) →
      ∀ s st2 memo2, DecodeStmtReached C k sc opened.2 st1 memo1 s st2 memo2 →
        P ⟨.stmt s, sc, st2, memo2⟩)
    (resume : ∀ out st1 memo1,
      sliceDecodePrefix C (callBodyRec C k) view sc st memo = .ok ((out, st1), memo1) →
      Covered C k (fun K => (callBodyRec C K).hoist (next out.1)) sc st1 memo1 P) :
    Covered C k (fun K => do
      let fresh ← freshCapture "mv"
      let opened ← ElabM.lift (inlineSliceOpen (toString fresh) view)
      let Q ← (callBodyRec C K).elabStmtsP opened.2
      let out ← (callBodyRec C K).hoist (next opened.1)
      pure (Q ++ out.1, out.2)) sc st memo P := by
  refine .bind (.const _) fun fresh st1 memo1 h1 => .bind (.const _) fun opened st2 memo2 h2 => ?_
  have hopen : sliceDecodeOpen view sc st memo = .ok ((opened, st2), memo2) :=
    (run_bind h1).trans h2
  refine .bind (.stmts opened.2 (prelude opened st2 memo2 hopen)) fun Q st3 memo3 h3 =>
    .bind (resume (opened.1, Q) st3 memo3 ?_) fun _ _ _ _ => .const _
  exact (run_bind hopen).trans ((run_bind h3).trans rfl)

/-- `#sliceLength`: the reached prelude statements, then the opened length,
whose height is below the entry's. -/
theorem sliceLength_covered (k : DecodeKnot C) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (view : RawExpr) (P : DecodeSite → Prop)
    (prelude : ∀ opened st1 memo1, sliceDecodeOpen view sc st memo = .ok ((opened, st1), memo1) →
      ∀ s st2 memo2, DecodeStmtReached C k sc opened.2 st1 memo1 s st2 memo2 →
        P ⟨.stmt s, sc, st2, memo2⟩)
    (length : ∀ out st1 memo1,
      sliceDecodePrefix C (callBodyRec C k) view sc st memo = .ok ((out, st1), memo1) →
      height out.1.len < height (.call "#sliceLength" [view]) →
      Covered C k (fun K => (callBodyRec C K).hoist out.1.len) sc st1 memo1 P) :
    Covered C k (fun K => hoistWith C (callBodyRec C K) (.call "#sliceLength" [view]))
      sc st memo P := by
  open_arm (.call "#sliceLength" [view])
  exact afterSlice_covered C k sc st memo view SliceView.len P prelude fun out st1 memo1 run =>
    length out st1 memo1 run (sliceLength_run_request_lt C _ sc view out ⟨_, _, _, _, run⟩)

/-- `#sliceAt`: the reached prelude statements, then the subscript of the
opened base, offset and length, whose height is below the entry's. -/
theorem sliceAt_covered (k : DecodeKnot C) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (view ix : RawExpr) (P : DecodeSite → Prop)
    (prelude : ∀ opened st1 memo1, sliceDecodeOpen view sc st memo = .ok ((opened, st1), memo1) →
      ∀ s st2 memo2, DecodeStmtReached C k sc opened.2 st1 memo1 s st2 memo2 →
        P ⟨.stmt s, sc, st2, memo2⟩)
    (subscript : ∀ out st1 memo1,
      sliceDecodePrefix C (callBodyRec C k) view sc st memo = .ok ((out, st1), memo1) →
      let e := RawExpr.index (.name out.1.base)
        (.call "#sliceIndex" [out.1.off, out.1.len, ix, .field (.name out.1.base) "length"])
      height e < height (.call "#sliceAt" [view, ix]) →
      Covered C k (fun K => (callBodyRec C K).hoist e) sc st1 memo1 P) :
    Covered C k (fun K => hoistWith C (callBodyRec C K) (.call "#sliceAt" [view, ix]))
      sc st memo P := by
  open_arm (.call "#sliceAt" [view, ix])
  exact afterSlice_covered C k sc st memo view (fun v => .index (.name v.base)
    (.call "#sliceIndex" [v.off, v.len, ix, .field (.name v.base) "length"])) P prelude
    fun out st1 memo1 run => subscript out st1 memo1 run
      (sliceAt_run_request_lt C _ sc view ix out ⟨_, _, _, _, run⟩)

/-- `#sliceDecode`: the reached prelude statements, then the ABI decode of
the opened view with the original arguments, below the entry's height. -/
theorem sliceDecode_covered (k : DecodeKnot C) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (view : RawExpr) (rest : List RawExpr) (P : DecodeSite → Prop)
    (prelude : ∀ opened st1 memo1, sliceDecodeOpen view sc st memo = .ok ((opened, st1), memo1) →
      ∀ s st2 memo2, DecodeStmtReached C k sc opened.2 st1 memo1 s st2 memo2 →
        P ⟨.stmt s, sc, st2, memo2⟩)
    (decode : ∀ out st1 memo1,
      sliceDecodePrefix C (callBodyRec C k) view sc st memo = .ok ((out, st1), memo1) →
      let e := RawExpr.call "abi.decode"
        (.call sliceViewName [.name out.1.base, out.1.off, out.1.len] :: rest)
      height e < height (.call "#sliceDecode" (view :: rest)) →
      Covered C k (fun K => (callBodyRec C K).hoist e) sc st1 memo1 P) :
    Covered C k (fun K => hoistWith C (callBodyRec C K) (.call "#sliceDecode" (view :: rest)))
      sc st memo P := by
  open_arm (.call "#sliceDecode" (view :: rest))
  exact afterSlice_covered C k sc st memo view (fun v => .call "abi.decode"
    (.call sliceViewName [.name v.base, v.off, v.len] :: rest)) P prelude
    fun out st1 memo1 run => decode out st1 memo1 run
      (sliceDecode_run_request_lt C _ sc view rest out ⟨_, _, _, _, run⟩)

/-- `#sliceCopy`: the reached prelude statements, then the reached statements
of the generated allocation and copy loop. The block is the one built from
the actual opening, context, three fresh names and element copy, and comes
with its landed count and height bounds. Each refusal precedes the block. -/
theorem sliceCopy_covered (k : DecodeKnot C) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (view : RawExpr) (P : DecodeSite → Prop)
    (prelude : ∀ opened st1 memo1, sliceDecodeOpen view sc st memo = .ok ((opened, st1), memo1) →
      ∀ s st2 memo2, DecodeStmtReached C k sc opened.2 st1 memo1 s st2 memo2 →
        P ⟨.stmt s, sc, st2, memo2⟩)
    (body : ∀ out Γ q memo1,
      sliceDecodePrefix C (callBodyRec C k) view sc st memo = .ok ((out, (Γ, q)), memo1) →
      ∀ E (p : MPath C Γ.toNCtx.ctx (.ref (.array E))),
      synth C Γ.toNCtx (.name out.1.base) = .ok (.mpath (.ref (.array E)) p) →
      let ws := exprShape C Γ (.name out.1.base)
      (ws.any fun (n, _) => n.endsWith "#enum" || (n.splitOn "#function").length > 1) ≠ true →
      let L := toString (Var.fresh "se" q)
      let j := toString (Var.fresh "se" (q + 1))
      let r := toString (Var.fresh "mv" (q + 2))
      ∀ copy st2 memo2, sliceElementCopy E ws
        (.index (.name out.1.base) (sliceAdd out.1.off (.name j)))
        (.index (.name r) (.name j)) sc (Γ, q + 3) memo1 = .ok ((copy, st2), memo2) →
      let T := if abiTyName ws "" (.ref (.array E)) == some "bytes" then RawTy.named "bytes"
        else rawTyW ws (.ref (.array E)) ""
      let block := sliceCopyBody out.1 T L j r copy
      ElabLoopMeasure.listCount block ≤ 2 ∧
        ElabV2.listHeight block ≤ max (height out.1.len) (height out.1.off + 3) →
      ∀ s st3 memo3, DecodeStmtReached C k sc block st2 memo2 s st3 memo3 →
        P ⟨.stmt s, sc, st3, memo3⟩) :
    Covered C k (fun K => hoistWith C (callBodyRec C K) (.call "#sliceCopy" [view]))
      sc st memo P := by
  revert prelude body
  rw [show (fun K => hoistWith C (callBodyRec C K) (.call "#sliceCopy" [view])) = _ from
    funext fun K => show Opened _ _ from by
      open_arm (.call "#sliceCopy" [view])
      split
      all_goals first
        | contradiction
        | (injections; done)
        | (injections; subst_vars
           exact (‹∀ v : RawExpr, "#sliceCopy" = "#sliceCopy" → [view] = [v] → False› view rfl rfl).elim)
        | (exfalso; simp_all; done)
        | (injections; subst_vars; dsimp only; exact Eq.refl _)]
  intro prelude body
  refine .bind (.const _) fun fresh st1 memo1 h1 => .bind (.const _) fun opened st2 memo2 h2 => ?_
  have hopen : sliceDecodeOpen view sc st memo = .ok ((opened, st2), memo2) :=
    (run_bind h1).trans h2
  refine .bind (.stmts opened.2 (prelude opened st2 memo2 hopen)) fun Q st3 memo3 h3 => ?_
  have hprefix : sliceDecodePrefix C (callBodyRec C k) view sc st memo =
      .ok (((opened.1, Q), st3), memo3) := (run_bind hopen).trans ((run_bind h3).trans rfl)
  obtain ⟨Γ, q⟩ := st3
  refine .bind (.const _) fun Γ' st4 memo4 h4 => ?_
  cases h4
  refine .bind (.const _) fun t st5 memo5 h5 => ?_
  obtain ⟨hsynth, rfl, rfl⟩ := run_lift h5
  cases t <;> (try dsimp only) <;> try exact .const _
  rename_i ty p
  cases ty <;> (try dsimp only) <;> try exact .const _
  rename_i R
  cases R <;> (try dsimp only) <;> try exact .const _
  rename_i E
  refine .ite (fun _ => .bind (.const _) fun _ _ _ h => nomatch h) fun allowed => ?_
  refine .bind (.const _) fun L st6 memo6 h6 => .bind (.const _) fun j st7 memo7 h7 =>
    .bind (.const _) fun r st8 memo8 h8 => .bind (.const _) fun copy st9 memo9 h9 => ?_
  cases h6
  cases h7
  cases h8
  exact .bind (.stmts _ (body (opened.1, Q) _ _ _ hprefix _ p hsynth allowed copy _ _ h9
    (sliceCopyBody_measure_of_copy sc opened.1 _ _ _ _ E _ copy ⟨_, _, _, _, h9⟩)))
    fun _ _ _ _ => .const _

/-- The index sent on by `#sliceIndex` and the state after it: the hoisted
index itself where it is read directly, otherwise the fresh name and the
state returned by its reached declaration. -/
def IndexHeld (k : DecodeKnot C) (sc : ElabScope) (kv : RawExpr) (Γ : ECtx) (q : Nat)
    (memo : CallMemo) (xv : RawExpr) (st' : ECtx × Nat) (memo' : CallMemo) : Prop :=
  (sliceIndexDirect C Γ kv = true ∧ xv = kv ∧ st' = (Γ, q) ∧ memo' = memo) ∨
  (sliceIndexDirect C Γ kv ≠ true ∧ xv = .name (toString (Var.fresh "se" q)) ∧
    ∃ Q, elabStmtsPWith C (fun s => k (.stmt s)) (sliceIndexDecl kv (Var.fresh "se" q))
      sc (Γ, q + 1) memo = .ok ((Q, st'), memo'))

/-- `#sliceIndex`: the index hoist; the declaration holding a returned index
that is not read directly, with its fresh name; then, from the state `IndexHeld`
names, the length hoist and, after the actual bounds guard, the addition.
No height bound on the hoisted index is supplied; that stays with the rank. -/
theorem sliceIndex_covered (k : DecodeKnot C) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (off len ix past : RawExpr) (P : DecodeSite → Prop)
    (index : Covered C k (fun K => (callBodyRec C K).hoist ix) sc st memo P)
    (hold : ∀ kh Γ q memo1, (callBodyRec C k).hoist ix sc st memo = .ok ((kh, (Γ, q)), memo1) →
      sliceIndexDirect C Γ kh.2 ≠ true →
      P ⟨.stmt (.decl (.named "uint") (toString (Var.fresh "se" q)) (some kh.2)), sc,
        (Γ, q + 1), memo1⟩)
    (rest : ∀ kh Γ q memo1, (callBodyRec C k).hoist ix sc st memo = .ok ((kh, (Γ, q)), memo1) →
      ∀ xv st2 memo2, IndexHeld C k sc kh.2 Γ q memo1 xv st2 memo2 →
      Covered C k (fun K => (callBodyRec C K).hoist len) sc st2 memo2 P ∧
      ∀ lh st3 memo3, (callBodyRec C k).hoist len sc st2 memo2 = .ok ((lh, st3), memo3) →
      ∀ guard st4 memo4, checkIn C st3.1.toNCtx .bool (.binop .lt xv lh.2) sc st3 memo3 =
        .ok ((guard, st4), memo4) →
      Covered C k (fun K => (callBodyRec C K).hoist (sliceAdd off xv)) sc st4 memo4 P) :
    Covered C k (fun K => hoistWith C (callBodyRec C K) (.call "#sliceIndex" [off, len, ix, past]))
      sc st memo P := by
  open_arm (.call "#sliceIndex" [off, len, ix, past])
  dsimp only
  refine .bind index fun kh st1 memo1 h1 => .bind (.const _) fun Γk st1' memo1' hctx => ?_
  obtain ⟨Γ, q⟩ := st1
  obtain ⟨rfl, rfl, rfl⟩ : Γ = Γk ∧ (Γ, q) = st1' ∧ memo1 = memo1' := by
    cases hctx; exact ⟨rfl, rfl, rfl⟩
  have tail (xv : RawExpr) (st2 : ECtx × Nat) (memo2 : CallMemo)
      (held : IndexHeld C k sc kh.2 Γ q memo1 xv st2 memo2) (Q : SProg C) :
      Covered C k (fun K => do
        let lh ← (callBodyRec C K).hoist len
        let Γn ← nctx
        let guard ← checkIn C Γn .bool (.binop .lt xv lh.2)
        let scope ← read
        let sum ← (callBodyRec C K).hoist (sliceAdd off xv)
        pure (kh.1 ++ Q ++ lh.1 ++ [.of Γn (if scope.selfFrame || scope.retainFailureData
          then panicStmt 0x32 guard else .require guard)] ++ sum.1, sum.2)) sc st2 memo2 P := by
    obtain ⟨hlen, hsum⟩ := rest kh Γ q memo1 h1 xv st2 memo2 held
    refine .bind hlen fun lh st3 memo3 h3 => .bind (.const _) fun Γn st3' memo3' hn => ?_
    cases hn
    refine .bind (.const _) fun guard st4 memo4 h4 => .bind (.const _) fun scope st4' memo4' hr => ?_
    cases hr
    exact .bind (hsum lh st3 memo3 h3 guard st4 memo4 h4) fun _ _ _ _ => .const _
  refine .ite (fun direct => tail kh.2 (Γ, q) memo1 (.inl ⟨direct, rfl, rfl, rfl⟩) [])
    fun captured => .bind (.const _) fun fresh st2 memo2 hfresh => ?_
  cases hfresh
  refine .bind (.stmts _ ?_) fun Q st3 memo3 hQ =>
    tail _ st3 memo3 (.inr ⟨captured, rfl, Q, hQ⟩) Q
  rintro s st' memo' (⟨rfl, rfl, rfl⟩ | ⟨_, _, _, _, impossible⟩)
  · exact hold kh _ _ _ h1 captured
  · cases impossible

/-- `#bytesIndex`: the base hoist; the index hoist after the actual base
capture; the shifted byte after the actual index capture and bounds guard.
No height bound on the captured operands is supplied; that stays with the rank. -/
theorem bytesIndex_covered (k : DecodeKnot C) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (b i : RawExpr) (n : Nat) (P : DecodeSite → Prop)
    (base : Covered C k (fun K => (callBodyRec C K).hoist b) sc st memo P)
    (rest : ∀ bh st1 memo1, (callBodyRec C k).hoist b sc st memo = .ok ((bh, st1), memo1) →
      ∀ bc st2 memo2, captureExpr C bh.2 sc st1 memo1 = .ok ((bc, st2), memo2) →
      Covered C k (fun K => (callBodyRec C K).hoist i) sc st2 memo2 P ∧
      ∀ ih st3 memo3, (callBodyRec C k).hoist i sc st2 memo2 = .ok ((ih, st3), memo3) →
      ∀ ic st4 memo4, captureExpr C ih.2 sc st3 memo3 = .ok ((ic, st4), memo4) →
      ∀ guard st5 memo5, checkIn C st4.1.toNCtx .bool (.binop .lt ic.2 (.num n)) sc st4 memo4 =
        .ok ((guard, st5), memo5) →
      Covered C k (fun K => (callBodyRec C K).hoist (.binop .mod (.binop .shr bc.2
        (.binop .mulW (.num 8) (.binop .subW (.num (n - 1)) ic.2))) (.num 256))) sc st5 memo5 P) :
    Covered C k (fun K => hoistWith C (callBodyRec C K) (.call "#bytesIndex" [b, i, .num n]))
      sc st memo P := by
  open_arm (.call "#bytesIndex" [b, i, .num n])
  dsimp only
  refine .bind base fun bh st1 memo1 h1 => .bind (.const _) fun bc st2 memo2 h2 => ?_
  obtain ⟨hindex, hbyte⟩ := rest bh st1 memo1 h1 bc st2 memo2 h2
  refine .bind hindex fun ih st3 memo3 h3 => .bind (.const _) fun ic st4 memo4 h4 =>
    .bind (.const _) fun Γn st4' memo4' hn => ?_
  cases hn
  refine .bind (.const _) fun guard st5 memo5 h5 => .bind (.const _) fun scope st5' memo5' hr => ?_
  cases hr
  exact .bind (hbyte ih st3 memo3 h3 ic st4 memo4 h4 guard st5 memo5 h5) fun _ _ _ _ => .const _

end Solidity.ElabAgree.HoistSlice
