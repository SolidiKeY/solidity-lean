import Solidity.Syntax.Elab.UncheckedNegationProducerV2
import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.Arithmetic
import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.NegationCastTransport

/-! Capture-preserving adapters for the unchecked signed-negation producer.
These equations retain both producer temporaries and the complete target state.
The receipt-derived producer equation and Source simulation are separate obligations.
-/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerNegation

variable {C : Contract} {Γ : Ctx}

/-- The two captures precede the destination write, including when it aliases
an operand. The second expression reads the context extended by the first. -/
def captures (unsignedName signedName : Var) (out : Idx Γ (.val .int))
    (first : Val C Γ .uint) (second : Val C (.val .uint :: Γ) .int) :
    Prog C Γ (.val .int :: .val .uint :: Γ) :=
  .cons (.declLocal .uint unsignedName (some first))
    (.cons (.declLocal .int signedName (some second))
      (.cons (.assignLocal (.there (.there out)) (.simple (.local .here))) .nil))

/-- Exact execution, including the first failing cast, with no projection of
successful states and no removal of either capture. -/
theorem captures_run (unsignedName signedName : Var) (out : Idx Γ (.val .int))
    (first : Val C Γ .uint) (second : Val C (.val .uint :: Γ) .int)
    (target : State C Γ) (fuel : Nat) :
    (captures unsignedName signedName out first second).runF fuel target = (do
      let u ← first.evalT target
      let v ← second.evalT (target.push (t := .val .uint) u)
      pure (⟨((target.setLocal out v).push (t := .val .uint) u).push (t := .val .int) v,
        List.prefix_refl _⟩ : Out C target.H (.val .int :: .val .uint :: Γ))) := by
  change (captures unsignedName signedName out first second).run target = _
  change TRun.seq (TRun.declLocal .uint (some first))
    (TRun.seq (TRun.declLocal .int (some second))
      (TRun.seq (TRun.assignLocal (.there (.there out)) (.simple (.local .here))) TRun.nil)) target = _
  unfold TRun.seq TRun.declLocal TRun.assignLocal TRun.nil
  dsimp only
  cases hfirst : first.evalT target with
  | error err => rfl
  | ok u =>
    simp only [bind, Except.bind, pure, Except.pure]
    cases hsecond : second.evalT (target.push (t := .val .uint) u) with
    | error err => rfl
    | ok v => rfl


open Solidity.Lowering.V07 in
/-- The reviewed arithmetic transport with arbitrary capture names and both
scratch bindings retained. This is typed-index execution, not producer name
selection: the canonical read must still come from representation linkage. -/
theorem captures_wrapped_run (unsignedName signedName : Var) (out : Idx Γ (.val .int))
    (target : State C Γ) (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (operand : Val C Γ .int) (x : Int)
    (hx : (SignedWidthCasts.ty bits valid).lo ≤ x ∧
      x ≤ (SignedWidthCasts.ty bits valid).hi)
    (read : operand.evalT target = .ok (integerValue
      (SignedWidthCasts.ty bits valid) x hx)) (fuel : Nat) :
    let u := integerValue .u256 (Source.IntTy.u256.wrap x)
      (Source.IntTy.u256.wrap_mem x)
    let t := SignedWidthCasts.ty bits valid
    let v := integerValue t (t.wrap (-x)) (t.wrap_mem (-x))
    (captures unsignedName signedName out (.unop .toUint rfl rfl operand)
      (UncheckedEntryV2.signedWord bits (.binop .subW rfl rfl
        (.simple (.lit 0 (by decide))) (.simple (.local .here))))).runF fuel target =
      .ok (⟨((target.setLocal out v).push (t := .val .uint) u).push (t := .val .int) v,
        List.prefix_refl _⟩ : Out C target.H (.val .int :: .val .uint :: Γ)) := by
  dsimp only
  have first := WordCasts.to_uint_run target operand x
    (SignedWidthCasts.word_range bits valid x hx) read
  have restored := NegationCastTransport.wrapped_run target bits valid out operand x hx read fuel
  rw [NegationCastTransport.program_run, first] at restored
  rw [captures_run, first]
  dsimp only [bind, Except.bind, pure, Except.pure] at restored ⊢
  cases second : (UncheckedEntryV2.signedWord bits (.binop .subW rfl rfl
      (.simple (.lit 0 (by decide))) (.simple (.local .here)))).evalT
      (target.push (t := .val .uint) (integerValue .u256
        (Source.IntTy.u256.wrap x) (Source.IntTy.u256.wrap_mem x))) with
  | error e =>
    simp only [second, bind, Except.bind] at restored
    cases restored
  | ok z =>
    simp only [second, bind, Except.bind, pure, Except.pure] at restored ⊢
    have value := congrArg (fun o : Out C target.H Γ => (TEnv.get out o.st.env).val)
      (Except.ok.inj restored)
    simp only [State.setLocal, State.withEnv, TEnv.get_set] at value
    have same := Subtype.ext value
    rw [same]

#print axioms captures_wrapped_run

open Solidity.Goals.Shrink.Lowering Solidity.Lowering.V07 in
/-- Writing the mapped destination and retaining both captures preserves all
other mapped locals, the complete global relation, and the original frame. -/
theorem captures_matching {E : Source.Env} {srcΓ : Source.RCtx}
    (G : Source.Glob E) (F : Source.Fr) (src : Source.EMState E srcΓ)
    (target : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 target.env)
    (glob : diagramV3.globRel src.2 target) (frame : FrameRel G F target)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (dest : Source.Idx srcΓ (.int (SignedWidthCasts.ty bits valid)))
    (out : Idx Γ (.val .int)) (mapped : m.slot dest = ⟨.val .int,out⟩)
    (z : Int) (hz : (SignedWidthCasts.ty bits valid).lo ≤ z ∧ z ≤ (SignedWidthCasts.ty bits valid).hi)
    (u : PrimTy.uint.Denote) :
    let v := integerValue (SignedWidthCasts.ty bits valid) z hz
    let post := ((target.setLocal out v).push (t := .val .uint) u).push (t := .val .int) v
    (m.wk (.drop (.drop .refl))).Related (fun τ u => diagramV3.valRel τ u)
      (src.1.set dest (.int z hz)) post.env ∧
      diagramV3.globRel src.2 post ∧ FrameRel G F post := by
  dsimp only
  refine ⟨?_,glob,frame⟩
  have written : m.Related (fun τ u => diagramV3.valRel τ u)
      (src.1.set dest (.int z hz))
      (TEnv.set out (integerValue (SignedWidthCasts.ty bits valid) z hz) target.env) :=
    m.related_write (fun τ u => diagramV3.valRel τ u) src.1 target.env
    related dest out mapped (.int z hz) (integerValue (SignedWidthCasts.ty bits valid) z hz)
    ⟨rfl,integer_related (SignedWidthCasts.ty bits valid) z hz⟩
  intro τ i
  exact m.related_wk (target.setLocal out (integerValue (SignedWidthCasts.ty bits valid) z hz))
    (fun τ u => diagramV3.valRel τ u) (src.1.set dest (.int z hz)) written
    (.drop (.drop .refl) : Thin Γ (.val .int :: .val .uint :: Γ))
    (integerValue (SignedWidthCasts.ty bits valid) z hz,u,
      (target.setLocal out (integerValue (SignedWidthCasts.ty bits valid) z hz)).env) i
open Solidity.Goals.Shrink.Lowering Solidity.Lowering.V07 in
/-- Compose published negation simulation with the exact two-capture execution.
The conversion is explicit and unchanged; this typed-index theorem does not
assert public producer selection or impose a restriction on the parent goal. -/
theorem captures_simulates {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr)
    (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (a dest : Source.Idx srcΓ (.int (SignedWidthCasts.ty bits valid)))
    (input out : Idx Γ (.val .int))
    (readMap : m.slot a = ⟨.val .int,input⟩) (destMap : m.slot dest = ⟨.val .int,out⟩)
    (h : Source.Conv E.isBase E.mapFree (.int (SignedWidthCasts.ty bits valid))
      (.int (SignedWidthCasts.ty bits valid)))
    (x : Int) (hx : (SignedWidthCasts.ty bits valid).lo ≤ x ∧ x ≤ (SignedWidthCasts.ty bits valid).hi)
    (read : src.1.get a = .int x hx) (unsignedName signedName : Var) :
    let program := captures unsignedName signedName out
      (.unop .toUint rfl rfl (.simple (.local input)))
      (UncheckedEntryV2.signedWord bits (.binop .subW rfl rfl
        (.simple (.lit 0 (by decide))) (.simple (.local .here))))
    let thin : Thin Γ (.val .int :: .val .uint :: Γ) := .drop (.drop .refl)
    let run := fun n => (Source.execS G F n nps ph
      (negationBlock (R := R) (M := M) (SignedWidthCasts.ty bits valid) dest a h)
      src.1).run (.nil,src.2)
    (∀ n, (run n).1 ≠ .error .timeout →
      diagramV3.Final m thin (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge →
      ∃ j, diagramV3.Final m thin (run j) (program.runF n tgt)) ∧
    (∀ n, ∃ post, program.runF n tgt = .ok post ∧ FrameRel G F post.st) := by
  let t := SignedWidthCasts.ty bits valid
  let statement := negationBlock (E := E) (R := R) (M := M) t dest a h
  let run := fun n => (Source.execS G F n nps ph statement src.1).run (.nil,src.2)
  have family := integerFamily m src.1 tgt.env related t
    (fun _ : Unit => a) (fun _ => input) (fun _ => readMap)
  have operand : (Val.simple (.local input)).evalT tgt = .ok (integerValue t x hx) :=
    congrArg Except.ok (family.read () x hx read)
  have base := negation_simulates (R := R) (M := M) G F nps ph src tgt m related glob frame
    bits valid a dest input out readMap destMap h x hx read
    (.cons (.assignLocal out (SignedNegation.negValue bits (.simple (.local input)))) .nil) rfl
  have targetRun := captures_wrapped_run unsignedName signedName out tgt bits valid
    (.simple (.local input)) x hx operand
  have matched := captures_matching G F src tgt m related glob frame bits valid dest out destMap
    (t.wrap (-x)) (t.wrap_mem (-x))
    (integerValue .u256 (Source.IntTy.u256.wrap x) (Source.IntTy.u256.wrap_mem x))
  have sourceRun : run 8 = (.ok (.normal (src.1.set dest (Source.intWrap t (-x)))), (.nil,src.2)) :=
    negation_source G F 0 nps ph src bits valid dest a h x hx read
  have done8 : (run 8).1 ≠ .error .timeout := by rw [sourceRun]; intro bad; cases bad
  refine ⟨?_,base.2.1,?_,?_⟩
  · intro n hn
    have same : run n = run 8 := by
      rcases Nat.le_total n 8 with le | le
      · exact (base.2.1 n 8 le hn).symm
      · exact base.2.1 8 n le done8
    change diagramV3.Final m (.drop (.drop .refl)) (run n) _
    rw [same,sourceRun,targetRun]
    exact ⟨matched.1,matched.2.1⟩
  · intro n _
    refine ⟨8,?_⟩
    change diagramV3.Final m (.drop (.drop .refl)) (run 8) _
    rw [sourceRun,targetRun]
    exact ⟨matched.1,matched.2.1⟩
  · intro n
    exact ⟨_,targetRun n,matched.2.2⟩
#print axioms captures_matching
#print axioms captures_simulates
open Solidity.Lowering.V07 Solidity.Goals.Shrink.Lowering in
/-- Exact raw producer lookup and actual Source resolution select the same
aligned slot. Parsed-name collisions, shadowing and aliases are unrestricted;
the mapping is derived from the retained spelling order, not assumed. -/
theorem raw_local_mapped (E : Source.Env) (names : List String) (scope : Option String)
    (locals : ECtx) {srcΓ : Source.RCtx} (m : ContextMap srcΓ locals.toNCtx.ctx)
    (aligned : Aligned m) (retained : locals.map Prod.fst = names)
    {τ : Source.STy} (source : Source.Idx srcΓ τ) (x : String)
    (resolved : E.resolve names scope x = some (.loc source.toNat))
    (bits : Nat) (metadata : List (String × Nat))
    (found : Semantics.lookupBy x locals = some (.val .int bits metadata)) :
    ∃ input : Idx locals.toNCtx.ctx (.val .int),
      UncheckedNegationProducerV2.rawFind locals x = some ⟨.val .int bits metadata,input⟩ ∧
      m.slot source = ⟨.val .int,input⟩ := by
  obtain ⟨input, selected⟩ := UncheckedNegationProducerV2.rawFind_exists locals x _ found
  have atSource : names.idxOf? x = some source.toNat := by
    cases Source.Env.resolve_sound resolved with
    | inLocals i index => exact index
  have position := UncheckedNegationProducerV2.rawFind_position locals x
  rw [selected, Option.map_some, retained, atSource] at position
  exact ⟨input, selected, Total.Simulation.slot_eq_of_toNat (m.slot source).2 input
    ((aligned.positional source).trans (Option.some.inj position).symm)⟩

#print axioms raw_local_mapped

open Solidity.Goals.Shrink.Lowering Solidity.Lowering.V07 in
/-- Source resolution and representation derive the canonical read of the
actual raw-selected producer operand. No mapped-index or target-read equality
is assumed; arbitrary metadata and raw spelling collisions are retained. -/
theorem raw_operand_run (E : Source.Env) (names : List String) (scope : Option String)
    (locals : ECtx) {srcΓ : Source.RCtx} (m : ContextMap srcΓ locals.toNCtx.ctx)
    (aligned : Aligned m) (retained : locals.map Prod.fst = names)
    (src : Source.EMState E srcΓ) (target : State C locals.toNCtx.ctx)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 target.env)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (source : Source.Idx srcΓ (.int (SignedWidthCasts.ty bits valid))) (name : String)
    (resolved : E.resolve names scope name = some (.loc source.toNat))
    (metadata : List (String × Nat))
    (found : Semantics.lookupBy name locals = some (.val .int bits metadata))
    (x : Int) (hx : (SignedWidthCasts.ty bits valid).lo ≤ x ∧
      x ≤ (SignedWidthCasts.ty bits valid).hi)
    (read : src.1.get source = .int x hx) :
    ∃ input : Idx locals.toNCtx.ctx (.val .int),
      UncheckedNegationProducerV2.rawFind locals name = some ⟨.val .int bits metadata,input⟩ ∧
      (Val.simple (.local input) : Val C locals.toNCtx.ctx .int).evalT target =
        .ok (integerValue (SignedWidthCasts.ty bits valid) x hx) := by
  obtain ⟨input, selected, mapped⟩ := raw_local_mapped E names scope locals m
    aligned retained source name resolved bits metadata found
  have family := integerFamily m src.1 target.env related (SignedWidthCasts.ty bits valid)
    (fun _ : Unit => source) (fun _ => input) (fun _ => mapped)
  exact ⟨input, selected, congrArg Except.ok (family.read () x hx read)⟩

#print axioms raw_operand_run


open Solidity.Goals.Shrink.Lowering Solidity.Lowering.V07 in
/-- Source resolution derives both physical indices in the actual producer and
its chain placement. The real destination fit check and every elaboration state
remain in the equation; this helper boundary is not a public-entry receipt. -/
theorem placed_from_source [FreshNames] (E : Source.Env) (names : List String)
    (scope : Option String) (locals : ECtx) {srcΓ : Source.RCtx}
    (m : ContextMap srcΓ locals.toNCtx.ctx) (aligned : Aligned m)
    (retained : locals.map Prod.fst = names)
    {operandTy destTy : Source.STy}
    (operand : Source.Idx srcΓ operandTy) (dest : Source.Idx srcΓ destTy)
    (a d : String)
    (ar : E.resolve names scope a = some (.loc operand.toNat))
    (dr : E.resolve names scope d = some (.loc dest.toNat))
    (bits destBits counter : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (am dm : List (String × Nat))
    (ha : Semantics.lookupBy a locals = some (.val .int bits am))
    (hd : Semantics.lookupBy d locals = some (.val .int destBits dm))
    (rc : ElabRec C) (sc : ElabScope) (memo : CallMemo) :
    ∃ input out : Idx locals.toNCtx.ctx (.val .int),
      m.slot operand = ⟨.val .int,input⟩ ∧ m.slot dest = ⟨.val .int,out⟩ ∧
      let j := UncheckedNegationProducerV2.start C locals sc d a counter
      let y := toString (Var.fresh "se" (j+1))
      let after : ECtx := (y,.val .int bits)::
        (toString (Var.fresh "se" j),.val .uint 256)::locals
      UncheckedNegationProducerV2.placedRaw C rc bits d a sc locals counter memo = (do
        fitCheck C after .int destBits (.name y)
        pure ((⟨.val .int::.val .uint::locals.toNCtx.ctx,
          captures (.fresh "se" j) (.fresh "se" (j+1)) out
            (.unop .toUint rfl rfl (.simple (.local input)))
            (UncheckedEntryV2.signedWord bits (.binop .subW rfl rfl
              (.simple (.lit 0 (by decide))) (.simple (.local .here))))⟩,
          (after,j+2)),memo)) := by
  have select {τ : Source.STy} (source : Source.Idx srcΓ τ) (name : String)
      (resolved : E.resolve names scope name = some (.loc source.toNat))
      (width : Nat) (metadata : List (String × Nat))
      (found : Semantics.lookupBy name locals = some (.val .int width metadata)) :
      ∃ i : Idx locals.toNCtx.ctx (.val .int),
        UncheckedNegationProducerV2.rawFind locals name = some ⟨.val .int width metadata,i⟩ ∧
        m.slot source = ⟨.val .int,i⟩ := by
    obtain ⟨i, selected⟩ := UncheckedNegationProducerV2.rawFind_exists locals name _ found
    have atSource : names.idxOf? name = some source.toNat := by
      cases Source.Env.resolve_sound resolved with
      | inLocals j index => exact index
    have position := UncheckedNegationProducerV2.rawFind_position locals name
    rw [selected, Option.map_some, retained, atSource] at position
    exact ⟨i, selected, Total.Simulation.slot_eq_of_toNat (m.slot source).2 i
      ((aligned.positional source).trans (Option.some.inj position).symm)⟩
  obtain ⟨input, selectedInput, mappedInput⟩ := select operand a ar bits am ha
  obtain ⟨out, selectedOutput, mappedOutput⟩ := select dest d dr destBits dm hd
  refine ⟨input, out, mappedInput, mappedOutput, ?_⟩
  exact UncheckedNegationProducerV2.placedRaw_run C rc locals d a bits destBits counter
    valid am dm input out selectedInput selectedOutput sc memo

#print axioms placed_from_source

/-- The actual Source spelling of one primitive local negation assignment. -/
def sourceExpr (dest operand : String) : Source.Syn .expr :=
  .assign .assign (.ident dest) (.unaryPrefix .neg (.ident operand))

def raw (dest operand : String) : List RawStmt :=
  [.unchecked [.assign (.name dest) (.unop .neg (.name operand))]]

/-- Lowering preserves this exact block and every state layer for arbitrary
names, return slots, reader scope, fresh counter and memo. -/
theorem raw_lower [FreshNames] (dest operand : String) (rs : Option (List String))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (((lowerLoops rs (raw dest operand)).run sc).run st).run memo =
      .ok ((raw dest operand, st), memo) := by
  simp only [raw, lowerLoops, LowerKernel.fixed.1, LowerKernel.listStep,
    LowerKernel.fixed.2.1, LowerKernel.stmtStep, LowerKernel.stmtOutside,
    LowerKernel.stmtInside]
  rfl

#print axioms raw_lower

def sourceItems (dest operand : String) : Source.Syn (.list (.item .body)) :=
  .cons (.uncheckedItem (.block
    (.cons (.stmtItem (.simpleStmt (.exprStmt (sourceExpr dest operand)))) .nil))) .nil

def sourceSyntax (dest operand : String) : Source.Syn (.stmt .body) :=
  .blockStmt (.block (sourceItems dest operand))

/-- The published spelling relation connects the exact raw input to this block. -/
theorem source_spelled (T : Solidity.Correctness.Lowering.Total.Decode.Tables)
    (dest operand : String) :
    Solidity.Correctness.Lowering.Total.Spells.ItemsT T .body
      (raw dest operand) (sourceItems dest operand) :=
  .unchecked (.stmt (.simple (.assign (.name dest) (.neg (.name operand)))) .nil) .nil


/-- The assignment conversion is derived, rather than required as an extra
assumption. The operand of unary negation needs no conversion. -/
theorem integer_identity (E : Source.Env) (t : Source.IntTy) :
    (Source.STy.int t).implicit E.isBase E.mapFree (.int t) = true := by
  change Source.IntTy.implicit t t = true
  simp only [Source.IntTy.implicit, beq_self_eq_true, Nat.le_refl,
    decide_true, Bool.and_true, Bool.true_or]

/-- Construct the ordinary published typing derivation from name resolution.
There is no distinctness requirement on names or indices. -/
def sourceTyping (Q : Source.Ctx) (L : List (String × Source.STy))
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (dest operand : String) (di ai : Nat)
    (dr : (Q.at L).resolve dest = some (.loc di))
    (ar : (Q.at L).resolve operand = some (.loc ai))
    (dt : (Q.at L).tys[di]? = some (.int (Solidity.Lowering.V07.SignedWidthCasts.ty bits valid)))
    (ah : (Q.at L).tys[ai]? = some (.int (Solidity.Lowering.V07.SignedWidthCasts.ty bits valid))) :
    Source.StmtD Q L (sourceSyntax dest operand) L :=
  .block (.unchecked (.stmt (.expr
    (.assign (.loc dr dt) (.neg (.loc ar ah) rfl)
      (integer_identity Q.env _) rfl)
      (by simp only [sourceExpr, Source.Syn.isUnderscore, Bool.and_false])) .nil) .nil)

/-- Resolution retains exactly the unchecked block and assignment conversion
used by the published local simulation theorem. This is a typing link, not an
elaboration receipt or a producer-program equality. -/
theorem source_resolved (Q : Source.Ctx) (L : List (String × Source.STy))
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (dest operand : String) (di ai : Nat)
    (dr : (Q.at L).resolve dest = some (.loc di))
    (ar : (Q.at L).resolve operand = some (.loc ai))
    (dt : (Q.at L).tys[di]? = some (.int (Solidity.Lowering.V07.SignedWidthCasts.ty bits valid)))
    (ah : (Q.at L).tys[ai]? = some (.int (Solidity.Lowering.V07.SignedWidthCasts.ty bits valid))) :
    (sourceTyping Q L bits valid dest operand di ai dr ar dt ah).toR =
      negationBlock (R := Q.rets) (M := Q.inModifier)
        (Solidity.Lowering.V07.SignedWidthCasts.ty bits valid)
        (Source.Idx.ofGet? _ di dt) (Source.Idx.ofGet? _ ai ah)
        (.inl (integer_identity Q.env _)) := rfl


/-- The actual fit check succeeds for the newly captured signed value at its
own width. Caller names and metadata cannot shadow this newest binding. -/
private theorem fit_capture_same [FreshNames] (C : Contract) (locals : ECtx)
    (name : String) (bits : Nat) :
    fitCheck C ((name, .val .int bits) :: locals) .int bits (.name name) = .ok () := by
  have found : Semantics.lookupBy name ((name, .val .int bits) :: locals) =
      some (.val .int bits) := by simp [Semantics.lookupBy]
  have ty := UncheckedQuotRemProducerV2.raw_name_type C _ name .int bits [] found
  simp [fitCheck, RawExpr.litVal?, ty, Nat.lt_irrefl]
  rfl

open Solidity.Goals.Shrink.Lowering Solidity.Lowering.V07 in
/-- Actual repaired-helper placement and all four simulation guarantees for
same-width signed locals. Both slot selection and emitted syntax are derived;
fit checking and identity conversion are discharged. Public-entry selection and
remaining conversion families are separate obligations, not exclusions here. -/
theorem placed_simulates [FreshNames] {E : Source.Env} {R : List Source.STy} {M : Bool}
    (names : List String) (scope : Option String) (locals : ECtx) {srcΓ : Source.RCtx}
    (m : ContextMap srcΓ locals.toNCtx.ctx) (aligned : Aligned m)
    (retained : locals.map Prod.fst = names)
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (target : State C locals.toNCtx.ctx)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 target.env)
    (glob : diagramV3.globRel src.2 target) (frame : FrameRel G F target)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (operand dest : Source.Idx srcΓ (.int (SignedWidthCasts.ty bits valid)))
    (a d : String)
    (ar : E.resolve names scope a = some (.loc operand.toNat))
    (dr : E.resolve names scope d = some (.loc dest.toNat))
    (am dm : List (String × Nat))
    (ha : Semantics.lookupBy a locals = some (.val .int bits am))
    (hd : Semantics.lookupBy d locals = some (.val .int bits dm))
    (x : Int) (hx : (SignedWidthCasts.ty bits valid).lo ≤ x ∧
      x ≤ (SignedWidthCasts.ty bits valid).hi)
    (read : src.1.get operand = .int x hx)
    (rc : ElabRec C) (sc : ElabScope) (counter : Nat) (memo : CallMemo) :
    let j := UncheckedNegationProducerV2.start C locals sc d a counter
    let after : ECtx := (toString (Var.fresh "se" (j+1)),.val .int bits)::
      (toString (Var.fresh "se" j),.val .uint 256)::locals
    let run := fun n => (Source.execS G F n nps ph
      (negationBlock (R := R) (M := M) (SignedWidthCasts.ty bits valid) dest operand
        (.inl (integer_identity E _))) src.1).run (.nil,src.2)
    ∃ program : Prog C locals.toNCtx.ctx (.val .int::.val .uint::locals.toNCtx.ctx),
      UncheckedNegationProducerV2.placedRaw C rc bits d a sc locals counter memo =
        .ok ((⟨_,program⟩,(after,j+2)),memo) ∧
      (∀ n, (run n).1 ≠ .error .timeout →
        diagramV3.Final m (.drop (.drop .refl)) (run n)
          (program.runF (diagramV3.fuel n) target)) ∧
      (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
      (∀ n, program.runF n target ≠ .error .diverge →
        ∃ j, diagramV3.Final m (.drop (.drop .refl)) (run j) (program.runF n target)) ∧
      (∀ n, ∃ post, program.runF n target = .ok post ∧ FrameRel G F post.st) := by
  obtain ⟨input, out, readMap, destMap, placed⟩ := placed_from_source E names scope locals m
    aligned retained operand dest a d ar dr bits bits counter valid am dm ha hd rc sc memo
  dsimp only at placed ⊢
  rw [fit_capture_same] at placed
  simp only [bind, Except.bind, pure, Except.pure] at placed
  refine ⟨_,placed,?_⟩
  exact captures_simulates (R := R) (M := M) G F nps ph src target m related glob frame
    bits valid operand dest input out readMap destMap (.inl (integer_identity E _))
    x hx read (.fresh "se" (UncheckedNegationProducerV2.start C locals sc d a counter))
    (.fresh "se" (UncheckedNegationProducerV2.start C locals sc d a counter+1))

#print axioms placed_simulates

#print axioms integer_identity
#print axioms source_spelled
#print axioms source_resolved

#print axioms captures_run

open Solidity.Lowering.V07 in
/-- Signed widening is admitted by the actual Source implicit-conversion rule.
The width ordering describes this local conversion family, not a parent premise. -/
theorem signed_widen_allowed (bits destBits : Nat)
    (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (destValid : destBits % 8 = 0 ∧ 8 ≤ destBits ∧ destBits ≤ 256)
    (le : bits ≤ destBits) :
    (SignedWidthCasts.ty bits valid).implicit (SignedWidthCasts.ty destBits destValid) = true := by
  simp [Source.IntTy.implicit, SignedWidthCasts.ty, le]

open Solidity.Lowering.V07 in
/-- Integer widening retains the complete interpreter state, including the
same-type shortcut. Its range proof comes from the published conversion rule. -/
theorem integer_conversion_run {E : Source.Env} {srcΓ : Source.RCtx}
    (F : Source.Fr) (fuel : Nat) (src : Source.EMState E srcΓ)
    (t u : Source.IntTy) (allowed : t.implicit u = true)
    (x : Int) (hx : t.lo ≤ x ∧ x ≤ t.hi) :
    (Source.convRV F fuel (.int u) (.val (.int x hx))).run src =
      (.ok (.val (.int x (implicit_integer_range t u allowed x hx))),src) := by
  by_cases same : t = u
  · subst u
    simp only [Source.convRV]
    rfl
  · unfold Source.convRV
    rw [dif_neg (by intro h; exact same (Source.STy.int.inj h))]
    change (do
      let value ← Source.EM.lift (Source.convVal (.int u) (.int x hx : Source.Val E.layout (.int t)))
      pure (Source.RVal.val value)).run src = _
    rw [implicit_integer_run t u allowed x hx]
    rfl

open Solidity.Lowering.V07 in
/-- Negation wraps at the operand width before the assignment widens it.
In particular, widening does not turn a wrapped signed minimum positive. -/
theorem widening_negation_conversion {E : Source.Env} {srcΓ : Source.RCtx}
    (F : Source.Fr) (fuel : Nat) (src : Source.EMState E srcΓ)
    (bits destBits : Nat)
    (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (destValid : destBits % 8 = 0 ∧ 8 ≤ destBits ∧ destBits ≤ 256)
    (le : bits ≤ destBits) (x : Int) :
    let t := SignedWidthCasts.ty bits valid
    let u := SignedWidthCasts.ty destBits destValid
    let allowed := signed_widen_allowed bits destBits valid destValid le
    (Source.convRV F fuel (.int u) (.val (Source.intWrap t (-x)))).run src =
      (.ok (.val (.int (t.wrap (-x))
        (implicit_integer_range t u allowed (t.wrap (-x)) (t.wrap_mem (-x))))),src) := by
  exact integer_conversion_run F fuel src _ _
    (signed_widen_allowed bits destBits valid destValid le) _ _

/-- The actual fit check accepts a newest signed capture in a destination at
least as wide. No fit-success equation is required from the caller. -/
theorem fit_capture_widen [FreshNames] (C : Contract) (locals : ECtx)
    (name : String) (bits destBits : Nat) (le : bits ≤ destBits) :
    fitCheck C ((name, .val .int bits) :: locals) .int destBits (.name name) = .ok () := by
  have found : Semantics.lookupBy name ((name, .val .int bits) :: locals) =
      some (.val .int bits) := by simp [Semantics.lookupBy]
  have ty := UncheckedQuotRemProducerV2.raw_name_type C _ name .int bits [] found
  simp [fitCheck, RawExpr.litVal?, ty, Nat.not_lt_of_ge le]
  rfl

#print axioms widening_negation_conversion
#print axioms fit_capture_widen

end Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerNegation
