import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.Arithmetic

/-! Consumer facts for the actual signed cast prefix. The common transport
supplies the arithmetic and Source simulation; these additive laws expose
lookup, representation and exact failures without a producer receipt. -/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2.PowerCaptureTransport.SignedNarrow
open Solidity.Lowering.V07 Solidity.Lowering.G16.Arithmetic

/-- A failing wrapped power remains the same halt through the production
shifted-modulus readback. Half and modulus are evaluated only after the word. -/
theorem readback_error {C : Contract} {Γ : Ctx} (s : State C Γ)
    (word half modulus : Val C Γ .uint) (e : THalt)
    (failed : word.evalT s = .error e) :
    (Val.unop .toInt rfl rfl (.binop .subW rfl rfl
      (.binop .mod rfl rfl (.binop .addW rfl rfl word half) modulus) half)).evalT s =
        .error e := by
  simp only [Val.evalT, failed, bind, Except.bind]

/-- Exponent failure is propagated after the unsigned base capture, through
the actual shifted readback and before the destination assignment. -/
theorem exponent_error {C : Contract} {Γ : Ctx} (s : State C Γ)
    (baseName resultName : Var) (dest : Idx Γ (.val .int))
    (base : Val C Γ .int) (exponent half modulus : Val C (.val .uint :: Γ) .uint)
    (word : PrimTy.uint.Denote) (e : THalt)
    (captured : (Val.unop .toUint rfl rfl base).evalT s = .ok word)
    (failed : exponent.evalT (s.push (t := .val .uint) word) = .error e) :
    (Prog.cons (.declLocal .uint baseName (some (.unop .toUint rfl rfl base)))
      (.cons (.declLocal .int resultName (some (.unop .toInt rfl rfl
        (.binop .subW rfl rfl (.binop .mod rfl rfl
          (.binop .addW rfl rfl
            (.binop .powW rfl rfl (.simple (.local .here)) exponent) half) modulus) half))))
        (.cons (.assignLocal (.there (.there dest)) (.simple (.local .here))) .nil))).run s =
      .error e := by
  have power : (Val.binop .powW rfl rfl (.simple (.local .here)) exponent).evalT
      (s.push (t := .val .uint) word) = .error e := by
    change (do
      let a ← (Except.ok word : TRes PrimTy.uint.Denote)
      let b ← exponent.evalT (s.push (t := .val .uint) word)
      TRes.ofOpt (BinOp.evalT .powW rfl a b)) = .error e
    rw [failed]
    rfl
  have readback := readback_error (s.push (t := .val .uint) word) _ half modulus e power
  change TRun.seq (TRun.declLocal .uint (some (.unop .toUint rfl rfl base)))
    (TRun.seq (TRun.declLocal .int (some _))
      (TRun.seq (TRun.assignLocal (.there (.there dest)) (.simple (.local .here))) TRun.nil)) s = _
  simp only [TRun.seq, TRun.declLocal, captured, bind, Except.bind,
    pure, Except.pure, readback, Except.map]

/-- Execute the production-shaped prefix before any continuation. Both captures
remain available to the continuation, and a failure prevents all later steps. -/
theorem prefix_then {C : Contract} {Γ Δ : Ctx} (s : State C Γ)
    (baseName resultName : Var) (dest : Idx Γ (.val .int))
    (base : Val C Γ .int) (exponent half modulus : Val C (.val .uint :: Γ) .uint)
    (tail : Prog C (.val .int :: .val .uint :: Γ) Δ) :
    (Prog.cons (.declLocal .uint baseName (some (.unop .toUint rfl rfl base)))
      (.cons (.declLocal .int resultName (some (.unop .toInt rfl rfl
        (.binop .subW rfl rfl (.binop .mod rfl rfl
          (.binop .addW rfl rfl
            (.binop .powW rfl rfl (.simple (.local .here)) exponent) half) modulus) half))))
        (.cons (.assignLocal (.there (.there dest)) (.simple (.local .here))) tail))).run s =
      (do
        let word ← (Val.unop .toUint rfl rfl base).evalT s
        let value ← (Val.unop .toInt rfl rfl
          (.binop .subW rfl rfl (.binop .mod rfl rfl
            (.binop .addW rfl rfl
              (.binop .powW rfl rfl (.simple (.local .here)) exponent) half) modulus) half)).evalT
                (s.push (t := .val .uint) word)
        tail.run (((s.setLocal dest value).push (t := .val .uint) word).push
          (t := .val .int) value)) := by
  change TRun.seq (TRun.declLocal .uint (some (.unop .toUint rfl rfl base)))
    (TRun.seq (TRun.declLocal .int (some _))
      (TRun.seq (TRun.assignLocal (.there (.there dest)) (.simple (.local .here))) tail.runR)) s = _
  cases first : (Val.unop .toUint rfl rfl base).evalT s with
  | error e => simp only [TRun.seq, TRun.declLocal, first]; rfl
  | ok word =>
    cases second : (Val.unop .toInt rfl rfl
      (.binop .subW rfl rfl (.binop .mod rfl rfl
        (.binop .addW rfl rfl
          (.binop .powW rfl rfl (.simple (.local .here)) exponent) half) modulus) half)).evalT
            (s.push (t := .val .uint) word) with
    | error e =>
      simp only [TRun.seq, TRun.declLocal, first, second, bind, Except.bind,
        pure, Except.pure]
      rfl
    | ok value =>
      simp only [TRun.seq, TRun.declLocal, first, second, bind, Except.bind,
        pure, Except.pure]
      simp only [TRun.assignLocal, Val.evalT, Simple.evalT, bind, Except.bind,
        pure, Except.pure]
      change Except.map id (Except.map id (Except.map id
        (tail.run (((s.setLocal dest value).push (t := .val .uint) word).push
          (t := .val .int) value)))) = _
      cases tail.run (((s.setLocal dest value).push (t := .val .uint) word).push
        (t := .val .int) value) <;> rfl

/-- The selected caller slot survives both captures at its original value.
This derives the lookup from the original context relation, not from a new
readback assumption; source aliases are unchanged. -/
theorem selected_read {D : Source.Layout} {C : Contract} {Γ : Ctx}
    {srcΓ : Source.RCtx} {τ : Source.STy}
    (m : ContextMap srcΓ Γ) (ls : Source.Locals D srcΓ) (s : State C Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) ls s.env)
    (i : Source.Idx srcΓ τ) (word : PrimTy.uint.Denote) (value : PrimTy.int.Denote) :
    diagramV3.valRel τ (m.slot i).1 (ls.get i)
      (TEnv.get ((m.slot i).2.wk (.drop (.drop .refl)))
        ((s.push (t := .val .uint) word).push (t := .val .int) value).env) := by
  simpa only [Idx.wk, Idx.wk_refl] using related i

/-- The assigned destination is selected behind both captures, including when
it aliases the input; neither capture is overwritten by the destination write. -/
theorem destination_read {C : Contract} {Γ : Ctx} (s : State C Γ)
    (dest : Idx Γ (.val .int)) (word : PrimTy.uint.Denote) (value : PrimTy.int.Denote) :
    TEnv.get (.there (.there dest))
      (((s.setLocal dest value).push (t := .val .uint) word).push
        (t := .val .int) value).env = value :=
  TEnv.get_set dest value s.env

/-- Every unrelated caller slot is preserved at its lifted position. The
condition identifies an observation outside the write, not an alias exclusion
on the accepted power program. -/
theorem other_read {C : Contract} {Γ : Ctx} {u : LTy} (s : State C Γ)
    (dest : Idx Γ (.val .int)) (i : Idx Γ u)
    (word : PrimTy.uint.Denote) (value : PrimTy.int.Denote)
    (other : dest.toNat ≠ i.toNat) :
    TEnv.get (.there (.there i))
      (((s.setLocal dest value).push (t := .val .uint) word).push
        (t := .val .int) value).env = TEnv.get i s.env :=
  TEnv.get_set_ne dest i value s.env other

/-- Writing the signed result preserves every mapped Source binding behind
both captures. The original position certificate handles destination aliases. -/
theorem related_after_assignment {D : Source.Layout} {C : Contract} {Γ : Ctx}
    {srcΓ : Source.RCtx} (m : ContextMap srcΓ Γ) (ls : Source.Locals D srcΓ)
    (s : State C Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) ls s.env)
    (width : Nat) (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (dest : Source.Idx srcΓ (.int (SignedWidthCasts.ty width valid)))
    (out : Idx Γ (.val .int)) (mapped : m.slot dest = ⟨.val .int, out⟩)
    (x : Int) (word : PrimTy.uint.Denote) :
    let t := SignedWidthCasts.ty width valid
    let value := integerValue t (t.wrap x) (t.wrap_mem x)
    (m.wk (.drop (.drop .refl))).Related (fun τ u => diagramV3.valRel τ u)
      (ls.set dest (Source.intWrap t x))
      (((s.setLocal out value).push (t := .val .uint) word).push
        (t := .val .int) value).env := by
  let t := SignedWidthCasts.ty width valid
  let value := integerValue t (t.wrap x) (t.wrap_mem x)
  have written : m.Related (fun τ u => diagramV3.valRel τ u)
      (ls.set dest (Source.intWrap t x)) (TEnv.set out value s.env) :=
    m.related_write (fun τ u => diagramV3.valRel τ u) ls s.env
    related dest out mapped (Source.intWrap t x) value
    ⟨rfl, integer_related t (t.wrap x) (t.wrap_mem x)⟩
  exact fun {τ} i => selected_read m (ls.set dest (Source.intWrap t x)) (s.setLocal out value)
    written i word value

end Solidity.Correctness.Lowering.Sim.UncheckedV2.PowerCaptureTransport.SignedNarrow
