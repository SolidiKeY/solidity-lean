import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.Arithmetic
import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.EffectPower
import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.PowerCaptureTransport.SignedNarrow
import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.PowerCaptureTransport

/-! Aggregate export for narrow signed unchecked power through the actual
two-capture prefix. It composes the landed child lemmas; it selects no public
producer and does not claim the parent lowering goal. -/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2.PowerCaptureTransport.SignedNarrowAcceptance
open Solidity.Lowering.V07 Solidity.Lowering.G16.Arithmetic

/-- The production prefix (unsigned base capture, shifted-modulus signed result
capture, destination assignment) followed by arbitrary emitted code; with
`.nil` it is `signedPrefix` by `rfl`. -/
def code {C : Contract} {Γ Δ : Ctx} (bits : Nat) (baseName resultName : Var)
    (dest : Idx Γ (.val .int)) (base : Val C Γ .int)
    (exponent : Val C (.val .uint :: Γ) .uint)
    (tail : Prog C (.val .int :: .val .uint :: Γ) Δ) : Prog C Γ Δ :=
  .cons (.declLocal .uint baseName (some (.unop .toUint rfl rfl base)))
    (.cons (.declLocal .int resultName (some (signedReadback bits
      (.binop .powW rfl rfl (.simple (.local .here)) exponent))))
      (.cons (.assignLocal (.there (.there dest)) (.simple (.local .here))) tail))

/-- Exact evaluation order below 256 bits: base cast, then power and readback
behind the base capture, then the destination write, then the continuation. -/
theorem code_run {C : Contract} {Γ Δ : Ctx} (s : State C Γ) (bits : Nat)
    (narrow : bits < 256) (baseName resultName : Var) (dest : Idx Γ (.val .int))
    (base : Val C Γ .int) (exponent : Val C (.val .uint :: Γ) .uint)
    (tail : Prog C (.val .int :: .val .uint :: Γ) Δ) :
    (code bits baseName resultName dest base exponent tail).run s =
      (do
        let word ← (Val.unop .toUint rfl rfl base).evalT s
        let value ← (signedReadback bits
          (.binop .powW rfl rfl (.simple (.local .here)) exponent)).evalT
            (s.push (t := .val .uint) word)
        tail.run (((s.setLocal dest value).push (t := .val .uint) word).push
          (t := .val .int) value)) := by
  unfold code signedReadback
  simp only [dif_pos narrow]
  exact SignedNarrow.prefix_then s baseName resultName dest base exponent _ _ tail

/-- A failing first read, whether the base itself or its unsigned cast
capture, is the exact halt; nothing later is evaluated or written. -/
theorem code_capture_error {C : Contract} {Γ Δ : Ctx} (s : State C Γ) (bits : Nat)
    (narrow : bits < 256) (baseName resultName : Var) (dest : Idx Γ (.val .int))
    (base : Val C Γ .int) (exponent : Val C (.val .uint :: Γ) .uint)
    (tail : Prog C (.val .int :: .val .uint :: Γ) Δ) (e : THalt)
    (failed : (Val.unop .toUint rfl rfl base).evalT s = .error e) :
    (code bits baseName resultName dest base exponent tail).run s = .error e := by
  rw [code_run s bits narrow, failed]
  rfl

/-- After the base capture, a failing power or readback is the exact halt,
before the destination write and the continuation. -/
theorem code_result_error {C : Contract} {Γ Δ : Ctx} (s : State C Γ) (bits : Nat)
    (narrow : bits < 256) (baseName resultName : Var) (dest : Idx Γ (.val .int))
    (base : Val C Γ .int) (exponent : Val C (.val .uint :: Γ) .uint)
    (tail : Prog C (.val .int :: .val .uint :: Γ) Δ)
    (word : PrimTy.uint.Denote) (e : THalt)
    (captured : (Val.unop .toUint rfl rfl base).evalT s = .ok word)
    (failed : (signedReadback bits
      (.binop .powW rfl rfl (.simple (.local .here)) exponent)).evalT
        (s.push (t := .val .uint) word) = .error e) :
    (code bits baseName resultName dest base exponent tail).run s = .error e := by
  rw [code_run s bits narrow, captured]
  simp only [bind, Except.bind, failed]

/-- A failing exponent, read behind the base capture, is the exact halt,
before the power, the readback, the destination write and the continuation. -/
theorem code_exponent_error {C : Contract} {Γ Δ : Ctx} (s : State C Γ) (bits : Nat)
    (narrow : bits < 256) (baseName resultName : Var) (dest : Idx Γ (.val .int))
    (base : Val C Γ .int) (exponent : Val C (.val .uint :: Γ) .uint)
    (tail : Prog C (.val .int :: .val .uint :: Γ) Δ)
    (word : PrimTy.uint.Denote) (e : THalt)
    (captured : (Val.unop .toUint rfl rfl base).evalT s = .ok word)
    (failed : exponent.evalT (s.push (t := .val .uint) word) = .error e) :
    (code bits baseName resultName dest base exponent tail).run s = .error e := by
  refine code_result_error s bits narrow baseName resultName dest base exponent tail word e
    captured (signedReadback_error _ bits _ e ?_)
  change (do
    let b ← exponent.evalT (s.push (t := .val .uint) word)
    TRes.ofOpt (BinOp.evalT .powW rfl word b)) = .error e
  rw [failed]
  rfl

/-- A successful prefix run determines both capture evaluations. -/
theorem evaluations {C : Contract} {Γ : Ctx} (s : State C Γ) (bits : Nat)
    (baseName resultName : Var) (dest : Idx Γ (.val .int)) (base : Val C Γ .int)
    (exponent : Val C (.val .uint :: Γ) .uint)
    (word : PrimTy.uint.Denote) (value : PrimTy.int.Denote)
    (ran : (signedPrefix bits baseName resultName dest base exponent).run s =
      .ok ⟨((s.setLocal dest value).push (t := .val .uint) word).push
        (t := .val .int) value, List.prefix_refl _⟩) :
    (Val.unop .toUint rfl rfl base).evalT s = .ok word ∧
    (signedReadback bits (.binop .powW rfl rfl (.simple (.local .here)) exponent)).evalT
      (s.push (t := .val .uint) word) = .ok value := by
  rw [signedPrefix_run] at ran
  cases first : (Val.unop .toUint rfl rfl base).evalT s with
  | error e => rw [first] at ran; cases ran
  | ok w =>
    rw [first] at ran
    cases second : (signedReadback bits
        (.binop .powW rfl rfl (.simple (.local .here)) exponent)).evalT
          (s.push (t := .val .uint) w) with
    | error e => simp only [bind, Except.bind, second] at ran; cases ran
    | ok v =>
      simp only [bind, Except.bind, second, pure, Except.pure] at ran
      have st := congrArg Out.st (Except.ok.inj ran)
      obtain rfl : w = word :=
        congrArg (fun r : State C (.val .int :: .val .uint :: Γ) =>
          (TEnv.get (H := r.H) (.there .here) r.env : PrimTy.uint.Denote)) st
      obtain rfl : v = value :=
        congrArg (fun r : State C (.val .int :: .val .uint :: Γ) =>
          (TEnv.get (H := r.H) .here r.env : PrimTy.int.Denote)) st
      exact ⟨rfl, second⟩

/-- The complete returned state: destination written, then both captures. -/
def final {C : Contract} {Γ : Ctx} (s : State C Γ) (width : Nat)
    (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256) (out : Idx Γ (.val .int))
    (x : Int) (n : Nat) : State C (.val .int :: .val .uint :: Γ) :=
  let t := SignedWidthCasts.ty width valid
  let value := integerValue t (t.wrap (x^n)) (t.wrap_mem (x^n))
  ((s.setLocal out value).push (t := .val .uint)
    (integerValue .u256 (Source.IntTy.u256.wrap x) (Source.IntTy.u256.wrap_mem x))).push
      (t := .val .int) value

/-- Everything a consumer of narrow signed power needs. `program tail` is the
actual prefix at the mapped local operands before arbitrary emitted `tail`. -/
structure Accepted {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (width : Nat) (widthValid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (dest a : Source.Idx srcΓ (.int (SignedWidthCasts.ty width widthValid)))
    (b : Source.Idx srcΓ (.int (UnsignedNarrowing.ty bits valid)))
    (out input : Idx Γ (.val .int)) (exponent : Idx Γ (.val .uint))
    (h : Source.Conv E.isBase E.mapFree (.int (SignedWidthCasts.ty width widthValid))
      (.int (SignedWidthCasts.ty width widthValid)))
    (x y : Int) (baseName resultName : Var) : Prop where
  /-- Forward simulation of the converted Source power block. -/
  forward : ∀ n, ((Source.execS G F n nps ph (convertedPowerBlock (R := R) (M := M)
      (SignedWidthCasts.ty width widthValid) bits valid dest a b h) src.1).run
        (.nil, src.2)).1 ≠ .error .timeout →
    diagramV3.Final m (.drop (.drop .refl))
      ((Source.execS G F n nps ph (convertedPowerBlock (R := R) (M := M)
        (SignedWidthCasts.ty width widthValid) bits valid dest a b h) src.1).run (.nil, src.2))
      ((code (C := C) width baseName resultName out (.simple (.local input))
        (.simple (.local (.there exponent))) .nil).runF (diagramV3.fuel n) tgt)
  /-- A completed Source run is stable under more fuel. -/
  stable : ∀ n n', n ≤ n' →
    ((Source.execS G F n nps ph (convertedPowerBlock (R := R) (M := M)
      (SignedWidthCasts.ty width widthValid) bits valid dest a b h) src.1).run
        (.nil, src.2)).1 ≠ .error .timeout →
    (Source.execS G F n' nps ph (convertedPowerBlock (R := R) (M := M)
      (SignedWidthCasts.ty width widthValid) bits valid dest a b h) src.1).run (.nil, src.2) =
    (Source.execS G F n nps ph (convertedPowerBlock (R := R) (M := M)
      (SignedWidthCasts.ty width widthValid) bits valid dest a b h) src.1).run (.nil, src.2)
  /-- Backward completion from every non-diverging target run. -/
  backward : ∀ n, (code (C := C) width baseName resultName out (.simple (.local input))
      (.simple (.local (.there exponent))) .nil).runF n tgt ≠ .error .diverge →
    ∃ j, diagramV3.Final m (.drop (.drop .refl))
      ((Source.execS G F j nps ph (convertedPowerBlock (R := R) (M := M)
        (SignedWidthCasts.ty width widthValid) bits valid dest a b h) src.1).run (.nil, src.2))
      ((code (C := C) width baseName resultName out (.simple (.local input))
        (.simple (.local (.there exponent))) .nil).runF n tgt)
  /-- The prefix alone returns the complete state at every fuel. -/
  returned : ∀ n, (code (C := C) width baseName resultName out (.simple (.local input))
      (.simple (.local (.there exponent))) .nil).runF n tgt =
    .ok ⟨final tgt width widthValid out x y.toNat, List.prefix_refl _⟩
  /-- Any emitted continuation starts in that complete state; its result,
  including an exact later halt, is the program's result. -/
  continued : ∀ {Δ : Ctx} (tail : Prog C (.val .int :: .val .uint :: Γ) Δ),
    (code width baseName resultName out (.simple (.local input))
      (.simple (.local (.there exponent))) tail).run tgt =
    tail.run (final tgt width widthValid out x y.toNat)
  /-- The frame contract holds in the returned state. -/
  frame : Solidity.Goals.Shrink.Lowering.FrameRel G F (final tgt width widthValid out x y.toNat)
  /-- Source locals after the assignment match behind both captures, for
  every alias of the destination. -/
  locals : (m.wk (.drop (.drop .refl))).Related (fun τ u => diagramV3.valRel τ u)
    (src.1.set dest (Source.intWrap (SignedWidthCasts.ty width widthValid) (x^y.toNat)))
    (final tgt width widthValid out x y.toNat).env
  /-- Source globals are unchanged and still match. -/
  globals : diagramV3.globRel src.2 (final tgt width widthValid out x y.toNat)
  /-- The destination holds the result behind both captures (which `final`
  shows by `rfl`), whatever it aliases. -/
  destination :
    TEnv.get (.there (.there out)) (final tgt width widthValid out x y.toNat).env =
      integerValue (SignedWidthCasts.ty width widthValid) _
        ((SignedWidthCasts.ty width widthValid).wrap_mem (x^y.toNat))
  /-- Every other caller slot keeps its value at its lifted position. -/
  preserved : ∀ {u : LTy} (i : Idx Γ u), out.toNat ≠ i.toNat →
    TEnv.get (.there (.there i)) (final tgt width widthValid out x y.toNat).env =
      TEnv.get i tgt.env
  /-- Exact order at arbitrary operands, states and continuations. -/
  ordered : ∀ {Δ : Ctx} (s : State C Γ) (base : Val C Γ .int)
    (operand : Val C (.val .uint :: Γ) .uint) (tail : Prog C (.val .int :: .val .uint :: Γ) Δ),
    (code width baseName resultName out base operand tail).run s =
      (do
        let word ← (Val.unop .toUint rfl rfl base).evalT s
        let value ← (signedReadback width
          (.binop .powW rfl rfl (.simple (.local .here)) operand)).evalT
            (s.push (t := .val .uint) word)
        tail.run (((s.setLocal out value).push (t := .val .uint) word).push
          (t := .val .int) value))
  /-- A failing base, or a failing unsigned cast capture of it, is the exact
  halt; nothing later is evaluated or written. -/
  captureError : ∀ {Δ : Ctx} (s : State C Γ) (base : Val C Γ .int)
    (operand : Val C (.val .uint :: Γ) .uint) (tail : Prog C (.val .int :: .val .uint :: Γ) Δ)
    (e : THalt), (base.evalT s = .error e ∨
      (Val.unop .toUint rfl rfl base).evalT s = .error e) →
    (code width baseName resultName out base operand tail).run s = .error e
  /-- After the base capture, a failing exponent is the exact halt, before
  the power, the readback, the destination write and the continuation. -/
  exponentError : ∀ {Δ : Ctx} (s : State C Γ) (base : Val C Γ .int)
    (operand : Val C (.val .uint :: Γ) .uint) (tail : Prog C (.val .int :: .val .uint :: Γ) Δ)
    (word : PrimTy.uint.Denote) (e : THalt),
    (Val.unop .toUint rfl rfl base).evalT s = .ok word →
    operand.evalT (s.push (t := .val .uint) word) = .error e →
    (code width baseName resultName out base operand tail).run s = .error e
  /-- A failing power or readback is the exact halt, before the write. -/
  resultError : ∀ {Δ : Ctx} (s : State C Γ) (base : Val C Γ .int)
    (operand : Val C (.val .uint :: Γ) .uint) (tail : Prog C (.val .int :: .val .uint :: Γ) Δ)
    (word : PrimTy.uint.Denote) (e : THalt),
    (Val.unop .toUint rfl rfl base).evalT s = .ok word →
    (signedReadback width (.binop .powW rfl rfl (.simple (.local .here)) operand)).evalT
      (s.push (t := .val .uint) word) = .error e →
    (code width baseName resultName out base operand tail).run s = .error e

/-- Aggregate narrow signed power transport: every admitted result/base width
below 256 and every admitted unsigned exponent width, with the original
premises only. `G` is arbitrary, so both pipeline orders of the converted
Source block are covered; its operands are locals, so no effectful operand
order is claimed. No alias exclusion and no singleton-output premise. -/
theorem transport {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : Solidity.Goals.Shrink.Lowering.FrameRel G F tgt)
    (width : Nat) (widthValid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (narrow : width < 256)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (dest a : Source.Idx srcΓ (.int (SignedWidthCasts.ty width widthValid)))
    (b : Source.Idx srcΓ (.int (UnsignedNarrowing.ty bits valid)))
    (out input : Idx Γ (.val .int)) (exponent : Idx Γ (.val .uint))
    (destMap : m.slot dest = ⟨.val .int, out⟩)
    (baseMap : m.slot a = ⟨.val .int, input⟩)
    (exponentMap : m.slot b = ⟨.val .uint, exponent⟩)
    (h : Source.Conv E.isBase E.mapFree (.int (SignedWidthCasts.ty width widthValid))
      (.int (SignedWidthCasts.ty width widthValid)))
    (x y : Int) (hx : (SignedWidthCasts.ty width widthValid).lo ≤ x ∧
      x ≤ (SignedWidthCasts.ty width widthValid).hi)
    (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
    (readA : src.1.get a = .int x hx) (readB : src.1.get b = .int y hy)
    (baseName resultName : Var) :
    Accepted (R := R) (M := M) G F nps ph src tgt m width widthValid bits valid
      dest a b out input exponent h x y baseName resultName := by
  have all := PowerCaptureTransport.transport (R := R) (M := M) G F nps ph src tgt m related
    glob frame (SignedWidthCasts.ty width widthValid) bits valid dest a b out input exponent
    destMap baseMap exponentMap h x y hx hy readA readB baseName resultName
  have evaluated := evaluations tgt width baseName resultName out (.simple (.local input))
    (.simple (.local (.there exponent))) _ _ (all.2.2.2.1 0)
  refine
    { forward := all.1, stable := all.2.1, backward := all.2.2.1, returned := all.2.2.2.1
      frame := all.2.2.2.2.1, locals := all.2.2.2.2.2.1, globals := all.2.2.2.2.2.2
      destination := SignedNarrow.destination_read tgt out _ _
      preserved := fun i other => SignedNarrow.other_read tgt out i _ _ other
      ordered := fun s base operand tail =>
        code_run s width narrow baseName resultName out base operand tail
      continued := ?_, captureError := ?_
      exponentError := fun s base operand tail word e =>
        code_exponent_error s width narrow baseName resultName out base operand tail word e
      resultError := fun s base operand tail word e =>
        code_result_error s width narrow baseName resultName out base operand tail word e }
  · intro Δ tail
    rw [code_run tgt width narrow, evaluated.1]
    simp only [bind, Except.bind]
    rw [evaluated.2]
    rfl
  · intro Δ s base operand tail e failed
    refine code_capture_error s width narrow baseName resultName out base operand tail e
      (failed.elim (fun bad => ?_) id)
    rw [Val.evalT, bad]
    rfl

/-! ### `dest = (i = a) ** b`: operand captures in the pipeline's order -/

/-- Returned context: both cast captures above the two ordered operand captures. -/
def effectCtx (pipeline : Roadmap.Pipeline) (Γ : Ctx) : Ctx :=
  match pipeline with
  | .legacy => .val .int :: .val .uint :: .val .int :: .val .uint :: Γ
  | .viaIR => .val .int :: .val .uint :: .val .uint :: .val .int :: Γ

def effectEmb (pipeline : Roadmap.Pipeline) (Γ : Ctx) : Thin Γ (effectCtx pipeline Γ) :=
  match pipeline with
  | .legacy => .drop (.drop (.drop (.drop .refl)))
  | .viaIR => .drop (.drop (.drop (.drop .refl)))

/-- Legacy reads the exponent before the base write; via-IR reads it after.
Either way the cast prefix then runs on the two operand captures. -/
def effectCode {C : Contract} {Γ : Ctx} (width : Nat) (pipeline : Roadmap.Pipeline)
    (baseName resultName : Var) (out write input : Idx Γ (.val .int))
    (exponent : Idx Γ (.val .uint)) : Prog C Γ (effectCtx pipeline Γ) :=
  match pipeline with
  | .legacy =>
    .cons (.declLocal .uint (.user "v07_right") (some (.simple (.local exponent))))
      (.cons (.assignLocal (.there write) (.simple (.local (.there input))))
        (.cons (.declLocal .int (.user "v07_left") (some (.simple (.local (.there write)))))
          (code width baseName resultName (.there (.there out)) (.simple (.local .here))
            (.simple (.local (.there (.there .here)))) .nil)))
  | .viaIR =>
    .cons (.assignLocal write (.simple (.local input)))
      (.cons (.declLocal .int (.user "v07_left") (some (.simple (.local write))))
        (.cons (.declLocal .uint (.user "v07_right") (some (.simple (.local (.there exponent)))))
          (code width baseName resultName (.there (.there out)) (.simple (.local (.there .here)))
            (.simple (.local (.there .here))) .nil)))

/-- The complete returned state: base write, destination write, the ordered
operand captures, then the unsigned base capture and the signed result. -/
def effectOut {C : Contract} {Γ : Ctx} (s : State C Γ) (width : Nat)
    (widthValid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (pipeline : Roadmap.Pipeline) (out write : Idx Γ (.val .int)) (x y : Int)
    (hx : (SignedWidthCasts.ty width widthValid).lo ≤ x ∧
      x ≤ (SignedWidthCasts.ty width widthValid).hi)
    (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi) :
    Out C s.H (effectCtx pipeline Γ) :=
  let t := SignedWidthCasts.ty width widthValid
  let vx := integerValue t x hx
  let vy := integerValue (UnsignedNarrowing.ty bits valid) y hy
  let result := integerValue t (t.wrap (x^y.toNat)) (t.wrap_mem (x^y.toNat))
  let word := integerValue .u256 (Source.IntTy.u256.wrap x) (Source.IntTy.u256.wrap_mem x)
  let written := (s.setLocal write vx).setLocal out result
  match pipeline with
  | .legacy => ⟨(((written.push (t := .val .uint) vy).push (t := .val .int) vx).push
      (t := .val .uint) word).push (t := .val .int) result, List.prefix_refl _⟩
  | .viaIR => ⟨(((written.push (t := .val .int) vx).push (t := .val .uint) vy).push
      (t := .val .uint) word).push (t := .val .int) result, List.prefix_refl _⟩

/-- Exact execution in either order, for every alias of destination, written
base, read base and exponent. -/
theorem effect_run {E : Source.Env} {C : Contract} {Γ : Ctx}
    (G : Source.Glob E) (F : Source.Fr) (st : Source.St E) (tgt : State C Γ)
    (width : Nat) (widthValid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (pipeline : Roadmap.Pipeline) (baseName resultName : Var)
    (out write input : Idx Γ (.val .int)) (exponent : Idx Γ (.val .uint)) (x y : Int)
    (hx : (SignedWidthCasts.ty width widthValid).lo ≤ x ∧
      x ≤ (SignedWidthCasts.ty width widthValid).hi)
    (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
    (ha : TEnv.get input tgt.env = integerValue (SignedWidthCasts.ty width widthValid) x hx)
    (hb : TEnv.get exponent (if pipeline = .legacy then tgt.env else
      TEnv.set write (integerValue (SignedWidthCasts.ty width widthValid) x hx) tgt.env) =
        integerValue (UnsignedNarrowing.ty bits valid) y hy) (n : Nat) :
    (effectCode width pipeline baseName resultName out write input exponent).runF n tgt =
      .ok (effectOut tgt width widthValid bits valid pipeline out write x y hx hy) := by
  cases pipeline with
  | legacy =>
    simp only [if_true] at hb
    have power := signedPrefix_power_run G F st
      (((tgt.setLocal write (integerValue (SignedWidthCasts.ty width widthValid) x hx)).push
        (t := .val .uint) (integerValue (UnsignedNarrowing.ty bits valid) y hy)).push
        (t := .val .int) (integerValue (SignedWidthCasts.ty width widthValid) x hx))
      width widthValid bits valid baseName resultName (.there (.there out)) .here
      (.there .here) x y hx hy rfl rfl
    change Except.map _ (Except.map _ (Except.map _ (Prog.run
      (((tgt.setLocal write (TEnv.get input tgt.env)).push (t := .val .uint)
        (TEnv.get exponent tgt.env)).push (t := .val .int)
        (TEnv.get write (TEnv.set write (TEnv.get input tgt.env) tgt.env)))
      (signedPrefix width baseName resultName (.there (.there out)) (.simple (.local .here))
        (.simple (.local (.there (.there .here)))))))) = _
    rw [hb, ha, TEnv.get_set, power]
    rfl
  | viaIR =>
    simp only [reduceCtorEq, if_false] at hb
    have power := signedPrefix_power_run G F st
      (((tgt.setLocal write (integerValue (SignedWidthCasts.ty width widthValid) x hx)).push
        (t := .val .int) (integerValue (SignedWidthCasts.ty width widthValid) x hx)).push
        (t := .val .uint) (integerValue (UnsignedNarrowing.ty bits valid) y hy))
      width widthValid bits valid baseName resultName (.there (.there out)) (.there .here)
      .here x y hx hy rfl rfl
    change Except.map _ (Except.map _ (Except.map _ (Prog.run
      (((tgt.setLocal write (TEnv.get input tgt.env)).push (t := .val .int)
        (TEnv.get write (TEnv.set write (TEnv.get input tgt.env) tgt.env))).push
        (t := .val .uint) (TEnv.get exponent (TEnv.set write (TEnv.get input tgt.env) tgt.env)))
      (signedPrefix width baseName resultName (.there (.there out))
        (.simple (.local (.there .here))) (.simple (.local (.there .here))))))) = _
    rw [ha, hb, TEnv.get_set, power]
    rfl

/-- A final correspondence lifts through four fresh capture slots. -/
theorem final_four {E : Source.Env} {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx} {H : HTy}
    {t1 t2 t3 t4 : LTy} (m : ContextMap srcΓ Γ) (s : State C Γ) (ext : H <+: s.H)
    (v1 : t1.TDenote C s.H) (v2 : t2.TDenote C s.H) (v3 : t3.TDenote C s.H)
    (v4 : t4.TDenote C s.H)
    (src : Except Source.Halt (Source.Out E.layout srcΓ srcΓ) ×
      (Source.Locals E.layout [] × Source.St E))
    (matched : diagramV3.Final m .refl src (.ok ⟨s, ext⟩)) :
    diagramV3.Final m (.drop (.drop (.drop (.drop .refl)))) src
      (.ok ⟨(((s.push (t := t1) v1).push (t := t2) v2).push (t := t3) v3).push (t := t4) v4,
        ext⟩) := by
  have lift (ls : Source.Locals E.layout srcΓ)
      (related : m.Related (fun τ u => diagramV3.valRel τ u) ls s.env) :
      (m.wk (.drop (.drop (.drop (.drop .refl))))).Related (fun τ u => diagramV3.valRel τ u) ls
        ((((s.push (t := t1) v1).push (t := t2) v2).push (t := t3) v3).push (t := t4) v4).env := by
    intro τ i
    change diagramV3.valRel τ (m.slot i).1 (ls.get i)
      (TEnv.get ((m.slot i).2.wk (.drop (.drop (.drop (.drop .refl)))))
        ((v4, v3, v2, v1, s.env) : TEnv C s.H (t4 :: t3 :: t2 :: t1 :: Γ)))
    simpa only [Idx.wk, Idx.wk_refl] using related i
  cases h : src.1 with
  | error e => simp only [Solidity.Goals.Shrink.Lowering.Diagram.Final, h] at matched
  | ok out =>
    cases out <;>
      simp only [Solidity.Goals.Shrink.Lowering.Diagram.Final, h, ContextMap.wk_identity] at matched ⊢
    all_goals first | exact ⟨lift _ matched.1, matched.2⟩ | exact matched

/-- Effectful narrow signed power through the cast prefix, in both pipeline
orders: the premises of `EffectPower.simulates` at every admitted signed width,
with no alias exclusion. Simulation, exact complete state and frame. -/
theorem effect_simulates {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : Solidity.Goals.Shrink.Lowering.FrameRel G F tgt)
    (width : Nat) (widthValid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (dest i a : Source.Idx srcΓ (.int (SignedWidthCasts.ty width widthValid)))
    (b : Source.Idx srcΓ (.int (UnsignedNarrowing.ty bits valid)))
    (out write input : Idx Γ (.val .int)) (exponent : Idx Γ (.val .uint))
    (destMap : m.slot dest = ⟨.val .int, out⟩) (writeMap : m.slot i = ⟨.val .int, write⟩)
    (baseMap : m.slot a = ⟨.val .int, input⟩)
    (exponentMap : m.slot b = ⟨.val .uint, exponent⟩)
    (h : Source.Conv E.isBase E.mapFree (.int (SignedWidthCasts.ty width widthValid))
      (.int (SignedWidthCasts.ty width widthValid)))
    (x y : Int) (hx : (SignedWidthCasts.ty width widthValid).lo ≤ x ∧
      x ≤ (SignedWidthCasts.ty width widthValid).hi)
    (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
    (readA : src.1.get a = .int x hx)
    (readB : (EffectPower.readLocals G.pipeline src.1 i (.int x hx)).get b = .int y hy)
    (baseName resultName : Var) :
    let program := effectCode (C := C) width G.pipeline baseName resultName out write input exponent
    let run := fun n => (Source.execS G F n nps ph (EffectPower.statement (R := R) (M := M)
      (SignedWidthCasts.ty width widthValid) bits valid dest i a b h) src.1).run (.nil, src.2)
    let final := effectOut tgt width widthValid bits valid G.pipeline out write x y hx hy
    (∀ n, (run n).1 ≠ .error .timeout →
      diagramV3.Final m (effectEmb G.pipeline Γ) (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge →
      ∃ j, diagramV3.Final m (effectEmb G.pipeline Γ) (run j) (program.runF n tgt)) ∧
    (∀ n, program.runF n tgt = .ok final) ∧
    Solidity.Goals.Shrink.Lowering.FrameRel G F final.st := by
  have base := EffectPower.simulates (R := R) (M := M) G F nps ph src tgt m related glob frame
    (SignedWidthCasts.ty width widthValid) bits valid dest i a b out write input exponent
    destMap writeMap baseMap exponentMap h x y hx hy readA readB _ rfl
  have ha := (integerFamily m src.1 tgt.env related _ (fun _ : Unit => a)
    (fun _ => input) (fun _ => baseMap)).read () x hx readA
  have selected : m.Related (fun τ u => diagramV3.valRel τ u)
      (EffectPower.readLocals G.pipeline src.1 i (.int x hx))
      (if G.pipeline = .legacy then tgt.env else TEnv.set write
        (integerValue (SignedWidthCasts.ty width widthValid) x hx) tgt.env) := by
    unfold EffectPower.readLocals
    cases G.pipeline
    · exact related
    · exact m.related_write _ _ _ related i write writeMap (.int x hx) _
        ⟨rfl, integer_related _ x hx⟩
  have hb := (integerFamily m _ _ selected _ (fun _ : Unit => b)
    (fun _ => exponent) (fun _ => exponentMap)).read () y hy readB
  have ran := effect_run (C := C) G F src.2 tgt width widthValid bits valid G.pipeline baseName
    resultName out write input exponent x y hx hy ha hb
  have lifted : ∀ srcOut, diagramV3.Final (E := E) m .refl srcOut (.ok (⟨(tgt.setLocal write
      (integerValue (SignedWidthCasts.ty width widthValid) x hx)).setLocal out
        (integerValue (SignedWidthCasts.ty width widthValid) _
          ((SignedWidthCasts.ty width widthValid).wrap_mem (x^y.toNat))),
        List.prefix_refl _⟩ : Out C tgt.H Γ)) →
      diagramV3.Final m (effectEmb G.pipeline Γ) srcOut (.ok
        (effectOut tgt width widthValid bits valid G.pipeline out write x y hx hy)) := by
    generalize G.pipeline = pipeline
    intro srcOut matched
    cases pipeline <;> exact final_four m _ _ _ _ _ _ srcOut matched
  refine ⟨fun n done => ?_, base.2.1, fun n _ => ?_, ran, ?_⟩
  · have matched := base.1 n done
    rw [base.2.2.2.1] at matched
    change diagramV3.Final m _ _ (Prog.runF _ _ tgt)
    rw [ran]
    exact lifted _ matched
  · obtain ⟨j, matched⟩ := base.2.2.1 n (by rw [base.2.2.2.1]; intro bad; cases bad)
    rw [base.2.2.2.1] at matched
    refine ⟨j, ?_⟩
    change diagramV3.Final m _ _ (Prog.runF _ _ tgt)
    rw [ran]
    exact lifted _ matched
  · unfold effectOut
    generalize G.pipeline = pipeline
    cases pipeline <;> exact frame

end Solidity.Correctness.Lowering.Sim.UncheckedV2.PowerCaptureTransport.SignedNarrowAcceptance
