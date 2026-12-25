import Solidity.Source.Eval
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Values
import Solidity.Source.ConvRVLaws

/-! Pure literal conversion branches and exact Source state laws; general staged conversion remains unfinished. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
/- Pure literal branches; references and pending evaluated values require their
separate conversion machinery. These helpers introduce no admission condition. -/

def implicitRational {D : Source.Layout} (q : Source.Q) (τ : Source.STy) :
    Source.R (SRVal D τ) :=
  if h : .rational q = τ then .ok (h ▸ .const q)
  else (Source.constVal q τ).map fun v => .val (embed v)

def explicitRational {D : Source.Layout} (q : Source.Q) (τ : Source.STy) :
    Source.R (SRVal D τ) :=
  (Source.constExplicit q τ).map fun v => .val (embed v)

def implicitHex {D : Source.Layout} (q : Source.Q) (len : Nat) (τ : Source.STy) :
    Source.R (SRVal D τ) :=
  if h : .hexConst q len = τ then .ok (h ▸ .hex q len)
  else match τ with
    | .fixedBytes k hk => .ok (.val (embed (Source.mkBytes (n := k) (h := hk)
        (Source.natBytes k q.toInt.toNat))))
    | τ => (Source.constVal q τ).map fun v => .val (embed v)

def explicitHex {D : Source.Layout} (q : Source.Q) (_len : Nat) (τ : Source.STy) :
    Source.R (SRVal D τ) :=
  match τ with
  | .fixedBytes k hk => .ok (.val (embed (Source.mkBytes (n := k) (h := hk)
      (Source.natBytes k q.toInt.toNat))))
  | τ => (Source.constExplicit q τ).map fun v => .val (embed v)

/-- Lifting a pure literal result preserves the full ordinary Source state. -/
private theorem liftedLiteral {E : Source.Env} {Γ : Source.RCtx} {τ : Source.STy}
    (r : Source.R (Source.Val E.layout τ)) (s : Source.Locals E.layout Γ × Source.St E) :
    let (r', s') := ((do
      let v ← Source.EM.lift r
      pure (Source.RVal.val v)) : Source.EM E Γ (Source.RVal E.layout τ)).run s
    (r'.map embedR, s') = (r.map (fun v => .val (embed v)), s) := by
  cases r <;> rfl

/-- Explicit rational conversion preserves Source results and unchanged complete states. -/
theorem explicitRational_source {E : Source.Env} {Γ : Source.RCtx}
    (F : Source.Fr) (n : Nat) (q : Source.Q) (τ : Source.STy)
    (s : Source.Locals E.layout Γ × Source.St E) :
    let (r, s') := (Source.convExplicitRV F n τ (.const q)).run s
    (r.map embedR, s') = (explicitRational q τ, s) := by
  exact liftedLiteral _ s

/-- Implicit rational conversion preserves identity-first dispatch and complete states. -/
theorem implicitRational_source {E : Source.Env} {Γ : Source.RCtx}
    (F : Source.Fr) (n : Nat) (q : Source.Q) (τ : Source.STy)
    (s : Source.Locals E.layout Γ × Source.St E) :
    let (r, s') := (Source.convRV F n τ (.const q)).run s
    (r.map embedR, s') = (implicitRational q τ, s) := by
  by_cases heq : .rational q = τ
  · subst τ
    simp only [Source.ConvRVLaws.of_eq, implicitRational]
    rfl
  · simpa only [Source.ConvRVLaws.rational F n heq, implicitRational, dif_neg heq] using
      liftedLiteral (Source.constVal q τ) s

/-- Explicit hex conversion preserves Source results, target byte widths and complete states. -/
theorem explicitHex_source {E : Source.Env} {Γ : Source.RCtx}
    (F : Source.Fr) (n : Nat) (q : Source.Q) (len : Nat) (τ : Source.STy)
    (s : Source.Locals E.layout Γ × Source.St E) :
    let (r, s') := (Source.convExplicitRV F n τ (.hex q len)).run s
    (r.map embedR, s') = (explicitHex q len τ, s) := by
  have lifted := liftedLiteral (E := E) (Γ := Γ) (τ := τ)
    (Source.constExplicit (D := E.layout) q τ) s
  cases τ <;> first | exact lifted | rfl

/-- Implicit hex conversion preserves literal identity and complete Source results. -/
theorem implicitHex_source {E : Source.Env} {Γ : Source.RCtx}
    (F : Source.Fr) (n : Nat) (q : Source.Q) (len : Nat) (τ : Source.STy)
    (s : Source.Locals E.layout Γ × Source.St E) :
    let (r, s') := (Source.convRV F n τ (.hex q len)).run s
    (r.map embedR, s') = (implicitHex q len τ, s) := by
  by_cases heq : .hexConst q len = τ
  · subst τ
    simp only [Source.ConvRVLaws.of_eq, implicitHex]
    rfl
  · have lifted := liftedLiteral (E := E) (Γ := Γ) (τ := τ)
      (Source.constVal (D := E.layout) q τ) s
    cases τ <;> first
      | simpa only [Source.ConvRVLaws.hexConst F n heq (fun _ _ h => by cases h), implicitHex,
          dif_neg heq] using lifted
      | simp only [Source.ConvRVLaws.hexConst_fixedBytes, implicitHex, dif_neg heq]
        rfl

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
