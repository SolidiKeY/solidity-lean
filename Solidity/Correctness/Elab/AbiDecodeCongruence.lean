import Solidity.Correctness.Elab.Congruence

/-! Callback agreement for the unchanged ABI decoder. This is a helper
agreement, not elaborator totality. -/
namespace Solidity.ElabAgree

open Solidity Semantics

/-- Successful binds expose their preceding result at the same scope. -/
theorem Out.bind {α β : Type} {sc : ElabScope} {a : ElabM α} {f : α → ElabM β}
    {b : β} (h : Out sc (a >>= f) b) : ∃ x, Out sc a x ∧ Out sc (f x) b := by
  rcases h with ⟨st, m, st', m', h⟩
  change (do let ((x, s), n) ← a sc st m; f x sc s n) = .ok ((b, st'), m') at h
  cases he : a sc st m with
  | error e => simp only [he] at h; cases h
  | ok v =>
    rcases v with ⟨⟨x, s⟩, n⟩
    simp only [he] at h
    exact ⟨x, ⟨st, m, s, n, he⟩, ⟨s, n, st', m', h⟩⟩

/-- A pure stage can only emit its own value. -/
theorem Out.pure_value {α : Type} {sc : ElabScope} {a b : α}
    (h : Out sc (pure a) b) : b = a := by
  rcases h with ⟨_, _, _, _, h⟩
  cases h
  rfl

private theorem decode_call_name {f g : String} {as bs : List RawExpr}
    (h : RawExpr.call f as = .call g bs) : f = g := by
  cases h
  rfl

local macro "decode_ordinary" : tactic => `(tactic| (
  intro base o L he
  cases he <;> first
  | contradiction
  | exact (‹∀ (f base' : String) (o' L' : RawExpr),
      RawExpr.call sliceViewName [.name base,o,L] = .call f [.name base',o',L'] → False›
      sliceViewName base o L rfl)
  | exact (‹∀ (f base' : String) (o' L' : RawExpr),
      sliceViewName = f → base = base' → o = o' → L = L' → False›
      sliceViewName base o L rfl rfl rfl rfl)
  | (cases decode_call_name ‹RawExpr.call _ _ = RawExpr.call _ _›
     exact ‹¬(sliceViewName == sliceViewName) = true› rfl)))

/-- Only this exact view shape bypasses hoisting; malformed views do not. -/
def AbiDecodeOrdinary (b : RawExpr) : Prop :=
  ∀ base o L, b ≠ .call sliceViewName [.name base, o, L]

variable (C : Contract) [FreshNames]

/-- The decoder's byte source is either its exact view or the result of its
memory callback at the expression returned by hoisting. -/
inductive AbiDecodeSource (sc : ElabScope)
    (H : RawExpr → ElabM (SProg C × RawExpr))
    (M : RawExpr → ElabM (SProg C × String)) (b : RawExpr) : ByteSrc → Prop
  | view (base : String) (o L : RawExpr)
      (h : b = .call sliceViewName [.name base, o, L]) :
      AbiDecodeSource sc H M b
        (ByteSrc.mk base (match (generalizing := false) o with | .num 0 => none | o => some o) (some L))
  | memory (P Q : SProg C) (b' : RawExpr) (d : String) (hv : AbiDecodeOrdinary b)
      (hh : Out sc (H b) (P, b')) (hm : Out sc (M b') (Q, d)) :
      AbiDecodeSource sc H M b (d : ByteSrc)

/-- Decoder callbacks preserve the complete run, including failures and memo.
The memory callback receives the expression returned by the preceding hoist.
Statement and byte decoding callbacks run in the original scope. -/
theorem abiDecodeWith_agree_callbacks
    (H K : RawExpr → ElabM (SProg C × RawExpr))
    (M N : RawExpr → ElabM (SProg C × String))
    (S T : List RawStmt → ElabM (SProg C))
    (D E : String → ByteSrc → Nat → Nat → ElabM (SProg C × String))
    (sc : ElabScope) (f : String) (args : List RawExpr)
    (hp : ∀ b ty, args = [b, ty] →
      Agree sc (H (.call abiDecodeName [b, ty, .num 0, .num (decodeHeadWords C ty)]))
        (K (.call abiDecodeName [b, ty, .num 0, .num (decodeHeadWords C ty)])))
    (hh : ∀ b ty i n, args = [b, ty, .num i, .num n] → Agree sc (H b) (K b))
    (hm : ∀ a ty i n, args = [a, ty, .num i, .num n] →
      ∀ P b, Out sc (H a) (P, b) → Agree sc (M b) (N b))
    (hs : ∀ ss, Agree sc (S ss) (T ss))
    (hd : ∀ b ty i n, args = [b, .name ty, .num i, .num n] →
      ∀ d, Agree sc (D ty d (32 * i) n) (E ty d (32 * i) n)) :
    Agree sc (abiDecodeWith C H M S D f args)
      (abiDecodeWith C K N T E f args) := by
  unfold abiDecodeWith
  agree_run
  all_goals subst_vars
  all_goals first
    | exact hp _ _ ‹_›
    | exact hh _ _ _ _ ‹_›
    | exact hm _ _ _ _ ‹_› _ _ ‹_›
    | exact hs _
    | exact hd _ _ _ _ ‹_› _

/-- Internal byte sources are linked through the preceding callback outputs.
Statement agreement is still supplied independently of the generated list. -/
theorem abiDecodeWith_source_agree
    (H K : RawExpr → ElabM (SProg C × RawExpr))
    (M N : RawExpr → ElabM (SProg C × String))
    (S T : List RawStmt → ElabM (SProg C))
    (D E : String → ByteSrc → Nat → Nat → ElabM (SProg C × String))
    (sc : ElabScope) (f : String) (b Te : RawExpr) (i n : Nat)
    (hh : AbiDecodeOrdinary b → Agree sc (H b) (K b))
    (hm : AbiDecodeOrdinary b → ∀ P b', Out sc (H b) (P,b') → Agree sc (M b') (N b'))
    (hs : ∀ ss, Agree sc (S ss) (T ss))
    (hd : ∀ ty d, Te = .name ty → dynBytesTy ty = true →
      AbiDecodeSource C sc H M b d → Agree sc (D ty d (32*i) n) (E ty d (32*i) n)) :
    Agree sc (abiDecodeWith C H M S D f [b,Te,.num i,.num n])
      (abiDecodeWith C K N T E f [b,Te,.num i,.num n]) := by
  unfold abiDecodeWith
  agree_run
  all_goals first
    | exact hs _
    | (apply hh; decode_ordinary)
    | (apply hm _ _ _ ‹_›; decode_ordinary)
    | (apply hd _ _ rfl ‹_›
       have hsrc := ‹Out sc _ (_, _, _)›
       cases b <;> dsimp only at hsrc <;> try (split at hsrc)
       all_goals try (split at hsrc)
       all_goals first
         | (obtain ⟨⟨P,b'⟩, hp, hrest⟩ := hsrc.bind
            obtain ⟨⟨Q,d⟩, hq, hret⟩ := hrest.bind
            have e := congrArg (fun p : SProg C × SProg C × ByteSrc => p.2.2) hret.pure_value
            dsimp only at e
            rw [e]
            exact .memory P Q b' d (by decode_ordinary) hp hq)
         | (rename_i g base o L heq hcond
            have hfn : g = sliceViewName := by simpa only [beq_iff_eq] using hcond
            subst g
            have e := congrArg (fun p : SProg C × SProg C × ByteSrc => p.2.2) hsrc.pure_value
            dsimp only at e
            rw [e]
            exact .view base o L heq))

/-- An exact calldata slice of bytes/string bypasses hoist, memory and
statement callbacks. Only the byte decoder at this view and head slot matters. -/
theorem abiDecodeWith_slice_bytes_agree
    (H K : RawExpr → ElabM (SProg C × RawExpr))
    (M N : RawExpr → ElabM (SProg C × String))
    (S T : List RawStmt → ElabM (SProg C))
    (D E : String → ByteSrc → Nat → Nat → ElabM (SProg C × String))
    (sc : ElabScope) (f base ty : String) (o L : RawExpr) (i n : Nat)
    (hf : f ≠ "abi.decode") (ht : dynBytesTy ty = true)
    (hd : Agree sc
      (D ty (ByteSrc.mk base (match o with | .num 0 => none | o => some o) (some L)) (32 * i) n)
      (E ty (ByteSrc.mk base (match o with | .num 0 => none | o => some o) (some L)) (32 * i) n)) :
    Agree sc
      (abiDecodeWith C H M S D f [.call sliceViewName [.name base, o, L], .name ty, .num i, .num n])
      (abiDecodeWith C K N T E f [.call sliceViewName [.name base, o, L], .name ty, .num i, .num n]) := by
  have hfb : (f == "abi.decode") = false := by
    change decide (f = "abi.decode") = false
    exact decide_eq_false hf
  have hsv : (sliceViewName == sliceViewName) = true := rfl
  unfold abiDecodeWith
  simp only [hfb, Bool.false_eq_true, ↓reduceIte, ht, hsv, pure_bind]
  exact agree_bind hd (fun _ _ => agree_refl _ _)

/-- The public rewrite calls only the synthesized internal decoder request;
its malformed tuple refusal needs no callback agreement. -/
theorem abiDecodeWith_public_agree
    (H K : RawExpr → ElabM (SProg C × RawExpr))
    (M N : RawExpr → ElabM (SProg C × String))
    (S T : List RawStmt → ElabM (SProg C))
    (D E : String → ByteSrc → Nat → Nat → ElabM (SProg C × String))
    (sc : ElabScope) (b ty : RawExpr)
    (h : (ty matches .tuple _) = false →
      Agree sc (H (.call abiDecodeName [b, ty, .num 0, .num (decodeHeadWords C ty)]))
        (K (.call abiDecodeName [b, ty, .num 0, .num (decodeHeadWords C ty)]))) :
    Agree sc (abiDecodeWith C H M S D "abi.decode" [b, ty])
      (abiDecodeWith C K N T E "abi.decode" [b, ty]) := by
  rw [ElabControlProof.decode_front_eq, ElabControlProof.decode_front_eq]
  cases ty <;> first | exact agree_refl _ _ | exact h rfl

end Solidity.ElabAgree
