import Solidity.Correctness.Elab.CallBodyCut
import Solidity.Correctness.Elab.Total
import Solidity.Correctness.Elab.KnotStable.HoistArgumentTrace

/-! Conditional cut agreement for the one-argument conversion arms of
`hoistWith`: `address(a)` (`addressCapture`), an enum conversion
(`enumCapture`) and an integer cast (`castCapture`). The selector follows the
production branch priority; no stability or concrete rank is asserted. -/
namespace Solidity.ElabAgree.Conversion
open Solidity Semantics
variable (C : Contract) [FreshNames]

/-- The conversion arm production selects for a call. -/
inductive Arm where
  | address
  | enum (members : Nat)
  | cast
  deriving DecidableEq, Repr

/-- The dedicated `.call` patterns that `hoistWith` matches before its
generic call arm, with their exact argument shapes. -/
def dedicated : String → List RawExpr → Bool
  | "#bytesIndex", [_, _, .num _] => true
  | "#sliceIndex", [_, _, _, _] => true
  | "#sliceAt", [_, _] => true
  | "#sliceLength", [_] => true
  | "#sliceDecode", _ :: _ => true
  | "#sliceCopy", [_] => true
  | "#array", _ => true
  | _, _ => false

/-- The builtin names tested before `address` in the generic call arm. -/
def earlierBuiltin (f : String) : Bool :=
  f.startsWith "#bytesPrefix" || f == "erc7201" || isHashName f ||
  f == "abi.encodeWithSelector" || f == "abi.encodeWithSignature" ||
  f == "abi.encodeCall" || f == "abi.encode" || f == "abi.encodePacked" ||
  f == "string.concat" || f == "bytes.concat" || f == "abi.decode" ||
  f == abiDecodeName

/-- The conversion arm selected at reader scope `sc`, in production order:
dedicated patterns, the bytes literal, the earlier builtins, then `address`
(a builtin only), an enum, a cast. Nothing else is a conversion. -/
def select (sc : ElabScope) (f : String) (args : List RawExpr) : Option Arm :=
  if dedicated f args || (RawExpr.call f args).bytesLit?.isSome then none
  else if sc.funs.all (·.1 != f) && earlierBuiltin f then none
  else if sc.funs.all (·.1 != f) && f == "address" then some .address
  else match lookupBy f C.enums with
    | some ms => some (.enum ms.length)
    | none => if (castTy? f).isSome then some .cast else none

/-- The arm's production capture of the hoisted argument. -/
def Arm.capture : Arm → String → RawExpr → ElabM (SProg C × RawExpr)
  | .address, _, a => addressCapture C a
  | .enum n, _, a => enumCapture C n a
  | .cast, f, a => castCapture C f a

/-- The arm's production arity refusal. -/
def Arm.refusal : Arm → String → String
  | .address, _ => "an address conversion takes one argument"
  | .enum _, f => s!"a conversion {f}(…) takes one argument"
  | .cast, f => s!"a cast {f}(…) takes one argument"

/-- The arm with its argument callback: refuse any arity but one, else hoist
the argument once and capture it at the produced state. -/
def Arm.run (hoist : RawExpr → ElabM (SProg C × RawExpr)) (arm : Arm) (f : String) :
    List RawExpr → ElabM (SProg C × RawExpr)
  | [a] => do
    let (P, a) ← hoist a
    let (Q, e) ← arm.capture C f a
    pure (P ++ Q, e)
  | _ => throw (arm.refusal f)

omit [FreshNames] in
private theorem read_bind_run {β : Type} (g : ElabScope → ElabM β) (sc : ElabScope)
    (st : ECtx × Nat) (m : CallMemo) :
    ((read : ElabM ElabScope) >>= g) sc st m = g sc sc st m := rfl

/-- Exact production equation of a selected conversion arm, at the reader
scope that selected it, for every callback record, state and memo. -/
theorem hoistWith_conversion (rc : ElabRec C) (sc : ElabScope)
    (f : String) (args : List RawExpr) (arm : Arm)
    (hsel : select C sc f args = some arm) :
    Agree sc (hoistWith C rc (.call f args)) (arm.run C rc.hoist f args) := by
  have hfold : (liftM (RawExpr.call f args).foldConst : ElabM RawExpr) =
      pure (.call f args) := by rfl
  unfold hoistWith
  extract_lets
  rw [hfold]
  revert hsel
  simp -zeta only [pure_bind]
  split <;> (try (rename_i heq; rcases heq with ⟨rfl, rfl⟩))
  all_goals try (intro h; simp [select, dedicated] at h; done)
  case h_21 hcall _ _ _ =>
    exact (hcall f args rfl).elim
  intro h st m
  have hb : (RawExpr.call f args).bytesLit? = none := by
    revert h; simp only [select]
    cases (RawExpr.call f args).bytesLit? <;> simp
  have hd : dedicated f args = false := by
    revert h; simp only [select]
    cases dedicated f args <;> simp
  simp only [select, hd, hb, Option.isSome_none, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte] at h
  simp -zeta only [hb]
  dsimp only
  rw [read_bind_run]
  cases hbi : sc.funs.all (fun x => x.fst != f)
  · simp only [hbi, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hms : lookupBy f C.enums with
    | some ms =>
      simp only [hms, Option.some.injEq] at h ⊢
      subst h
      rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> rfl
    | none =>
      cases hcast : (castTy? f).isSome
      · simp only [hms, hcast, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
      · simp only [hms, hcast, ↓reduceIte, Option.some.injEq] at h ⊢
        subst h
        rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> rfl
  · simp only [hbi, Bool.true_and] at h ⊢
    cases heb : earlierBuiltin f
    · simp only [heb, Bool.false_eq_true, ↓reduceIte] at h
      simp only [earlierBuiltin, Bool.or_eq_false_iff] at heb
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := heb
      simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte]
      cases hA : f == "address"
      · simp only [hA, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hms : lookupBy f C.enums with
        | some ms =>
          simp only [hms, Option.some.injEq] at h ⊢
          subst h
          rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> rfl
        | none =>
          cases hcast : (castTy? f).isSome
          · simp only [hms, hcast, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
          · simp only [hms, hcast, ↓reduceIte, Option.some.injEq] at h ⊢
            subst h
            rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> rfl
      · simp only [hA, ↓reduceIte, Option.some.injEq] at h ⊢
        subst h
        rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> rfl
    · simp only [heb, ↓reduceIte, reduceCtorEq] at h

omit [FreshNames] in
private theorem bind_run_congr {β γ : Type} (x y : ElabM β) (g : β → ElabM γ)
    (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) (h : x sc st m = y sc st m) :
    (x >>= g) sc st m = (y >>= g) sc st m := by
  change (do let ((a, st'), m') ← x sc st m; g a sc st' m') =
    (do let ((a, st'), m') ← y sc st m; g a sc st' m')
  rw [h]

/-- The production entry of a conversion request: the knot's own `.hoist` arm
at a call, with the callback record `knotF` builds from `k`. -/
theorem knotF_hoist_call (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (f : String) (args : List RawExpr) :
    knotF C k (.hoist (.call f args)) = hoistWith C (ElabAgree.callBodyRec C k) (.call f args) :=
  rfl

/-- Each arity refusal of a selected conversion arm is its exact error,
independent of the callback record: no callback is reached. -/
theorem hoistWith_conversion_refusal (rc : ElabRec C) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (f : String) (args : List RawExpr) (arm : Arm)
    (hsel : select C sc f args = some arm) (harity : args.length ≠ 1) :
    hoistWith C rc (.call f args) sc st memo = .error (arm.refusal f) := by
  rw [hoistWith_conversion C rc sc f args arm hsel st memo]
  rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp only [Arm.run]; rfl
  · exact (harity rfl).elim
  · simp only [Arm.run]; rfl

/-- A selected one-argument conversion hoists its argument once, then runs
the arm's capture at the produced state, context, counter and memo. -/
theorem hoistWith_conversion_single (rc : ElabRec C) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (f : String) (a : RawExpr) (arm : Arm)
    (hsel : select C sc f [a] = some arm) :
    hoistWith C rc (.call f [a]) sc st memo = (do
      let (P, a) ← rc.hoist a
      let (Q, e) ← arm.capture C f a
      pure (P ++ Q, e)) sc st memo :=
  hoistWith_conversion C rc sc f [a] arm hsel st memo

variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- Conditional cut agreement for a selected conversion arm, given agreement
of the argument's hoist only at the reached argument, scope, state and memo.
Refusals need no premise. Errors, programs, context, counter and memo are
retained, because the capture is the same production helper on both sides. -/
theorem conversion_cut_run_of_argument (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (f : String) (args : List RawExpr) (arm : Arm)
    (hsel : select C sc f args = some arm)
    (h_argument : ∀ a, args = [a] →
      (callBodyRec C (ElabV2.cut μ level k)).hoist a sc st memo =
        (callBodyRec C k).hoist a sc st memo) :
    hoistWith C (callBodyRec C (ElabV2.cut μ level k)) (.call f args) sc st memo =
      hoistWith C (callBodyRec C k) (.call f args) sc st memo := by
  by_cases harity : args.length = 1
  · rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · cases harity
    · rw [hoistWith_conversion_single C _ sc st memo f a arm hsel,
        hoistWith_conversion_single C _ sc st memo f a arm hsel]
      exact bind_run_congr _ _ _ sc st memo (h_argument a rfl)
    · cases harity
  · rw [hoistWith_conversion_refusal C _ sc st memo f args arm hsel harity,
      hoistWith_conversion_refusal C _ sc st memo f args arm hsel harity]

/-- The knot's own conversion request, for an arbitrary argument whose hoist
is supplied to agree only at the reached argument, scope, state and memo. -/
theorem knotF_conversion_cut_run_of_argument (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (f : String) (args : List RawExpr) (arm : Arm)
    (hsel : select C sc f args = some arm)
    (h_argument : ∀ a, args = [a] →
      (callBodyRec C (ElabV2.cut μ level k)).hoist a sc st memo =
        (callBodyRec C k).hoist a sc st memo) :
    knotF C (ElabV2.cut μ level k) (.hoist (.call f args)) sc st memo =
      knotF C k (.hoist (.call f args)) sc st memo := by
  rw [knotF_hoist_call, knotF_hoist_call]
  exact conversion_cut_run_of_argument C μ level k sc st memo f args arm hsel h_argument

/-- The argument's own hoist, for an arbitrary argument, survives the cut
when every knot request it actually reaches from this scope, state and memo
strictly decreases. The production evaluator constructs the trace itself
(`HoistArgumentTrace.callBodyHoist_trace`); unreached requests carry nothing. -/
theorem argument_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (a : RawExpr)
    (h_argument_decrease : ∀ site, DecodeReached k (fun K => (callBodyRec C K).hoist a)
      sc st memo site → WellFoundedRelation.rel (μ site.entry site.scope) level) :
    (callBodyRec C (ElabV2.cut μ level k)).hoist a sc st memo =
      (callBodyRec C k).hoist a sc st memo := by
  obtain ⟨sites, traced⟩ := HoistArgumentTrace.callBodyHoist_trace C k a sc st memo
  exact (traced.cut_run μ level
    (fun site reached => h_argument_decrease site ⟨sites, traced, reached⟩)).symm

/-- A selected conversion of an arbitrary argument, reached from the knot's
own `.hoist` request. The only premise is the strict decrease of each request
the argument's hoist actually reaches; refusals reach none, and the capture
reaches none. Errors, programs, fresh names, context, counter and memo agree. -/
theorem conversion_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (f : String) (args : List RawExpr) (arm : Arm)
    (hsel : select C sc f args = some arm)
    (h_argument_decrease : ∀ a, args = [a] → ∀ site,
      DecodeReached k (fun K => (callBodyRec C K).hoist a) sc st memo site →
      WellFoundedRelation.rel (μ site.entry site.scope) level) :
    knotF C (ElabV2.cut μ level k) (.hoist (.call f args)) sc st memo =
      knotF C k (.hoist (.call f args)) sc st memo :=
  knotF_conversion_cut_run_of_argument C μ level k sc st memo f args arm hsel
    (fun a ha => argument_cut_run C μ level k sc st memo a (h_argument_decrease a ha))

/-- The argument hoist of a call argument is the knot's direct `.hoist`
request, and survives the cut when its one strict decrease holds. -/
theorem argument_call_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (g : String) (bs : List RawExpr)
    (h_argument_decrease : WellFoundedRelation.rel (μ (.hoist (.call g bs)) sc) level) :
    (callBodyRec C (ElabV2.cut μ level k)).hoist (.call g bs) sc st memo =
      (callBodyRec C k).hoist (.call g bs) sc st memo := by
  change hoistWithCallbacks C _ _ _ _ sc st memo = hoistWithCallbacks C _ _ _ _ sc st memo
  simp only [hoistWithCallbacks, ElabHoist.namedStructural_call, ElabV2.cut,
    if_pos h_argument_decrease]
  rfl

/-- A conversion of a call argument: only the one reached `.hoist` request of
that argument at reader scope `sc` must decrease. -/
theorem conversion_call_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (f g : String) (bs : List RawExpr) (arm : Arm)
    (hsel : select C sc f [.call g bs] = some arm)
    (h_argument_decrease : WellFoundedRelation.rel (μ (.hoist (.call g bs)) sc) level) :
    knotF C (ElabV2.cut μ level k) (.hoist (.call f [.call g bs])) sc st memo =
      knotF C k (.hoist (.call f [.call g bs])) sc st memo := by
  rw [knotF_hoist_call, knotF_hoist_call]
  apply conversion_cut_run_of_argument C μ level k sc st memo f _ arm hsel
  intro a ha
  cases ha
  exact argument_call_cut_run C μ level k sc st memo g bs h_argument_decrease

/-- An arity refusal agrees under every cut: no callback is reached. -/
theorem conversion_refusal_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (f : String) (args : List RawExpr) (arm : Arm)
    (hsel : select C sc f args = some arm) (harity : args.length ≠ 1) :
    knotF C (ElabV2.cut μ level k) (.hoist (.call f args)) sc st memo =
      knotF C k (.hoist (.call f args)) sc st memo := by
  rw [knotF_hoist_call, knotF_hoist_call,
    hoistWith_conversion_refusal C _ sc st memo f args arm hsel harity,
    hoistWith_conversion_refusal C _ sc st memo f args arm hsel harity]

end Solidity.ElabAgree.Conversion
