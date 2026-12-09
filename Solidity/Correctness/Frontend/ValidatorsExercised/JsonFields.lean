import Solidity.Interfaces.FrontendValidation

/-! The `JsonFields` conjunct of `frontendValidatorsExercised`: each solc JSON
field reader returns only what the object holds at its key. -/
namespace Solidity.Frontend.ValidatorsExercised
open Lean Solidity.Frontend Solidity.Interfaces.FrontendValidation

private theorem toOption_some {ε α} {x : Except ε α} {a : α} (h : x.toOption = some a) :
    x = .ok a := by
  cases x <;> simp_all [Except.toOption]

private theorem objStr {j : Json} {k s : String} (hv : j.getObjValAs? String k = .ok s) :
    j.getObjVal? k = .ok (.str s) := by
  unfold Json.getObjValAs? Json.getObjValD at hv
  cases hg : j.getObjVal? k <;> simp [hg, Except.toOption, fromJson?, Json.getStr?] at hv
  rename_i w; cases w <;> simp_all <;> cases hv <;> rfl

theorem jsonFields : JsonFields := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j k v h
    unfold J.get at h; split at h <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  · intro j k v h
    unfold J.opt at h; split at h <;> simp_all
  · intro j k s h
    unfold J.str at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact objStr (by assumption)
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  · intro j k xs h
    unfold J.arr at h
    cases hg : J.get j k with
    | error e => simp [hg, bind, Except.bind] at h
    | ok w =>
      simp only [hg, bind, Except.bind] at h
      have := (jsonFields_get j k w hg)
      split at h
      · rename_i a ha
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        cases w <;> simp_all [Json.getArr?, pure, Except.pure]
      · simp [throw, throwThe, MonadExceptOf.throw] at h
  · intro j k s h; exact objStr (toOption_some h)
  · intro j k xs h
    unfold J.arr? at h
    cases ho : J.opt j k with
    | none => simp [ho] at h
    | some w =>
      simp only [ho, Option.bind_some] at h
      have hw := toOption_some h
      unfold J.opt at ho; split at ho <;> simp_all
      cases w <;> simp_all [Json.getArr?, pure, Except.pure]
  · intro j i h; exact toOption_some h
  · intro j i h; exact toOption_some h
  · intro j k i h; exact toOption_some h
  · intro j k b h; exact toOption_some h
  · intro j k i v h
    unfold TryPanicSourcePlan.memberAt at h
    cases ho : J.arr? j k with
    | none => simp [ho] at h
    | some xs => exact ⟨xs, rfl, by simpa [ho] using h⟩
where
  jsonFields_get (j : Json) (k : String) (v : Json) (h : J.get j k = .ok v) :
      j.getObjVal? k = .ok v := by
    unfold J.get at h; split at h <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

end Solidity.Frontend.ValidatorsExercised
