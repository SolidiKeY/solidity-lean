import Solidity.Correctness.Lowering.Total.OperationOverflowReference.DataRepresentation

/-! Exact ordinary projection of staged aggregate data and its typed children. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

private def projectFin {α : Type} : {n : Nat} → (Fin n → Option α) → Option (Fin n → α)
  | 0, _ => some Fin.elim0
  | _ + 1, values =>
    (values 0).bind fun first => (projectFin fun i => values i.succ).map (Fin.cases first)

private theorem projectFin_some {n : Nat} (values : Fin n → Option α) (ordinary : Fin n → α) :
    projectFin values = some ordinary ↔ ∀ i, values i = some (ordinary i) := by
  induction n with
  | zero =>
    constructor
    · intro _ i
      exact Fin.elim0 i
    · intro _
      change some Fin.elim0 = some ordinary
      apply congrArg some
      funext i
      exact Fin.elim0 i
  | succ n ih =>
    constructor
    · intro projected
      cases firstEq : values 0 with
      | none =>
        simp only [projectFin, firstEq, Option.bind_none] at projected
        cases projected
      | some first =>
        cases restEq : projectFin (fun i => values i.succ) with
        | none =>
          simp only [projectFin, firstEq, restEq, Option.bind_some, Option.map_none] at projected
          cases projected
        | some rest =>
          have eq : Fin.cases first rest = ordinary := Option.some.inj (by
            simpa only [projectFin, firstEq, restEq, Option.bind_some, Option.map_some] using projected)
          intro index
          rw [← eq]
          refine Fin.cases ?_ (fun i => ?_) index
          · exact firstEq
          · exact (ih (fun j => values j.succ) rest).mp restEq i
    · intro all
      have restEq : projectFin (fun i => values i.succ) = some (fun i => ordinary i.succ) :=
        (ih _ _).mpr fun i => all i.succ
      have eq : Fin.cases (ordinary 0) (fun i => ordinary i.succ) = ordinary := by
        funext index
        exact Fin.cases rfl (fun _ => rfl) index
      simp only [projectFin, all 0, restEq, Option.bind_some, Option.map_some, eq]

mutual
/-- Reconstruct every original typed child, retaining its exact position and
aggregate shape. A child outside the ordinary range makes projection absent. -/
def projectData : SData D τ → Option (Source.Data D τ)
  | .original data => some data
  | .val value => (project value).map .val
  | .bytes bytes => some (.bytes bytes)
  | .string bytes => some (.string bytes)
  | .array count valid children =>
    (projectFin fun i => projectData (children i)).map (.array count valid)
  | .struct fields => (projectDataList fields).map .struct
termination_by structural data => data

def projectDataList : SDataList D τs → Option (Source.DataList D τs)
  | .nil => some .nil
  | .cons field fields =>
    (projectData field).bind fun first => (projectDataList fields).map (.cons first)
termination_by structural fields => fields
end

mutual
theorem projectData_sound (staged : SData D τ) (ordinary : Source.Data D τ)
    (h : projectData staged = some ordinary) : DataRep D staged ordinary := by
  cases staged with
  | original data =>
    obtain rfl := Option.some.inj h
    exact .original data
  | val value =>
    cases hp : project value with
    | none =>
      simp only [projectData, hp, Option.map_none] at h
      cases h
    | some found =>
      have eq : Source.Data.val found = ordinary := Option.some.inj (by
        simpa only [projectData, hp, Option.map_some] using h)
      subst ordinary
      exact .value value found hp
  | bytes bytes =>
    obtain rfl := Option.some.inj h
    exact .bytes bytes
  | string bytes =>
    obtain rfl := Option.some.inj h
    exact .string bytes
  | array count valid children =>
    cases hp : projectFin (fun i => projectData (children i)) with
    | none =>
      simp only [projectData, hp, Option.map_none] at h
      cases h
    | some found =>
      have eq : Source.Data.array count valid found = ordinary := Option.some.inj (by
        simpa only [projectData, hp, Option.map_some] using h)
      subst ordinary
      exact .array count valid children found fun i =>
        projectData_sound (children i) (found i) ((projectFin_some _ _).mp hp i)
  | struct fields =>
    cases hp : projectDataList fields with
    | none =>
      simp only [projectData, hp, Option.map_none] at h
      cases h
    | some found =>
      have eq : Source.Data.struct found = ordinary := Option.some.inj (by
        simpa only [projectData, hp, Option.map_some] using h)
      subst ordinary
      exact .struct fields found (projectDataList_sound fields found hp)
termination_by structural staged

theorem projectDataList_sound (staged : SDataList D τs) (ordinary : Source.DataList D τs)
    (h : projectDataList staged = some ordinary) : DataListRep D staged ordinary := by
  cases staged with
  | nil =>
    obtain rfl := Option.some.inj h
    exact .nil
  | cons field fields =>
    cases hf : projectData field with
    | none =>
      simp only [projectDataList, hf, Option.bind_none] at h
      cases h
    | some first =>
      cases hs : projectDataList fields with
      | none =>
        simp only [projectDataList, hf, hs, Option.bind_some, Option.map_none] at h
        cases h
      | some rest =>
        have eq : Source.DataList.cons first rest = ordinary := Option.some.inj (by
          simpa only [projectDataList, hf, hs, Option.bind_some, Option.map_some] using h)
        subst ordinary
        exact .cons field first fields rest
          (projectData_sound field first hf) (projectDataList_sound fields rest hs)
termination_by structural staged
end

private theorem project_complete (D : Source.Layout) :
    (∀ {τ} {staged : SData D τ} {ordinary : Source.Data D τ},
      DataRep D staged ordinary → projectData staged = some ordinary) ∧
    (∀ {τs} {staged : SDataList D τs} {ordinary : Source.DataList D τs},
      DataListRep D staged ordinary → projectDataList staged = some ordinary) := by
  constructor <;> intro _ _ _ h <;>
    first
    | refine DataRep.rec (motive_1 := fun s d _ => projectData s = some d)
        (motive_2 := fun s d _ => projectDataList s = some d) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    | refine DataListRep.rec (motive_1 := fun s d _ => projectData s = some d)
        (motive_2 := fun s d _ => projectDataList s = some d) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  all_goals
    intros
    first
    | rfl
    | (simp only [projectData, projectDataList, Option.bind_some, Option.map_some, *]; done)
    | (simp only [projectData]
       exact Option.map_eq_some_iff.mpr ⟨_, (projectFin_some _ _).mpr (by assumption), rfl⟩)

theorem projectData_complete {staged : SData D τ} {ordinary : Source.Data D τ}
    (h : DataRep D staged ordinary) : projectData staged = some ordinary :=
  (project_complete D).1 h

theorem projectDataList_complete {staged : SDataList D τs} {ordinary : Source.DataList D τs}
    (h : DataListRep D staged ordinary) : projectDataList staged = some ordinary :=
  (project_complete D).2 h

theorem projectData_iff (staged : SData D τ) (ordinary : Source.Data D τ) :
    projectData staged = some ordinary ↔ DataRep D staged ordinary :=
  ⟨projectData_sound staged ordinary, projectData_complete⟩

theorem projectDataList_iff (staged : SDataList D τs) (ordinary : Source.DataList D τs) :
    projectDataList staged = some ordinary ↔ DataListRep D staged ordinary :=
  ⟨projectDataList_sound staged ordinary, projectDataList_complete⟩

/-- A single reached child without a projection prevents projecting the whole array. -/
theorem projectData_array_missing (count : Nat) (valid : ∀ m, n = some m → m = count)
    (children : Fin count → SData D τ) (i : Fin count) (missing : projectData (children i) = none) :
    projectData (SData.array (l := l) count valid children) = none := by
  cases hp : projectFin (fun j => projectData (children j)) with
  | none => simp only [projectData, hp, Option.map_none]
  | some found =>
    have projection := (projectFin_some _ found).mp hp i
    rw [missing] at projection
    cases projection

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
