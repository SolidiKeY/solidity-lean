import Solidity.Yul.CatalogLaws

/-!
# Intrinsic local binder tables

A binder group has one positional word slot per declared name. The independent
position relation does not use executable lookup. Completeness requires distinct
names; enclosing no-shadow checks additionally use `Fresh` against all visible
names, including names unavailable for capture.
-/
namespace Solidity.Yul

/-- Mapping a typed payload preserves lexical lookup, including its priority. -/
theorem resolve_map {α β : Type} (f : α → β) (env : List (String × α)) (name : String) :
    resolve (env.map (fun p => (p.1, f p.2))) name = (resolve env name).map f := by
  induction env with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨key, value⟩
      change (if name = key then some (f value) else _) =
        (if name = key then some value else _).map f
      by_cases h : name = key
      · rw [if_pos h, if_pos h]; rfl
      · rw [if_neg h, if_neg h]; exact ih

/-- Source-order positions of a newly declared group, before older slots. -/
def localBindings : (names : List String) → List (String × Fin names.length)
  | [] => []
  | key :: rest => (key, ⟨0, Nat.zero_lt_succ _⟩) :: (localBindings rest).map (fun p => (p.1, p.2.succ))

/-- Independent name-at-position relation for a binder group. -/
inductive Named : (names : List String) → Fin names.length → String → Prop where
  | head {key rest} : Named (key :: rest) ⟨0, Nat.zero_lt_succ _⟩ key
  | tail {key rest i name} : Named rest i name → Named (key :: rest) i.succ name

theorem Named.mem {names i name} (d : Named names i name) : name ∈ names := by
  induction d with
  | head => exact List.mem_cons_self
  | tail _ ih => exact List.mem_cons_of_mem _ ih

theorem Named.complete {names i name} (d : Named names i name) :
    names.Nodup → resolve (localBindings names) name = some i := by
  induction d with
  | head => intro _; exact if_pos rfl
  | @tail key rest i name d ih =>
      intro hn
      have hs := List.nodup_cons.mp hn
      have hne : name ≠ key := by
        intro he
        exact hs.1 (he ▸ d.mem)
      change (if name = key then some 0 else
        resolve ((localBindings rest).map (fun p => (p.1, p.2.succ))) name) = _
      rw [if_neg hne, resolve_map, ih hs.2]
      rfl

def extendLocals {n : Nat} (names : List String) (old : List (String × Fin n)) :
    List (String × Fin (names.length + n)) :=
  (localBindings names).map (fun p => (p.1, p.2.castAdd n)) ++
    old.map (fun p => (p.1, Fin.natAdd names.length p.2))


end Solidity.Yul
