import Solidity.Correctness.Lowering.Total.Decode.FullDomain
import Solidity.Correctness.Lowering.Total.Decode.FullDomain.ExpressionRoots

/-! Finite positional enumeration of the existing V2 declared-type domain.
Only legacy expression roots participate; this is not Source association or
full decoder completeness. Equal types retain their distinct coordinates. -/
namespace Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.TypeCarriers

/-- The published operand lookup agrees with the decoder's existing lookup. -/
theorem lookup_eq_exprAt (e : RawExpr) (p : List Nat) :
    ExpressionRoots.lookup e p = exprAt e p := by
  induction p generalizing e with
  | nil => rfl
  | cons i p ih =>
    simp only [ExpressionRoots.lookup_cons, exprAt, ih]

/-- Tuple bounds include holes, preserving the original slot numbers. -/
def tupleSlots : RawStmt → Nat
  | .tupleDecl ts _ => ts.length
  | _ => 0

/-- Return bounds preserve the order of the retained return declarations. -/
def returnSlots : RawStmt → Nat
  | .tryCall _ _ _ ts _ _ _ _ _ => ts.length
  | _ => 0

/-- Finite candidate positions; failed declarations are removed by `entries`.
Allocation roots are exactly `RawStmt.exprs`, never supplementary roots. -/
def candidates (s : RawStmt) : List TypeCarrier :=
  [.value, .storage, .memory, .storagePush, .valuePush, .send] ++
  (List.range (tupleSlots s)).map TypeCarrier.tuple ++
  (List.range (returnSlots s)).map TypeCarrier.tryReturn ++
  s.exprs.zipIdx.flatMap (fun entry =>
    (ExpressionRoots.paths entry.1).map (TypeCarrier.newArray entry.2))

/-- Every successful retained declaration has a finite candidate position. -/
theorem mem_candidates_of_declaredType (s : RawStmt) (c : TypeCarrier) (t : RawTy)
    (h : declaredType c s = some t) : c ∈ candidates s := by
  cases c with
  | value | storage | memory | storagePush | valuePush | send =>
    simp only [candidates, List.mem_append, List.mem_cons, List.not_mem_nil,
      true_or, or_true]
  | tuple i =>
    have hi : i < tupleSlots s := by
      cases s <;> simp only [declaredType, reduceCtorEq] at h
      case tupleDecl ts rhs =>
        obtain ⟨slot, hs, rest⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp hs
        exact bound
    have hm : TypeCarrier.tuple i ∈ (List.range (tupleSlots s)).map TypeCarrier.tuple :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm))
  | tryReturn i =>
    have hi : i < returnSlots s := by
      cases s <;> simp only [declaredType, reduceCtorEq] at h
      case tryCall receiver name args ts body catches catchAll catchName catchBody =>
        obtain ⟨slot, hs, rest⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp hs
        exact bound
    have hm : TypeCarrier.tryReturn i ∈ (List.range (returnSlots s)).map TypeCarrier.tryReturn :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    exact List.mem_append_left _ (List.mem_append_right _ hm)
  | newArray root path =>
    obtain ⟨e, he, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, ha, _⟩ := Option.bind_eq_some_iff.mp rest
    have hp : path ∈ ExpressionRoots.paths e :=
      (ExpressionRoots.mem_paths_iff e path).mpr
        ⟨a, by rw [lookup_eq_exprAt]; exact ha⟩
    have hm : TypeCarrier.newArray root path ∈
        s.exprs.zipIdx.flatMap (fun entry =>
          (ExpressionRoots.paths entry.1).map (TypeCarrier.newArray entry.2)) := by
      apply List.mem_flatMap.mpr
      exact ⟨(e, root), List.mk_mem_zipIdx_iff_getElem?.mpr he,
        List.mem_map.mpr ⟨path, hp, rfl⟩⟩
    exact List.mem_append_right _ hm

/-- Successful carrier/type pairs, without collapsing equal returned types. -/
def entries (s : RawStmt) : List (TypeCarrier × RawTy) :=
  (candidates s).filterMap fun c => (declaredType c s).map fun t => (c, t)

/-- Exact agreement with the existing lookup, including every refusal boundary. -/
theorem mem_entries_iff (s : RawStmt) (c : TypeCarrier) (t : RawTy) :
    (c, t) ∈ entries s ↔ declaredType c s = some t := by
  constructor
  · intro h
    obtain ⟨d, _, hd⟩ := List.mem_filterMap.mp h
    obtain ⟨u, hu, eq⟩ := Option.map_eq_some_iff.mp hd
    cases eq
    exact hu
  · intro h
    apply List.mem_filterMap.mpr
    exact ⟨c, mem_candidates_of_declaredType s c t h, by rw [h]; rfl⟩

end Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.TypeCarriers
