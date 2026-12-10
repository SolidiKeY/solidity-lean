import Solidity.Correctness.Lowering.Total.Decode.FullDomain

/-!
# Finite local marker sites

Enumeration is relative to supplied lookup keys, not a proof that those keys
cover a Request. Positions, including owners, are retained independently of
marker text. No annotation or Source association is supplied here.
-/
namespace Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2

/-- All actual slot/shape-row positions of one table at the supplied key. -/
def tableSites (locals : ECtx) (owner : LocalOwner) (key : String) : List LocalSite :=
  locals.zipIdx.flatMap fun entry =>
    entry.1.2.shape.zipIdx.map fun row => ⟨owner, entry.2, row.2, key⟩

/-- Membership records the actual table and shape-row lookups, not their names. -/
theorem mem_tableSites (locals : ECtx) (owner : LocalOwner) (key : String)
    (s : LocalSite) :
    s ∈ tableSites locals owner key ↔
      s.owner = owner ∧ s.key = key ∧
        ∃ entry selected, locals[s.slot]? = some entry ∧
          entry.2.shape[s.row]? = some selected := by
  constructor
  · intro h
    obtain ⟨entry, he, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨row, hr, hs⟩ := List.mem_map.mp hm
    subst s
    exact ⟨rfl, rfl, entry.1, row.1,
      List.mem_zipIdx_iff_getElem?.mp he, List.mem_zipIdx_iff_getElem?.mp hr⟩
  · rintro ⟨ho, hk, entry, selected, he, hr⟩
    apply List.mem_flatMap.mpr
    refine ⟨(entry, s.slot), List.mk_mem_zipIdx_iff_getElem?.mpr he, ?_⟩
    apply List.mem_map.mpr
    refine ⟨(selected, s.row), List.mk_mem_zipIdx_iff_getElem?.mpr hr, ?_⟩
    cases s
    simp_all

/-- Candidates from both owners; an absent callee contributes no positions. -/
def localCandidates (r : Request) (key : String) : List LocalSite :=
  [LocalOwner.caller, .callee].flatMap fun owner =>
    ((localTable r owner).toList).flatMap fun locals => tableSites locals owner key

/-- Any successful read at this key is at one of the finite actual positions. -/
theorem localMarker_mem_candidates (r : Request) (s : LocalSite) (text : String)
    (h : localMarker r s = some text) : s ∈ localCandidates r s.key := by
  unfold localMarker at h
  cases ht : localTable r s.owner with
  | none => simp [ht] at h
  | some locals =>
    cases he : locals[s.slot]? with
    | none => simp [ht, he] at h
    | some entry =>
      cases hr : entry.2.shape[s.row]? with
      | none => simp [ht, he, hr] at h
      | some selected =>
        apply List.mem_flatMap.mpr
        refine ⟨s.owner, ?_, ?_⟩
        · cases s.owner <;> simp
        · simp only [ht, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
          exact (mem_tableSites locals s.owner s.key s).mpr
            ⟨rfl, rfl, entry, selected, he, hr⟩

/-- Successful sites paired with the exact returned substring. Equal texts do
not collapse positions; every row is queried as a singleton by `localMarker`. -/
def localSites (r : Request) (key : String) : List (LocalSite × String) :=
  (localCandidates r key).filterMap fun s => (localMarker r s).map (s, ·)

private theorem candidate_key (r : Request) (key : String) (s : LocalSite)
    (h : s ∈ localCandidates r key) : s.key = key := by
  obtain ⟨owner, _, hs⟩ := List.mem_flatMap.mp h
  obtain ⟨locals, _, hs⟩ := List.mem_flatMap.mp hs
  exact ((mem_tableSites locals owner key s).mp hs).2.1

/-- Sound and complete, including the exact marker text, for any supplied key. -/
theorem mem_localSites (r : Request) (key : String) (s : LocalSite) (text : String) :
    (s, text) ∈ localSites r key ↔ s.key = key ∧ localMarker r s = some text := by
  simp only [localSites, List.mem_filterMap]
  constructor
  · rintro ⟨site, hs, hm⟩
    cases he : localMarker r site with
    | none => simp [he] at hm
    | some marker =>
      simp only [he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩
      exact ⟨candidate_key r key site hs, he⟩
  · rintro ⟨hk, hm⟩
    refine ⟨s, ?_, ?_⟩
    · rw [← hk]
      exact localMarker_mem_candidates r s text hm
    · simp [hm]

/-- The wrapper covers exactly the supplied finite key list, even if incomplete
or repeated. Completeness of the key set remains the caller's obligation. -/
def localSitesForKeys (r : Request) (keys : List String) : List (LocalSite × String) :=
  keys.flatMap (localSites r)

/-- No assumption that the supplied keys cover the complete Request is needed. -/
theorem mem_localSitesForKeys (r : Request) (keys : List String)
    (s : LocalSite) (text : String) :
    (s, text) ∈ localSitesForKeys r keys ↔
      s.key ∈ keys ∧ localMarker r s = some text := by
  simp only [localSitesForKeys, List.mem_flatMap, mem_localSites]
  constructor
  · rintro ⟨key, hk, he, hm⟩
    exact ⟨he.symm ▸ hk, hm⟩
  · rintro ⟨hk, hm⟩
    exact ⟨s.key, hk, rfl, hm⟩

end Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2
