import Solidity.Examples.SpecCollections.Runs
import Solidity.Examples.SpecCollections.Contracts

/-!
# A cardinality invariant

A list with a mapping of its members and a counter.  `|set(list[..])| == count`,
with the mapping true at exactly the set's elements, holds of the initial storage
and is kept by `add`, for every argument.
-/

namespace Solidity.Examples.SpecCollections.Members

open Solidity.SpecCollections Solidity.Examples.SpecCollections.Contracts Solidity.Examples.SpecCollections.Runs

/-! ## The invariant on storages -/

abbrev listRef : SRef Members (.ref (.array (.prim .uint))) := .ofRoot "list" rfl
abbrev countRef : SRef Members (.prim .uint) := .ofRoot "count" rfl
abbrev isInRef (x : U) : SRef Members (.prim .bool) := (SRef.ofRoot "isIn" rfl).index .map x

/-- `membersInv`, read of a storage. -/
def Counted (st : Storage Members) : Prop :=
  ∃ v n, st.find listRef = some v ∧ st.find countRef = some (.prim n) ∧
    ((FSet.ofList (words .dyn v)).card : Int) = n.1 ∧
    ∀ x, st.find (isInRef x) = some (.prim (decide (x ∈ words .dyn v) : Bool))

/-- A word read through its view is the word stored. -/
theorem find_word {p : PrimTy} {st : Storage Members} {q : SRef Members (.prim p)} {x : p.Denote} :
    ((st.find q).bind fun v => some (SVal.view v : p.Denote)) = some x ↔
      st.find q = some (.prim x) := by
  cases st.find q with
  | none => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | some v =>
    rw [prim_view v]
    exact ⟨fun h => congrArg (fun o => o.map SVal.prim) h, fun h => by cases h; rfl⟩

section Read

variable {Γ : Ctx} {Δ : List CSrt} {ρ : CEnv Δ}

/-- The value of `count`. -/
theorem eval_count {s : State Members Γ} {n : Int} :
    (dl{cterm toInt(tm(countTm))} : CTm Members Γ Δ .int).eval ρ s = some n ↔
      ∃ x : U, s.storage.find countRef = some (.prim x) ∧ x.1 = n :=
  eval_index.trans (exists_congr fun x => and_congr_left fun _ => by
    show ((s.storage.find countRef).bind fun v => some (SVal.view v : U)) = some x ↔ _
    exact find_word)

/-- The value of `isIn[x]`. -/
theorem eval_isIn {s : State Members Γ} {x : U} {b : Bool} :
    (isInTm (Γ := Γ)).eval (s.push (t := .val .uint) x) = some b ↔
      s.storage.find (isInRef x) = some (.prim (p := .bool) b) := find_word

/-- The value of `list[..]`. -/
theorem eval_listSeq {s : State Members Γ} {l : List U} :
    (listSeq (Δ := Δ)).eval ρ s = some l ↔
      ∃ v, s.storage.find listRef = some v ∧ words .dyn v = l := by
  refine eval_storSeq.trans ⟨?_, fun ⟨v, h⟩ => ⟨_, rfl, _, rfl, v, h⟩⟩
  rintro ⟨_, h, _, h', v, hv⟩
  cases h; cases h'
  exact ⟨v, hv⟩

/-- The invariant is `Counted` of the storage. -/
theorem membersInv_iff {s : State Members Γ} : membersInv.sat s ρ ↔ Counted s.storage := by
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨_, ha, hn⟩ := sat_eq.1 h
    obtain ⟨_, hS, rfl⟩ := eval_app1.1 ha
    obtain ⟨_, hL, rfl⟩ := eval_app1.1 hS
    obtain ⟨v, hv, rfl⟩ := eval_listSeq.1 hL
    obtain ⟨n, hn, e⟩ := eval_count.1 hn
    refine ⟨v, n, hv, hn, e.symm, fun x => ?_⟩
    obtain ⟨b, hb, hm⟩ := sat_eq.1 (h' x)
    obtain ⟨_, hx, _, hS, hm⟩ := eval_app2.1 hm
    cases hx
    obtain ⟨l, hL, rfl⟩ := eval_app1.1 hS
    obtain ⟨v', hv', rfl⟩ := eval_listSeq.1 hL
    cases hv.symm.trans hv'
    refine (eval_isIn.1 hb).trans (congrArg (fun b => some (SVal.prim (p := .bool) b)) ?_)
    exact (Option.some.inj hm).symm.trans (decide_eq_decide.2 FSet.mem_ofList)
  · rintro ⟨v, n, hv, hn, e, h⟩
    have hl : ∀ {Γ' : Ctx} (t : State Members Γ'), t.storage = s.storage →
        (dl{cterm set(listSeq)} : CTm Members Γ' Δ (.set .uint)).eval ρ t =
          some (FSet.ofList (words .dyn v)) := fun t e =>
      eval_app1.2 ⟨_, eval_listSeq.2 ⟨v, e ▸ hv, rfl⟩, rfl⟩
    refine ⟨sat_eq.2 ⟨_, eval_app1.2 ⟨_, hl s rfl, rfl⟩, eval_count.2 ⟨n, hn, e.symm⟩⟩, fun x => ?_⟩
    refine sat_eq.2 ⟨_, eval_isIn.2 (h x), eval_app2.2 ⟨x, rfl, _, hl _ rfl, ?_⟩⟩
    exact congrArg some (decide_eq_decide.2 FSet.mem_ofList)

end Read

/-- The initial storage has it. -/
theorem counted_init : Counted (Storage.init Members) := by
  have hl : (Storage.init Members).find listRef = some (.array .nil .nil (by decide)) := by
    rw [Storage.find, SVal.find_eq_findM]; rfl
  have hc : (Storage.init Members).find countRef = some (.prim (PrimTy.dflt .uint)) := by
    rw [Storage.find, SVal.find_eq_findM]; rfl
  have hw : words .dyn (.array .nil .nil (by decide)) = ([] : List U) := by
    show (SVec.toList (E := .prim .uint) .nil).map _ = _
    rw [SVec.toList_nil]; rfl
  refine ⟨_, _, hl, hc, by rw [hw]; rfl, fun x => ?_⟩
  rw [hw]
  have hr : (Storage.init Members).find (SRef.ofRoot "isIn" rfl :
      SRef Members (.ref (.mapping .uint (.prim .bool)))) = some (.map .nil (SVal.dflt _)) := by
    rw [Storage.find, SVal.find_eq_findM]; rfl
  rw [isInRef, SRef.index, Path.index_map, Storage.find_appendM, hr, Option.bind_some]
  simp only [SVal.findM, SMap.toList_nil, Semantics.lookupBy, List.not_mem_nil, decide_false]
  rfl

/-! ## `add` keeps it -/

/-- `add(x)` keeps `Counted`, or is out of gas. -/
theorem add_safe {s : State Members [.val .uint]} (h : Counted s.storage) :
    Safe s addCall.runC fun t => Counted t.storage := by
  refine .seq (.mono (.callWord rfl fun t ht _ => ?_) fun t h => .inl (.nil h))
  rw [← ht] at h
  clear ht
  obtain ⟨x, hx⟩ : ∃ x : U, TEnv.get .here t.env = x := ⟨_, rfl⟩
  obtain ⟨v, n, hv, hn, hcard, hin⟩ := h
  have hr : (Loc.index .map (.loc (.root "isIn" rfl)) (.simple (.local .here)) :
      Loc Members [.val .uint] (.prim .bool)).resolveT t = .ok (isInRef x) := by
    have hi := hin x
    subst hx
    simp only [Loc.resolveT, SPath.resolveT, Val.evalT]
    have hck : t.storage.checkIndex (SRef.ofRoot "isIn" rfl) .map (TEnv.get .here t.env : U) =
        some () := by
      rw [isInRef, SRef.index, Storage.find_appendM] at hi
      obtain ⟨m, hm, _⟩ := Option.bind_eq_some_iff.1 hi
      unfold Storage.checkIndex
      rw [hm]; rfl
    show ((TRes.ofOpt (t.storage.checkIndex (SRef.ofRoot "isIn" rfl) .map
      (TEnv.get .here t.env : U))).bind fun _ => _) = _
    rw [hck]; rfl
  have hc : (Val.read (.index .map (.loc (.root "isIn" rfl)) (.simple (.local .here))) :
      Val Members [.val .uint] .bool).evalT t = .ok (decide (x ∈ words .dyn v) : Bool) := by
    simp only [Val.evalT, hr]
    show (TRes.ofOpt (t.storage.find (isInRef x)) >>= _) = _
    rw [hin x]; rfl
  refine .seq (.ite (b := !decide (x ∈ words .dyn v)) ?_ ?_)
  · simp only [Val.evalT] at hc ⊢
    rw [hc]; rfl
  by_cases hm : x ∈ words .dyn v
  · rw [decide_eq_true hm]
    exact .inl (.nil (.inl (.nil ⟨v, n, hv, hn, hcard, hin⟩)))
  rw [decide_eq_false hm]
  -- `isIn[x] = true;`
  obtain ⟨st₁, h₁⟩ := Storage.save_of_find (hin x) (.prim (p := .bool) true)
  refine .seq (.inl ⟨⟨t.withStorage st₁, List.prefix_refl _⟩, ?_, ?_⟩)
  · show TRun.assign (.index .map (.loc (.root "isIn" rfl)) (.simple (.local .here)))
      (.val (.simple (.bool true))) t = _
    unfold TRun.assign
    rw [hr]
    show (TRes.ofOpt (t.storage.write (isInRef x) (.prim (p := .bool) true)) >>= _) = _
    rw [Storage.write_word, h₁]; rfl
  have hv₁ : st₁.find listRef = some v := (find_save_root (show "isIn" ≠ _ by decide) h₁).trans hv
  have hn₁ : st₁.find countRef = some (.prim n) := (find_save_root (show "isIn" ≠ _ by decide) h₁).trans hn
  -- `list.push(x);`
  have hpush : ∀ o, (if st₁.full listRef then .error .exhausted else
      TRes.ofOpt (st₁.push listRef fun _ => some (.prim x)) >>= fun st =>
        .ok ⟨(t.withStorage st₁).withStorage st, List.prefix_refl _⟩) = o →
      TRun.push (.loc (.root "list" rfl)) (some (.val (.simple (.local .here))))
        (t.withStorage st₁) = o := by
    intro o h
    rw [← h, ← hx]
    show (if st₁.full listRef then .error .exhausted else TRes.ofOpt (st₁.push listRef fun slot =>
      some ((some (SVal.prim (p := .uint) (TEnv.get .here t.env)).strip).getD slot)) >>= _) = _
    rw [SVal.strip_prim]; rfl
  rcases push_ok hv₁ x with hf | ⟨hf, hlt, st₂, h₂⟩
  · refine .seq (.inr (hpush _ ?_))
    rw [hf]; rfl
  obtain ⟨w, v', hw, hv₂, hwords⟩ := words_push h₂
  cases hv₁.symm.trans hw
  obtain ⟨_, _, _, _, _, _, _, _, hs₂⟩ := Storage.push_some h₂
  have hn₂ : st₂.find countRef = some (.prim n) := (find_save_root (by decide) hs₂).trans hn₁
  refine .seq (.inl ⟨⟨(t.withStorage st₁).withStorage st₂, List.prefix_refl _⟩, hpush _ ?_, ?_⟩)
  · rw [hf, h₂]; rfl
  -- `count++;`
  have hle : (FSet.ofList (words .dyn v)).card ≤ (words .dyn v).length :=
    FSet.card_ofMSet_le (.ofList _)
  have hr' : PrimTy.uint.inRange (n.1 + 1) = true := by
    simp only [PrimTy.inRange, decide_eq_true_eq]; omega
  obtain ⟨st₃, h₃⟩ := Storage.save_of_find hn₂ (.prim (p := .uint) ⟨n.1 + 1, hr'⟩)
  refine .seq (.inl ⟨⟨((t.withStorage st₁).withStorage st₂).withStorage st₃, List.prefix_refl _⟩,
    ?_, .inl (.nil (.inl (.nil ?_)))⟩)
  · show (bumpStoreT ((t.withStorage st₁).withStorage st₂) .postInc countRef >>= _) = _
    rw [bumpStore_ok (σ := (t.withStorage st₁).withStorage st₂) hn₂ (ofInt_pos hr') h₃]; rfl
  refine ⟨v', ⟨n.1 + 1, hr'⟩, (find_save_root (by decide) h₃).trans hv₂,
    Storage.find_save_same h₃, ?_, fun y => ?_⟩
  · rw [hwords, show FSet.ofList (words .dyn v ++ [x]) =
      (FSet.ofList (words .dyn v)).union (.ofList [x]) from FSet.ext fun a => by
        rw [FSet.mem_union, FSet.mem_ofList, FSet.mem_ofList, FSet.mem_ofList, List.mem_append],
      FSet.card_insert, if_neg (mt FSet.mem_ofList.1 hm)]
    show ((_ + 1 : Nat) : Int) = n.1 + 1
    omega
  · show st₃.find _ = _
    rw [find_save_root (r := isInRef y) (show _ ≠ "isIn" by decide) h₃,
      find_save_root (r := isInRef y) (show _ ≠ "isIn" by decide) hs₂, hwords]
    by_cases e : x = y
    · subst e
      rw [Storage.find_save_same h₁, decide_eq_true (List.mem_append_right _ (.head _))]
    · rw [find_save_key e h₁]
      refine (hin y).trans (congrArg (fun b => some (SVal.prim (p := .bool) b))
        (decide_eq_decide.2 ?_))
      rw [List.mem_append, List.mem_singleton]
      exact ⟨.inl, fun h => h.resolve_right (Ne.symm e)⟩

/-- The invariant holds initially. -/
theorem members_init : membersInv.sat (Δ := []) (State.init Members) () := membersInv_iff.2 counted_init

/-- `addSpec` under both modalities. -/
theorem add_spec (m : Modality) (s : State Members [.val .uint]) : (addSpec m).sat s () :=
  fun h => ((add_safe (membersInv_iff.1 h)).mono fun _ => membersInv_iff.2).modal m

end Solidity.Examples.SpecCollections.Members
