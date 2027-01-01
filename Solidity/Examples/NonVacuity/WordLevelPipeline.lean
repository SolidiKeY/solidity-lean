import Solidity.WordLevel.Cert
import Solidity.Examples.WordLevel.Extension.IntrinsicRun

/-!
# Non-vacuity of the word-level pipeline goal

`Goals.wordLevelPipeline` at `uint n; Toggle t;` (`Toggle` is
`{ bool on; uint n; }`), the program `t.on = true; n = t.n;` and the storage
`n = 5`, `t = { on = false, n = 7 }`.

* **No packed write exists in the pilot** (`write_full_slot`,
  `store_full_slot`): every write Pass A emits, and every store in Pass B's
  domain, takes all 32 bytes of a slot.  The write to the `bool` member
  `t.on`, one byte in solc's layout, stands in for it.
* `premises`, `conclusion`, `goal_final`: the hypotheses hold, and the goal's
  conclusion alone fixes the EVM code's final trees at this state.
* `wrong_word`, `wrong_outcome`, `no_cert_wrong_word`, `no_cert_fault`: another
  final word or a failed run is false, for the run and as a certified pass.
* `not_geometric_fails`, `not_frag_type_fails`, `not_frag_slots_fails`: without
  `Geometric`, or without either half of `Frag`, the conclusion can fail
  (each time its first part, Pass A's certificate).  Lost writes break the
  simulation; without `Frag` Pass A's domain is empty, and what breaks is that
  every storage must be the image of a machine (`envOnto`).
* The last section refutes `Rel`, `Allowed`, `Words` and `Prefix.Le` at
  neighbours of this instance and moves `decode` and the semantics (so
  `physTrees`); `Geometric`, `Frag` and `Cert` are refuted above.
  `trivial_by_design` names the parts that say nothing in this pilot.

The contract, its fragment proof and its paths are those of
`Examples/WordLevel/Extension/IntrinsicRun.lean`, which runs another program
from the zero storage.
-/

namespace Solidity.Examples.NonVacuity.WordLevelPipeline

open Solidity.WordLevel
open Solidity.Goals.Shrink
open Solidity.Roadmap (Cert Pass Lang)
open Solidity.Examples.WordLevel.Extension.IntrinsicRun (toggle toggle_frag five pn pon ptn)

/-! ## What the pilot lacks: a packed write -/

/-- Every write Pass A emits is a 32-byte store at byte offset `0`. -/
theorem write_full_slot {V : LayoutView} (hg : V.Geometric) (P : Params) {C : Contract}
    (hf : Frag C) {p : PrimTy} (q : TPath C p) (e : TExpr C p) :
    (TStmt.write q e).compile V.geometry P =
        .seq (.set tmp (e.compile V.geometry P)) (.store 32 (q.loc V.geometry P) (.var tmp)) ∧
      (q.loc V.geometry P).offset = 0 :=
  ⟨rfl, by rw [TPath.loc_eq hg P hf.2 q]⟩

/-- Pass B's domain has no narrower store either. -/
theorem store_full_slot {w : Nat} {l : Goals.Shrink.Loc} {e : WExpr}
    (h : (WStmt.store w l e).Words) : w = 32 ∧ l.offset = 0 := ⟨h.1, h.2.2.1⟩

/-! ## The instance -/

def seven : PrimTy.uint.Denote := (⟨7, by decide⟩ : {n : Int // PrimTy.uint.inRange n = true})

/-- `n`, `t.on` and `t.n`. -/
def store (n : PrimTy.uint.Denote) (on : Bool) (tn : PrimTy.uint.Denote) : Storage toggle :=
  .cons (.prim n) (.cons (.struct (s := "Toggle")
    (.cons (.prim (p := .bool) on) (.cons (.prim tn) .nil))) .nil)

/-- `n = 5`, `t = { on = false, n = 7 }` -/
def start : Storage toggle := store five false seven

/-- `t.on = true; n = t.n;` -/
def prog : TStmt toggle := .seq (.write pon (.lit (true : Bool))) (.write pn (.read ptn))

/-- The trees after the run: `n = 7`, `t = { on = true, n = 7 }`. -/
def final : Obs := [some (.leaf 7), some (.node [.leaf 1, .leaf 7])]

theorem typed_final : SFields.trees (prog.run start) = final := rfl

abbrev V : LayoutView := Yul.Layout.view
def P : Params := ⟨fun _ => 0, false, .viaIR⟩

theorem premises : V.Geometric ∧ Frag toggle := ⟨Yul.Layout.view_geometric, toggle_frag⟩

/-- The goal's conclusion at one view, parameter record and contract. -/
def Conclusion (V : LayoutView) (P : Params) (C : Contract) : Prop :=
  Nonempty (Cert (passA V.geometry P C)) ∧ Nonempty (Cert (passB V.geometry P C)) ∧
    ∃ closed : ∀ p h, (passB V.geometry P C).Dom ((passA V.geometry P C).run p h),
      Nonempty (Cert ((passA V.geometry P C).comp (passB V.geometry P C) closed))

/-- `Conclusion` is the goal's own, word for word. -/
theorem goal_iff : Goals.wordLevelPipeline ↔
    ∀ V : LayoutView, V.Geometric → ∀ P C, Frag C → Conclusion V P C := Iff.rfl

theorem conclusion : Conclusion V P toggle := pipeline_correct V premises.1 P toggle premises.2

/-- The EVM code of `prog`: slot `1` is `t.on`, slot `2` is `t.n`, slot `0` is `n`. -/
def code : List Evm.Instr := (prog.compile V.geometry P).toEvm

example : code = [.push (.val ⟨1, by decide⟩), .mstore 0,
    .mload 0, .push (.slot (.root 1)), .sstore,
    .push (.slot (.root 2)), .sload, .mstore 0,
    .mload 0, .push (.slot (.root 0)), .sstore] := rfl

theorem start_rel : Rel V.geometry P toggle start (physOf (encode start)) :=
  encode_rel premises.1 P toggle_frag start

theorem word_allowed : (wordLang V.geometry P toggle).Allowed (physOf (encode start)) :=
  ⟨⟨start, start_rel⟩, physOf_clean _⟩

theorem evm_allowed : (evmLang V.geometry P toggle).Allowed (encode start) :=
  ⟨word_allowed, rfl, fun _ => rfl⟩

theorem decode_start : decode V.geometry P toggle (physOf (encode start)) = start :=
  decode_eq _ _ toggle_frag start_rel

/-- What the EVM layer observes after code `c` from the encoded storage. -/
def evmFinal (c : List Evm.Instr) : Option Obs :=
  ((evmLang V.geometry P toggle).sem c (encode start) (0 : Nat)).final

/-- Any certificate whose pass reads environments through `decode` and
`physOf` makes its code for `p` end in the trees of `p`'s typed run. -/
theorem cert_final {π : Pass (typedLang toggle) (evmLang V.geometry P toggle)}
    (henv : π.envAbs = fun e => decode V.geometry P toggle (physOf e)) (c : Cert π)
    (p : TStmt toggle) (h : π.Dom p) :
    evmFinal (π.run p h) = some (SFields.trees (p.run start)) := by
  have hle := (c.need_ok p h (encode start) (0 : Nat) evm_allowed trivial trivial trivial).2.2.2
  rcases hle.2 with hn | he
  · cases hn
  · have := congrArg Roadmap.Prefix.final he
    simp only [henv, decode_start] at this
    exact this

/-- **What the goal says here**: by the goal, without the simulation lemmas,
the compiled code runs to the word `7` in `n`. -/
theorem goal_final (goal : Goals.wordLevelPipeline) : evmFinal code = some final := by
  obtain ⟨_, _, _, ⟨c⟩⟩ := goal V premises.1 P toggle premises.2
  have h := cert_final rfl c prog toggle_frag
  exact h

/-- The word observed for the first variable. -/
def firstWord : Option Obs → Option Nat
  | some (some (.leaf n) :: _) => some n
  | _ => none

/-- A completed run shows root slot `0` as its first word. -/
theorem firstWord_run {c : List Evm.Instr} {e : Evm.Machine}
    (h : Evm.run c (encode start) = .ok e 0) :
    firstWord (evmFinal c) = some (e.store.cells (.root 0)).val := by
  have hr := read32 premises.1 P (toWord 0) (physOf e)
  show firstWord (match Evm.run c (encode start) with
    | .ok e' 0 => some (physTrees V.geometry P toggle.vars 0 (physOf e'))
    | _ => none) = _
  rw [h]
  simp only [toggle, physTrees, Ty.layout?, Option.bind_some, hr, firstWord]
  rfl

attribute [local irreducible] evmFinal

/-! ## Wrong variants -/

/-- Another final word: `n` still `5`. -/
theorem wrong_word :
    evmFinal code ≠ some [some (.leaf 5), some (.node [.leaf 1, .leaf 7])] := by
  rw [goal_final pipeline_correct]; simp [final]

/-- The other outcome: no completed run. -/
theorem wrong_outcome : evmFinal code ≠ none := by
  rw [goal_final pipeline_correct]; exact Option.some_ne_none _

/-- The composed pass with `extra` appended to its code. -/
noncomputable def altered (extra : List Evm.Instr) :
    Pass (typedLang toggle) (evmLang V.geometry P toggle) where
  Dom _ := Frag toggle
  run p _ := (p.compile V.geometry P).toEvm ++ extra
  envAbs e := decode V.geometry P toggle (physOf e)

/-- With nothing appended it is the goal's pass, so it has a certificate. -/
theorem altered_nil : Nonempty (Cert (altered [])) := by
  obtain ⟨_, _, _, h⟩ := conclusion
  have e : altered [] = (passA V.geometry P toggle).comp (passB V.geometry P toggle)
      (fun p _ => TStmt.compile_words premises.1 P toggle_frag p) := by
    simp only [altered, List.append_nil]; rfl
  rw [e]; exact h

/-- `n = 5;` -/
def setFive : List Evm.Instr := [.push (.val ⟨5, by decide⟩), .push (.slot (.root 0)), .sstore]

/-- The program's code, then `setFive`, ends with `5` in slot `0`. -/
theorem setFive_run : ∃ e, Evm.run (code ++ setFive) (encode start) = .ok e 0 ∧
    (e.store.cells (.root 0)).val = 5 := by
  obtain ⟨m, hm, hs, _⟩ := TStmt.compile_evm premises.1 P toggle_frag
    prog start (encode start) start_rel (fun _ => rfl)
  have h : Evm.run (code ++ setFive) (encode start) = Evm.exec setFive 0 m := by
    rw [Evm.run, Evm.exec_append, show Evm.exec code 0 (encode start) = _ from hm]; rfl
  cases m; cases hs
  exact ⟨_, h.trans rfl, rfl⟩

/-- Code that then sets `n` to `5` again has no certificate. -/
theorem no_cert_wrong_word : ¬ Nonempty (Cert (altered setFive)) := by
  rintro ⟨c⟩
  have h := cert_final rfl c prog toggle_frag
  obtain ⟨e, he, hw⟩ := setFive_run
  have h5 : firstWord (evmFinal (code ++ setFive)) = some 5 := by rw [firstWord_run he, hw]
  exact absurd ((congrArg firstWord h).symm.trans h5) (by decide)

/-- Code that then underflows the stack has no certificate. -/
theorem no_cert_fault : ¬ Nonempty (Cert (altered [.pop])) := by
  rintro ⟨c⟩
  have h := cert_final rfl c prog toggle_frag
  have h0 : (evmFinal ((prog.compile V.geometry P).toEvm ++ [.pop])).isNone = true := by
    decide +kernel
  exact absurd ((congrArg Option.isNone h).symm.trans h0) (by decide)

/-! ## Each hypothesis is needed -/

/-- The view whose scalar writes are lost. -/
def lossy : LayoutView :=
  { V with geometry := { V.geometry with writeScalar := fun _ _ _ _ m => some m } }

theorem lossy_phys : ∀ (s : WStmt) (a b : WState),
    s.run lossy.geometry P a = some b → b.phys = a.phys
  | .skip, _, _, h => by cases h; rfl
  | .seq s t, a, b, h => by
    simp only [WStmt.run, Option.bind_eq_some_iff] at h
    obtain ⟨c, hs, ht⟩ := h
    rw [lossy_phys t c b ht, lossy_phys s a c hs]
  | .set x e, a, b, h => by
    simp only [WStmt.run, Option.map_eq_some_iff] at h
    obtain ⟨v, _, rfl⟩ := h; rfl
  | .store w l e, a, b, h => by
    simp only [WStmt.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, _, m, hm, hb⟩ := h
    simp only [Geometry.write] at hm
    split at hm
    · cases hm; cases hb; rfl
    · cases hm

/-- With lost writes Pass A has no certificate, at the same contract. -/
theorem lossy_fails : ¬ Conclusion lossy P toggle := by
  rintro ⟨⟨c⟩, _⟩
  obtain ⟨m, hm, hd⟩ := c.envOnto start trivial
  have hle := (c.need_ok prog toggle_frag m (0 : Nat) hm trivial trivial trivial).2.2.2
  rw [hd] at hle
  have hr : Rel lossy.geometry P toggle start m := by
    obtain ⟨σ, hσ⟩ := hm.1
    have e : σ = start := (decode_eq _ _ toggle_frag hσ).symm.trans hd
    exact e ▸ hσ
  have hf : (((prog.compile lossy.geometry P).run lossy.geometry P ⟨fun _ => 0, m⟩).map
      fun s => physTrees lossy.geometry P toggle.vars 0 s.phys) = some final := by
    rcases hle.2 with hn | he
    · cases hn
    · exact congrArg Roadmap.Prefix.final he
  obtain ⟨b, hb, ht⟩ := Option.map_eq_some_iff.mp hf
  rw [lossy_phys _ _ _ hb, physTrees_rel _ _ m start 0 fun T i => by
    simpa only [Nat.zero_add, rootLoc] using hr T i] at ht
  have := congrArg List.head? ht
  simp [final, start, store, SFields.trees, SVal.tree?, PrimTy.word, five] at this

/-- `Geometric` fails and the conclusion fails; `Frag` holds. -/
theorem not_geometric_fails :
    ¬ lossy.Geometric ∧ Frag toggle ∧ ¬ Conclusion lossy P toggle :=
  ⟨fun hg => lossy_fails (pipeline_correct lossy hg P toggle toggle_frag), toggle_frag, lossy_fails⟩

/-- `uint[] xs;`, which has no pilot layout. -/
def arr : Contract := { vars := [("xs", .ref (.array (.prim .uint)))] }

def arrNil : Storage arr := .cons (.array .nil .nil (by decide)) .nil
def arrOne : Storage arr := .cons (.array (.cons (.prim five) .nil) .nil (by decide)) .nil

/-- Every storage of `arr` is related to every machine. -/
theorem arr_rel (σ : Storage arr) (m : Phys) : Rel V.geometry P arr σ m := by
  intro T i
  cases i with
  | here => cases σ with | cons v _ => cases v; rfl
  | there i => cases i

/-- So `decode` returns one storage, whatever the machine. -/
theorem arr_decode (m m' : Phys) : decode V.geometry P arr m = decode V.geometry P arr m' := by
  have e : (fun σ => Rel V.geometry P arr σ m) = fun σ => Rel V.geometry P arr σ m' :=
    funext fun σ => propext ⟨fun _ => arr_rel σ m', fun _ => arr_rel σ m⟩
  have key : ∀ p q : Storage arr → Prop, p = q → ∀ (hp : ∃ σ, p σ) (hq : ∃ σ, q σ),
      hp.choose = hq.choose := by rintro p _ rfl _ _; rfl
  simp only [decode, dif_pos (⟨arrNil, arr_rel arrNil _⟩ : ∃ σ, Rel V.geometry P arr σ m),
    dif_pos (⟨arrNil, arr_rel arrNil _⟩ : ∃ σ, Rel V.geometry P arr σ m')]
  exact key _ _ e _ _

/-- `Frag`'s first half (a layout for every variable) fails and so does the
conclusion; the view is `Geometric` and the second half holds. -/
theorem not_frag_type_fails : ¬ Frag arr ∧ V.Geometric ∧
    (arr.vars.map fun f => Ty.slots f.2).sum < 2 ^ 256 ∧ ¬ Conclusion V P arr := by
  refine ⟨fun h => absurd h.1 (by decide), premises.1, by decide, ?_⟩
  rintro ⟨⟨c⟩, _⟩
  obtain ⟨m, _, h⟩ := c.envOnto arrNil trivial
  obtain ⟨m', _, h'⟩ := c.envOnto arrOne trivial
  have : arrNil = arrOne := h.symm.trans ((arr_decode m m').trans h')
  injection this with _ _ _ hv _; injection hv with _ hn; cases hn

/-- `n` variables of type `uint`, named `""`, `"x"`, `"xx"`, … from the last. -/
def uints : Nat → List (Name × Ty)
  | 0 => []
  | n + 1 => (String.mk (List.replicate n 'x'), .prim .uint) :: uints n

theorem uints_mem : ∀ {n : Nat} {f : Name × Ty}, f ∈ uints n →
    f.2 = .prim .uint ∧ f.1.length < n
  | n + 1, f, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨rfl, by simp [String.length]⟩
    · exact ⟨(uints_mem h).1, Nat.lt_succ_of_lt (uints_mem h).2⟩

theorem lookup_none {k : Name} : ∀ {l : List (Name × Ty)}, (∀ f ∈ l, f.1 ≠ k) →
    (Semantics.lookupBy k l).isNone = true
  | [], _ => rfl
  | f :: l, h => by
    rw [Semantics.lookupBy, if_neg (Ne.symm (h f List.mem_cons_self))]
    exact lookup_none fun g hg => h g (List.mem_cons_of_mem _ hg)

theorem uints_nodup : ∀ n, Semantics.nodupKeysB (uints n) = true
  | 0 => rfl
  | n + 1 => by
    simp only [uints, Semantics.nodupKeysB, uints_nodup n, Bool.and_true]
    exact lookup_none fun f hf he => by
      have := (uints_mem hf).2
      simp [he, String.length] at this

/-- `n` variables of type `uint`. -/
def many (n : Nat) : Contract where
  vars := uints n
  vars_ok := List.all_eq_true.mpr fun f hf => by rw [(uints_mem hf).1]; rfl
  vars_nodup := uints_nodup n

/-- The last of them. -/
def last : (n : Nat) → Pos (uints (n + 1)) (.prim .uint)
  | 0 => .here
  | n + 1 => .there (last n)

theorem last_slot : ∀ n, (last n).slot = n
  | 0 => rfl
  | n + 1 => by
    show Ty.slots (.prim .uint) + (last n).slot = n + 1
    rw [last_slot n]; exact Nat.add_comm 1 n

/-- Two variables whose slots agree modulo `2 ^ 256` cannot differ, so no
machine encodes a storage where they do. -/
theorem many_fails (V : LayoutView) (P : Params) (n : Nat) (h : toWord (n + 1) = toWord 0) :
    ¬ Conclusion V P (many (n + 2)) := by
  rintro ⟨⟨c⟩, _⟩
  let zero : Storage (many (n + 2)) := SFields.dflt _
  let i : Pos (many (n + 2)).vars (.prim .uint) := .there (last n)
  let j : Pos (many (n + 2)).vars (.prim .uint) := .here
  have reads : ∀ σ : Storage (many (n + 2)), SFields.at σ i = SFields.at σ j := by
    intro σ
    obtain ⟨m, ⟨hσ, _⟩, hd⟩ := c.envOnto σ trivial
    have hr : Rel V.geometry P (many (n + 2)) σ m := by
      rw [← hd]; show Rel _ _ _ (decode _ _ _ _) _
      simp only [decode, dif_pos hσ]; exact hσ.choose_spec
    have hl : rootLoc i = rootLoc j := by
      have hi : i.slot = n + 1 := last_slot (n + 1)
      simp only [rootLoc, hi, h]; rfl
    exact SVal.tree?_inj rfl _ _ ((hr _ i).symm.trans (hl ▸ hr _ j))
  have h5 := reads (SFields.put zero j (.prim five))
  have h7 := reads (SFields.put zero j (.prim seven))
  have hi : ∀ x, SFields.at (SFields.put zero j x) i = SFields.at zero i := fun _ => rfl
  rw [hi, SFields.at_put_self] at h5 h7
  have := h5.symm.trans h7
  injection this with _ h; exact absurd (congrArg (PrimTy.word .uint) h) (by decide)

/-- `Frag`'s second half (fewer than `2 ^ 256` slots) fails and so does the
conclusion; the view is `Geometric` and the first half holds. -/
theorem not_frag_slots_fails : ∃ C : Contract, ¬ Frag C ∧ V.Geometric ∧
    C.vars.all (fun f => (Ty.layout? f.2).isSome) = true ∧ ¬ Conclusion V P C := by
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = 2 ^ 256 := ⟨2 ^ 256 - 1, Nat.sub_add_cancel (Nat.pow_pos (by decide))⟩
  have hc : ¬ Conclusion V P (many (n + 2)) :=
    many_fails V P n (Fin.ext (by simp only [toWord, hn, Nat.mod_self, Nat.zero_mod]))
  exact ⟨many (n + 2), fun hf => hc (pipeline_correct V premises.1 P _ hf), premises.1,
    List.all_eq_true.mpr fun f hf => by rw [(uints_mem hf).1]; rfl, hc⟩

/-! ## What is not trivial here, and what is by design -/

/-- `Rel` relates the start machine to the start storage and to no other. -/
theorem rel_start (σ : Storage toggle) :
    Rel V.geometry P toggle σ (physOf (encode start)) ↔ σ = start :=
  ⟨fun h => rel_functional _ _ toggle_frag h start_rel, by rintro rfl; exact start_rel⟩

theorem start_ne_final : start ≠ prog.run start := fun h => by
  have := congrArg SFields.trees h
  rw [typed_final] at this
  simp [final, start, store, SFields.trees, SVal.tree?, PrimTy.word, five] at this

/-- `decode` is not constant. -/
theorem decode_moves : decode V.geometry P toggle (physOf (encode start)) ≠
    decode V.geometry P toggle (physOf (encode (prog.run start))) := by
  rw [decode_start, decode_eq _ _ toggle_frag (encode_rel premises.1 P toggle_frag _)]
  exact start_ne_final

/-- The word layer refuses a machine with transient storage. -/
theorem word_not_allowed : ¬ (wordLang V.geometry P toggle).Allowed
    { physOf (encode start) with transient := fun _ => 1 } := by
  rintro ⟨_, h, _⟩
  exact absurd (congrFun h 0) (by decide)

/-- The word layer refuses a clean machine whose slot `1` (`t.on`) is `2`. -/
theorem word_not_related : ¬ (wordLang V.geometry P toggle).Allowed
    ⟨fun _ => toWord 2, fun _ => 0, fun _ => 0⟩ := by
  rintro ⟨⟨σ, h⟩, _⟩
  have h1 := (rel_iff premises.1 P toggle_frag.2 σ _).mp h _ (.there .here)
  match σ, h1 with
  | .cons _ (.cons (.struct (.cons (.prim b) (.cons (.prim _) .nil))) .nil), h1 =>
    have h2 : (2 : Nat) = PrimTy.word .bool b :=
      Tree.leaf.inj (List.cons.inj (Tree.node.inj (Option.some.inj h1))).1
    revert h2; cases b <;> decide

/-- A completed run is not below an unfinished one, nor below another result. -/
theorem le_strict : ¬ (Roadmap.Prefix.mk ([] : List Roadmap.Event) (some final)).Le ⟨[], none⟩ ∧
    ¬ (Roadmap.Prefix.mk ([] : List Roadmap.Event) (some final)).Le
      ⟨[], some (SFields.trees start)⟩ := by
  constructor <;> rintro ⟨_, h | h⟩
  · cases h
  · cases congrArg Roadmap.Prefix.final h
  · cases h
  · exact absurd (congrArg (fun q => firstWord q.final) h) (by decide)

/-- The EVM layer refuses a machine with a word on its stack. -/
theorem evm_not_allowed : ¬ (evmLang V.geometry P toggle).Allowed
    { encode start with stack := [.val ⟨0, Evm.W_pos⟩] } := by
  rintro ⟨_, h, _⟩; cases h

/-- Pass B's domain holds the compiled program and refuses a one-byte store. -/
theorem words_prog : (prog.compile V.geometry P).Words ∧
    ¬ (WStmt.store 1 ⟨.storage, 1, 0⟩ (.lit 1)).Words :=
  ⟨TStmt.compile_words premises.1 P toggle_frag prog, fun h => absurd h.1 (by decide)⟩

/-- The semantics of all three layers tell `prog` from `skip` at this state. -/
theorem sem_moves :
    (typedLang toggle).sem prog start ≠ (typedLang toggle).sem .skip start ∧
    (wordLang V.geometry P toggle).sem (prog.compile V.geometry P) (physOf (encode start)) ≠
      (wordLang V.geometry P toggle).sem .skip (physOf (encode start)) ∧
    evmFinal code ≠ evmFinal [] := by
  have ht : (typedLang toggle).sem prog start ≠ (typedLang toggle).sem .skip start := fun h =>
    absurd (congrArg (fun s => firstWord (Roadmap.Prefix.final (s (0 : Nat)))) h) (by decide)
  have ha : ∀ p : TStmt toggle, (typedLang toggle).sem p start =
      (wordLang V.geometry P toggle).sem (p.compile V.geometry P) (physOf (encode start)) :=
    fun p => funext fun r => by
      have := semA_eq premises.1 P toggle_frag p _ word_allowed r r
      rwa [decode_start] at this
  have h5 : evmFinal [] = some (SFields.trees start) := by
    obtain ⟨_, _, _, ⟨c⟩⟩ := conclusion
    exact cert_final rfl c .skip toggle_frag
  refine ⟨ht, fun h => ht ((ha prog).trans (h.trans (ha .skip).symm)), fun h => ?_⟩
  rw [← h, goal_final pipeline_correct] at h5
  exact absurd (congrArg firstWord h5) (by decide)

/-- Trivial by design, for every view, parameters and contract: the pilot has
no resources, hashes or events, so `Admissible`, `Forward` and `Guard` always
hold, a run ignores its bound and emits nothing, every typed storage is
allowed, and Pass A's domain is `Frag C` whatever the program. -/
theorem trivial_by_design (G : Geometry) (P : Params) (C : Contract) :
    (∀ σ, (typedLang C).Allowed σ) ∧ (∀ p, (passA G P C).Dom p ↔ Frag C) ∧
    (∀ p σ r r', (typedLang C).Admissible r ∧ (typedLang C).Forward p σ r ∧
      (typedLang C).Guard p σ r ∧ ((typedLang C).sem p σ r).events = [] ∧
      (typedLang C).sem p σ r = (typedLang C).sem p σ r') ∧
    (∀ p m r r', (wordLang G P C).Admissible r ∧ (wordLang G P C).Forward p m r ∧
      (wordLang G P C).Guard p m r ∧ ((wordLang G P C).sem p m r).events = [] ∧
      (wordLang G P C).sem p m r = (wordLang G P C).sem p m r') ∧
    (∀ p e r r', (evmLang G P C).Admissible r ∧ (evmLang G P C).Forward p e r ∧
      (evmLang G P C).Guard p e r ∧ ((evmLang G P C).sem p e r).events = [] ∧
      (evmLang G P C).sem p e r = (evmLang G P C).sem p e r') :=
  ⟨fun _ => trivial, fun _ => Iff.rfl, fun _ _ _ _ => ⟨trivial, trivial, trivial, rfl, rfl⟩,
    fun _ _ _ _ => ⟨trivial, trivial, trivial, rfl, rfl⟩,
    fun _ _ _ _ => ⟨trivial, trivial, trivial, rfl, rfl⟩⟩

/-! ## Axioms -/

/-- info: 'Solidity.Examples.NonVacuity.WordLevelPipeline.conclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms conclusion

/-- info: 'Solidity.Examples.NonVacuity.WordLevelPipeline.goal_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms goal_final

/-- info: 'Solidity.Examples.NonVacuity.WordLevelPipeline.write_full_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms write_full_slot

/-- info: 'Solidity.Examples.NonVacuity.WordLevelPipeline.no_cert_wrong_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms no_cert_wrong_word

/-- info: 'Solidity.Examples.NonVacuity.WordLevelPipeline.no_cert_fault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms no_cert_fault

/-- info: 'Solidity.Examples.NonVacuity.WordLevelPipeline.not_geometric_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_geometric_fails

/-- info: 'Solidity.Examples.NonVacuity.WordLevelPipeline.not_frag_type_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_frag_type_fails

/-- info: 'Solidity.Examples.NonVacuity.WordLevelPipeline.not_frag_slots_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_frag_slots_fails

/-- info: 'Solidity.Examples.NonVacuity.WordLevelPipeline.sem_moves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sem_moves

end Solidity.Examples.NonVacuity.WordLevelPipeline
