import Solidity.Examples.Benchmark.Tokens.ERC721Burnable
import Solidity.Examples.SumInvariants.Voting
import Solidity.Examples.TotalSpecs.Support
import Solidity.Taclets.Loops.LoopRun

/-!
# Total specification of an authorised ERC721 burn

`burn(id)` of the port `Benchmark/Tokens/ERC721Burnable.lean`, unchanged.

* `burn_total`: where `burnRequires` holds the call returns with `burnEnsures` and
  `burnFrame`; elsewhere it reverts. No premise says that the owner's count is positive:
  `burnEnsures` has both cases of the unchecked decrement.
* `burn_again`, `burn_twice`: a second burn of the same token has no successful run.
* `owner_burns`: the owner of an existing token can always burn it.
* `burn_obligation_valid`: the port's `burn_obligation`.
* `not_ownerOnly`: `requires` with the owner as only caller has no total specification.

`TotalSpec.ofValid'` does not apply: `Prog.revOnly` excludes `delete` and storage writes. So the
body's run is computed once in the typed semantics (`body_run`), and the specification is read
off it. The port's "verdict UNKNOWN" is about its own automatic proof attempt; the port is unchanged.
-/

namespace Solidity.Examples.TotalSpecs.ERC721Burnable

open Solidity.Examples.Benchmark.Tokens.ERC721Burnable
open SumInvariants.Voting (diverges_root diverges_key cmp_ok)
open Taclets.LoopRun (run_cons_error)
open scoped Scoped
local instance : InContract := ⟨ERC721Burnable⟩

/-! ## The specification -/

def burnCall : Fml ERC721Burnable [] := dl!{ [ burn(tokenId); ] true }

/-- The body of `burn`. -/
abbrev burnBody := call_part% 2 burnCall

/-- `requires _owners[id] != address(0) && (msg.sender == _owners[id] ||
_operatorApprovals[_owners[id]][msg.sender] || _tokenApprovals[id] == msg.sender);` -/
abbrev burnRequires : Fml ERC721Burnable [.val .uint] := cdlIn![uint se1]{
  _owners[se1] != 0 ∧ (msg.sender == _owners[se1] ∨
    _operatorApprovals[_owners[se1]][msg.sender] = true ∨ _tokenApprovals[se1] == msg.sender) }

/-- The owner and the token approval are cleared; the former owner's count is one less, or
`type(uint).max` where it was 0. -/
abbrev burnEnsures : Fml ERC721Burnable [.oldNet, .old, .val .uint] := cdlIn![uint se1, old, oldNet]{
  (find(storage, _owners[se1]) = 0 ∧ find(storage, _tokenApprovals[se1]) = 0) ∧
  (find(old, _balances[find(old, _owners[se1])]) >= 1 →
    find(storage, _balances[find(old, _owners[se1])]) =
      find(old, _balances[find(old, _owners[se1])]) - 1) ∧
  (find(old, _balances[find(old, _owners[se1])]) = 0 →
    find(storage, _balances[find(old, _owners[se1])]) =
      115792089237316195423570985008687907853269984665640564039457584007913129639935) }

/-- `assignable _tokenApprovals[id], _balances[_owners[id]], _owners[id];` -/
abbrev burnFrame : Fml ERC721Burnable [.oldNet, .old, .val .uint] := cdlIn![uint se1, old, oldNet]{
  (∀ uint k; (k != se1 → find(storage, _owners[k]) = find(old, _owners[k]))) ∧
  (∀ uint k; (k != se1 → find(storage, _tokenApprovals[k]) = find(old, _tokenApprovals[k]))) ∧
  (∀ uint k; (¬ k = find(old, _owners[se1]) →
    find(storage, _balances[k]) = find(old, _balances[k]))) ∧
  (∀ uint k; ∀ uint j;
    find(storage, _operatorApprovals[k][j]) = find(old, _operatorApprovals[k][j])) }

/-! ## Reads and writes of single words

For every word type, and read as `find` in a formula denotes them, so that `holds_requires` and
`holds_post` unfold; `readWord` and `readFlag` of the sum invariants are per type. -/

section Words
variable {C : Contract} {s t : Storage C} {p q : PrimTy} {r : SRef C (.prim p)}

/-- The value at `r`, as `find` in a formula denotes it. -/
abbrev rd (s : Storage C) (r : SRef C (.prim p)) : p.Denote := s.obs.word (.ref r)

theorem find_rd (s : Storage C) (r : SRef C (.prim p)) (h : r.path.total = true) :
    s.find r = some (.prim (rd s r)) := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (Storage.find_ne_none_total s r h)
  rw [rd, Decide.obs_word_ref_find, hv]; cases v; rfl

theorem rd_save {v : p.Denote} (h : s.save r (.prim v) = some t) : rd t r = v := by
  rw [rd, Decide.obs_word_ref_find, Storage.find_save_same h]; rfl

theorem rd_frame {T : Ty} {r : SRef C T} {v : SVal T} {r' : SRef C (.prim q)} (h : s.save r v = some t)
    (hd : Theory.diverges r.labels r'.labels = true) : rd t r' = rd s r' := by
  rw [rd, rd, Decide.obs_word_ref_find, Decide.obs_word_ref_find, Storage.find_save_frame hd h]

theorem rd_other {T : Ty} {r : SRef C T} {v : SVal T} {r' : SRef C (.prim q)}
    (h : s.save r v = some t) (ne : r.root ≠ r'.root := by simp) : rd t r' = rd s r' :=
  rd_frame h (diverges_root ne)

/-- `delete` of a word returns, and saves the default. -/
theorem delete_word (s : Storage C) (r : SRef C (.prim p)) (h : r.path.total = true) :
    ∃ t, s.delete r = some t ∧ s.save r (.prim (PrimTy.dflt p)) = some t := by
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 (Storage.delete_ne_none_total s r h)
  obtain ⟨x, -, hx⟩ := Storage.delete_save ht
  exact ⟨t, ht, SVal.defaultOf_prim' x ▸ hx⟩

end Words

/-! ## Runs, statement by statement -/

section Runs
variable {C : Contract} {Γ Γ₁ Γ₂ : Ctx} {σ : State C Γ} {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂}

theorem run_require {c : Val C Γ .bool} {b : Bool} {P : Prog C Γ Γ₂} (h : c.evalT σ = .ok b) :
    Prog.run σ (.cons (.require c) P) = if b then Prog.run σ P else .error .revert := by
  have e : Stmt.run σ (.require c) = if b then .ok ⟨σ, List.prefix_refl _⟩ else .error .revert := by
    show (c.evalT σ >>= _) = _
    rw [h]; rfl
  cases b with
  | true => rw [Prog.run_cons_ok (o := ⟨σ, List.prefix_refl _⟩) e]; cases Prog.run σ P <;> rfl
  | false => exact run_cons_error e

theorem eval_or {a b : Val C Γ .bool} {x y : Bool} {ha hq} (hx : a.evalT σ = .ok x)
    (hy : b.evalT σ = .ok y) :
    (Val.binop (p := .bool) .or ha hq a b : Val C Γ .bool).evalT σ = .ok (x || y : Bool) := by
  rw [Val.evalT, hx]; cases x <;> first | rfl | exact (congrArg (· >>= _) hy).trans rfl

theorem eval_eq {a b : Val C Γ .uint} {x y : PrimTy.uint.Denote} {ha hq} (hx : a.evalT σ = .ok x)
    (hy : b.evalT σ = .ok y) :
    (Val.binop .eqB ha hq a b : Val C Γ .bool).evalT σ = .ok (decide (x.val = y.val) : Bool) :=
  cmp_ok _ hx hy rfl rfl

end Runs

/-! ## The storage of the contract -/

attribute [local semireducible] Path.append Path.index

abbrev W := PrimTy.uint.Denote
abbrev ownerAt (k : W) : SRef ERC721Burnable (.prim .uint) :=
  ⟨"_owners", rfl, .key (K := .uint) k .nil⟩
abbrev countAt (k : W) : SRef ERC721Burnable (.prim .uint) :=
  ⟨"_balances", rfl, .key (K := .uint) k .nil⟩
abbrev approvedAt (k : W) : SRef ERC721Burnable (.prim .uint) :=
  ⟨"_tokenApprovals", rfl, .key (K := .uint) k .nil⟩
/-- `_operatorApprovals[k]`. -/
abbrev operatorsOf (k : W) : SRef ERC721Burnable (.ref (.mapping .uint (.prim .bool))) :=
  ⟨"_operatorApprovals", rfl, .key (K := .uint) k .nil⟩
abbrev operatorAt (k j : W) : SRef ERC721Burnable (.prim .bool) :=
  ⟨"_operatorApprovals", rfl, .key (K := .uint) k (.key (K := .uint) j .nil)⟩

/-- What `burnRequires` says of a storage and a sender. -/
def Auth (s : Storage ERC721Burnable) (id who : W) : Prop :=
  rd s (ownerAt id) ≠ PrimTy.dflt .uint ∧ (who = rd s (ownerAt id) ∨
    rd s (operatorAt (rd s (ownerAt id)) who) = true ∨ rd s (approvedAt id) = who)

theorem holds_requires (σ : State ERC721Burnable [.val .uint]) :
    holds σ burnRequires ↔ Auth σ.storage σ.env.1 σ.tx.msgSender := by
  show (¬ some (rd σ.storage (ownerAt σ.env.1)) = some (PrimTy.dflt .uint) ∧
    ¬ (¬ some σ.tx.msgSender = some (rd σ.storage (ownerAt σ.env.1)) ∧
      ¬ ¬ (¬ some (rd σ.storage (operatorAt (rd σ.storage (ownerAt σ.env.1)) σ.tx.msgSender)) =
          some true ∧ ¬ some (rd σ.storage (approvedAt σ.env.1)) = some σ.tx.msgSender))) ↔ _
  simp only [Option.some.injEq, Auth]
  grind

/-- What the three writes of `burn` leave of `s`, `o` the former owner. -/
structure Burnt (s t : Storage ERC721Burnable) (id o : W) : Prop where
  owner : rd t (ownerAt id) = PrimTy.dflt .uint
  approved : rd t (approvedAt id) = PrimTy.dflt .uint
  count : (rd t (countAt o)).val = ((rd s (countAt o)).val - 1) % Semantics.uintBound
  owners : ∀ k, k ≠ id → rd t (ownerAt k) = rd s (ownerAt k)
  approvals : ∀ k, k ≠ id → rd t (approvedAt k) = rd s (approvedAt k)
  counts : ∀ k, k ≠ o → rd t (countAt k) = rd s (countAt k)
  operators : ∀ k j, rd t (operatorAt k j) = rd s (operatorAt k j)

/-! ## The run of the body -/

/-- `owner != address(0)`. -/
def exists? : Val ERC721Burnable [.val .uint, .val .uint] .bool :=
  .binop .neB rfl rfl (.simple (.local .here)) (.simple (.lit 0 rfl))

/-- `msg.sender == owner || _operatorApprovals[owner][msg.sender] ||
_tokenApprovals[id] == msg.sender`. -/
def allowed? : Val ERC721Burnable [.val .uint, .val .uint] .bool :=
  .binop (p := .bool) .or rfl rfl
    (.binop (p := .uint) .eqB rfl rfl (.simple (.env .msgSender rfl)) (.simple (.local .here)))
    (.binop (p := .bool) .or rfl rfl
      (.read (.index .map (.loc (.index .map (.loc (.root "_operatorApprovals" rfl))
        (.simple (.local .here)))) (.simple (.env .msgSender rfl))))
      (.binop (p := .uint) .eqB rfl rfl (.read (.index .map (.loc (.root "_tokenApprovals" rfl))
        (.simple (.local (.there .here))))) (.simple (.env .msgSender rfl))))

/-- `delete _tokenApprovals[id]; unchecked { _balances[owner] -= 1; } delete _owners[id];` -/
def writes : Prog ERC721Burnable [.val .uint, .val .uint] [.val .uint, .val .uint] :=
  .cons (.delete (.index .map (.loc (.root "_tokenApprovals" rfl))
    (.simple (.local (.there .here)))))
  (.cons (.assign (.index .map (.loc (.root "_balances" rfl)) (.simple (.local .here)))
    (.val (.binop .subW rfl rfl
      (.read (.index .map (.loc (.root "_balances" rfl)) (.simple (.local .here))))
      (.simple (.lit 1 rfl)))))
  (.cons (.delete (.index .map (.loc (.root "_owners" rfl))
    (.simple (.local (.there .here))))) .nil))

theorem allowed_eval (σ : State ERC721Burnable [.val .uint, .val .uint]) :
    allowed?.evalT σ = .ok (decide (σ.tx.msgSender.val = σ.env.1.val) ||
      ((rd σ.storage (operatorAt σ.env.1 σ.tx.msgSender) : Bool) ||
        decide ((rd σ.storage (approvedAt σ.env.2.1)).val = σ.tx.msgSender.val)) : Bool) := by
  refine eval_or (eval_eq rfl rfl) (eval_or ?_ (eval_eq (x := rd σ.storage (approvedAt σ.env.2.1)) ?_ rfl))
  · show (TRes.ofOpt ((σ.storage.find (operatorsOf σ.env.1)).bind _) >>= _) >>= _ = _
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1
      (Storage.find_ne_none_total σ.storage (operatorsOf σ.env.1) rfl)
    rw [hm]
    show (TRes.ofOpt (σ.storage.find (operatorAt σ.env.1 σ.tx.msgSender)) >>= _) = _
    rw [find_rd _ _ rfl]; rfl
  · show (TRes.ofOpt (σ.storage.find (approvedAt σ.env.2.1)) >>= _) = _
    rw [find_rd _ _ rfl]; rfl

theorem writes_run (σ : State ERC721Burnable [.val .uint, .val .uint]) :
    ∃ t, Burnt σ.storage t σ.env.2.1 σ.env.1 ∧
      ∃ h, Prog.run σ writes = .ok ⟨σ.withStorage t, h⟩ := by
  obtain ⟨s₁, d₁, w₁⟩ := delete_word σ.storage (approvedAt σ.env.2.1) rfl
  have hc : rd s₁ (countAt σ.env.1) = rd σ.storage (countAt σ.env.1) := rd_other w₁
  have hr : PrimTy.uint.inRange (((rd s₁ (countAt σ.env.1)).val - 1) % Semantics.uintBound) = true :=
    decide_eq_true ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  obtain ⟨s₂, w₂⟩ := Option.ne_none_iff_exists'.1 (Storage.save_ne_none_total s₁ (countAt σ.env.1) rfl
    (.prim (⟨((rd s₁ (countAt σ.env.1)).val - 1) % Semantics.uintBound, hr⟩ : W)))
  obtain ⟨s₃, d₃, w₃⟩ := delete_word s₂ (ownerAt σ.env.2.1) rfl
  refine ⟨s₃, ⟨rd_save w₃, ?_, ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k j => ?_⟩,
    List.prefix_refl _, ?_⟩
  · rw [rd_other w₃, rd_other w₂, rd_save w₁]
  · rw [rd_other w₃, rd_save w₂, ← hc]
  · rw [rd_frame w₃ (diverges_key (Ne.symm hk)), rd_other w₂, rd_other w₁]
  · rw [rd_other w₃, rd_other w₂, rd_frame w₁ (diverges_key (Ne.symm hk))]
  · rw [rd_other w₃, rd_frame w₂ (diverges_key (Ne.symm hk)), rd_other w₁]
  · rw [rd_other w₃, rd_other w₂, rd_other w₁]
  · refine (Prog.run_cons_ok (σ := σ) (o := ⟨σ.withStorage s₁, List.prefix_refl _⟩) ?_).trans ?_
    · show (TRes.ofOpt (σ.storage.delete (approvedAt σ.env.2.1)) >>= _) = _
      rw [d₁]; rfl
    refine (congrArg _ (Prog.run_cons_ok (σ := σ.withStorage s₁)
      (o := ⟨σ.withStorage s₂, List.prefix_refl _⟩) ?_)).trans ?_
    · show ((((TRes.ofOpt (s₁.find (countAt σ.env.1)) >>= _) >>= _) >>= _) >>= _) = _
      rw [find_rd _ _ rfl]
      show ((TRes.ofOpt (PrimTy.uint.ofInt?
        (((rd s₁ (countAt σ.env.1)).val - 1) % Semantics.uintBound)) >>= _) >>= _) = _
      rw [Decide.ofInt?_uint hr]
      show (TRes.ofOpt (s₁.save (countAt σ.env.1) (.prim _)) >>= _) = _
      rw [w₂]; rfl
    refine (congrArg _ (congrArg _ (Prog.run_cons_ok (σ := σ.withStorage s₂)
      (o := ⟨σ.withStorage s₃, List.prefix_refl _⟩) ?_))).trans rfl
    show (TRes.ofOpt (s₂.delete (ownerAt σ.env.2.1)) >>= _) = _
    rw [d₃]; rfl

/-- **The run of `burn`'s body**: it returns having done the three writes where the caller
is authorised, and reverts elsewhere. -/
theorem body_run (σ : State ERC721Burnable [.val .uint]) :
    (Auth σ.storage σ.env.1 σ.tx.msgSender →
      ∃ t, Burnt σ.storage t σ.env.1 (rd σ.storage (ownerAt σ.env.1)) ∧
      ∃ h, Prog.run σ burnBody =
        .ok ⟨(σ.push (t := .val .uint) (rd σ.storage (ownerAt σ.env.1))).withStorage t, h⟩) ∧
    (¬ Auth σ.storage σ.env.1 σ.tx.msgSender → Prog.run σ burnBody = .error .revert) := by
  let τ := σ.push (t := .val .uint) (rd σ.storage (ownerAt σ.env.1))
  have e : Prog.run σ burnBody =
      (Prog.run τ (.cons (.require exists?) (.cons (.require allowed?) writes))).map
        fun o' => ⟨o'.st, (List.prefix_refl _).trans o'.ext⟩ := by
    refine Prog.run_cons_ok (σ := σ) (o := ⟨τ, List.prefix_refl _⟩) ?_
    show ((TRes.ofOpt (σ.storage.find (ownerAt σ.env.1)) >>= _) >>= _) = _
    rw [find_rd _ _ rfl]; rfl
  rw [e, run_require (b := !decide (τ.env.1.val = 0)) rfl, run_require (allowed_eval τ)]
  obtain ⟨t, hb, h, ht⟩ := writes_run τ
  rw [ht]
  have a : Auth σ.storage σ.env.1 σ.tx.msgSender ↔ (!decide (τ.env.1.val = 0)) = true ∧
      (decide (τ.tx.msgSender.val = τ.env.1.val) ||
        ((rd τ.storage (operatorAt τ.env.1 τ.tx.msgSender) : Bool) ||
          decide ((rd τ.storage (approvedAt τ.env.2.1)).val = τ.tx.msgSender.val))) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    unfold Auth
    rw [Ne, Subtype.ext_iff (a1 := rd σ.storage (ownerAt σ.env.1)),
      Subtype.ext_iff (a1 := σ.tx.msgSender), Subtype.ext_iff (a2 := σ.tx.msgSender)]
    rfl
  rw [a]
  refine ⟨fun ⟨h₁, h₂⟩ => ⟨t, hb, h, ?_⟩, fun hn => ?_⟩
  · rw [if_pos h₁, if_pos h₂]; rfl
  · split
    · rw [if_neg fun h₂ => hn ⟨by assumption, h₂⟩]; rfl
    · rfl

/-! ## The total specification -/

theorem holds_post (σ : State ERC721Burnable [.val .uint]) {t : Storage ERC721Burnable}
    (h : Burnt σ.storage t σ.env.1 (rd σ.storage (ownerAt σ.env.1))) :
    holds ((σ.withStorage t).withOlds [] σ.net σ.storage) (.and burnEnsures burnFrame) := by
  refine ⟨⟨⟨congrArg some h.owner, congrArg some h.approved⟩, fun hp => ?_, fun hp => ?_⟩,
    fun k hk => congrArg some (h.owners k fun e => hk (congrArg some e)),
    fun k hk => congrArg some (h.approvals k fun e => hk (congrArg some e)),
    fun k hk => congrArg some (h.counts k fun e => hk (congrArg some e)),
    fun k j => congrArg some (h.operators k j)⟩
  · have hx := of_decide_eq_true (rd σ.storage (countAt (rd σ.storage (ownerAt σ.env.1)))).2
    have h1 : 1 ≤ (rd σ.storage (countAt (rd σ.storage (ownerAt σ.env.1)))).val :=
      of_decide_eq_true (Option.some.inj hp)
    have hr : PrimTy.uint.inRange
        ((rd σ.storage (countAt (rd σ.storage (ownerAt σ.env.1)))).val - 1) = true :=
      decide_eq_true (by omega)
    refine Eq.trans (congrArg some (Subtype.ext (h.count.trans ?_))) (Decide.ofInt?_uint hr).symm
    exact Int.emod_eq_of_lt (by omega) (by unfold Semantics.uintBound; omega)
  · refine congrArg some (Subtype.ext (h.count.trans ?_))
    rw [show (rd σ.storage (countAt (rd σ.storage (ownerAt σ.env.1)))).val = 0 from
      congrArg Subtype.val (Option.some.inj hp)]
    decide

/-- **`burn(id)`**: `burnRequires` is exactly when it returns, then with `burnEnsures` and
`burnFrame`. -/
theorem burn_total :
    TotalSpec (call_part% 1 burnCall) burnBody burnRequires burnEnsures burnFrame := by
  refine ⟨fun σ hq => ?_, fun σ hq => ⟨_, (body_run σ).2 (mt (holds_requires σ).2 hq), .inl rfl⟩⟩
  obtain ⟨t, hb, h, hr⟩ := (body_run σ).1 ((holds_requires σ).1 hq)
  show Modality.diamond.afterRunTR _ ((Prog.run σ burnBody).map _)
  rw [hr]
  exact ⟨holds_post σ hb, nofun⟩

/-- `_owners[id] != 0 && msg.sender == _owners[id] → ⟨ burn(id); ⟩ _owners[id] == 0 &&
_tokenApprovals[id] == 0`: the owner can always burn an existing token. -/
theorem owner_burns : ⊨ᶠ dl!{ (¬ _owners[id] = 0 ∧ msg.sender = _owners[id]) →
    ⟨ burn(id); ⟩ (_owners[id] == 0 ∧ _tokenApprovals[id] == 0) } := by
  total_contract .nonpayable burn_total
  all_goals (sol_symex; sol_close)

/-! ## A second burn -/

/-- **A burnt token is not burnt again**: after a run that returned, the body reverts from
every state with that storage and the same `id`, whoever calls. -/
theorem burn_again {σ : State ERC721Burnable [.val .uint]} {o} (h : Prog.run σ burnBody = .ok o)
    {τ : State ERC721Burnable [.val .uint]} (hs : τ.storage = o.st.storage)
    (hi : τ.env.1 = σ.env.1) : Prog.run τ burnBody = .error .revert := by
  by_cases ha : Auth σ.storage σ.env.1 σ.tx.msgSender
  · obtain ⟨t, hb, _, hr⟩ := (body_run σ).1 ha
    cases h.symm.trans hr
    exact (body_run τ).2 fun hτ => hτ.1 (by rw [hs, hi]; exact hb.owner)
  · cases h.symm.trans ((body_run σ).2 ha)

/-- `burn(id);` with `id` in scope. -/
abbrev burnStmt : Stmt ERC721Burnable [.val .uint] [.val .uint] :=
  .call "burn" (call_part% 0 burnCall) (call_part% 1 burnCall) burnBody

/-- `[ burn(id); burn(id); ] false`: no run of the two calls returns. -/
theorem burn_twice : ⊨ᶠ dl!{ [ burn(id); burn(id); ] false } := by
  intro σ v
  show holds (σ.push (t := .val .uint) v) (.modal .box (.cons burnStmt (.cons burnStmt .nil)) .nil .ff)
  rw [holds_modal_iff]
  generalize σ.push (t := .val .uint) v = τ
  have rev {τ : State ERC721Burnable [.val .uint]} (h : Prog.run τ burnBody = .error .revert) :
      Stmt.run τ burnStmt = .error .revert := by
    show (Prog.run τ burnBody >>= _) = _
    rw [h]; rfl
  unfold Prog.runSt
  by_cases ha : Auth τ.storage τ.env.1 τ.tx.msgSender
  · obtain ⟨t, _, _, hr⟩ := (body_run τ).1 ha
    have h₁ : Stmt.run τ burnStmt = .ok ⟨τ.withStorage t, List.prefix_refl _⟩ := by
      show (Prog.run τ burnBody >>= _) = _
      rw [hr]; rfl
    rw [Prog.run_cons_ok (σ := τ) h₁, run_cons_error (σ := τ.withStorage t) (rev (burn_again hr rfl rfl))]
    exact ⟨trivial, nofun⟩
  · rw [run_cons_error (rev ((body_run τ).2 ha))]
    exact ⟨trivial, nofun⟩

/-! ## The port's obligation -/

/-- `burnRequires`, read at the entry state from the exit. -/
abbrev burnAllowed : Fml ERC721Burnable [.oldNet, .old, .val .uint] := cdlIn![uint se1, old, oldNet]{
  ¬ find(old, _owners[se1]) = 0 ∧ (msg.sender = find(old, _owners[se1]) ∨
    find(old, _operatorApprovals[find(old, _owners[se1])][msg.sender]) = true ∨
      find(old, _tokenApprovals[se1]) = msg.sender) }

/-- `burn_total` with its `requires` also ensured, so that the box, which owes no
`requires`, says that a call that returned was authorised. At the call `() = burn(id);`
that `spec!{ burn }` writes. -/
theorem burn_total_allowed : TotalSpec (CallRet.rets (Γ := [.old, .val .uint]) .nil) burnBody
    burnRequires (.and burnAllowed burnEnsures) burnFrame := by
  refine ⟨fun σ hq => ?_, burn_total.revert⟩
  obtain ⟨t, hb, _, hr⟩ := (body_run σ).1 ((holds_requires σ).1 hq)
  show Modality.diamond.afterRunTR _ ((Prog.run σ burnBody).map _)
  rw [hr]
  exact ⟨⟨⟨hq, (holds_post σ hb).1⟩, (holds_post σ hb).2⟩, nofun⟩

/-- **The port's full obligation holds**, from the total specification. `sol_close` runs out
of heartbeats on `post`; its own first steps leave clauses that are the premises. -/
theorem burn_obligation_valid : ⊨ᶠ burn_obligation := by
  unfold burn_obligation
  total_contract .nonpayable burn_total_allowed
  case pre => sol_symex; sol_close
  case post =>
    sol_symex
    sol_close_unwrap
    intro σ
    sol_close_eval
    intro n h₀ h₁ _ _ _ _ _ _
    sol_close_landed
    intros
    repeat' apply And.intro
    all_goals first
      | assumption
      | -- the authorisation: its premise with `sender = owner` flipped and `||` reassociated
        (rename_i allowed _ _ _ _ _ _ _ _ _
         exact fun h => allowed (fun e => h fun e' => absurd e.symm e') fun b => h fun _ => b)

/-! ## Control: an operator is not the owner -/

/-- `requires _owners[id] != address(0) && msg.sender == _owners[id];` -/
abbrev ownerOnly : Fml ERC721Burnable [.val .uint] :=
  cdlIn![uint se1]{ _owners[se1] != 0 ∧ msg.sender == _owners[se1] }

/-- With the owner as the only caller in `requires`, no `ensures` and `frame` make a total
specification: account 2, an operator of account 1, burns token 1 of account 1. -/
theorem not_ownerOnly (ens frame) :
    ¬ TotalSpec (call_part% 1 burnCall) burnBody ownerOnly ens frame := by
  intro ht
  let one : W := ⟨1, by decide⟩
  let two : W := ⟨2, by decide⟩
  obtain ⟨s₁, w₁⟩ := Option.ne_none_iff_exists'.1
    (Storage.save_ne_none_total (Storage.init ERC721Burnable) (ownerAt one) rfl (.prim one))
  obtain ⟨s₂, w₂⟩ := Option.ne_none_iff_exists'.1
    (Storage.save_ne_none_total s₁ (operatorAt one two) rfl (.prim true))
  let σ : State ERC721Burnable [.val .uint] :=
    { storage := s₂, H := [], heap := Heap.empty, env := (one, ()), tx := { msgSender := two } }
  have ho : rd s₂ (ownerAt one) = one := (rd_other w₂).trans (rd_save w₁)
  have hp : rd s₂ (operatorAt one two) = true := rd_save w₂
  have ha : Auth σ.storage σ.env.1 σ.tx.msgSender := by
    show rd s₂ (ownerAt one) ≠ _ ∧ (_ ∨ rd s₂ (operatorAt (rd s₂ (ownerAt one)) two) = true ∨ _)
    rw [ho]
    exact ⟨fun h => absurd (congrArg Subtype.val h) (by decide), .inr (.inl hp)⟩
  obtain ⟨_, _, _, hr⟩ := (body_run σ).1 ha
  obtain ⟨e, he, _⟩ := ht.revert σ fun h => by
    have h2 : two = rd s₂ (ownerAt one) := Option.some.inj h.2
    rw [ho] at h2
    exact absurd (congrArg Subtype.val h2) (by decide)
  cases (show Prog.run σ burnBody = .error e from he).symm.trans hr

-- The theorems rest on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [``burn_total, ``burn_again, ``burn_twice, ``owner_burns, ``burn_obligation_valid,
      ``not_ownerOnly] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.ERC721Burnable
