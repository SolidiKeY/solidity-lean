import Solidity.Examples.Stress.NftMarketplace.Functions

/-!
# NftMarketplace is solvent

In every world reached from a deployment by calls that commit and by ether sent without a call, the
balance covers all pending withdrawals and all escrowed offers. The runs allow callbacks; code that
re-enters is assumed to hand control back with the books in order. `Entry.keeps` shows that of each
function under the same assumption; the induction on nested calls that would discharge it is not
proved here. This is the contract with `list`'s token call in `try` form.
-/

namespace Solidity.Examples.Stress.NftMarketplace
open MappingSum Lifetime Solidity.Examples.SumInvariants Operations
attribute [local irreducible] bsum escrow
attribute [local semireducible] Path.append Path.index

/-- The constructor keeps the books it finds in the initial storage. -/
theorem constructor_books (σ : State M _) (hB : Books 0 σ) :
    AfterC books σ sumCall[NftMarketplaceTry]{ «constructor» } (Books 0) := by
  apply AfterC.call; intro a ha
  guarded
  step declVal; intro c hc; cases hc
  refine AfterC.guard (by repeat (step decl; intro _)
                          exact AfterC.reverts) ?_
  intro hq
  step assignVal; intro r v t hr _ hs; cases hr
  replace h : Books 0 _ := Books.other (by exact hB) (by decide) hs
  step assignVal; intro r v t' hr _ hs; cases hr
  replace h : Books 0 _ := Books.other (by exact h) (by decide) hs
  step assignVal; intro r w t' hr hw hs'; cases hr
  have hv : w.val ≤ 1000 := by
    cases hw; exact Int.not_lt.1 (of_decide_eq_false (Option.some.inj (TRes.ofOpt_ok hq)))
  replace h : Books 0 _ := Books.setFee (by exact h) hv hs'
  exact AfterC.nil fun _ => AfterC.nil h

/-- The programs a transaction may run; the getters of public variables, which write nothing, are
left out. -/
inductive Entry : {Γ Δ : Ctx} → Prog M Γ Δ → Prop
  | list : Entry sumCall[NftMarketplaceTry]{ list }
  | updatePrice : Entry sumCall[NftMarketplaceTry]{ updatePrice }
  | cancelListing : Entry sumCall[NftMarketplaceTry]{ cancelListing }
  | buy : Entry sumCall[NftMarketplaceTry]{ buy }
  | makeOffer : Entry sumCall[NftMarketplaceTry]{ makeOffer }
  | cancelOffer : Entry sumCall[NftMarketplaceTry]{ cancelOffer }
  | acceptOffer : Entry sumCall[NftMarketplaceTry]{ acceptOffer }
  | withdraw : Entry sumCall[NftMarketplaceTry]{ withdraw }
  | setFee : Entry sumCall[NftMarketplaceTry]{ setFee }
  | setPaused : Entry sumCall[NftMarketplaceTry]{ setPaused }
  | transferOwnership : Entry sumCall[NftMarketplaceTry]{ transferOwnership }
  | feeOf : Entry sumCall[NftMarketplaceTry]{ feeOf }
/-- **Every function keeps the books**, when code that re-enters it does too. -/
theorem Entry.keeps {Γ Δ : Ctx} {P : Prog M Γ Δ} (h : Entry P) (σ : State M Γ) (hB : Books (σ.envVal .msgValue).val σ) :
    AfterC books σ P (Books 0) := by
  have h0 : Books 0 σ := hB.weaken (word_bounds _).1
  cases h
  · exact list_books σ h0
  · exact updatePrice_books σ h0
  · exact cancelListing_books σ h0
  · exact buy_books σ hB
  · exact make_books σ hB
  · exact cancelOffer_books σ h0
  · exact accept_books σ h0
  · exact withdraw_books σ h0
  · exact setFee_books σ h0
  · exact setPaused_books σ h0
  · exact transferOwnership_books σ h0
  · exact feeOf_books σ h0
/-- The worlds reached from a deployment by calls that commit and by ether sent without a call. -/
inductive Reached : World M → Prop
  | deploy {tx e o} (run : ExecP books ((State.deploy M tx).withEnv e) sumCall[NftMarketplaceTry]{ «constructor» } (.ok o)) :
      Reached (World.ofState o.st)
  | call {s tx σ} {Γ Δ : Ctx} {P : Prog M Γ Δ} {e o} (before : Reached s) (entry : Entry P)
      (enter : s.enter tx = .ok σ) (run : ExecP books (σ.withEnv e) P (.ok o)) : Reached (World.ofState o.st)
  | forced {s t} (before : Reached s) (same : t.storage = s.storage) (more : s.balance.val ≤ t.balance.val) : Reached t
/-- **The marketplace is solvent** when code that re-enters it hands back the books in order, and
its fee stays within the cap. -/
theorem Reached.books {s : World M} (h : Reached s) : readWord s.storage fee ≤ 1000 ∧ liab s.storage ≤ s.balance.val := by
  have out : ∀ {Γ} {σ : State M Γ}, Books 0 σ → readWord (World.ofState σ).storage fee ≤ 1000 ∧
      liab (World.ofState σ).storage ≤ (World.ofState σ).balance.val := fun h =>
    ⟨h.1, Int.add_zero (liab _) ▸ h.2⟩
  induction h with
  | deploy run => exact out (constructor_books _ ⟨show readWord (Storage.init M) fee ≤ 1000 by decide +kernel, by
      show liab (Storage.init M) + 0 ≤ _
      rw [liab, pending.initial, escrow_initial]; exact (word_bounds _).1⟩ _ run)
  | call _ entry enter run ih =>
    obtain ⟨b, hb, rfl⟩ := World.enter_ok enter
    exact out (entry.keeps _ ⟨ih.1, by show liab _ + _ ≤ b.val; rw [hb]; exact Int.add_le_add_right ih.2 _⟩ _ run)
  | forced _ same more ih => rw [same]; exact ⟨ih.1, Int.le_trans ih.2 more⟩

/-- An expiry, a token's number and its collection, below the call's snapshot. -/
def offerArgs {H : HTy} : TEnv M H [.old, .val .uint, .val .uint, .val .uint] :=
  (Storage.init M, PrimTy.ofLit .uint 3 rfl, PrimTy.ofLit .uint 2 rfl, PrimTy.ofLit .uint 1 rfl, ())
/-- A world that holds an offer of 5 wei, after a deployment and one `makeOffer`. -/
theorem offered : ∃ s, Reached s ∧ readWord s.storage (amountAt (PrimTy.ofLit .uint 0 rfl)) = 5 := by
  let σ₁ : State M [.val .uint, .val .uint] := (State.deploy M { msgSender := PrimTy.ofLit .uint 7 rfl }).withEnv
    (PrimTy.ofLit .uint 100 rfl, PrimTy.ofLit .uint 9 rfl, ())
  let tx : TTx := { msgSender := PrimTy.ofLit .uint 8 rfl, msgValue := PrimTy.ofLit .uint 5 rfl }
  have h : (match Prog.run σ₁ sumCall[NftMarketplaceTry]{ «constructor» } with
    | .ok o => match (World.ofState o.st).enter tx with
      | .ok σ => match Prog.run (σ.withEnv offerArgs) sumCall[NftMarketplaceTry]{ makeOffer } with
        | .ok p => decide (readWord (World.ofState p.st).storage (amountAt (PrimTy.ofLit .uint 0 rfl)) = 5)
        | _ => false
      | _ => false
    | _ => false) = true := by decide +kernel
  split at h <;> try cases h
  rename_i o r₁; split at h <;> try cases h
  rename_i σ en; split at h <;> try cases h
  rename_i p r₂
  have d := ExecP.of_run (J := books) (τ := σ₁) (P := sumCall[NftMarketplaceTry]{ «constructor» }) (by decide)
  have m := ExecP.of_run (J := books) (τ := σ.withEnv offerArgs) (P := sumCall[NftMarketplaceTry]{ makeOffer }) (by decide)
  rw [r₁] at d; rw [r₂] at m
  exact ⟨_, .call (.deploy d) .makeOffer en m, of_decide_eq_true h⟩
/-- info: 'Solidity.Examples.Stress.NftMarketplace.Reached.books' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Reached.books

end Solidity.Examples.Stress.NftMarketplace
