import Solidity.Taclets.Remaining.LoopsSpecPrefix.Read

/-! `invariantQuantifiedOverUintPrefix` of `taclets/Loops.sol`, its `ensures` derived by `⊢`:
the loop zeroes `values` under the invariants `i <= values.length` and
`\forall uint q; q < i -> values[q] == 0`.

`sol_prove` closes the entry and leaves the step and the exit (`leaf1`, `leaf2`).
`sol_leaf` would instantiate the invariant's `∀` at `i` alone, which loses it, so
`sol_leaf_keep` keeps it.  The step reads `values[q]` past the write `values[i] = 0` by the
cases `q < i` (the invariant) and `q = i` (the word written); at the exit `i >= values.length`
puts every `q < values.length` below `i`. -/

open Solidity Solidity.Taclets.Remaining.LoopsSpecPrefix
open scoped Scoped

/-- A leaf over the typed state: evaluated, its reads named, every binder introduced (the
first passes of `sol_close_quantified`, `Calculus/CloseScoped/Steps.lean`). -/
local macro "prefix_leaf" : tactic => `(tactic| (
  sol_leaf_keep
  sol_close_unwrap_th
  intro σ
  sol_close_eval
  all_goals try sol_close_facts
  all_goals try sol_close_reads
  all_goals try sol_close_landed
  all_goals try (intros; sol_close_reads_all)
  all_goals try (subst_vars; sol_close_reads_all)
  all_goals try intros))

/-- `for (uint i = 0; i < values.length; i++) { values[i] = 0; }`
ensures `\forall uint q; q < values.length -> values[q] == 0`. -/
theorem Solkey.Taclets.Loops.invariantQuantifiedOverUintPrefix.proved :
    ⊢ spec[Solkey.Taclets.Loops]{invariantQuantifiedOverUintPrefix} := by
  sol_prove (steps := 512)
  case leaf1 =>
    prefix_leaf
    simp only [denote_find_index, Option.bind_some, Option.some.injEq, CloseS.Landed.storage_eq,
      CloseS.glob_storage, CloseS.withStorage_storage, CloseS.havoc_storage] at *
    rename_i len hlen0 hlen1 _ _ _ hlt _ _ _ _ hw _ _ _ _ _ _ _ _ _ hall
    refine ⟨⟨⟨len, by simp only [PrimTy.inRange, decide_eq_true_eq]; exact ⟨hlen0, hlen1⟩⟩,
      rfl, Int.add_one_le_of_lt hlt⟩, fun q h0 h1 hq => decide_eq_true ?_⟩
    rw [word_write _ hw]
    split
    · rfl
    · rename_i hne
      refine of_decide_eq_true (hall q h0 h1 ?_)
      have : _ ≠ q := fun e => hne (Subtype.ext e)
      omega
  case leaf2 =>
    prefix_leaf
    simp only [denote_find_index, Option.bind_some, Option.some.injEq, CloseS.Landed.storage_eq,
      CloseS.glob_storage, CloseS.havoc_storage, CloseS.uint_eq_mk] at *
    rename_i q h0 h1 _ _ _ _ _ _ _ _ _ _ _ hall
    exact of_decide_eq_true (hall q h0 h1 (by omega))

/--
info: 'Solkey.Taclets.Loops.invariantQuantifiedOverUintPrefix.proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Solkey.Taclets.Loops.invariantQuantifiedOverUintPrefix.proved
