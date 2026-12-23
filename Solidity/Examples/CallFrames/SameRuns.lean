import Solidity.Calculus.CallFrames.ReadsStmts
import Solidity.Calculus.WalkSyntax

/-!
# Same reads, same run

From two storages that agree on what they read, `balances[to] + fee` has the
same value, and `uint[] storage p = archive[1];`, a call and a loop with the
body `w += fee;` have the same run.
-/

namespace Solidity.Examples.CallFrames.SameRuns

open Solidity.CallFrames

/-- Balances, a total, a fee and an archive. -/
def Shop : Contract := contract!{
  uint total;
  uint fee;
  uint[][] archive;
  mapping(address => uint) balances;
}

/-- `address to, uint v`, the innermost first; an address is a number. -/
abbrev Params : Ctx := [.val .uint, .val .uint]

/-- `reads fee;`. -/
def feeSet {ps : Ctx} : LocSet Shop ps := [⟨_, .root "fee" rfl⟩]

/-- `reads balances[to], fee;`. -/
def quoteSet : LocSet Shop Params :=
  ⟨_, .index .map (.root "balances" rfl) (.local (.there .here))⟩ :: feeSet

/-- `fee`. -/
def fee {Γ : Ctx} : Val Shop Γ .uint := .read (.root "fee" rfl)

/-- `balances[to] + fee`. -/
def quote : Val Shop Params .uint :=
  .binop .add rfl rfl
    (.read (.index .map (.loc (.root "balances" rfl)) (.simple (.local (.there .here))))) fee

/-! ## Values -/

/-- `balances[to] + fee` is the same in a storage that agrees on both. -/
theorem quote_same (σ : State Shop Params) {st' : Storage Shop}
    (h : AgreeOn (quoteSet.shapes σ) σ.storage st') :
    quote.evalT (σ.withStorage st') = quote.evalT σ :=
  readsV_sound (R := quoteSet.syms) ⟨rfl, rfl⟩ (.self σ) h quote rfl

/-- So it is after any change of `total` alone. -/
theorem quote_framed (σ : State Shop Params) {st' : Storage Shop}
    (h : FramedBy (LocSet.shapes σ [⟨_, .root "total" rfl⟩]) σ.storage st') :
    quote.evalT (σ.withStorage st') = quote.evalT σ :=
  quote_same σ (.ofFrame (LocSet.disjoint_sound (L := [⟨_, .root "total" rfl⟩]) rfl σ) h)

/-! ## Statements -/

/-- `uint[] storage p = archive[1];` runs the same where `archive` agrees: its
index is compared with the length. -/
theorem declStorage_same (x : Var) (σ : State Shop Params) {st' : Storage Shop}
    (h : AgreeOn (LocSet.shapes σ [⟨_, .root "archive" rfl⟩]) σ.storage st') :
    let s : Stmt Shop Params _ := .declStorage (.array (.prim .uint)) x
      (some (.path (.loc (.index (.arr .dyn) (.loc (.root "archive" rfl)) (.simple (.lit 1 rfl))))))
    Stmt.run (σ.withStorage st') s = (Stmt.run σ s).map (swap st') :=
  declStorage_swap (R := LocSet.syms [⟨_, .root "archive" rfl⟩]) ⟨rfl, rfl⟩ (.self σ) h _ x _ rfl

/-- A body of one statement runs the same where the statement does. -/
theorem single_same {Γ Γ' : Ctx} {σ : State Shop Γ} {st' : Storage Shop} (s : Stmt Shop Γ Γ')
    (h : Stmt.run (σ.withStorage st') s = (Stmt.run σ s).map (swap st')) :
    Prog.run (σ.withStorage st') (.cons s .nil) = (Prog.run σ (.cons s .nil)).map (swap st') := by
  change TRun.seq s.runR (Prog.runR .nil) (σ.withStorage st') =
    (TRun.seq s.runR (Prog.runR .nil) σ).map _
  unfold TRun.seq
  rw [show s.runR (σ.withStorage st') = _ from h, show s.runR σ = Stmt.run σ s from rfl]
  cases Stmt.run σ s <;> rfl

/-- The body `w += fee;`, `w` the local at `i`. -/
def addFee {Γ : Ctx} (i : Idx Γ (.val .uint)) : Prog Shop Γ Γ :=
  .cons (.opAssign .add rfl rfl (.local i) fee) .nil

/-- `w += fee;` runs the same where `fee` agrees, in any function. -/
theorem addFee_same {ps Γ : Ctx} {σ₀ : State Shop ps} {σ : State Shop Γ} {α : AbsEnv Shop ps Γ}
    (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) {st' : Storage Shop}
    (h : AgreeOn (LocSet.shapes σ₀ feeSet) σ.storage st') (i : Idx Γ (.val .uint)) :
    Prog.run (σ.withStorage st') (addFee i) = (Prog.run σ (addFee i)).map (swap st') :=
  single_same _ (opAssign_swap (R := LocSet.syms feeSet) hs ha h .add (.local i) fee rfl)

/-- `add(v);` with the body `w += fee;` runs the same where `fee` agrees. -/
theorem call_same (f : Name) (x : Var) (σ : State Shop Params) {st' : Storage Shop}
    (h : AgreeOn (feeSet.shapes σ) σ.storage st') :
    let s : Stmt Shop Params Params := .call f (.snoc .nil .uint x (.simple (.local .here))) .none
      (addFee (Γ := [.val .uint]) .here)
    Stmt.run (σ.withStorage st') s = (Stmt.run σ s).map (swap st') :=
  call_swap (R := feeSet.syms) ⟨rfl, rfl⟩ (.self σ) h
    (.snoc .nil .uint x (.simple (.local .here))) .none (addFee (Γ := [.val .uint]) .here) rfl rfl
    fun hs ha hr => addFee_same hs ha hr .here

/-- `while (v < fee) { v += fee; }` runs the same where `fee` agrees, however
often it turns. -/
theorem loop_same (a : LoopAnn Shop Params) (σ : State Shop Params) {st' : Storage Shop}
    (h : AgreeOn (feeSet.shapes σ) σ.storage st') :
    let s : Stmt Shop Params Params :=
      .loop a (.binop .lt rfl rfl (.simple (.local .here)) fee) (addFee .here)
    Stmt.run (σ.withStorage st') s = (Stmt.run σ s).map (swap st') :=
  loop_swap (R := feeSet.syms) ⟨rfl, rfl⟩ (.self σ) h a _ (addFee .here)
    (fun _ _ hs ha hr => addFee_same hs ha hr .here) rfl

end Solidity.Examples.CallFrames.SameRuns
