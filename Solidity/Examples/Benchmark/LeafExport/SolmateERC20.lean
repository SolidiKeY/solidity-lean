import Solidity.Examples.Benchmark.Tokens.SolmateERC20
import Solidity.Calculus.LeafExport.Tactic

/-!
# Solmate ERC20 leaves closed as plain Lean goals

`Examples/Benchmark/Tokens/SolmateERC20.lean` leaves its five full
obligations unknown: guarded two-key allowance frames and unchecked `+%`/`-%`
updates, outside the closer's fragment.  After `sol_prove`, `sol_export`
(`Calculus/LeafExport/Tactic.lean`) reads each leaf as a goal over `Int` and
functions `Int → Int`, `Int → Int → Int` (each mapping before and after each
write, the write's frame as a disequality of keys, the unchecked result as
`% 2^256`), and `sol_plain` splits it into its conjuncts, each closed by
`omega` or `grind`.  Back to the calculus through `sol_leaf_keep`
(`Proves.closeValid`, that is `Proves.closeHolds`).

A leaf whose export and proof do not fit one declaration's heartbeats is
split as `sol_export?` prints it: the exported statement is a theorem of its
own (`transfer_plain`), and the leaf is `sol_export_revert; exact` it.
`transferFrom` stays unknown: its evaluation alone (`sol_close_eval`) passes
a declaration's heartbeats.
-/
namespace Solidity.Examples.Benchmark.LeafExport.SolmateERC20

open Solidity.Examples.Benchmark.Tokens.SolmateERC20

local instance : InContract := ⟨SolmateERC20⟩
open scoped Scoped

/-- The full `approve` obligation:
```solidity
ensures \result && allowance[msg.sender][spender] == amount;
ensures totalSupply == \old(totalSupply);
ensures \forall address a; balanceOf[a] == \old(balanceOf[a]);
assignable allowance[msg.sender][spender];
function approve(address spender, uint amount) returns (bool) {
  allowance[msg.sender][spender] = amount;
  return true;
}
``` -/
theorem approve_proved : ⊢ approve_obligation := by
  sol_prove
  all_goals sol_export
  all_goals sol_plain

/-- `_mint`'s walk (`function _mint(address to, uint amount)`), its one leaf handed back. -/
def mintLeaves : (L : Prop) ×' (L → ⊢ mint_obligation) := by
  apply PSigma.mk; intro l
  sol_prove
  case leaf1 => sol_leaf_keep; exact l

/-- `_mint`'s leaf: `totalSupply += amount; unchecked { balanceOf[to] += amount; }`,
the checked supply addition and the unchecked credit. -/
theorem mint_leaf : mintLeaves.1 := by
  show Fml.Valid _
  sol_export
  sol_plain

/-- The full `_mint` obligation:
```solidity
ensures totalSupply == \old(totalSupply) + amount;
ensures \old(balanceOf[to]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> balanceOf[to] == \old(balanceOf[to]) + amount;
ensures \old(balanceOf[to]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> balanceOf[to] == \old(balanceOf[to]) - (115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount) - 1;
ensures \forall address a; a != to -> balanceOf[a] == \old(balanceOf[a]);
assignable totalSupply, balanceOf[to];
function _mint(address to, uint amount) {
  totalSupply += amount;
  unchecked { balanceOf[to] += amount; }
}
``` -/
theorem mint_proved : ⊢ mint_obligation := mintLeaves.2 mint_leaf

/-- `_burn`'s walk (`function _burn(address holder, uint amount)`), its one leaf handed back. -/
def burnLeaves : (L : Prop) ×' (L → ⊢ burn_obligation) := by
  apply PSigma.mk; intro l
  sol_prove
  case leaf1 => sol_leaf_keep; exact l

/-- `_burn`'s leaf: `balanceOf[holder] -= amount; unchecked { totalSupply -= amount; }`,
the checked debit and the unchecked supply subtraction. -/
theorem burn_leaf : burnLeaves.1 := by
  show Fml.Valid _
  sol_export
  sol_plain

/-- The full `_burn` obligation:
```solidity
ensures \old(balanceOf[holder]) >= amount && balanceOf[holder] == \old(balanceOf[holder]) - amount;
ensures \old(totalSupply) >= amount -> totalSupply == \old(totalSupply) - amount;
ensures \old(totalSupply) < amount -> totalSupply == 115792089237316195423570985008687907853269984665640564039457584007913129639935 - (amount - \old(totalSupply)) + 1;
ensures \forall address a; a != holder -> balanceOf[a] == \old(balanceOf[a]);
assignable balanceOf[holder], totalSupply;
function _burn(address holder, uint amount) {
  balanceOf[holder] -= amount;
  unchecked { totalSupply -= amount; }
}
``` -/
theorem burn_proved : ⊢ burn_obligation := burnLeaves.2 burn_leaf

/-- `transfer`'s walk (`function transfer(address to, uint amount)`), its one leaf handed back. -/
def transferLeaves : (L : Prop) ×' (L → ⊢ transfer_obligation) := by
  apply PSigma.mk; intro l
  sol_prove
  case leaf1 => sol_leaf_keep; exact l

/-- `transfer`'s leaf (`balanceOf[msg.sender] -= amount; unchecked { balanceOf[to] += amount; }`)
exported (`sol_export?`), as it printed at this commit; a change to the
export's naming or order changes it, and `sol_export?` prints the new one: `n` is `to`, `n_1` is
`amount`, `msgSender` is `msg.sender`; `balanceOf`, `balanceOf_2` and
`balanceOf_1` are the mapping before, between and after the two writes, the
frames (`∀ a, … → ¬msgSender = a ∨ … → …`) relate them. -/
theorem transfer_plain
    (n : Int)
    (h : 0 ≤ n)
    (h_1 : n < 115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (n_1 : Int)
    (h_2 : 0 ≤ n_1)
    (h_3 : n_1 < 115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (h_4 : n ≤ 115792089237316195423570985008687907853269984665640564039457584007913129639935)
    (h_5 : n_1 ≤ 115792089237316195423570985008687907853269984665640564039457584007913129639935)
    (h_6 : 0 ≤ n ∧ n < 115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (h_7 : 0 ≤ n_1 ∧ n_1 < 115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (totalSupply : Int)
    (h_8 : 0 ≤ totalSupply ∧
        totalSupply < 115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (totalSupply_1 : Int)
    (h_9 : 0 ≤ totalSupply_1)
    (h_10 : totalSupply_1 ≤ 115792089237316195423570985008687907853269984665640564039457584007913129639935)
    (h_11 : 0 ≤ totalSupply_1 ∧
        totalSupply_1 <
          115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (balanceOf : Int → Int)
    (h_12 : ∀ (n : Int),
        0 ≤ n →
          n < 115792089237316195423570985008687907853269984665640564039457584007913129639936 →
            0 ≤ balanceOf n ∧
              balanceOf n ≤
                115792089237316195423570985008687907853269984665640564039457584007913129639935)
    (h_13 : ∀ (a : Int),
        0 ≤ balanceOf a ∧
          balanceOf a <
            115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (msgSender : Int)
    (h_14 : 0 ≤ msgSender ∧
        msgSender < 115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (h_15 : 0 ≤ balanceOf msgSender - n_1 ∧
        balanceOf msgSender - n_1 <
          115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (balanceOf_1 : Int → Int)
    (h_16 : ∀ (a : Int),
        0 ≤ balanceOf_1 a ∧
          balanceOf_1 a <
            115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (allowance : Int → Int → Int)
    (h_17 : ∀ (a b : Int),
        0 ≤ allowance a b ∧
          allowance a b <
            115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (allowance_1 : Int → Int → Int)
    (h_18 : ∀ (a b : Int),
        0 ≤ allowance_1 a b ∧
          allowance_1 a b <
            115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (view : Int)
    (h_19 : 0 ≤ view - n_1)
    (h_20 : view - n_1 < 115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (h_21 : 0 ≤ view ∧ view < 115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (rdU : Int)
    (h_22 : 0 ≤ rdU ∧ rdU < 115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (h_23 : 0 ≤ (rdU + n_1) % 115792089237316195423570985008687907853269984665640564039457584007913129639936 ∧
        (rdU + n_1) %
            115792089237316195423570985008687907853269984665640564039457584007913129639936 <
          115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (balanceOf_2 : Int → Int)
    (h_24 : ∀ (a : Int),
        0 ≤ balanceOf_2 a ∧
          balanceOf_2 a <
            115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (h_25 : 0 ≤
          (balanceOf_2 n + n_1) %
            115792089237316195423570985008687907853269984665640564039457584007913129639936 ∧
        (balanceOf_2 n + n_1) %
            115792089237316195423570985008687907853269984665640564039457584007913129639936 <
          115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (h_26 : balanceOf_2 msgSender = balanceOf msgSender - n_1)
    (h_27 : ∀ (a : Int),
        0 ≤ a →
          a < 115792089237316195423570985008687907853269984665640564039457584007913129639936 →
            ¬msgSender = a ∨ ¬a = msgSender → balanceOf_2 a = balanceOf a)
    (h_28 : balanceOf_1 n =
        (balanceOf_2 n + n_1) %
          115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (h_29 : ∀ (a : Int),
        0 ≤ a →
          a < 115792089237316195423570985008687907853269984665640564039457584007913129639936 →
            ¬n = a ∨ ¬a = n → balanceOf_1 a = balanceOf_2 a)
    (totalSupply_2 : Int)
    (h_30 : 0 ≤ totalSupply_2 ∧
        totalSupply_2 <
          115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (h_31 : totalSupply = totalSupply_2)
    (h_32 : totalSupply_2 = totalSupply_1)
    (allowance_2 : Int → Int → Int)
    (h_33 : ∀ (a b : Int),
        0 ≤ allowance_2 a b ∧
          allowance_2 a b <
            115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (h_34 : ∀ (a : Int),
        0 ≤ a →
          a < 115792089237316195423570985008687907853269984665640564039457584007913129639936 →
            ∀ (b : Int),
              0 ≤ b →
                b < 115792089237316195423570985008687907853269984665640564039457584007913129639936 →
                  allowance a b = allowance_2 a b)
    (h_35 : ∀ (a : Int),
        0 ≤ a →
          a < 115792089237316195423570985008687907853269984665640564039457584007913129639936 →
            ∀ (b : Int),
              0 ≤ b →
                b < 115792089237316195423570985008687907853269984665640564039457584007913129639936 →
                  allowance_2 a b = allowance_1 a b) :
    totalSupply = totalSupply_1 ∧
      n_1 ≤ balanceOf msgSender ∧
        (¬msgSender = n →
            (0 ≤ balanceOf msgSender - n_1 →
                balanceOf msgSender - n_1 <
                    115792089237316195423570985008687907853269984665640564039457584007913129639936 →
                  balanceOf_1 msgSender = balanceOf msgSender - n_1) ∧
              ((0 ≤ balanceOf msgSender - n_1 →
                  ¬balanceOf msgSender - n_1 <
                      115792089237316195423570985008687907853269984665640564039457584007913129639936) →
                False)) ∧
          (¬msgSender = n →
              (0 ≤
                    115792089237316195423570985008687907853269984665640564039457584007913129639935 -
                      n_1 →
                  115792089237316195423570985008687907853269984665640564039457584007913129639935 -
                        n_1 <
                      115792089237316195423570985008687907853269984665640564039457584007913129639936 →
                    balanceOf n ≤
                      115792089237316195423570985008687907853269984665640564039457584007913129639935 -
                        n_1) →
                ((0 ≤
                        115792089237316195423570985008687907853269984665640564039457584007913129639935 -
                          n_1 →
                      ¬115792089237316195423570985008687907853269984665640564039457584007913129639935 -
                            n_1 <
                          115792089237316195423570985008687907853269984665640564039457584007913129639936) →
                    False) →
                  (0 ≤ balanceOf n + n_1 →
                      balanceOf n + n_1 <
                          115792089237316195423570985008687907853269984665640564039457584007913129639936 →
                        balanceOf_1 n = balanceOf n + n_1) ∧
                    ((0 ≤ balanceOf n + n_1 →
                        ¬balanceOf n + n_1 <
                            115792089237316195423570985008687907853269984665640564039457584007913129639936) →
                      False)) ∧
            (¬msgSender = n →
                (0 ≤
                      115792089237316195423570985008687907853269984665640564039457584007913129639935 -
                        n_1 →
                    115792089237316195423570985008687907853269984665640564039457584007913129639935 -
                          n_1 <
                        115792089237316195423570985008687907853269984665640564039457584007913129639936 →
                      115792089237316195423570985008687907853269984665640564039457584007913129639935 -
                          n_1 <
                        balanceOf n) →
                  ((0 ≤
                          115792089237316195423570985008687907853269984665640564039457584007913129639935 -
                            n_1 →
                        ¬115792089237316195423570985008687907853269984665640564039457584007913129639935 -
                              n_1 <
                            115792089237316195423570985008687907853269984665640564039457584007913129639936) →
                      False) →
                    (0 ≤
                          115792089237316195423570985008687907853269984665640564039457584007913129639935 -
                            n_1 →
                        115792089237316195423570985008687907853269984665640564039457584007913129639935 -
                              n_1 <
                            115792089237316195423570985008687907853269984665640564039457584007913129639936 →
                          (0 ≤
                                balanceOf n -
                                  (115792089237316195423570985008687907853269984665640564039457584007913129639935 -
                                    n_1) →
                              balanceOf n -
                                    (115792089237316195423570985008687907853269984665640564039457584007913129639935 -
                                      n_1) <
                                  115792089237316195423570985008687907853269984665640564039457584007913129639936 →
                                (0 ≤
                                      balanceOf n -
                                          (115792089237316195423570985008687907853269984665640564039457584007913129639935 -
                                            n_1) -
                                        1 →
                                    balanceOf n -
                                            (115792089237316195423570985008687907853269984665640564039457584007913129639935 -
                                              n_1) -
                                          1 <
                                        115792089237316195423570985008687907853269984665640564039457584007913129639936 →
                                      balanceOf_1 n =
                                        balanceOf n -
                                            (115792089237316195423570985008687907853269984665640564039457584007913129639935 -
                                              n_1) -
                                          1) ∧
                                  ((0 ≤
                                        balanceOf n -
                                            (115792089237316195423570985008687907853269984665640564039457584007913129639935 -
                                              n_1) -
                                          1 →
                                      ¬balanceOf n -
                                              (115792089237316195423570985008687907853269984665640564039457584007913129639935 -
                                                n_1) -
                                            1 <
                                          115792089237316195423570985008687907853269984665640564039457584007913129639936) →
                                    False)) ∧
                            ((0 ≤
                                  balanceOf n -
                                    (115792089237316195423570985008687907853269984665640564039457584007913129639935 -
                                      n_1) →
                                ¬balanceOf n -
                                      (115792089237316195423570985008687907853269984665640564039457584007913129639935 -
                                        n_1) <
                                    115792089237316195423570985008687907853269984665640564039457584007913129639936) →
                              False)) ∧
                      ((0 ≤
                            115792089237316195423570985008687907853269984665640564039457584007913129639935 -
                              n_1 →
                          ¬115792089237316195423570985008687907853269984665640564039457584007913129639935 -
                                n_1 <
                              115792089237316195423570985008687907853269984665640564039457584007913129639936) →
                        False)) ∧
              (msgSender = n → balanceOf_1 n = balanceOf n) ∧
                (∀ (n_2 : Int),
                    0 ≤ n_2 →
                      n_2 <
                          115792089237316195423570985008687907853269984665640564039457584007913129639936 →
                        ¬n_2 = msgSender → ¬n_2 = n → balanceOf_1 n_2 = balanceOf n_2) ∧
                  totalSupply = totalSupply_1 ∧
                    (∀ (n_2 : Int),
                        0 ≤ n_2 →
                          n_2 <
                              115792089237316195423570985008687907853269984665640564039457584007913129639936 →
                            ¬n_2 = msgSender → ¬n_2 = n → balanceOf_1 n_2 = balanceOf n_2) ∧
                      ∀ (n : Int),
                        0 ≤ n →
                          n <
                              115792089237316195423570985008687907853269984665640564039457584007913129639936 →
                            ∀ (n_2 : Int),
                              0 ≤ n_2 →
                                n_2 <
                                    115792089237316195423570985008687907853269984665640564039457584007913129639936 →
                                  allowance n n_2 = allowance_1 n n_2 := by
  sol_plain

/-- `transfer`'s leaf: `balanceOf[msg.sender] -= amount; unchecked { balanceOf[to] += amount; }`,
the exported goal, proved above. -/
theorem transfer_leaf : transferLeaves.1 := by
  show Fml.Valid _
  sol_export_revert
  exact transfer_plain

/-- The full `transfer` obligation:
```solidity
ensures \result && totalSupply == \old(totalSupply) && \old(balanceOf[msg.sender]) >= amount;
ensures msg.sender != to -> balanceOf[msg.sender] == \old(balanceOf[msg.sender]) - amount;
ensures msg.sender != to && \old(balanceOf[to]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> balanceOf[to] == \old(balanceOf[to]) + amount;
ensures msg.sender != to && \old(balanceOf[to]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> balanceOf[to] == \old(balanceOf[to]) - (115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount) - 1;
ensures msg.sender == to -> balanceOf[to] == \old(balanceOf[to]);
ensures \forall address a; a != msg.sender && a != to -> balanceOf[a] == \old(balanceOf[a]);
assignable balanceOf[msg.sender], balanceOf[to];
function transfer(address to, uint amount) returns (bool) {
  balanceOf[msg.sender] -= amount;
  unchecked { balanceOf[to] += amount; }
  return true;
}
``` -/
theorem transfer_proved : ⊢ transfer_obligation := transferLeaves.2 transfer_leaf

end Solidity.Examples.Benchmark.LeafExport.SolmateERC20
