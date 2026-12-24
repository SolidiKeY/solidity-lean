import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.QuotientCut
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Examples.SumInvariants.Accounting

/-!
# RebasingToken: the contract, and the functions whose whole specification `sol_prove` proves

The source is `RebasingToken.sol` beside this file, original text (no published
implementation), compiled by solc 0.8.38. `contract!` reads it with the changes listed in
`Stress/RebasingToken.lean`. The clauses above a function are its specification. They list
what is kept instead of `assignable`, whose frame over the `string` constants stays open.
The six functions without clauses are specified clause by clause: `approve` below, the others in
`Shares.lean`, `Transfer.lean` and `TransferFrom.lean`, since `spec!` of all clauses stays open.
The six functions without clauses are specified clause by clause: `approve` below, the others in
`Shares.lean`, `Transfer.lean` and `TransferFrom.lean`, since `spec!` of all clauses stays open.
The six functions without clauses are specified clause by clause: `approve` below, the others in
`Shares.lean`, `Transfer.lean` and `TransferFrom.lean`, since `spec!` of all clauses stays open.
-/
namespace Solidity.Examples.Stress.RebasingToken

def Token : Contract := contract!{
  string public constant name = "Rebasing Token";
  string public constant symbol = "REB";
  uint8 public constant decimals = 18;
  uint256 public constant ONE = 10 ** 18;
  address public owner;
  address public pendingOwner;
  bool public paused;
  uint256 public index = ONE;
  uint256 public totalShares;
  mapping(address => uint256) public sharesOf;
  mapping(address => mapping(address => uint256)) public allowance;
  event Transfer(address indexed sender, address indexed to, uint256 value);
  event TransferShares(address indexed sender, address indexed to, uint256 shares);
  event Approval(address indexed holder, address indexed spender, uint256 value);
  event Rebase(uint256 oldIndex, uint256 newIndex);
  event OwnershipTransferStarted(address indexed sender, address indexed to);
  event OwnershipTransferred(address indexed sender, address indexed to);
  event PausedSet(bool paused);
  error NotOwner(address caller);
  error NotPendingOwner(address caller);
  error EnforcedPause();
  error ZeroAddress();
  error ZeroIndex();
  error InsufficientShares(address holder, uint256 held, uint256 needed);
  error InsufficientAllowance(address spender, uint256 allowed, uint256 needed);
  modifier onlyOwner() {
    if (msg.sender != owner) { revert NotOwner(msg.sender); }
    _;
  }
  modifier whenNotPaused() {
    if (paused) { revert EnforcedPause(); }
    _;
  }
  ensures initialOwner != 0 && owner == initialOwner && pendingOwner == 0 && !paused;
  ensures ONE == 1000000000000000000 && index == ONE && totalShares == 0;
  ensures \forall address a; sharesOf[a] == 0;
  constructor(address initialOwner) {
    if (initialOwner == address(0)) { revert ZeroAddress(); }
    owner = initialOwner;
    emit OwnershipTransferred(address(0), initialOwner);
  }
  ensures \result == totalShares * index / ONE;
  ensures ONE == \old(ONE) && owner == \old(owner) && pendingOwner == \old(pendingOwner) && paused == \old(paused) && index == \old(index) && totalShares == \old(totalShares);
  ensures \forall address a; sharesOf[a] == \old(sharesOf[a]);
  ensures \forall address a; \forall address b; allowance[a][b] == \old(allowance[a][b]);
  function totalSupply() external view returns (uint256) {
    return totalShares * index / ONE;
  }
  ensures \result == sharesOf[account] * index / ONE;
  ensures ONE == \old(ONE) && owner == \old(owner) && pendingOwner == \old(pendingOwner) && paused == \old(paused) && index == \old(index) && totalShares == \old(totalShares);
  ensures \forall address a; sharesOf[a] == \old(sharesOf[a]);
  ensures \forall address a; \forall address b; allowance[a][b] == \old(allowance[a][b]);
  function balanceOf(address account) external view returns (uint256) {
    return sharesOf[account] * index / ONE;
  }
  ensures \result == amount * ONE / index;
  ensures ONE == \old(ONE) && owner == \old(owner) && pendingOwner == \old(pendingOwner) && paused == \old(paused) && index == \old(index) && totalShares == \old(totalShares);
  ensures \forall address a; sharesOf[a] == \old(sharesOf[a]);
  ensures \forall address a; \forall address b; allowance[a][b] == \old(allowance[a][b]);
  function toShares(uint256 amount) public view returns (uint256) {
    return amount * ONE / index;
  }
  function _moveShares(address sender, address to, uint256 shares) internal {
    if (to == address(0)) { revert ZeroAddress(); }
    uint256 held = sharesOf[sender];
    if (held < shares) { revert InsufficientShares(sender, held, shares); }
    unchecked {
      sharesOf[sender] = held - shares;
      sharesOf[to] += shares;
    }
    emit TransferShares(sender, to, shares);
  }
  function approve(address spender, uint256 amount) external returns (bool) {
    if (spender == address(0)) { revert ZeroAddress(); }
    allowance[msg.sender][spender] = amount;
    emit Approval(msg.sender, spender, amount);
    return true;
  }
  function transfer(address to, uint256 amount) external whenNotPaused returns (bool) {
    _moveShares(msg.sender, to, toShares(amount));
    emit Transfer(msg.sender, to, amount);
    return true;
  }
  function transferShares(address to, uint256 shares) external whenNotPaused returns (bool) {
    _moveShares(msg.sender, to, shares);
    return true;
  }
  function transferFrom(address holder, address to, uint256 amount) external whenNotPaused returns (bool) {
    uint256 allowed = allowance[holder][msg.sender];
    if (allowed != type(uint256).max) {
      if (allowed < amount) { revert InsufficientAllowance(msg.sender, allowed, amount); }
      unchecked {
        allowance[holder][msg.sender] = allowed - amount;
      }
    }
    _moveShares(holder, to, toShares(amount));
    emit Transfer(holder, to, amount);
    return true;
  }
  function mint(address to, uint256 amount) external onlyOwner whenNotPaused returns (uint256) {
    if (to == address(0)) { revert ZeroAddress(); }
    uint256 shares = toShares(amount);
    totalShares += shares;
    unchecked {
      sharesOf[to] += shares;
    }
    emit Transfer(address(0), to, amount);
    emit TransferShares(address(0), to, shares);
    return shares;
  }
  function burnShares(uint256 shares) external whenNotPaused {
    uint256 held = sharesOf[msg.sender];
    if (held < shares) { revert InsufficientShares(msg.sender, held, shares); }
    unchecked {
      sharesOf[msg.sender] = held - shares;
      totalShares -= shares;
    }
    emit TransferShares(msg.sender, address(0), shares);
  }
  ensures msg.sender == owner && newIndex != 0 && index == newIndex;
  ensures ONE == \old(ONE) && owner == \old(owner) && pendingOwner == \old(pendingOwner) && paused == \old(paused) && totalShares == \old(totalShares);
  ensures \forall address a; sharesOf[a] == \old(sharesOf[a]);
  ensures \forall address a; \forall address b; allowance[a][b] == \old(allowance[a][b]);
  function rebase(uint256 newIndex) external onlyOwner {
    if (newIndex == 0) { revert ZeroIndex(); }
    emit Rebase(index, newIndex);
    index = newIndex;
  }
  ensures msg.sender == owner && paused == value;
  ensures ONE == \old(ONE) && owner == \old(owner) && pendingOwner == \old(pendingOwner) && index == \old(index) && totalShares == \old(totalShares);
  ensures \forall address a; sharesOf[a] == \old(sharesOf[a]);
  ensures \forall address a; \forall address b; allowance[a][b] == \old(allowance[a][b]);
  function setPaused(bool value) external onlyOwner {
    paused = value;
    emit PausedSet(value);
  }
  ensures msg.sender == owner && pendingOwner == newOwner;
  ensures ONE == \old(ONE) && owner == \old(owner) && paused == \old(paused) && index == \old(index) && totalShares == \old(totalShares);
  ensures \forall address a; sharesOf[a] == \old(sharesOf[a]);
  ensures \forall address a; \forall address b; allowance[a][b] == \old(allowance[a][b]);
  function transferOwnership(address newOwner) external onlyOwner {
    pendingOwner = newOwner;
    emit OwnershipTransferStarted(owner, newOwner);
  }
  ensures msg.sender == \old(pendingOwner) && owner == msg.sender && pendingOwner == 0;
  ensures ONE == \old(ONE) && paused == \old(paused) && index == \old(index) && totalShares == \old(totalShares);
  ensures \forall address a; sharesOf[a] == \old(sharesOf[a]);
  ensures \forall address a; \forall address b; allowance[a][b] == \old(allowance[a][b]);
  function acceptOwnership() external {
    if (msg.sender != pendingOwner) { revert NotPendingOwner(msg.sender); }
    emit OwnershipTransferred(owner, msg.sender);
    owner = msg.sender;
    delete pendingOwner;
  }
}
scoped instance inToken : InContract := ⟨Token⟩
open scoped Scoped
/-- Deployment sets the owner and the index `ONE`, with no shares. -/
theorem constructor_spec : ⊢ spec!{ constructor } := by sol_prove
/-- Exact, or reverts on overflow of `totalShares * index`. -/
theorem totalSupply_spec : ⊢ spec!{ totalSupply } := by sol_prove
/-- Exact, or reverts on overflow. -/
theorem balanceOf_spec : ⊢ spec!{ balanceOf } := by sol_prove
/-- Exact, rounded down. -/
theorem toShares_spec : ⊢ spec!{ toShares } := by sol_prove
/-- Only the owner, never to `0`, and nothing but `index` changes: every share stays. -/
theorem rebase_spec : ⊢ spec!{ rebase } := by sol_prove
/-- Only the owner. -/
theorem setPaused_spec : ⊢ spec!{ setPaused } := by sol_prove
/-- Only the owner, and only `pendingOwner` changes. -/
theorem transferOwnership_spec : ⊢ spec!{ transferOwnership } := by sol_prove
/-- Only the pending owner, who becomes the owner. -/
theorem acceptOwnership_spec : ⊢ spec!{ acceptOwnership } := by sol_prove
/-! ## `approve`: its clauses one by one, the frame split by its two keys -/
/-- The result and the written allowance. -/
theorem approve_sets : ⊢ dl!{ [ bool ok = approve(spender, amount); ] ok == true && allowance[msg.sender][spender] == amount } := by sol_prove
/-- Nothing but allowances changes. -/
theorem approve_keeps : ⊢ dl!{ ∀ bool q; (ONE == u ∧ owner == o ∧ pendingOwner == p ∧ paused == q ∧ index == i ∧ totalShares == t0 ∧ sharesOf[c] == c0 →
    [ bool ok = approve(spender, amount); ] ONE == u ∧ owner == o ∧ pendingOwner == p ∧ paused == q ∧ index == i ∧ totalShares == t0 ∧ sharesOf[c] == c0) } := by sol_prove
theorem approve_otherHolder : ⊢ dl!{ allowance[e][d] = l0 ∧ e != msg.sender → [ bool ok = approve(spender, amount); ] allowance[e][d] = l0 } := by sol_prove
theorem approve_otherSpender : ⊢ dl!{ allowance[e][d] = l0 ∧ d != spender → [ bool ok = approve(spender, amount); ] allowance[e][d] = l0 } := by sol_prove
theorem approve_zero : ⊢ dl!{ spender == 0 → [ bool ok = approve(spender, amount); ] false } := by sol_prove
/-! ## These calls succeed when their guards hold (`⟨ ⟩`: they do not revert) -/
theorem approve_succeeds : ⊢ dl!{ msg.value == 0 ∧ spender != 0 → ⟨ bool ok = approve(spender, amount); ⟩ ok == true } := by sol_prove
theorem setPaused_succeeds : ⊢ dl!{ ∀ bool value; (msg.value == 0 ∧ msg.sender == owner → ⟨ setPaused(value); ⟩ paused == value) } := by sol_prove
theorem rebase_succeeds : ⊢ dl!{ msg.value == 0 ∧ 0 <= owner ∧ owner <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧ msg.sender == owner ∧ 0 <= index ∧ index <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧ newIndex != 0 → ⟨ rebase(newIndex); ⟩ index == newIndex } := by sol_prove
theorem transferOwnership_succeeds : ⊢ dl!{ msg.value == 0 ∧ 0 <= owner ∧ owner <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧ msg.sender == owner → ⟨ transferOwnership(newOwner); ⟩ pendingOwner == newOwner } := by sol_prove
theorem acceptOwnership_succeeds : ⊢ dl!{ msg.value == 0 ∧ 0 <= owner ∧ owner <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧ 0 <= pendingOwner ∧ pendingOwner <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧ msg.sender == pendingOwner → ⟨ acceptOwnership(); ⟩ true } := by sol_prove
/-! ## Exact effects from wrapping ones -/
section
variable {Γ : Ctx} {σ : State Token Γ} {i j k : Idx Γ (.val .uint)}
theorem sumOf {ha} (h : holds σ (.eq (.pvV i) (.app2 (.binop (p := .uint) .add ha) (.pvV j) (.pvV k)))) :
    (TEnv.get i σ.env).val = (TEnv.get j σ.env).val + (TEnv.get k σ.env).val :=
  SumInvariants.Accounting.checked (Eq.symm h)
/-- `i = j + k` without overflow gives `j = i -% k`. -/
theorem subExact {ha hc} (h : holds σ (.eq (.pvV i) (.app2 (.binop (p := .uint) .add ha) (.pvV j) (.pvV k)))) :
    holds σ (.eq (.pvV j) (.app2 (.binop (p := .uint) .subW hc) (.pvV i) (.pvV k))) := by
  refine (Decide.uint_ofInt?_of_val ?_).symm
  have := sumOf h; have := MappingSum.word_bounds (TEnv.get j σ.env)
  show _ = (_ - _) % Semantics.uintBound
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
/-- `i = j + k` without overflow gives `i = j +% k`. -/
theorem addExact {ha hc} (h : holds σ (.eq (.pvV i) (.app2 (.binop (p := .uint) .add ha) (.pvV j) (.pvV k)))) :
    holds σ (.eq (.pvV i) (.app2 (.binop (p := .uint) .addW hc) (.pvV j) (.pvV k))) := by
  refine (Decide.uint_ofInt?_of_val ?_).symm
  have := sumOf h; have := MappingSum.word_bounds (TEnv.get i σ.env)
  show _ = (_ + _) % Semantics.uintBound
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
end
end Solidity.Examples.Stress.RebasingToken
