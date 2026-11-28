import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
/-!
# Governance benchmark: AccessControl
Source: OpenZeppelin Contracts v4.9.6, access/AccessControl.sol:
<https://github.com/OpenZeppelin/openzeppelin-contracts/blob/v4.9.6/contracts/access/AccessControl.sol>.
The RoleData struct (members, adminRole) becomes two mappings, role identifiers
are uint256 instead of bytes32 (DEFAULT_ADMIN_ROLE stays 0), the onlyRole check
is a require instead of a formatted revert string, events and ERC165 are
omitted. The constructor grants the default admin role to the deployer, as
every use of the abstract source contract does through _grantRole.
Natural @custom:key clauses state that only an admin of the role grants or
revokes, that only the account itself renounces, the membership effect, and
that no other (role, account) membership changes.
The verdicts below concern this model only. Complete-original executable
modeling remains an obligation; no full-source verification credit is claimed.
Model verdicts: constructor, hasRole, getRoleAdmin proved; grantRole, revokeRole,
renounceRole unknown (see obligations).
-/
namespace Solidity.Examples.Benchmark.Governance.AccessControl
def AccessControl : Contract := contract!{
  mapping(uint256 => mapping(address => bool)) private members;
  mapping(uint256 => uint256) private adminRole;
  ensures members[0][msg.sender];
  constructor() { members[0][msg.sender] = true; }
  ensures \result == members[role][account];
  function hasRole(uint256 role, address account) public view returns (bool) {
    return members[role][account];
  }
  ensures \result == adminRole[role];
  function getRoleAdmin(uint256 role) public view returns (uint256) {
    return adminRole[role];
  }
  ensures \old(members[adminRole[role]][msg.sender]) && members[role][account];
  ensures \forall uint256 r; \forall address a; (r != role || a != account) -> members[r][a] == \old(members[r][a]);
  function grantRole(uint256 role, address account) public {
    require(members[adminRole[role]][msg.sender]);
    if (!members[role][account]) { members[role][account] = true; }
  }
  ensures \old(members[adminRole[role]][msg.sender]) && !members[role][account];
  ensures \forall uint256 r; \forall address a; (r != role || a != account) -> members[r][a] == \old(members[r][a]);
  function revokeRole(uint256 role, address account) public {
    require(members[adminRole[role]][msg.sender]);
    if (members[role][account]) { members[role][account] = false; }
  }
  ensures account == msg.sender && !members[role][account];
  ensures \forall uint256 r; \forall address a; (r != role || a != account) -> members[r][a] == \old(members[r][a]);
  function renounceRole(uint256 role, address account) public {
    require(account == msg.sender);
    if (members[role][account]) { members[role][account] = false; }
  }
}
local instance : InContract := ⟨AccessControl⟩
open scoped Scoped
/-- `@custom:key` obligation for `constructor`. -/
theorem spec_constructor : ⊢ spec!{ constructor } := by
  sol_auto
/-- `@custom:key` obligation for `hasRole`. -/
theorem spec_hasRole : ⊢ spec!{ hasRole } := by
  sol_auto
/-- `@custom:key` obligation for `getRoleAdmin`. -/
theorem spec_getRoleAdmin : ⊢ spec!{ getRoleAdmin } := by
  sol_auto
/-- Unknown: without the frame clause `sol_auto` proves `grantRole`. With it the
leaf keeps `∀ r a, r ≠ role ∨ a ≠ account → (find(storage, members[r][a]) ↔
find(old, members[r][a]))` over `save(storage, members[role][account], _)`:
the quantified two-key read-over-save frame is missing from the leaf closer. -/
def grantRole_obligation := spec!{ grantRole }
/-- Unknown: without the frame clause `sol_auto` proves `revokeRole`. With it the
leaf keeps `∀ r a, r ≠ role ∨ a ≠ account → (find(storage, members[r][a]) ↔
find(old, members[r][a]))` over `save(storage, members[role][account], _)`:
the quantified two-key read-over-save frame is missing from the leaf closer. -/
def revokeRole_obligation := spec!{ revokeRole }
/-- Unknown: without the frame clause `sol_auto` proves `renounceRole`. With it the
leaf keeps `∀ r a, r ≠ role ∨ a ≠ account → (find(storage, members[r][a]) ↔
find(old, members[r][a]))` over `save(storage, members[role][account], _)`:
the quantified two-key read-over-save frame is missing from the leaf closer. -/
def renounceRole_obligation := spec!{ renounceRole }
end Solidity.Examples.Benchmark.Governance.AccessControl
