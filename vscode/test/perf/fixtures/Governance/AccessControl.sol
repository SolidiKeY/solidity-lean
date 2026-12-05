// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Governance/AccessControl.lean
pragma solidity 0.8.34;

// Local Contract definition AccessControl at source line 24
contract AccessControl {

  mapping(uint256 => mapping(address => bool)) private members;
  mapping(uint256 => uint256) private adminRole;
// Lean specification: ensures members[0][msg.sender];
  constructor() { members[0][msg.sender] = true; }
// Lean specification: ensures \result == members[role][account];
  function hasRole(uint256 role, address account) public view returns (bool) {
    return members[role][account];
  }
// Lean specification: ensures \result == adminRole[role];
  function getRoleAdmin(uint256 role) public view returns (uint256) {
    return adminRole[role];
  }
// Lean specification: ensures \old(members[adminRole[role]][msg.sender]) && members[role][account];
// Lean specification: ensures \forall uint256 r; \forall address a; (r != role || a != account) -> members[r][a] == \old(members[r][a]);
  function grantRole(uint256 role, address account) public {
    require(members[adminRole[role]][msg.sender]);
    if (!members[role][account]) { members[role][account] = true; }
  }
// Lean specification: ensures \old(members[adminRole[role]][msg.sender]) && !members[role][account];
// Lean specification: ensures \forall uint256 r; \forall address a; (r != role || a != account) -> members[r][a] == \old(members[r][a]);
  function revokeRole(uint256 role, address account) public {
    require(members[adminRole[role]][msg.sender]);
    if (members[role][account]) { members[role][account] = false; }
  }
// Lean specification: ensures account == msg.sender && !members[role][account];
// Lean specification: ensures \forall uint256 r; \forall address a; (r != role || a != account) -> members[r][a] == \old(members[r][a]);
  function renounceRole(uint256 role, address account) public {
    require(account == msg.sender);
    if (members[role][account]) { members[role][account] = false; }
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfHasRole(uint256 role, address account) public view returns (bool) { return hasRole(role, account); }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract AccessControlEditorLiterals is AccessControl {
  function hasDefaultAdminRoleForEditor(address account) external view returns (bool) {
    return hasRole(0, account);
  }
}
