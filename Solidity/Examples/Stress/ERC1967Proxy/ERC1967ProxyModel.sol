// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// The UUPS compatibility check of ERC-1822: an implementation names the slot it is upgraded through.
interface IProxiable {
    function proxiableUUID() external view returns (bytes32);
}

/// An upgradeable proxy: the ERC-1967 slots, a UUPS-compatible upgrade, a two-step admin,
/// an allow list of implementations and a one-way switch that ends upgrades.
/// @custom:key invariant _admin != address(0)
contract ERC1967Proxy {
    /// keccak256("eip1967.proxy.implementation") - 1
    bytes32 internal constant IMPLEMENTATION_SLOT =
        0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc;
    /// keccak256("eip1967.proxy.admin") - 1
    bytes32 internal constant ADMIN_SLOT =
        0xb53127684a568b3173ae13b9f8a6016e243e63b6e8ee1178d6a717850b5d6103;

    address private _pendingAdmin;
    bool private _frozen;
    uint256 private _upgradeCount;
    mapping(address => bool) private _approved;
    address private _implementation; // CHANGED: the word at IMPLEMENTATION_SLOT
    address private _admin; // CHANGED: the word at ADMIN_SLOT

    event Upgraded(address indexed implementation);
    event AdminChanged(address previousAdmin, address newAdmin);
    event AdminProposed(address indexed pendingAdmin);
    event ImplementationApproval(address indexed implementation, bool approved);
    event UpgradesFrozen(uint256 upgradeCount);

    error NotAdmin(address caller);
    error NotPendingAdmin(address caller);
    error ZeroAddress();
    error UpgradesAreFrozen();
    error NotApproved(address implementation);
    error NotAContract(address implementation);
    error NotProxiable(address implementation);
    error UnsupportedProxiableUUID(bytes32 slot);
    error NonPayable();

    modifier onlyAdmin() {
        if (msg.sender != _getAdmin()) revert NotAdmin(msg.sender);
        _;
    }

    modifier whenNotFrozen() {
        if (_frozen) revert UpgradesAreFrozen();
        _;
    }

    /// @custom:key ensures admin_ != address(0) && _admin == admin_ && _implementation == implementation_
    /// @custom:key ensures _approved[implementation_] && _upgradeCount == 1 && _pendingAdmin == address(0) && !_frozen
    constructor(address implementation_, address admin_) payable { // CHANGED: no setup data
        if (admin_ == address(0)) revert ZeroAddress();
        _setAdmin(admin_);
        emit AdminChanged(address(0), admin_);
        _approved[implementation_] = true;
        _upgradeTo(implementation_); // CHANGED: was _upgradeToAndCall(implementation_, data)
        if (msg.value > 0) revert NonPayable(); // CHANGED: from _upgradeToAndCall
    }

    // CHANGED: fallback and receive are left out, with _delegate

    /// @custom:key ensures \result == _implementation
    /// @custom:key assignable \nothing
    function implementation() external view returns (address) {
        return _getImplementation();
    }

    /// @custom:key ensures \result == _admin
    /// @custom:key assignable \nothing
    function admin() external view returns (address) {
        return _getAdmin();
    }

    /// @custom:key ensures \result == _pendingAdmin
    /// @custom:key assignable \nothing
    function pendingAdmin() external view returns (address) {
        return _pendingAdmin;
    }

    /// @custom:key ensures \result == _upgradeCount
    /// @custom:key assignable \nothing
    function upgradeCount() external view returns (uint256) {
        return _upgradeCount;
    }

    /// @custom:key ensures \result == _frozen
    /// @custom:key assignable \nothing
    function frozen() external view returns (bool) {
        return _frozen;
    }

    /// @custom:key ensures \result == _approved[implementation_]
    /// @custom:key assignable \nothing
    function isApproved(address implementation_) external view returns (bool) {
        return _approved[implementation_];
    }

    /// @custom:key ensures msg.sender == \old(_admin) && newAdmin != address(0) && _pendingAdmin == newAdmin
    /// @custom:key assignable _pendingAdmin
    function proposeAdmin(address newAdmin) external onlyAdmin {
        if (newAdmin == address(0)) revert ZeroAddress();
        _pendingAdmin = newAdmin;
        emit AdminProposed(newAdmin);
    }

    /// @custom:key requires msg.sender != address(0)
    /// @custom:key ensures msg.sender == \old(_pendingAdmin) && _admin == msg.sender && _pendingAdmin == address(0)
    /// @custom:key assignable _admin, _pendingAdmin
    function acceptAdmin() external {
        if (msg.sender != _pendingAdmin) revert NotPendingAdmin(msg.sender);
        emit AdminChanged(_getAdmin(), msg.sender);
        delete _pendingAdmin;
        _setAdmin(msg.sender);
    }

    /// @custom:key ensures msg.sender == \old(_admin) && implementation_ != address(0) && _approved[implementation_] == approved
    /// @custom:key assignable _approved[implementation_]
    function setApproval(address implementation_, bool approved) external onlyAdmin {
        if (implementation_ == address(0)) revert ZeroAddress();
        _approved[implementation_] = approved;
        emit ImplementationApproval(implementation_, approved);
    }

    /// @custom:key ensures msg.sender == \old(_admin) && !\old(_frozen) && _frozen
    /// @custom:key assignable _frozen
    function freezeUpgrades() external onlyAdmin whenNotFrozen {
        _frozen = true;
        emit UpgradesFrozen(_upgradeCount);
    }

    /// @custom:key ensures msg.sender == \old(_admin) && !\old(_frozen) && _approved[newImplementation] && _implementation == newImplementation
    /// @custom:key assignable _implementation, _upgradeCount
    function upgradeTo(address newImplementation) external onlyAdmin whenNotFrozen {
        _checkProxiable(newImplementation);
        _upgradeTo(newImplementation);
    }

    /// @custom:key ensures msg.sender == \old(_admin) && !\old(_frozen) && _approved[newImplementation] && _implementation == newImplementation
    /// @custom:key assignable _implementation, _upgradeCount
    function upgradeToAndCall(address newImplementation, bytes calldata data)
        external payable onlyAdmin whenNotFrozen
    {
        _checkProxiable(newImplementation);
        _upgradeToAndCall(newImplementation, data);
    }

    /// The new implementation must answer the ERC-1967 implementation slot, or it could brick the proxy.
    function _checkProxiable(address newImplementation) internal view {
        try IProxiable(newImplementation).proxiableUUID() returns (bytes32 slot) {
            if (slot != IMPLEMENTATION_SLOT) revert UnsupportedProxiableUUID(slot);
        } catch {
            revert NotProxiable(newImplementation);
        }
    }

    function _upgradeTo(address newImplementation) internal {
        if (!_approved[newImplementation]) revert NotApproved(newImplementation);
        _setImplementation(newImplementation);
        unchecked { _upgradeCount++; }
        emit Upgraded(newImplementation);
    }

    function _upgradeToAndCall(address newImplementation, bytes memory data) internal {
        _upgradeTo(newImplementation);
        if (data.length > 0) {
            revert(); // CHANGED: the setup delegatecall is not modelled
        } else if (msg.value > 0) {
            revert NonPayable();
        }
    }

    function _getImplementation() internal view returns (address impl) {
        impl = _implementation; // CHANGED: was sload
    }

    function _setImplementation(address newImplementation) internal {
        // CHANGED: the code.length check is left out
        _implementation = newImplementation; // CHANGED: was sstore
    }

    function _getAdmin() internal view returns (address adm) {
        adm = _admin; // CHANGED: was sload
    }

    function _setAdmin(address newAdmin) internal {
        _admin = newAdmin; // CHANGED: was sstore
    }
}
