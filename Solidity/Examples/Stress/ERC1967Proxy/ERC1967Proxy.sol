// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// The UUPS compatibility check of ERC-1822: an implementation names the slot it is upgraded through.
interface IProxiable {
    function proxiableUUID() external view returns (bytes32);
}

/// An upgradeable proxy: the ERC-1967 slots, a UUPS-compatible upgrade, a two-step admin,
/// an allow list of implementations and a one-way switch that ends upgrades.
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

    constructor(address implementation_, address admin_, bytes memory data) payable {
        if (admin_ == address(0)) revert ZeroAddress();
        _setAdmin(admin_);
        emit AdminChanged(address(0), admin_);
        _approved[implementation_] = true;
        _upgradeToAndCall(implementation_, data);
    }

    fallback() external payable {
        _delegate(_getImplementation());
    }

    receive() external payable {
        _delegate(_getImplementation());
    }

    function implementation() external view returns (address) {
        return _getImplementation();
    }

    function admin() external view returns (address) {
        return _getAdmin();
    }

    function pendingAdmin() external view returns (address) {
        return _pendingAdmin;
    }

    function upgradeCount() external view returns (uint256) {
        return _upgradeCount;
    }

    function frozen() external view returns (bool) {
        return _frozen;
    }

    function isApproved(address implementation_) external view returns (bool) {
        return _approved[implementation_];
    }

    function proposeAdmin(address newAdmin) external onlyAdmin {
        if (newAdmin == address(0)) revert ZeroAddress();
        _pendingAdmin = newAdmin;
        emit AdminProposed(newAdmin);
    }

    function acceptAdmin() external {
        if (msg.sender != _pendingAdmin) revert NotPendingAdmin(msg.sender);
        emit AdminChanged(_getAdmin(), msg.sender);
        delete _pendingAdmin;
        _setAdmin(msg.sender);
    }

    function setApproval(address implementation_, bool approved) external onlyAdmin {
        if (implementation_ == address(0)) revert ZeroAddress();
        _approved[implementation_] = approved;
        emit ImplementationApproval(implementation_, approved);
    }

    function freezeUpgrades() external onlyAdmin whenNotFrozen {
        _frozen = true;
        emit UpgradesFrozen(_upgradeCount);
    }

    function upgradeTo(address newImplementation) external onlyAdmin whenNotFrozen {
        _checkProxiable(newImplementation);
        _upgradeTo(newImplementation);
    }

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
            (bool ok, bytes memory ret) = newImplementation.delegatecall(data);
            if (!ok) assembly { revert(add(ret, 32), mload(ret)) }
        } else if (msg.value > 0) {
            revert NonPayable();
        }
    }

    function _getImplementation() internal view returns (address impl) {
        assembly { impl := sload(IMPLEMENTATION_SLOT) }
    }

    function _setImplementation(address newImplementation) internal {
        if (newImplementation.code.length == 0) revert NotAContract(newImplementation);
        assembly { sstore(IMPLEMENTATION_SLOT, newImplementation) }
    }

    function _getAdmin() internal view returns (address adm) {
        assembly { adm := sload(ADMIN_SLOT) }
    }

    function _setAdmin(address newAdmin) internal {
        assembly { sstore(ADMIN_SLOT, newAdmin) }
    }

    /// Forwards the calldata to `impl` in the proxy's storage and returns or reverts with its answer.
    function _delegate(address impl) internal {
        assembly {
            calldatacopy(0, 0, calldatasize())
            let ok := delegatecall(gas(), impl, 0, calldatasize(), 0, 0)
            returndatacopy(0, 0, returndatasize())
            switch ok
            case 0 { revert(0, returndatasize()) }
            default { return(0, returndatasize()) }
        }
    }
}
