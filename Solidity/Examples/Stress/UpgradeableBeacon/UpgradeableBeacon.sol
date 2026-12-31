// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

/// What a proxy needs of its beacon (EIP-1967, "Beacon contract address").
interface IBeacon {
    function implementation() external view returns (address);
}

/// The beacon: one storage word names the code every attached proxy runs.
contract UpgradeableBeacon is IBeacon {
    address private _implementation;
    address private _owner;
    address private _pendingOwner;
    uint256 private _version;

    event Upgraded(address indexed implementation, uint256 version);
    event OwnershipTransferStarted(address indexed previousOwner, address indexed newOwner);
    event OwnershipTransferred(address indexed previousOwner, address indexed newOwner);

    error BeaconInvalidImplementation(address implementation);
    error BeaconUnauthorizedAccount(address account);
    error BeaconInvalidOwner(address owner);

    modifier onlyOwner() {
        if (msg.sender != _owner) revert BeaconUnauthorizedAccount(msg.sender);
        _;
    }

    /// @custom:key ensures _implementation == implementation_ && _owner == initialOwner
    /// @custom:key ensures initialOwner != address(0) && _pendingOwner == address(0) && _version == 1
    constructor(address implementation_, address initialOwner) {
        if (initialOwner == address(0)) revert BeaconInvalidOwner(address(0));
        _transferOwnership(initialOwner);
        _setImplementation(implementation_);
    }

    /// @custom:key ensures \result == _implementation
    /// @custom:key assignable \nothing
    function implementation() external view override returns (address) {
        return _implementation;
    }

    /// @custom:key ensures \result == _owner
    /// @custom:key assignable \nothing
    function owner() external view returns (address) {
        return _owner;
    }

    /// @custom:key ensures \result == _pendingOwner
    /// @custom:key assignable \nothing
    function pendingOwner() external view returns (address) {
        return _pendingOwner;
    }

    /// @custom:key ensures \result == _version
    /// @custom:key assignable \nothing
    function version() external view returns (uint256) {
        return _version;
    }

    /// @custom:key ensures msg.sender == \old(_owner) && _implementation == newImplementation
    /// @custom:key ensures \old(_version) < 115792089237316195423570985008687907853269984665640564039457584007913129639935 -> _version == \old(_version) + 1
    /// @custom:key ensures \old(_version) == 115792089237316195423570985008687907853269984665640564039457584007913129639935 -> _version == 0
    /// @custom:key assignable _implementation, _version
    function upgradeTo(address newImplementation) external onlyOwner {
        _setImplementation(newImplementation);
    }

    /// @custom:key ensures msg.sender == \old(_owner) && _pendingOwner == newOwner
    /// @custom:key assignable _pendingOwner
    function transferOwnership(address newOwner) external onlyOwner {
        _pendingOwner = newOwner;
        emit OwnershipTransferStarted(_owner, newOwner);
    }

    /// @custom:key ensures msg.sender == \old(_pendingOwner) && _owner == msg.sender && _pendingOwner == address(0)
    /// @custom:key assignable _owner, _pendingOwner
    function acceptOwnership() external {
        if (msg.sender != _pendingOwner) revert BeaconUnauthorizedAccount(msg.sender);
        _transferOwnership(msg.sender);
    }

    /// @custom:key ensures msg.sender == \old(_owner) && _owner == address(0) && _pendingOwner == address(0)
    /// @custom:key assignable _owner, _pendingOwner
    function renounceOwnership() external onlyOwner {
        _transferOwnership(address(0));
    }

    function _setImplementation(address newImplementation) private {
        if (newImplementation.code.length == 0) {
            revert BeaconInvalidImplementation(newImplementation);
        }
        _implementation = newImplementation;
        unchecked {
            // 2^256 upgrades are out of reach
            _version += 1;
        }
        emit Upgraded(newImplementation, _version);
    }

    function _transferOwnership(address newOwner) private {
        address previousOwner = _owner;
        delete _pendingOwner;
        _owner = newOwner;
        emit OwnershipTransferred(previousOwner, newOwner);
    }
}

/// The proxy: every call asks the beacon for the code, then runs it here.
contract BeaconProxy {
    address private immutable _beacon;

    event BeaconUpgraded(address indexed beacon);

    error ProxyInvalidBeacon(address beacon);
    error ProxyInvalidImplementation(address implementation);

    /// @custom:key ensures _beacon == beacon_
    constructor(address beacon_, bytes memory data) payable {
        if (beacon_.code.length == 0) revert ProxyInvalidBeacon(beacon_);
        address target = IBeacon(beacon_).implementation();
        if (target.code.length == 0) revert ProxyInvalidImplementation(target);
        _beacon = beacon_;
        emit BeaconUpgraded(beacon_);
        if (data.length > 0) {
            (bool ok, bytes memory reason) = target.delegatecall(data);
            if (!ok) {
                assembly {
                    revert(add(reason, 32), mload(reason))
                }
            }
        }
    }

    /// @custom:key ensures \result == _beacon
    /// @custom:key assignable \nothing
    function proxyBeacon() external view returns (address) {
        return _beacon;
    }

    /// @custom:key assignable \nothing
    function proxyImplementation() external view returns (address) {
        return _currentImplementation();
    }

    fallback() external payable {
        _delegate(_currentImplementation());
    }

    receive() external payable {
        _delegate(_currentImplementation());
    }

    function _currentImplementation() private view returns (address) {
        return IBeacon(_beacon).implementation();
    }

    function _delegate(address target) private {
        assembly {
            calldatacopy(0, 0, calldatasize())
            let ok := delegatecall(gas(), target, 0, calldatasize(), 0, 0)
            returndatacopy(0, 0, returndatasize())
            switch ok
            case 0 { revert(0, returndatasize()) }
            default { return(0, returndatasize()) }
        }
    }
}
