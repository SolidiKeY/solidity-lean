// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

/// Deploys EIP-1167 minimal proxies of approved implementations, at CREATE2
/// addresses that can be predicted before the deployment.
contract ClonesFactory {
    address public owner;
    address public pendingOwner;
    bool public paused;
    uint256 public creationFee;
    uint256 public cloneCount;
    mapping(address => bool) public isImplementation;
    mapping(bytes32 => address) public cloneOf;
    mapping(address => address) public implementationOf;

    event OwnershipTransferStarted(address indexed previousOwner, address indexed newOwner);
    event OwnershipTransferred(address indexed previousOwner, address indexed newOwner);
    event PausedSet(bool paused);
    event CreationFeeSet(uint256 fee);
    event ImplementationSet(address indexed implementation, bool approved);
    event CloneCreated(address indexed implementation, address indexed clone, bytes32 salt);
    event FeesWithdrawn(address indexed to, uint256 amount);

    error NotOwner(address caller);
    error NotPendingOwner(address caller);
    error IsPaused();
    error ZeroAddress();
    error UnknownImplementation(address implementation);
    error SaltAlreadyUsed(bytes32 salt);
    error WrongFee(uint256 sent, uint256 expected);
    error DeploymentFailed();
    error InitializationFailed();
    error WithdrawalFailed();

    modifier onlyOwner() {
        if (msg.sender != owner) revert NotOwner(msg.sender);
        _;
    }

    modifier whenNotPaused() {
        if (paused) revert IsPaused();
        _;
    }

    /// @custom:key ensures owner == initialOwner && owner != address(0) && pendingOwner == address(0)
    /// @custom:key ensures creationFee == fee && cloneCount == 0 && !paused
    /// @custom:key ensures \forall address a; !isImplementation[a] && implementationOf[a] == address(0)
    /// @custom:key ensures \forall uint s; cloneOf[s] == address(0)
    constructor(address initialOwner, uint256 fee) {
        if (initialOwner == address(0)) revert ZeroAddress();
        owner = initialOwner;
        creationFee = fee;
        emit OwnershipTransferred(address(0), initialOwner);
    }

    /// @custom:key ensures msg.sender == \old(owner) && pendingOwner == newOwner
    /// @custom:key assignable pendingOwner
    function transferOwnership(address newOwner) external onlyOwner {
        pendingOwner = newOwner;
        emit OwnershipTransferStarted(owner, newOwner);
    }

    /// @custom:key ensures msg.sender == \old(pendingOwner) && owner == msg.sender && pendingOwner == address(0)
    /// @custom:key assignable owner, pendingOwner
    function acceptOwnership() external {
        if (msg.sender != pendingOwner) revert NotPendingOwner(msg.sender);
        emit OwnershipTransferred(owner, msg.sender);
        owner = msg.sender;
        delete pendingOwner;
    }

    /// @custom:key ensures msg.sender == \old(owner) && paused == value
    /// @custom:key assignable paused
    function setPaused(bool value) external onlyOwner {
        paused = value;
        emit PausedSet(value);
    }

    /// @custom:key ensures msg.sender == \old(owner) && creationFee == fee
    /// @custom:key assignable creationFee
    function setCreationFee(uint256 fee) external onlyOwner {
        creationFee = fee;
        emit CreationFeeSet(fee);
    }

    /// @custom:key ensures msg.sender == \old(owner) && implementation != address(0)
    /// @custom:key ensures isImplementation[implementation] == approved
    /// @custom:key assignable isImplementation[implementation]
    function setImplementation(address implementation, bool approved) external onlyOwner {
        if (implementation == address(0)) revert ZeroAddress();
        isImplementation[implementation] = approved;
        emit ImplementationSet(implementation, approved);
    }

    /// @custom:key ensures msg.sender == \old(owner) && to != address(0)
    /// @custom:key assignable \nothing
    function withdrawFees(address payable to) external onlyOwner {
        if (to == address(0)) revert ZeroAddress();
        uint256 amount = address(this).balance;
        (bool ok, ) = to.call{value: amount}("");
        if (!ok) revert WithdrawalFailed();
        emit FeesWithdrawn(to, amount);
    }

    /// @custom:key ensures !\old(paused) && \old(isImplementation[implementation]) && msg.value == \old(creationFee)
    /// @custom:key ensures \result != address(0) && implementationOf[\result] == implementation
    /// @custom:key assignable cloneCount, implementationOf[*]
    function clone(address implementation) external payable whenNotPaused returns (address instance) {
        _checkRequest(implementation, 1);
        bytes memory code = _initCode(implementation);
        assembly ("memory-safe") {
            instance := create(0, add(code, 0x20), mload(code))
        }
        if (instance == address(0)) revert DeploymentFailed();
        implementationOf[instance] = implementation;
        unchecked { ++cloneCount; }
        emit CloneCreated(implementation, instance, 0);
    }

    /// @custom:key ensures !\old(paused) && \old(isImplementation[implementation]) && msg.value == \old(creationFee)
    /// @custom:key ensures \old(cloneOf[salt]) == address(0) && \result != address(0)
    /// @custom:key ensures cloneOf[salt] == \result && implementationOf[\result] == implementation
    /// @custom:key assignable cloneCount, cloneOf[salt], implementationOf[*]
    function cloneDeterministic(address implementation, bytes32 salt)
        external payable whenNotPaused returns (address instance)
    {
        _checkRequest(implementation, 1);
        instance = _deploy(implementation, salt);
    }

    /// @custom:key ensures \old(cloneOf[salt]) == address(0) && cloneOf[salt] == \result && \result != address(0)
    function cloneAndInitialize(address implementation, bytes32 salt, bytes calldata data)
        external payable whenNotPaused returns (address instance)
    {
        _checkRequest(implementation, 1);
        instance = _deploy(implementation, salt);
        (bool ok, ) = instance.call(data);
        if (!ok) revert InitializationFailed();
    }

    /// @custom:key ensures !\old(paused) && \old(isImplementation[implementation])
    /// @custom:key ensures \forall uint k; k < salts.length -> cloneOf[salts[k]] != address(0)
    function cloneBatch(address implementation, bytes32[] calldata salts) external payable whenNotPaused {
        _checkRequest(implementation, salts.length);
        /// @custom:key invariant i <= salts.length
        /// @custom:key invariant \forall uint k; k < i -> cloneOf[salts[k]] != address(0)
        /// @custom:key decreases salts.length - i
        for (uint256 i = 0; i < salts.length; ) {
            _deploy(implementation, salts[i]);
            unchecked { ++i; }
        }
    }

    /// @custom:key assignable \nothing
    function predictDeterministicAddress(address implementation, bytes32 salt)
        public view returns (address)
    {
        bytes32 codeHash = keccak256(_initCode(implementation));
        return address(uint160(uint256(keccak256(
            abi.encodePacked(bytes1(0xff), address(this), salt, codeHash)))));
    }

    /// @custom:key ensures \result <-> implementationOf[account] != address(0)
    /// @custom:key assignable \nothing
    function isClone(address account) external view returns (bool) {
        return implementationOf[account] != address(0);
    }

    /// @custom:key ensures isImplementation[implementation] && msg.value == creationFee * count
    /// @custom:key assignable \nothing
    function _checkRequest(address implementation, uint256 count) internal {
        if (!isImplementation[implementation]) revert UnknownImplementation(implementation);
        uint256 expected = creationFee * count;
        if (msg.value != expected) revert WrongFee(msg.value, expected);
    }

    /// EIP-1167: creation code that returns the 45-byte proxy runtime.
    function _initCode(address implementation) internal pure returns (bytes memory) {
        return abi.encodePacked(
            hex"3d602d80600a3d3981f3363d3d373d3d3d363d73",
            implementation,
            hex"5af43d82803e903d91602b57fd5bf3"
        );
    }

    /// @custom:key ensures \old(cloneOf[salt]) == address(0) && cloneOf[salt] == \result && \result != address(0)
    function _deploy(address implementation, bytes32 salt) internal returns (address instance) {
        if (cloneOf[salt] != address(0)) revert SaltAlreadyUsed(salt);
        bytes memory code = _initCode(implementation);
        assembly ("memory-safe") {
            instance := create2(0, add(code, 0x20), mload(code), salt)
        }
        if (instance == address(0)) revert DeploymentFailed();
        cloneOf[salt] = instance;
        implementationOf[instance] = implementation;
        unchecked { ++cloneCount; }
        emit CloneCreated(implementation, instance, salt);
    }
}
