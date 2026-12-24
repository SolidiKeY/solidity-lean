// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

/// Typed structured data hashing and signing, written from the text of
/// EIP-712: encodeType, encodeData, hashStruct and the domain separator, for
/// atomic members, dynamic members, nested structs and arrays, with an order
/// book that authorizes, cancels and counts signed messages.
contract Eip712PinnedChain {
    struct Person {
        string name;
        address wallet;
    }

    struct Mail {
        Person from;
        Person to;
        string contents;
    }

    struct Item {
        address token;
        uint256 amount;
    }

    struct Order {
        address maker;
        Item deposit;
        Item[] wanted;
        uint256[] fees;
        uint64 expiry;
        bool partialFill;
        bytes32 salt;
    }

    bytes32 public constant DOMAIN_TYPEHASH =
        keccak256("EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)");
    bytes32 public constant PERSON_TYPEHASH = keccak256("Person(string name,address wallet)");
    bytes32 public constant MAIL_TYPEHASH =
        keccak256("Mail(Person from,Person to,string contents)Person(string name,address wallet)");
    bytes32 public constant ITEM_TYPEHASH = keccak256("Item(address token,uint256 amount)");
    bytes32 public constant ORDER_TYPEHASH = keccak256(
        "Order(address maker,Item deposit,Item[] wanted,uint256[] fees,uint64 expiry,bool partialFill,bytes32 salt)Item(address token,uint256 amount)"
    );
    uint256 private constant HALF_ORDER = 0x7fffffffffffffffffffffffffffffff5d576e7357a4501ddfe92f46681b20a0;

    uint256 private chainId;
    address public owner;
    bool public paused;
    bytes32 private nameHash;
    bytes32 private versionHash;
    uint256 private cachedChainId;
    bytes32 private cachedSeparator;
    mapping(address => uint256) public nonces;
    mapping(address => mapping(bytes32 => bool)) public spent;

    event DomainChanged(bytes32 nameHash, bytes32 versionHash);
    event OwnershipTransferred(address indexed previousOwner, address indexed newOwner);
    event OrderAuthorized(address indexed maker, bytes32 indexed orderHash);
    event OrderCancelled(address indexed maker, bytes32 indexed orderHash);
    event NonceUsed(address indexed account, uint256 nonce);
    event PausedSet(bool paused);

    error NotOwner(address caller);
    error ZeroOwner();
    error IsPaused();
    error Expired(uint256 expiry);
    error AlreadySpent(bytes32 orderHash);
    error BadSignature();

    modifier onlyOwner() {
        if (msg.sender != owner) revert NotOwner(msg.sender);
        _;
    }

    modifier whenActive() {
        if (paused) revert IsPaused();
        _;
    }

    /// @custom:key ensures owner == msg.sender && !paused
    constructor(string memory name_, string memory version_, uint256 chainId_) {
        chainId = chainId_;
        owner = msg.sender;
        _setDomain(name_, version_);
    }

    /// @custom:key ensures msg.sender == \old(owner) && owner == newOwner && newOwner != 0
    /// @custom:key assignable owner
    function transferOwnership(address newOwner) external onlyOwner {
        if (newOwner == address(0)) revert ZeroOwner();
        emit OwnershipTransferred(owner, newOwner);
        owner = newOwner;
    }

    /// @custom:key ensures msg.sender == owner && paused == paused_
    /// @custom:key assignable paused
    function setPaused(bool paused_) external onlyOwner {
        paused = paused_;
        emit PausedSet(paused_);
    }

    function setDomain(string calldata name_, string calldata version_) external onlyOwner {
        _setDomain(name_, version_);
    }

    function hashPerson(Person memory person) public pure returns (bytes32) {
        return keccak256(abi.encode(PERSON_TYPEHASH, keccak256(bytes(person.name)), person.wallet));
    }

    function hashMail(Mail memory mail) public pure returns (bytes32) {
        return keccak256(
            abi.encode(MAIL_TYPEHASH, hashPerson(mail.from), hashPerson(mail.to), keccak256(bytes(mail.contents)))
        );
    }

    function hashItem(address token, uint256 amount) public pure returns (bytes32) {
        return keccak256(abi.encode(ITEM_TYPEHASH, token, amount));
    }

    function hashItems(Item[] memory items) public pure returns (bytes32) {
        bytes32[] memory hashes = new bytes32[](items.length);
        for (uint256 i = 0; i < items.length; ) {
            hashes[i] = hashItem(items[i].token, items[i].amount);
            unchecked {
                ++i;
            }
        }
        return keccak256(abi.encodePacked(hashes));
    }

    function hashWords(uint256[] memory values) public pure returns (bytes32) {
        return keccak256(abi.encodePacked(values));
    }

    function hashOrder(Order memory order) public pure returns (bytes32) {
        return keccak256(
            abi.encode(
                ORDER_TYPEHASH,
                order.maker,
                hashItem(order.deposit.token, order.deposit.amount),
                hashItems(order.wanted),
                hashWords(order.fees),
                order.expiry,
                order.partialFill,
                order.salt
            )
        );
    }

    /// @custom:key ensures chainId == cachedChainId -> \result == cachedSeparator
    /// @custom:key assignable \nothing
    function domainSeparator() public view returns (bytes32) {
        return chainId == cachedChainId ? cachedSeparator : _buildSeparator();
    }

    /// @custom:key assignable \nothing
    function hashTypedData(bytes32 structHash) public view returns (bytes32) {
        return keccak256(abi.encodePacked(hex"1901", domainSeparator(), structHash));
    }

    /// @custom:key ensures s > 57896044618658097711785492504343953926418782139537452191302581570759080747168 -> \result == 0
    /// @custom:key assignable \nothing
    function recover(bytes32 digest, uint8 v, bytes32 r, bytes32 s) public pure returns (address) {
        if (uint256(s) > HALF_ORDER) return address(0);
        return ecrecover(digest, v, r, s);
    }

    function verifyMail(Mail memory mail, uint8 v, bytes32 r, bytes32 s) external view returns (bool) {
        address signer = recover(hashTypedData(hashMail(mail)), v, r, s);
        return signer != address(0) && signer == mail.from.wallet;
    }

    function authorize(Order memory order, uint8 v, bytes32 r, bytes32 s) external whenActive returns (bytes32 id) {
        if (block.timestamp > order.expiry) revert Expired(order.expiry);
        id = hashOrder(order);
        if (spent[order.maker][id]) revert AlreadySpent(id);
        address signer = recover(hashTypedData(id), v, r, s);
        if (signer == address(0) || signer != order.maker) revert BadSignature();
        spent[order.maker][id] = true;
        emit OrderAuthorized(order.maker, id);
    }

    /// @custom:key ensures !\old(spent[msg.sender][orderHash]) && spent[msg.sender][orderHash]
    /// @custom:key assignable spent[msg.sender][orderHash]
    function cancel(bytes32 orderHash) external {
        if (spent[msg.sender][orderHash]) revert AlreadySpent(orderHash);
        spent[msg.sender][orderHash] = true;
        emit OrderCancelled(msg.sender, orderHash);
    }

    /// @custom:key requires nonces[msg.sender] < 115792089237316195423570985008687907853269984665640564039457584007913129639935
    /// @custom:key ensures current == \old(nonces[msg.sender]) && nonces[msg.sender] == current + 1
    /// @custom:key assignable nonces[msg.sender]
    function useNonce() external whenActive returns (uint256 current) {
        unchecked {
            current = nonces[msg.sender];
            nonces[msg.sender] = current + 1;
        }
        emit NonceUsed(msg.sender, current);
    }

    function _setDomain(string memory name_, string memory version_) private {
        nameHash = keccak256(bytes(name_));
        versionHash = keccak256(bytes(version_));
        cachedChainId = chainId;
        cachedSeparator = _buildSeparator();
        emit DomainChanged(nameHash, versionHash);
    }

    function _buildSeparator() private view returns (bytes32) {
        return keccak256(abi.encode(DOMAIN_TYPEHASH, nameHash, versionHash, chainId, address(this)));
    }
}
