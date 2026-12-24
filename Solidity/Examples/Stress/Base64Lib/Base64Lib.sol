// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// @title Base64 (RFC 4648, section 4) over `bytes memory`, with a small owned
/// registry of encoded texts.
contract Base64Lib {
    bytes internal constant TABLE = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    bytes1 internal constant PAD = "=";
    uint256 internal constant HARD_LIMIT = 24576;

    address public owner;
    uint256 public maxInput;
    bool public paused;
    uint256 public count;
    mapping(uint256 => string) internal texts;
    mapping(uint256 => address) public authorOf;

    event OwnershipTransferred(address indexed previousOwner, address indexed newOwner);
    event MaxInputChanged(uint256 previousMax, uint256 newMax);
    event PausedSet(bool paused);
    event Published(uint256 indexed id, address indexed author, uint256 length);

    error NotOwner(address caller);
    error ZeroOwner();
    error LimitTooHigh(uint256 requested);
    error IsPaused();
    error InputTooLong(uint256 length, uint256 max);
    error UnknownId(uint256 id);
    error BadLength(uint256 length);
    error BadCharacter(bytes1 character);

    modifier onlyOwner() {
        if (msg.sender != owner) revert NotOwner(msg.sender);
        _;
    }

    modifier whenNotPaused() {
        if (paused) revert IsPaused();
        _;
    }

    /// @custom:key ensures owner == msg.sender && maxInput == initialMax && count == 0
    /// @custom:key ensures !paused && initialMax <= 24576
    constructor(uint256 initialMax) {
        if (initialMax > HARD_LIMIT) revert LimitTooHigh(initialMax);
        owner = msg.sender;
        maxInput = initialMax;
        emit OwnershipTransferred(address(0), msg.sender);
    }

    /// @custom:key ensures \old(owner) == msg.sender && newOwner != 0 && owner == newOwner
    /// @custom:key assignable owner
    function transferOwnership(address newOwner) external onlyOwner {
        if (newOwner == address(0)) revert ZeroOwner();
        emit OwnershipTransferred(owner, newOwner);
        owner = newOwner;
    }

    /// @custom:key ensures owner == msg.sender && newMax <= 24576 && maxInput == newMax
    /// @custom:key assignable maxInput
    function setMaxInput(uint256 newMax) external onlyOwner {
        if (newMax > HARD_LIMIT) revert LimitTooHigh(newMax);
        emit MaxInputChanged(maxInput, newMax);
        maxInput = newMax;
    }

    /// @custom:key ensures owner == msg.sender && paused == value
    /// @custom:key assignable paused
    function setPaused(bool value) external onlyOwner {
        paused = value;
        emit PausedSet(value);
    }

    /// @notice Length of the padded encoding of `n` bytes, `4 * ceil(n / 3)`.
    /// @custom:key ensures n % 3 == 0 -> \result == 4 * (n / 3)
    /// @custom:key ensures n % 3 != 0 -> \result == 4 * (n / 3 + 1)
    function encodedLength(uint256 n) public pure returns (uint256) {
        return 4 * ((n + 2) / 3);
    }

    /// @notice The padded Base64 text of `data`.
    function encode(bytes memory data) public pure returns (string memory) {
        uint256 n = data.length;
        bytes memory table = TABLE;
        bytes memory out = new bytes(encodedLength(n));
        uint256 full = n - n % 3;
        uint256 i = 0;
        uint256 j = 0;
        unchecked {
            while (i < full) {
                uint256 w = (uint256(uint8(data[i])) << 16)
                    | (uint256(uint8(data[i + 1])) << 8)
                    | uint256(uint8(data[i + 2]));
                out[j] = table[(w >> 18) & 63];
                out[j + 1] = table[(w >> 12) & 63];
                out[j + 2] = table[(w >> 6) & 63];
                out[j + 3] = table[w & 63];
                i += 3;
                j += 4;
            }
        }
        if (n - full == 1) {
            uint256 a = uint256(uint8(data[full]));
            out[j] = table[a >> 2];
            out[j + 1] = table[(a & 3) << 4];
            out[j + 2] = PAD;
            out[j + 3] = PAD;
        } else if (n - full == 2) {
            uint256 b = (uint256(uint8(data[full])) << 8) | uint256(uint8(data[full + 1]));
            out[j] = table[b >> 10];
            out[j + 1] = table[(b >> 4) & 63];
            out[j + 2] = table[(b & 15) << 2];
            out[j + 3] = PAD;
        }
        return string(out);
    }

    /// @notice The 6-bit value of an alphabet character; reverts on any other.
    /// @custom:key ensures \result < 64
    /// @custom:key ensures c >= 65 && c <= 90 -> \result == c - 65
    /// @custom:key ensures c >= 97 && c <= 122 -> \result == c - 71
    /// @custom:key ensures c >= 48 && c <= 57 -> \result == c + 4
    /// @custom:key ensures c == 43 -> \result == 62
    /// @custom:key ensures c == 47 -> \result == 63
    function sextet(uint8 c) public pure returns (uint256) {
        if (c >= 65 && c <= 90) return uint256(c) - 65;
        if (c >= 97 && c <= 122) return uint256(c) - 71;
        if (c >= 48 && c <= 57) return uint256(c) + 4;
        if (c == 43) return 62;
        if (c == 47) return 63;
        revert BadCharacter(bytes1(c));
    }

    /// @notice The bytes that the padded Base64 `text` stands for. Reverts on a length
    /// that 4 does not divide, a character outside the alphabet and a misplaced `=`.
    /// Unused low bits of the last character are ignored: "Zh==" decodes as "Zg==".
    function decode(string memory text) public pure returns (bytes memory) {
        bytes memory src = bytes(text);
        uint256 m = src.length;
        if (m % 4 != 0) revert BadLength(m);
        if (m == 0) return new bytes(0);
        uint256 pad = 0;
        if (src[m - 1] == PAD) pad = src[m - 2] == PAD ? 2 : 1;
        bytes memory out = new bytes(m / 4 * 3 - pad);
        uint256 k = 0;
        for (uint256 i = 0; i < m; i += 4) {
            uint256 left = i + 4 == m ? 4 - pad : 4;
            uint256 w = (sextet(uint8(src[i])) << 18) | (sextet(uint8(src[i + 1])) << 12);
            if (left > 2) w |= sextet(uint8(src[i + 2])) << 6;
            if (left > 3) w |= sextet(uint8(src[i + 3]));
            out[k++] = bytes1(uint8(w >> 16));
            if (left > 2) out[k++] = bytes1(uint8((w >> 8) & 255));
            if (left > 3) out[k++] = bytes1(uint8(w & 255));
        }
        return out;
    }

    /// @notice Store the encoding of `data` under the next id.
    /// @custom:key ensures !\old(paused)
    /// @custom:key ensures \result == \old(count) && count == \old(count) + 1
    /// @custom:key ensures authorOf[\result] == msg.sender
    /// @custom:key ensures owner == \old(owner) && maxInput == \old(maxInput) && paused == \old(paused)
    function publish(bytes memory data) external whenNotPaused returns (uint256 id) {
        if (data.length > maxInput) revert InputTooLong(data.length, maxInput);
        id = count++;
        texts[id] = encode(data);
        authorOf[id] = msg.sender;
        emit Published(id, msg.sender, data.length);
    }

    /// @notice The text stored under `id`.
    function textOf(uint256 id) external view returns (string memory) {
        if (id >= count) revert UnknownId(id);
        return texts[id];
    }
}
