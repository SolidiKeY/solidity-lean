// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// @notice The value does not fit in the requested number of hexadecimal digits.
error InsufficientHexLength(uint256 value, uint256 digits);
/// @notice The character at `index` is not a decimal digit.
error InvalidDigit(uint256 index);
/// @notice An empty string is no number.
error EmptyNumber();
/// @notice Only the owner may call.
error NotOwner(address caller);

/// @title Conversions between numbers and their text, and string equality.
library Text {
    bytes16 private constant ALPHABET = "0123456789abcdef";
    uint256 private constant ADDRESS_DIGITS = 40;

    /// @notice How many decimal digits `value` has; zero has one.
    function decimalLength(uint256 value) internal pure returns (uint256) {
        uint256 rest = value;
        uint256 digits = 1;
        unchecked {
            /// @custom:key invariant rest <= value && digits >= 1 && digits - 1 <= value - rest && (digits == 1 || value >= 10)
            /// @custom:key decreases rest
            while (rest >= 10) {
                rest /= 10;
                digits++;
            }
        }
        return digits;
    }

    /// @notice How many hexadecimal digits `value` has; zero has one.
    function hexLength(uint256 value) internal pure returns (uint256) {
        uint256 rest = value;
        uint256 digits = 1;
        unchecked {
            /// @custom:key invariant rest <= value && digits >= 1 && digits - 1 <= value - rest && (digits == 1 || value >= 16)
            /// @custom:key decreases rest
            while (rest >= 16) {
                rest >>= 4;
                digits++;
            }
        }
        return digits;
    }

    /// @notice The absolute value; `type(int256).min` has one as a `uint256`.
    function magnitude(int256 value) internal pure returns (uint256) {
        unchecked {
            return uint256(value < 0 ? -value : value);
        }
    }

    /// @notice The decimal digits of `value`, most significant first.
    function toString(uint256 value) internal pure returns (string memory) {
        uint256 cursor = decimalLength(value);
        bytes memory buffer = new bytes(cursor);
        unchecked {
            /// @custom:key invariant cursor <= buffer.length
            /// @custom:key decreases cursor
            while (cursor != 0) {
                cursor--;
                buffer[cursor] = bytes1(uint8(48 + value % 10));
                value /= 10;
            }
        }
        return string(buffer);
    }

    /// @notice The decimal digits of `value`, after a `-` if it is negative.
    function toString(int256 value) internal pure returns (string memory) {
        string memory digits = toString(magnitude(value));
        if (value >= 0) {
            return digits;
        }
        return string.concat("-", digits);
    }

    /// @notice `0x` and exactly `digits` hexadecimal digits.
    function toHexString(uint256 value, uint256 digits) internal pure returns (string memory) {
        bytes memory buffer = new bytes(digits + 2);
        buffer[0] = "0";
        buffer[1] = "x";
        uint256 rest = value;
        uint256 cursor = digits + 2;
        /// @custom:key invariant cursor >= 2 && cursor <= buffer.length && buffer.length == digits + 2
        /// @custom:key decreases cursor
        while (cursor > 2) {
            cursor--;
            buffer[cursor] = ALPHABET[rest & 0xf];
            rest >>= 4;
        }
        if (rest != 0) {
            revert InsufficientHexLength(value, digits);
        }
        return string(buffer);
    }

    /// @notice `0x` and as many hexadecimal digits as `value` has.
    function toHexString(uint256 value) internal pure returns (string memory) {
        return toHexString(value, hexLength(value));
    }

    /// @notice `0x` and the forty digits of an address, not checksummed.
    function toHexString(address account) internal pure returns (string memory) {
        return toHexString(uint256(uint160(account)), ADDRESS_DIGITS);
    }

    /// @notice Whether two strings hold the same bytes.
    function equal(string memory a, string memory b) internal pure returns (bool) {
        return bytes(a).length == bytes(b).length && keccak256(bytes(a)) == keccak256(bytes(b));
    }

    /// @notice The number that decimal `text` spells.
    function parse(string memory text) internal pure returns (uint256) {
        bytes memory input = bytes(text);
        if (input.length == 0) {
            revert EmptyNumber();
        }
        uint256 value = 0;
        /// @custom:key invariant i <= input.length
        /// @custom:key decreases input.length - i
        for (uint256 i = 0; i < input.length; i++) {
            uint8 char = uint8(input[i]);
            if (char < 48 || char > 57) {
                revert InvalidDigit(i);
            }
            value = value * 10 + (char - 48);
        }
        return value;
    }
}

/// @title The library as a service, with labels that its owner gives to numbers.
contract StringsLib {
    using Text for uint256;
    using Text for int256;
    using Text for address;
    using Text for string;

    address public owner;
    uint256 public labelCount;
    mapping(uint256 => string) private labels;
    mapping(uint256 => bool) public labelled;

    event OwnershipTransferred(address indexed previousOwner, address indexed newOwner);
    event Labelled(uint256 indexed id, string label);
    event Unlabelled(uint256 indexed id);

    modifier onlyOwner() {
        if (msg.sender != owner) {
            revert NotOwner(msg.sender);
        }
        _;
    }

    /// @custom:key ensures owner == msg.sender && labelCount == 0
    constructor() {
        owner = msg.sender;
        emit OwnershipTransferred(address(0), msg.sender);
    }

    /// @custom:key ensures \old(owner) == msg.sender && owner == newOwner
    /// @custom:key assignable owner
    function transferOwnership(address newOwner) external onlyOwner {
        address previous = owner;
        owner = newOwner;
        emit OwnershipTransferred(previous, newOwner);
    }

    function setLabel(uint256 id, string calldata label) external onlyOwner {
        if (!labelled[id]) {
            labelled[id] = true;
            labelCount++;
        }
        labels[id] = label;
        emit Labelled(id, label);
    }

    /// @custom:key ensures \old(owner) == msg.sender && \old(labelled[id]) && !labelled[id]
    /// @custom:key ensures \old(labelCount) >= 1 -> labelCount == \old(labelCount) - 1
    /// @custom:key ensures \forall uint256 j; j != id -> labelled[j] == \old(labelled[j])
    function clearLabel(uint256 id) external onlyOwner {
        require(labelled[id], "StringsLib: no label");
        labelled[id] = false;
        unchecked {
            labelCount--;
        }
        delete labels[id];
        emit Unlabelled(id);
    }

    /// @notice The label of `id`, its decimal digits if it has none.
    function labelOf(uint256 id) external view returns (string memory) {
        return labelled[id] ? labels[id] : id.toString();
    }

    function toDecimalString(uint256 value) external pure returns (string memory) {
        return value.toString();
    }

    function toSignedString(int256 value) external pure returns (string memory) {
        return value.toString();
    }

    function toFixedHexString(uint256 value, uint256 digits) external pure returns (string memory) {
        return value.toHexString(digits);
    }

    function toMinimalHexString(uint256 value) external pure returns (string memory) {
        return value.toHexString();
    }

    function toAddressString(address account) external pure returns (string memory) {
        return account.toHexString();
    }

    function equal(string calldata a, string calldata b) external pure returns (bool) {
        return a.equal(b);
    }

    function parseDecimal(string calldata text) external pure returns (uint256) {
        return text.parse();
    }

    /// @custom:key ensures \result >= 1 && (value < 10 -> \result == 1)
    function decimalLength(uint256 value) external pure returns (uint256) {
        return value.decimalLength();
    }

    /// @custom:key ensures \result >= 1 && (value < 16 -> \result == 1)
    function hexLength(uint256 value) external pure returns (uint256) {
        return value.hexLength();
    }

    /// @custom:key ensures (value == 0 -> \result == 0) && (value != 0 -> \result >= 1)
    function magnitude(int256 value) external pure returns (uint256) {
        return value.magnitude();
    }
}
