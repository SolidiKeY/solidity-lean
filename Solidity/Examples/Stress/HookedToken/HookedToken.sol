// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// A token in the style of EIP-777, written from the text of the standard for
// this repository; no published implementation was copied. Left out: `defaultOperators`
// and the token's registration of itself with the registry.
// The clauses do not frame every state variable: a slot no clause names may change.

interface IHookRegistry {
    function getInterfaceImplementer(address account, bytes32 interfaceHash) external view returns (address);
}

interface ITokensSender {
    function tokensToSend(address operator, address from, address to, uint256 amount,
        bytes calldata userData, bytes calldata operatorData) external;
}

interface ITokensRecipient {
    function tokensReceived(address operator, address from, address to, uint256 amount,
        bytes calldata userData, bytes calldata operatorData) external;
}

contract HookedToken {
    bytes32 private constant SENDER_HOOK = keccak256("ERC777TokensSender");
    bytes32 private constant RECIPIENT_HOOK = keccak256("ERC777TokensRecipient");
    uint256 public constant granularity = 1;

    string public name;
    string public symbol;
    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;
    mapping(address => mapping(address => bool)) private operators;
    address public owner;
    address public registry;

    event Sent(address indexed operator, address indexed from, address indexed to,
        uint256 amount, bytes data, bytes operatorData);
    event Minted(address indexed operator, address indexed to, uint256 amount, bytes data, bytes operatorData);
    event Burned(address indexed operator, address indexed from, uint256 amount, bytes data, bytes operatorData);
    event AuthorizedOperator(address indexed operator, address indexed holder);
    event RevokedOperator(address indexed operator, address indexed holder);
    event Transfer(address indexed from, address indexed to, uint256 amount);
    event Approval(address indexed holder, address indexed spender, uint256 amount);
    event OwnershipTransferred(address indexed previousOwner, address indexed newOwner);

    error NotOwner(address caller);
    error NotOperator(address caller, address holder);
    error ZeroAddress();
    error SelfOperator();
    error InsufficientBalance(address holder, uint256 balance, uint256 needed);
    error InsufficientAllowance(address spender, uint256 allowed, uint256 needed);
    error RecipientWithoutHook(address to);

    modifier onlyOwner() {
        if (msg.sender != owner) revert NotOwner(msg.sender);
        _;
    }

    modifier onlyOperatorFor(address holder) {
        if (!isOperatorFor(msg.sender, holder)) revert NotOperator(msg.sender, holder);
        _;
    }

    /// @custom:key ensures owner == msg.sender && registry == registry_ && totalSupply == 0
    constructor(string memory name_, string memory symbol_, address registry_) {
        name = name_;
        symbol = symbol_;
        registry = registry_;
        owner = msg.sender;
        emit OwnershipTransferred(address(0), msg.sender);
    }

    /// @custom:key ensures \result == 18
    /// @custom:key ensures totalSupply == \old(totalSupply) && owner == \old(owner)
    /// @custom:key ensures \forall address a; balanceOf[a] == \old(balanceOf[a])
    function decimals() external pure returns (uint8) {
        return 18;
    }

    /// @custom:key ensures \old(owner) == msg.sender && newOwner != address(0) && owner == newOwner
    /// @custom:key ensures totalSupply == \old(totalSupply) && registry == \old(registry)
    /// @custom:key ensures \forall address a; balanceOf[a] == \old(balanceOf[a])
    function transferOwnership(address newOwner) external onlyOwner {
        if (newOwner == address(0)) revert ZeroAddress();
        emit OwnershipTransferred(owner, newOwner);
        owner = newOwner;
    }

    /// @custom:key ensures operator == holder || operators[holder][operator] -> \result
    /// @custom:key ensures \result -> operator == holder || operators[holder][operator]
    /// @custom:key ensures totalSupply == \old(totalSupply) && owner == \old(owner)
    /// @custom:key ensures \forall address a; balanceOf[a] == \old(balanceOf[a])
    function isOperatorFor(address operator, address holder) public view returns (bool) {
        return operator == holder || operators[holder][operator];
    }

    /// @custom:key ensures operator != msg.sender && operators[msg.sender][operator]
    /// @custom:key ensures \forall address h; \forall address o; h != msg.sender -> operators[h][o] == \old(operators[h][o])
    /// @custom:key ensures \forall address o; o != operator -> operators[msg.sender][o] == \old(operators[msg.sender][o])
    /// @custom:key ensures totalSupply == \old(totalSupply) && owner == \old(owner)
    /// @custom:key ensures \forall address a; balanceOf[a] == \old(balanceOf[a])
    function authorizeOperator(address operator) external {
        if (operator == msg.sender) revert SelfOperator();
        operators[msg.sender][operator] = true;
        emit AuthorizedOperator(operator, msg.sender);
    }

    /// @custom:key ensures operator != msg.sender && !operators[msg.sender][operator]
    /// @custom:key ensures \forall address h; \forall address o; h != msg.sender -> operators[h][o] == \old(operators[h][o])
    /// @custom:key ensures \forall address o; o != operator -> operators[msg.sender][o] == \old(operators[msg.sender][o])
    /// @custom:key ensures totalSupply == \old(totalSupply) && owner == \old(owner)
    /// @custom:key ensures \forall address a; balanceOf[a] == \old(balanceOf[a])
    function revokeOperator(address operator) external {
        if (operator == msg.sender) revert SelfOperator();
        delete operators[msg.sender][operator];
        emit RevokedOperator(operator, msg.sender);
    }

    /// @custom:key ensures msg.sender != address(0) && to != address(0) && \old(balanceOf[msg.sender]) >= amount
    /// @custom:key ensures msg.sender != to -> balanceOf[msg.sender] == \old(balanceOf[msg.sender]) - amount
    /// @custom:key ensures msg.sender != to && \old(balanceOf[to]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> balanceOf[to] == \old(balanceOf[to]) + amount
    /// @custom:key ensures msg.sender == to -> balanceOf[to] == \old(balanceOf[to])
    /// @custom:key ensures totalSupply == \old(totalSupply) && owner == \old(owner)
    /// @custom:key ensures \forall address a; a != msg.sender && a != to -> balanceOf[a] == \old(balanceOf[a])
    function send(address to, uint256 amount, bytes calldata data) external {
        _send(msg.sender, msg.sender, to, amount, data, "", true);
    }

    /// @custom:key ensures msg.sender == from || \old(operators[from][msg.sender])
    /// @custom:key ensures from != address(0) && to != address(0) && \old(balanceOf[from]) >= amount
    /// @custom:key ensures from != to -> balanceOf[from] == \old(balanceOf[from]) - amount
    /// @custom:key ensures from != to && \old(balanceOf[to]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> balanceOf[to] == \old(balanceOf[to]) + amount
    /// @custom:key ensures from == to -> balanceOf[to] == \old(balanceOf[to])
    /// @custom:key ensures totalSupply == \old(totalSupply) && owner == \old(owner)
    /// @custom:key ensures \forall address a; a != from && a != to -> balanceOf[a] == \old(balanceOf[a])
    function operatorSend(address from, address to, uint256 amount, bytes calldata data,
        bytes calldata operatorData) external onlyOperatorFor(from) {
        _send(msg.sender, from, to, amount, data, operatorData, true);
    }

    /// @custom:key ensures \result
    /// @custom:key ensures msg.sender != address(0) && to != address(0) && \old(balanceOf[msg.sender]) >= amount
    /// @custom:key ensures msg.sender != to -> balanceOf[msg.sender] == \old(balanceOf[msg.sender]) - amount
    /// @custom:key ensures msg.sender != to && \old(balanceOf[to]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> balanceOf[to] == \old(balanceOf[to]) + amount
    /// @custom:key ensures msg.sender == to -> balanceOf[to] == \old(balanceOf[to])
    /// @custom:key ensures totalSupply == \old(totalSupply) && owner == \old(owner)
    /// @custom:key ensures \forall address a; a != msg.sender && a != to -> balanceOf[a] == \old(balanceOf[a])
    function transfer(address to, uint256 amount) external returns (bool) {
        _send(msg.sender, msg.sender, to, amount, "", "", false);
        return true;
    }

    /// @custom:key ensures \result && spender != address(0) && allowance[msg.sender][spender] == amount
    /// @custom:key ensures \forall address h; \forall address o; h != msg.sender -> allowance[h][o] == \old(allowance[h][o])
    /// @custom:key ensures \forall address o; o != spender -> allowance[msg.sender][o] == \old(allowance[msg.sender][o])
    /// @custom:key ensures totalSupply == \old(totalSupply) && owner == \old(owner)
    /// @custom:key ensures \forall address a; balanceOf[a] == \old(balanceOf[a])
    function approve(address spender, uint256 amount) external returns (bool) {
        if (spender == address(0)) revert ZeroAddress();
        allowance[msg.sender][spender] = amount;
        emit Approval(msg.sender, spender, amount);
        return true;
    }

    /// @custom:key ensures \result && \old(allowance[from][msg.sender]) >= amount
    /// @custom:key ensures \old(allowance[from][msg.sender]) == 115792089237316195423570985008687907853269984665640564039457584007913129639935 -> allowance[from][msg.sender] == 115792089237316195423570985008687907853269984665640564039457584007913129639935
    /// @custom:key ensures \old(allowance[from][msg.sender]) != 115792089237316195423570985008687907853269984665640564039457584007913129639935 -> allowance[from][msg.sender] == \old(allowance[from][msg.sender]) - amount
    /// @custom:key ensures from != address(0) && to != address(0) && \old(balanceOf[from]) >= amount
    /// @custom:key ensures from != to -> balanceOf[from] == \old(balanceOf[from]) - amount
    /// @custom:key ensures from != to && \old(balanceOf[to]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> balanceOf[to] == \old(balanceOf[to]) + amount
    /// @custom:key ensures from == to -> balanceOf[to] == \old(balanceOf[to])
    /// @custom:key ensures totalSupply == \old(totalSupply) && owner == \old(owner)
    /// @custom:key ensures \forall address a; a != from && a != to -> balanceOf[a] == \old(balanceOf[a])
    function transferFrom(address from, address to, uint256 amount) external returns (bool) {
        uint256 allowed = allowance[from][msg.sender];
        if (allowed != type(uint256).max) {
            if (allowed < amount) revert InsufficientAllowance(msg.sender, allowed, amount);
            unchecked { allowance[from][msg.sender] = allowed - amount; }
        }
        _send(msg.sender, from, to, amount, "", "", false);
        return true;
    }

    /// @custom:key ensures \old(owner) == msg.sender && to != address(0) && totalSupply == \old(totalSupply) + amount
    /// @custom:key ensures \old(balanceOf[to]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> balanceOf[to] == \old(balanceOf[to]) + amount
    /// @custom:key ensures owner == \old(owner)
    /// @custom:key ensures \forall address a; a != to -> balanceOf[a] == \old(balanceOf[a])
    function mint(address to, uint256 amount, bytes calldata data) external onlyOwner {
        if (to == address(0)) revert ZeroAddress();
        totalSupply += amount;
        unchecked { balanceOf[to] += amount; }
        emit Minted(msg.sender, to, amount, data, "");
        emit Transfer(address(0), to, amount);
        _callRecipient(msg.sender, address(0), to, amount, data, "", true);
    }

    /// @custom:key ensures \old(balanceOf[msg.sender]) >= amount && balanceOf[msg.sender] == \old(balanceOf[msg.sender]) - amount
    /// @custom:key ensures \old(totalSupply) >= amount -> totalSupply == \old(totalSupply) - amount
    /// @custom:key ensures owner == \old(owner)
    /// @custom:key ensures \forall address a; a != msg.sender -> balanceOf[a] == \old(balanceOf[a])
    function burn(uint256 amount, bytes calldata data) external {
        _burn(msg.sender, msg.sender, amount, data, "");
    }

    /// @custom:key ensures msg.sender == from || \old(operators[from][msg.sender])
    /// @custom:key ensures \old(balanceOf[from]) >= amount && balanceOf[from] == \old(balanceOf[from]) - amount
    /// @custom:key ensures \old(totalSupply) >= amount -> totalSupply == \old(totalSupply) - amount
    /// @custom:key ensures owner == \old(owner)
    /// @custom:key ensures \forall address a; a != from -> balanceOf[a] == \old(balanceOf[a])
    function operatorBurn(address from, uint256 amount, bytes calldata data,
        bytes calldata operatorData) external onlyOperatorFor(from) {
        _burn(msg.sender, from, amount, data, operatorData);
    }

    function _send(address operator, address from, address to, uint256 amount,
        bytes memory data, bytes memory operatorData, bool requireHook) private {
        if (from == address(0) || to == address(0)) revert ZeroAddress();
        _callSender(operator, from, to, amount, data, operatorData);
        uint256 balance = balanceOf[from];
        if (balance < amount) revert InsufficientBalance(from, balance, amount);
        unchecked {
            balanceOf[from] = balance - amount;
            balanceOf[to] += amount;
        }
        emit Sent(operator, from, to, amount, data, operatorData);
        emit Transfer(from, to, amount);
        _callRecipient(operator, from, to, amount, data, operatorData, requireHook);
    }

    function _burn(address operator, address from, uint256 amount,
        bytes memory data, bytes memory operatorData) private {
        _callSender(operator, from, address(0), amount, data, operatorData);
        uint256 balance = balanceOf[from];
        if (balance < amount) revert InsufficientBalance(from, balance, amount);
        unchecked {
            balanceOf[from] = balance - amount;
            totalSupply -= amount;
        }
        emit Burned(operator, from, amount, data, operatorData);
        emit Transfer(from, address(0), amount);
    }

    function _callSender(address operator, address from, address to, uint256 amount,
        bytes memory data, bytes memory operatorData) private {
        address hook = IHookRegistry(registry).getInterfaceImplementer(from, SENDER_HOOK);
        if (hook != address(0)) {
            ITokensSender(hook).tokensToSend(operator, from, to, amount, data, operatorData);
        }
    }

    function _callRecipient(address operator, address from, address to, uint256 amount,
        bytes memory data, bytes memory operatorData, bool requireHook) private {
        address hook = IHookRegistry(registry).getInterfaceImplementer(to, RECIPIENT_HOOK);
        if (hook != address(0)) {
            ITokensRecipient(hook).tokensReceived(operator, from, to, amount, data, operatorData);
        } else if (requireHook && to.code.length != 0) {
            revert RecipientWithoutHook(to);
        }
    }
}
