// H9841 construct fixture; local DSL text, not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Syntax.lean
// Input revision: b8cea4f11a575cd9433973d2df2e58e7970da583
// Below the pragma, every line is verbatim input text inside a generated contract or function envelope (corpus manifest: constructCorrespondence).
pragma solidity 0.8.34;

contract Elaborates {
  uint public total;
  address payable public owner;
  enum Phase { Open, Closed }
  Phase public phase;
  event Paid(address indexed to, uint amount);
  error TooLow(uint got, uint want);
  modifier counted() { _; total += 1; }
  function get() public view returns (uint) { return total; }
  function line55() public {
    total = 2 ether + 3 days; total = 1 gwei;
  }
  function line78() public {
    emit Paid(owner, total); emit Paid(owner, total + 1);
  }
  function line82() public {
    emit Paid(owner, total++);
  }
  function line87() public {
    require(total > 0, "empty"); require(total > 0, TooLow(total, 2));
    revert TooLow(1, 2); revert("no");
  }
  function line93() public {
    require(total > 0, TooLow(total + 1, 2));
  }
  function line99() public {
    phase = Phase.Closed;
  }
  function line102() public {
    Phase p = Phase.Closed; phase = p;
  }
}

contract WithCtor {
  uint constant limit = 10;
  address public immutable owner;
  uint total;
  enum Phase { Open, Closed }
  constructor(uint start) payable {
    Phase p = Phase.Open;
    if (start > limit) { total = limit; } else if (start > 0) { total = start; } else { total = 1; }
    owner = msg.sender;
  }
}

contract WithInits {
  uint x = 5; uint y;
}
