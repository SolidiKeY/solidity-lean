// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/SolcVerify/Storage.lean
pragma solidity 0.8.34;

// Local Contract definition Storage at source line 20
contract Storage {

  struct Record {
    int data;
    bool set;
  }
  mapping(address=>Record) records;
  address owner;
  constructor() {
    owner = msg.sender;
  }
// Lean specification: assignable owner;
  function changeOwner(address newOwner) public {
    require(msg.sender == owner);
    owner = newOwner;
  }
  function isSet(Record storage record) internal view returns(bool) {
    return record.set;
  }
// Lean specification: assignable records[msg.sender];
// Lean specification: ensures records[msg.sender].set;
// Lean specification: ensures records[msg.sender].data == data;
  function set(int data) public {
    require(!isSet(records[msg.sender]));
    Record memory rec = Record(data, true);
    records[msg.sender] = rec;
  }
// Lean specification: assignable records[msg.sender].data;
// Lean specification: ensures records[msg.sender].data == data;
  function update(int data) public {
    Record storage rec = records[msg.sender];
    require(isSet(rec));
    rec.data = data;
  }
// Lean specification: assignable records;
// Lean specification: ensures msg.sender != \old(owner) -> \forall address a; a != msg.sender -> records[a].set == \old(records[a].set) && records[a].data == \old(records[a].data);
// Lean specification: ensures !records[at_].set;
// Lean specification: ensures records[at_].data == 0;
  function clear(address at_) public {
    require(msg.sender == owner || msg.sender == at_);
    Record storage rec = records[at_];
    rec.set = false;
    rec.data = 0;
  }
}
