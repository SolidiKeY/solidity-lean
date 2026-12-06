#!/usr/bin/env python3
"""Recheck external acceptance only; no repository compiler or EVM oracle.

Usage: python3 check-external-typing.py /path/to/solc-0.8.30
Writes results to stdout; keep receipts outside the code branch.
"""
import json
import subprocess
import sys


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    solc = sys.argv[1]
    version = subprocess.check_output([solc, "--version"], text=True)
    if "Version: 0.8.30+commit.73712a01" not in version:
        raise SystemExit("Expected solc 0.8.30+commit.73712a01")
    cases = [
        ("array_bad", "function f() external pure returns(int8) {return [1,-1][0];}", "6378"),
        ("array_good", "function f() external pure returns(int8) {return [int8(1),-1][0];}", None),
        ("decode_bad", "function f(bytes memory b) public pure returns(uint) {return abi.decode(b,uint256);}", "6444"),
        ("decode_good", "function f(bytes memory b) public pure returns(uint) {return abi.decode(b,(uint256));}", None),
    ]
    print(version.strip())
    for name, body, expected in cases:
        for via_ir in (False, True):
            request = {
                "language": "Solidity",
                "sources": {"C.sol": {"content": "pragma solidity ^0.8.30; contract C {" + body + "}"}},
                "settings": {"viaIR": via_ir, "outputSelection": {"*": {"*": ["evm.bytecode.object"]}}},
            }
            result = subprocess.run([solc, "--standard-json"], input=json.dumps(request),
                                    text=True, capture_output=True, check=True)
            output = json.loads(result.stdout)
            errors = [e for e in output.get("errors", []) if e.get("severity") == "error"]
            codes = [str(e.get("errorCode")) for e in errors]
            if expected is not None:
                if expected not in codes:
                    raise SystemExit(f"{name} viaIR={via_ir}: expected {expected}, got {errors}")
            elif errors or not output.get("contracts", {}).get("C.sol", {}).get("C", {}).get("evm", {}).get("bytecode", {}).get("object"):
                raise SystemExit(f"{name} viaIR={via_ir}: did not compile: {errors}")
            print(f"PASS {name} viaIR={via_ir} errors={codes}")


if __name__ == "__main__":
    main()
