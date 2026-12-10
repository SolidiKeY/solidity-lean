#!/usr/bin/env python3
"""Read-only external citation check; not a Solidity or Lean correctness test."""
import urllib.request

SOL = "https://raw.githubusercontent.com/ethereum/solidity/v0.8.30/"
EVM = ("https://raw.githubusercontent.com/ethereum/execution-specs/"
       "95094cfed21c2397c2da6b5f51f64cfaf19e7d37/src/ethereum/forks/")
CHECKS = [
    (SOL + "docs/types/reference-types.rst", ["[1, -1]", "uint8", "int8"]),
    (SOL + "libsolidity/analysis/TypeChecker.cpp", ["6444_error", "has to be a tuple of types"]),
    (SOL + "docs/control-structures.rst", ["will wrap without an error", "``/=``", "0x01:"]),
    (SOL + "docs/contracts/functions.rst", ["STATICCALL", "state"]),
    (SOL + "docs/units-and-global-variables.rst", ["balance", "Wei", "transfer"]),
    (SOL + "docs/contracts/transient-storage.rst", ["transaction", "transient"]),
    (SOL + "docs/yul.rst", ["right to left", "mstore8"]),
    (SOL + "libsolidity/codegen/YulUtilFunctions.cpp", ["storageArrayPushFunction", "(u256(1) << 64)"]),
    (EVM + "cancun/vm/instructions/__init__.py", ["DUP16 = 0x8F", "SWAP16 = 0x9F", "TSTORE = 0x5D"]),
    (EVM + "cancun/vm/instructions/storage.py", ["def tstore", "set_transient_storage(", "raise WriteInStaticContext"]),
    (EVM + "cancun/vm/instructions/system.py", ["raise WriteInStaticContext", "def generic_call", "STACK_DEPTH_LIMIT"]),
    (EVM + "osaka/vm/instructions/bitwise.py", ["def count_leading_zeros", "result = U256(256) - bit_length", "bit_length()"]),
]

def main():
    for url, fragments in CHECKS:
        body = urllib.request.urlopen(url, timeout=30).read().decode()
        for fragment in fragments:
            if fragment not in body:
                raise SystemExit(f"MISSING {fragment!r}: {url}")
        print(f"PASS {url}")
    print("External citation text present; semantic adjudication remains human review.")

if __name__ == "__main__":
    main()
