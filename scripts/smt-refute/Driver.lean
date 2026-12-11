import Solidity.Tools.SmtRefute.Run

/-! The optional SMT refuter's executable (`scripts/smt-refute/build.py`). -/

def main (args : List String) : IO UInt32 := Solidity.Tools.SmtRefute.main args
