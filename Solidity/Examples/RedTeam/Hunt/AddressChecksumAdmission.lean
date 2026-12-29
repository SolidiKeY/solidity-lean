import Solidity.Syntax.Splice

/-! Address admission and numeric token reading in the helper and quotations. -/

namespace Solidity.Examples.RedTeam.Hunt.AddressChecksumAdmission

open Solidity.Frontend.LiteralGrammarH28
open Solidity.Frontend.Checked (ascii)

private def mixedCase := ascii "0x5aAeb6053F3E94C9b9A09f33669435E7Ef1BeAed"
private def separated := ascii "0x5aAeb6053F3E94C9b9A0_9f33669435E7Ef1BeAed"
private def wrongCase := ascii "0x5aaeb6053F3E94C9b9A09f33669435E7Ef1BeAed"
private def lowerCase := ascii "0xde709f2102306220921060314715629080e2fb77"
private def shortNumber := ascii "0xAb_cd"
private def malformed := ascii "0xAb__cd"

theorem address_admission :
    (admitHexNumeral .address mixedCase).isSome = true ∧
    (admitHexNumeral .address lowerCase).isSome = true ∧
    admitHexNumeral .address separated = admitHexNumeral .address mixedCase ∧
    admitHexNumeral .address wrongCase = none ∧
    admitHexNumeral .address shortNumber = none ∧
    admitHexNumeral .address malformed = none := by decide +kernel

theorem numeric_token_reading :
    (admitHexNumeral .number wrongCase).isSome = true ∧
    admitHexNumeral .number shortNumber = some (.hex [10, 11, 12, 13] false) ∧
    admitHexNumeral .number malformed = none := by decide +kernel

private def Accepted : Contract := contract!{
  address owner = 0x5aAeb6053F3E94C9b9A0_9f33669435E7Ef1BeAed;
  function echo(address a) public pure returns (address) { return a; }
  function second(uint first, uint value) public pure returns (uint) { return value; }
  function readOwner() public pure returns (address) {
    return 0xde709f2102306220921060314715629080e2fb77;
  }
}

private def BadInitializer : Contract := contract!{
  address owner = 0x5aaeb6053F3E94C9b9A09f33669435E7Ef1BeAed;
}

private def BadReturn : Contract := contract!{
  function readOwner() public pure returns (address) {
    return 0x5aaeb6053F3E94C9b9A09f33669435E7Ef1BeAed;
  }
}

private def isChecksumError (result : Except String α) : Bool :=
  match result with
  | .error msg => msg.endsWith "invalid address literal checksum: 0x5aaeb6053F3E94C9b9A09f33669435E7Ef1BeAed"
  | .ok _ => false

#guard (ctorProgS Accepted []).toOption.isSome
#guard isChecksumError (ctorProgS BadInitializer [])
#guard isChecksumError (elabProgS BadReturn (sol_raw!{ address a = readOwner(); }))
#guard isChecksumError (elabProgS Accepted (sol_raw!{
  address a = echo(0x5aaeb6053F3E94C9b9A09f33669435E7Ef1BeAed);
}))
#guard isChecksumError (elabProgS Accepted (sol_raw!{
  address a; a = true ? 0x5aAeb6053F3E94C9b9A09f33669435E7Ef1BeAed : 0x5aaeb6053F3E94C9b9A09f33669435E7Ef1BeAed;
}))
#guard isChecksumError (elabProgS Accepted (sol_raw!{
  address a = address(0x5aaeb6053F3E94C9b9A09f33669435E7Ef1BeAed);
}))

#guard isChecksumError (elabProgS Accepted (sol_raw!{
  address a; uint n; (a, n) = (0x5aaeb6053F3E94C9b9A09f33669435E7Ef1BeAed, 1);
}))

/-- error: Solidity elaboration failed: invalid address literal checksum: 0X5aaeb6053F3E94C9b9A09f33669435E7Ef1BeAed -/
#guard_msgs in
example := sol[Accepted]{ address a = 0X5aaeb6053F3E94C9b9A09f33669435E7Ef1BeAed; }

-- `unchecked` folds numeric constants before lowering the operators.
#guard match sol_raw!{ unchecked { uint8 n = 0x00000000000000000000000000000000000000ff - 1; }; } with
  | [.unchecked [.decl _ _ (some e)]] => e.constRat? == some (254, 1)
  | _ => false

example := sol[Accepted]{
  address a = echo(0x5aAeb6053F3E94C9b9A09f33669435E7Ef1BeAed);
  address b = readOwner();
  address c = address(0x1);
  uint160 n = 0x5aaeb6053F3E94C9b9A09f33669435E7Ef1BeAed;
  uint reordered = second({ value: 0x5aaeb6053F3E94C9b9A09f33669435E7Ef1BeAed, first: 1 });
  unchecked { uint8 small = 0x00000000000000000000000000000000000000ff - 1; };
  assert(uint160(a) == n);
}

end Solidity.Examples.RedTeam.Hunt.AddressChecksumAdmission
