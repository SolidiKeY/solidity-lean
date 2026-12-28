import Solidity.Frontend.LiteralGrammarH28.Hex

/-! Concrete checks of address admission and numeric token reading. -/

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

end Solidity.Examples.RedTeam.Hunt.AddressChecksumAdmission
