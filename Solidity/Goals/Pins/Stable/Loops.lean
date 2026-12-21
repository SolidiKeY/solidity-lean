import Solidity.Tools.GoalPins
import Solidity.Goals.Loops

/-! Reviewed statement digest rows for the goals of `Solidity.Goals.Loops`. One module
per goal module, so the rows are checked in parallel and only when that goal changes. -/

#goal_pin Solidity.Goals.lowerLoopsCorrect "H503" gp_bytes
  98 194 226 172 88 76 241 152
  175 132 28 52 123 51 54 206
  195 77 107 114 39 201 176 161
  43 56 86 49 134 199 139 175 end gp_fuel 48

#goal_pin Solidity.Goals.loweringKernelTotal "H503" gp_bytes 80 206 194 94 174 208 137 188 173 59 29 49 106 217 174 124
  200 17 117 33 106 25 170 0 211 129 174 120 70 193 177 206 end gp_fuel 96
