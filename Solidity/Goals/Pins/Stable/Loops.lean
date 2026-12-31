import Solidity.Tools.GoalPins
import Solidity.Goals.Loops

/-! Reviewed statement digest rows for the goals of `Solidity.Goals.Loops`. One module
per goal module, so the rows are checked in parallel and only when that goal changes. -/

#goal_pin Solidity.Goals.lowerLoopsCorrect "H13895" gp_bytes
  151 212 137 166 12 137 137 12
  125 24 153 253 34 205 91 155
  150 133 240 174 87 157 79 250
  178 254 7 14 183 182 55 199 end gp_fuel 48

#goal_pin Solidity.Goals.loweringKernelTotal "H503" gp_bytes 80 206 194 94 174 208 137 188 173 59 29 49 106 217 174 124
  200 17 117 33 106 25 170 0 211 129 174 120 70 193 177 206 end gp_fuel 96
