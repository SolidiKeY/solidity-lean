import Solidity.Tools.GoalPins
import Solidity.Goals.Pins.Stable
import Solidity.Goals.ProseCalibrated
import Solidity.Goals.OffCriticalPath

/-! Complete pin-table entry point; the graph-dependent rows are checked here. -/

#goal_pin Solidity.Goals.proseCalibratedRatioRuleSound "H503" gp_bytes
  59 75 68 160 31 253 230 149
  108 191 22 245 159 45 132 118
  25 165 72 187 87 94 112 106
  206 254 141 3 96 62 152 86 end gp_fuel 96

#goal_pin Solidity.Goals.controlsOffCriticalPath "H503" gp_bytes
  53 171 131 18 47 32 58 227
  124 11 178 2 23 15 30 242
  83 196 13 241 201 37 41 194
  7 190 62 119 118 196 231 147 end gp_fuel 96
