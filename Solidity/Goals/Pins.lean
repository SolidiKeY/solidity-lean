import Solidity.Tools.GoalPins
import Solidity.Goals.Endpoint
import Solidity.Goals.Finish
import Solidity.Goals.GoalPinsSpec
import Solidity.Goals.Hash
import Solidity.Goals.Headline
import Solidity.Goals.Loops
import Solidity.Goals.OpcodeEvalUniversal
import Solidity.Goals.Optimized
import Solidity.Goals.Panic
import Solidity.Goals.PanicProvenance
import Solidity.Goals.PanicRun
import Solidity.Goals.PanicSource
import Solidity.Goals.ProseCalibrated
import Solidity.Goals.ProseRatioRuleSound
import Solidity.Goals.Shrink
import Solidity.Goals.Taclets
import Solidity.Goals.Total

/-! Reviewed goal-statement pins, recomputed during elaboration (H503). -/

#goal_pin Solidity.Goals.lowerLoopsCorrect "H503" gp_bytes
  98 194 226 172 88 76 241 152
  175 132 28 52 123 51 54 206
  195 77 107 114 39 201 176 161
  43 56 86 49 134 199 139 175 end gp_fuel 48

#goal_pin Solidity.Goals.panicCodeProvenance "H503" gp_bytes
  46 2 107 237 143 11 49 186
  185 124 166 158 7 137 199 104
  71 7 11 130 41 106 196 134
  140 167 62 177 218 73 110 171 end gp_fuel 48

#goal_pin Solidity.Goals.tacletsPartitioned "H503" gp_bytes
  194 61 84 172 20 161 94 137
  40 89 156 113 149 133 44 99
  195 189 165 152 151 60 244 201
  87 101 179 65 38 87 118 50 end gp_fuel 48

#goal_pin Solidity.Goals.proseRatioRuleSound "H503" gp_bytes
  253 72 241 157 91 182 128 75
  100 219 21 39 141 138 74 71
  99 115 206 34 209 113 105 45
  166 228 217 234 69 212 209 191 end gp_fuel 96

#goal_pin Solidity.Goals.proseCalibratedRatioRuleSound "H503" gp_bytes
  59 75 68 160 31 253 230 149
  108 191 22 245 159 45 132 118
  25 165 72 187 87 94 112 106
  206 254 141 3 96 62 152 86 end gp_fuel 96
