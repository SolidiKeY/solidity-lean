import Solidity.Tools.GoalPins
import Solidity.Goals.Total
import Solidity.Goals.PanicRun
import Solidity.Goals.DedupStatementsPreserved
import Solidity.Goals.OpcodeEvalUniversal
import Solidity.Goals.Loops
import Solidity.Goals.PanicProvenance
import Solidity.Goals.Taclets
import Solidity.Goals.ProseRatioRuleSound
import Solidity.Goals.ProseCalibrated
import Solidity.Goals.TrustedSurfaceClosed
import Solidity.Goals.AuditData
import Solidity.Goals.YulAcceptedCompilesWithArtifact
import Solidity.Goals.OffCriticalPath

/-! Reviewed goal-statement pins, recomputed during elaboration. -/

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

#goal_pin Solidity.Goals.trustedSurfaceClosedV2 "H503" gp_bytes
  148 78 193 25 112 24 152 180
  48 238 160 108 94 94 107 57
  190 25 84 200 239 102 178 151
  239 157 238 94 181 88 54 240 end gp_fuel 24

#goal_pin Solidity.Goals.trustedSurfaceClosed "H503" gp_bytes
  90 130 37 172 221 123 117 215
  165 190 105 116 74 192 4 209
  152 26 6 4 106 118 229 253
  59 99 53 62 98 161 247 15 end gp_fuel 24

#goal_pin Solidity.Goals.auditDataRegenerable "H503" gp_bytes
  131 162 48 5 73 63 54 14
  83 45 138 13 82 115 144 90
  229 128 251 116 88 119 188 139
  36 69 187 197 189 24 3 96 end gp_fuel 48

#goal_pin Solidity.Goals.yulAcceptedCompilesWithArtifact "H503" gp_bytes
  44 118 65 160 214 211 117 192
  244 239 170 227 92 162 63 194
  138 207 52 7 83 71 247 221
  229 185 200 236 76 16 240 215 end gp_fuel 96

#goal_pin Solidity.Goals.controlsOffCriticalPath "H503" gp_bytes
  53 171 131 18 47 32 58 227
  124 11 178 2 23 15 30 242
  83 196 13 241 201 37 41 194
  7 190 62 119 118 196 231 147 end gp_fuel 96

#goal_pin Solidity.Goals.opcodeEvalUniversal "H503" gp_bytes 187 40 184 110 41 177 150 77 89 165 207 55 175 148 200 18
  59 12 129 166 102 93 94 28 163 212 31 51 193 218 60 203 end gp_fuel 96
#goal_pin Solidity.Goals.loweringKernelTotal "H503" gp_bytes 80 206 194 94 174 208 137 188 173 59 29 49 106 217 174 124
  200 17 117 33 106 25 170 0 211 129 174 120 70 193 177 206 end gp_fuel 96
#goal_pin Solidity.Goals.dedupStatementsPreserved "H503" gp_bytes 103 142 94 203 117 105 186 83 104 28 81 233 147 237 57 28
  159 139 1 106 160 88 232 130 88 185 51 206 186 1 92 160 end gp_fuel 96
#goal_pin Solidity.Goals.panicRunOutcomes "H503" gp_bytes 83 33 20 116 238 215 78 84 203 231 232 149 242 65 60 71
  225 45 242 173 42 235 233 38 112 102 206 206 249 54 60 183 end gp_fuel 96
#goal_pin Solidity.Goals.compilerTotal "H503" gp_bytes 207 6 17 60 194 83 174 136 145 1 115 93 235 191 168 226
  81 112 214 157 150 108 251 49 208 188 41 43 135 98 36 76 end gp_fuel 192
