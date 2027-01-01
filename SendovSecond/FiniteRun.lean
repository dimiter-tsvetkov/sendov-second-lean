import SendovSecond.Finite5

/-! # The finite computation, part 6: the kernel checks for the orders 4 to 299.
Generated; every check is `decide +kernel` on natural numbers
(only the kernel, no compiled evaluation).  About 27 minutes in all. -/

open Finset Set Polynomial
open scoped ENNReal
namespace Whitney.Second
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem checkS_4 : checks 4 (betaS 4) = true := by decide +kernel
theorem checkS_5 : checks 5 (betaS 5) = true := by decide +kernel
theorem checkS_6 : checks 6 (betaS 6) = true := by decide +kernel
theorem checkS_7 : checks 7 (betaS 7) = true := by decide +kernel
theorem checkS_8 : checks 8 (betaS 8) = true := by decide +kernel
theorem checkS_9 : checks 9 (betaS 9) = true := by decide +kernel
theorem checkS_10 : checks 10 (betaS 10) = true := by decide +kernel
theorem checkS_11 : checks 11 (betaS 11) = true := by decide +kernel
theorem checkS_12 : checks 12 (betaS 12) = true := by decide +kernel
theorem checkS_13 : checks 13 (betaS 13) = true := by decide +kernel
theorem checkS_14 : checks 14 (betaS 14) = true := by decide +kernel
theorem checkS_15 : checks 15 (betaS 15) = true := by decide +kernel
theorem checkS_16 : checks 16 (betaS 16) = true := by decide +kernel
theorem checkS_17 : checks 17 (betaS 17) = true := by decide +kernel
theorem checkS_18 : checks 18 (betaS 18) = true := by decide +kernel
theorem checkS_19 : checks 19 (betaS 19) = true := by decide +kernel
theorem checkS_20 : checks 20 (betaS 20) = true := by decide +kernel
theorem checkS_21 : checks 21 (betaS 21) = true := by decide +kernel
theorem checkS_22 : checks 22 (betaS 22) = true := by decide +kernel
theorem checkS_23 : checks 23 (betaS 23) = true := by decide +kernel
theorem checkS_24 : checks 24 (betaS 24) = true := by decide +kernel
theorem checkS_25 : checks 25 (betaS 25) = true := by decide +kernel
theorem checkL_26 : checks 26 (betaL 26) = true := by decide +kernel
theorem checkL_27 : checks 27 (betaL 27) = true := by decide +kernel
theorem checkL_28 : checks 28 (betaL 28) = true := by decide +kernel
theorem checkL_29 : checks 29 (betaL 29) = true := by decide +kernel
theorem checkL_30 : checks 30 (betaL 30) = true := by decide +kernel
theorem checkL_31 : checks 31 (betaL 31) = true := by decide +kernel
theorem checkL_32 : checks 32 (betaL 32) = true := by decide +kernel
theorem checkL_33 : checks 33 (betaL 33) = true := by decide +kernel
theorem checkL_34 : checks 34 (betaL 34) = true := by decide +kernel
theorem checkL_35 : checks 35 (betaL 35) = true := by decide +kernel
theorem checkL_36 : checks 36 (betaL 36) = true := by decide +kernel
theorem checkL_37 : checks 37 (betaL 37) = true := by decide +kernel
theorem checkL_38 : checks 38 (betaL 38) = true := by decide +kernel
theorem checkL_39 : checks 39 (betaL 39) = true := by decide +kernel
theorem checkL_40 : checks 40 (betaL 40) = true := by decide +kernel
theorem checkL_41 : checks 41 (betaL 41) = true := by decide +kernel
theorem checkL_42 : checks 42 (betaL 42) = true := by decide +kernel
theorem checkL_43 : checks 43 (betaL 43) = true := by decide +kernel
theorem checkL_44 : checks 44 (betaL 44) = true := by decide +kernel
theorem checkL_45 : checks 45 (betaL 45) = true := by decide +kernel
theorem checkL_46 : checks 46 (betaL 46) = true := by decide +kernel
theorem checkL_47 : checks 47 (betaL 47) = true := by decide +kernel
theorem checkL_48 : checks 48 (betaL 48) = true := by decide +kernel
theorem checkL_49 : checks 49 (betaL 49) = true := by decide +kernel
theorem checkL_50 : checks 50 (betaL 50) = true := by decide +kernel
theorem checkL_51 : checks 51 (betaL 51) = true := by decide +kernel
theorem checkL_52 : checks 52 (betaL 52) = true := by decide +kernel
theorem checkL_53 : checks 53 (betaL 53) = true := by decide +kernel
theorem checkL_54 : checks 54 (betaL 54) = true := by decide +kernel
theorem checkL_55 : checks 55 (betaL 55) = true := by decide +kernel
theorem checkL_56 : checks 56 (betaL 56) = true := by decide +kernel
theorem checkL_57 : checks 57 (betaL 57) = true := by decide +kernel
theorem checkL_58 : checks 58 (betaL 58) = true := by decide +kernel
theorem checkL_59 : checks 59 (betaL 59) = true := by decide +kernel
theorem checkL_60 : checks 60 (betaL 60) = true := by decide +kernel
theorem checkL_61 : checks 61 (betaL 61) = true := by decide +kernel
theorem checkL_62 : checks 62 (betaL 62) = true := by decide +kernel
theorem checkL_63 : checks 63 (betaL 63) = true := by decide +kernel
theorem checkL_64 : checks 64 (betaL 64) = true := by decide +kernel
theorem checkL_65 : checks 65 (betaL 65) = true := by decide +kernel
theorem checkL_66 : checks 66 (betaL 66) = true := by decide +kernel
theorem checkL_67 : checks 67 (betaL 67) = true := by decide +kernel
theorem checkL_68 : checks 68 (betaL 68) = true := by decide +kernel
theorem checkL_69 : checks 69 (betaL 69) = true := by decide +kernel
theorem checkL_70 : checks 70 (betaL 70) = true := by decide +kernel
theorem checkL_71 : checks 71 (betaL 71) = true := by decide +kernel
theorem checkL_72 : checks 72 (betaL 72) = true := by decide +kernel
theorem checkL_73 : checks 73 (betaL 73) = true := by decide +kernel
theorem checkL_74 : checks 74 (betaL 74) = true := by decide +kernel
theorem checkL_75 : checks 75 (betaL 75) = true := by decide +kernel
theorem checkL_76 : checks 76 (betaL 76) = true := by decide +kernel
theorem checkL_77 : checks 77 (betaL 77) = true := by decide +kernel
theorem checkL_78 : checks 78 (betaL 78) = true := by decide +kernel
theorem checkL_79 : checks 79 (betaL 79) = true := by decide +kernel
theorem checkL_80 : checks 80 (betaL 80) = true := by decide +kernel
theorem checkL_81 : checks 81 (betaL 81) = true := by decide +kernel
theorem checkL_82 : checks 82 (betaL 82) = true := by decide +kernel
theorem checkL_83 : checks 83 (betaL 83) = true := by decide +kernel
theorem checkL_84 : checks 84 (betaL 84) = true := by decide +kernel
theorem checkL_85 : checks 85 (betaL 85) = true := by decide +kernel
theorem checkL_86 : checks 86 (betaL 86) = true := by decide +kernel
theorem checkL_87 : checks 87 (betaL 87) = true := by decide +kernel
theorem checkL_88 : checks 88 (betaL 88) = true := by decide +kernel
theorem checkL_89 : checks 89 (betaL 89) = true := by decide +kernel
theorem checkL_90 : checks 90 (betaL 90) = true := by decide +kernel
theorem checkL_91 : checks 91 (betaL 91) = true := by decide +kernel
theorem checkL_92 : checks 92 (betaL 92) = true := by decide +kernel
theorem checkL_93 : checks 93 (betaL 93) = true := by decide +kernel
theorem checkL_94 : checks 94 (betaL 94) = true := by decide +kernel
theorem checkL_95 : checks 95 (betaL 95) = true := by decide +kernel
theorem checkL_96 : checks 96 (betaL 96) = true := by decide +kernel
theorem checkL_97 : checks 97 (betaL 97) = true := by decide +kernel
theorem checkL_98 : checks 98 (betaL 98) = true := by decide +kernel
theorem checkL_99 : checks 99 (betaL 99) = true := by decide +kernel
theorem checkL_100 : checks 100 (betaL 100) = true := by decide +kernel
theorem checkL_101 : checks 101 (betaL 101) = true := by decide +kernel
theorem checkL_102 : checks 102 (betaL 102) = true := by decide +kernel
theorem checkL_103 : checks 103 (betaL 103) = true := by decide +kernel
theorem checkL_104 : checks 104 (betaL 104) = true := by decide +kernel
theorem checkL_105 : checks 105 (betaL 105) = true := by decide +kernel
theorem checkL_106 : checks 106 (betaL 106) = true := by decide +kernel
theorem checkL_107 : checks 107 (betaL 107) = true := by decide +kernel
theorem checkL_108 : checks 108 (betaL 108) = true := by decide +kernel
theorem checkL_109 : checks 109 (betaL 109) = true := by decide +kernel
theorem checkL_110 : checks 110 (betaL 110) = true := by decide +kernel
theorem checkL_111 : checks 111 (betaL 111) = true := by decide +kernel
theorem checkL_112 : checks 112 (betaL 112) = true := by decide +kernel
theorem checkL_113 : checks 113 (betaL 113) = true := by decide +kernel
theorem checkL_114 : checks 114 (betaL 114) = true := by decide +kernel
theorem checkL_115 : checks 115 (betaL 115) = true := by decide +kernel
theorem checkL_116 : checks 116 (betaL 116) = true := by decide +kernel
theorem checkL_117 : checks 117 (betaL 117) = true := by decide +kernel
theorem checkL_118 : checks 118 (betaL 118) = true := by decide +kernel
theorem checkL_119 : checks 119 (betaL 119) = true := by decide +kernel
theorem checkL_120 : checks 120 (betaL 120) = true := by decide +kernel
theorem checkL_121 : checks 121 (betaL 121) = true := by decide +kernel
theorem checkL_122 : checks 122 (betaL 122) = true := by decide +kernel
theorem checkL_123 : checks 123 (betaL 123) = true := by decide +kernel
theorem checkL_124 : checks 124 (betaL 124) = true := by decide +kernel
theorem checkL_125 : checks 125 (betaL 125) = true := by decide +kernel
theorem checkL_126 : checks 126 (betaL 126) = true := by decide +kernel
theorem checkL_127 : checks 127 (betaL 127) = true := by decide +kernel
theorem checkL_128 : checks 128 (betaL 128) = true := by decide +kernel
theorem checkL_129 : checks 129 (betaL 129) = true := by decide +kernel
theorem checkL_130 : checks 130 (betaL 130) = true := by decide +kernel
theorem checkL_131 : checks 131 (betaL 131) = true := by decide +kernel
theorem checkL_132 : checks 132 (betaL 132) = true := by decide +kernel
theorem checkL_133 : checks 133 (betaL 133) = true := by decide +kernel
theorem checkL_134 : checks 134 (betaL 134) = true := by decide +kernel
theorem checkL_135 : checks 135 (betaL 135) = true := by decide +kernel
theorem checkL_136 : checks 136 (betaL 136) = true := by decide +kernel
theorem checkL_137 : checks 137 (betaL 137) = true := by decide +kernel
theorem checkL_138 : checks 138 (betaL 138) = true := by decide +kernel
theorem checkL_139 : checks 139 (betaL 139) = true := by decide +kernel
theorem checkL_140 : checks 140 (betaL 140) = true := by decide +kernel
theorem checkL_141 : checks 141 (betaL 141) = true := by decide +kernel
theorem checkL_142 : checks 142 (betaL 142) = true := by decide +kernel
theorem checkL_143 : checks 143 (betaL 143) = true := by decide +kernel
theorem checkL_144 : checks 144 (betaL 144) = true := by decide +kernel
theorem checkL_145 : checks 145 (betaL 145) = true := by decide +kernel
theorem checkL_146 : checks 146 (betaL 146) = true := by decide +kernel
theorem checkL_147 : checks 147 (betaL 147) = true := by decide +kernel
theorem checkL_148 : checks 148 (betaL 148) = true := by decide +kernel
theorem checkL_149 : checks 149 (betaL 149) = true := by decide +kernel
theorem checkL_150 : checks 150 (betaL 150) = true := by decide +kernel
theorem checkL_151 : checks 151 (betaL 151) = true := by decide +kernel
theorem checkL_152 : checks 152 (betaL 152) = true := by decide +kernel
theorem checkL_153 : checks 153 (betaL 153) = true := by decide +kernel
theorem checkL_154 : checks 154 (betaL 154) = true := by decide +kernel
theorem checkL_155 : checks 155 (betaL 155) = true := by decide +kernel
theorem checkL_156 : checks 156 (betaL 156) = true := by decide +kernel
theorem checkL_157 : checks 157 (betaL 157) = true := by decide +kernel
theorem checkL_158 : checks 158 (betaL 158) = true := by decide +kernel
theorem checkL_159 : checks 159 (betaL 159) = true := by decide +kernel
theorem checkL_160 : checks 160 (betaL 160) = true := by decide +kernel
theorem checkL_161 : checks 161 (betaL 161) = true := by decide +kernel
theorem checkL_162 : checks 162 (betaL 162) = true := by decide +kernel
theorem checkL_163 : checks 163 (betaL 163) = true := by decide +kernel
theorem checkL_164 : checks 164 (betaL 164) = true := by decide +kernel
theorem checkL_165 : checks 165 (betaL 165) = true := by decide +kernel
theorem checkL_166 : checks 166 (betaL 166) = true := by decide +kernel
theorem checkL_167 : checks 167 (betaL 167) = true := by decide +kernel
theorem checkL_168 : checks 168 (betaL 168) = true := by decide +kernel
theorem checkL_169 : checks 169 (betaL 169) = true := by decide +kernel
theorem checkL_170 : checks 170 (betaL 170) = true := by decide +kernel
theorem checkL_171 : checks 171 (betaL 171) = true := by decide +kernel
theorem checkL_172 : checks 172 (betaL 172) = true := by decide +kernel
theorem checkL_173 : checks 173 (betaL 173) = true := by decide +kernel
theorem checkL_174 : checks 174 (betaL 174) = true := by decide +kernel
theorem checkL_175 : checks 175 (betaL 175) = true := by decide +kernel
theorem checkL_176 : checks 176 (betaL 176) = true := by decide +kernel
theorem checkL_177 : checks 177 (betaL 177) = true := by decide +kernel
theorem checkL_178 : checks 178 (betaL 178) = true := by decide +kernel
theorem checkL_179 : checks 179 (betaL 179) = true := by decide +kernel
theorem checkL_180 : checks 180 (betaL 180) = true := by decide +kernel
theorem checkL_181 : checks 181 (betaL 181) = true := by decide +kernel
theorem checkL_182 : checks 182 (betaL 182) = true := by decide +kernel
theorem checkL_183 : checks 183 (betaL 183) = true := by decide +kernel
theorem checkL_184 : checks 184 (betaL 184) = true := by decide +kernel
theorem checkL_185 : checks 185 (betaL 185) = true := by decide +kernel
theorem checkL_186 : checks 186 (betaL 186) = true := by decide +kernel
theorem checkL_187 : checks 187 (betaL 187) = true := by decide +kernel
theorem checkL_188 : checks 188 (betaL 188) = true := by decide +kernel
theorem checkL_189 : checks 189 (betaL 189) = true := by decide +kernel
theorem checkL_190 : checks 190 (betaL 190) = true := by decide +kernel
theorem checkL_191 : checks 191 (betaL 191) = true := by decide +kernel
theorem checkL_192 : checks 192 (betaL 192) = true := by decide +kernel
theorem checkL_193 : checks 193 (betaL 193) = true := by decide +kernel
theorem checkL_194 : checks 194 (betaL 194) = true := by decide +kernel
theorem checkL_195 : checks 195 (betaL 195) = true := by decide +kernel
theorem checkL_196 : checks 196 (betaL 196) = true := by decide +kernel
theorem checkL_197 : checks 197 (betaL 197) = true := by decide +kernel
theorem checkL_198 : checks 198 (betaL 198) = true := by decide +kernel
theorem checkL_199 : checks 199 (betaL 199) = true := by decide +kernel
theorem checkL_200 : checks 200 (betaL 200) = true := by decide +kernel
theorem checkL_201 : checks 201 (betaL 201) = true := by decide +kernel
theorem checkL_202 : checks 202 (betaL 202) = true := by decide +kernel
theorem checkL_203 : checks 203 (betaL 203) = true := by decide +kernel
theorem checkL_204 : checks 204 (betaL 204) = true := by decide +kernel
theorem checkL_205 : checks 205 (betaL 205) = true := by decide +kernel
theorem checkL_206 : checks 206 (betaL 206) = true := by decide +kernel
theorem checkL_207 : checks 207 (betaL 207) = true := by decide +kernel
theorem checkL_208 : checks 208 (betaL 208) = true := by decide +kernel
theorem checkL_209 : checks 209 (betaL 209) = true := by decide +kernel
theorem checkL_210 : checks 210 (betaL 210) = true := by decide +kernel
theorem checkL_211 : checks 211 (betaL 211) = true := by decide +kernel
theorem checkL_212 : checks 212 (betaL 212) = true := by decide +kernel
theorem checkL_213 : checks 213 (betaL 213) = true := by decide +kernel
theorem checkL_214 : checks 214 (betaL 214) = true := by decide +kernel
theorem checkL_215 : checks 215 (betaL 215) = true := by decide +kernel
theorem checkL_216 : checks 216 (betaL 216) = true := by decide +kernel
theorem checkL_217 : checks 217 (betaL 217) = true := by decide +kernel
theorem checkL_218 : checks 218 (betaL 218) = true := by decide +kernel
theorem checkL_219 : checks 219 (betaL 219) = true := by decide +kernel
theorem checkL_220 : checks 220 (betaL 220) = true := by decide +kernel
theorem checkL_221 : checks 221 (betaL 221) = true := by decide +kernel
theorem checkL_222 : checks 222 (betaL 222) = true := by decide +kernel
theorem checkL_223 : checks 223 (betaL 223) = true := by decide +kernel
theorem checkL_224 : checks 224 (betaL 224) = true := by decide +kernel
theorem checkL_225 : checks 225 (betaL 225) = true := by decide +kernel
theorem checkL_226 : checks 226 (betaL 226) = true := by decide +kernel
theorem checkL_227 : checks 227 (betaL 227) = true := by decide +kernel
theorem checkL_228 : checks 228 (betaL 228) = true := by decide +kernel
theorem checkL_229 : checks 229 (betaL 229) = true := by decide +kernel
theorem checkL_230 : checks 230 (betaL 230) = true := by decide +kernel
theorem checkL_231 : checks 231 (betaL 231) = true := by decide +kernel
theorem checkL_232 : checks 232 (betaL 232) = true := by decide +kernel
theorem checkL_233 : checks 233 (betaL 233) = true := by decide +kernel
theorem checkL_234 : checks 234 (betaL 234) = true := by decide +kernel
theorem checkL_235 : checks 235 (betaL 235) = true := by decide +kernel
theorem checkL_236 : checks 236 (betaL 236) = true := by decide +kernel
theorem checkL_237 : checks 237 (betaL 237) = true := by decide +kernel
theorem checkL_238 : checks 238 (betaL 238) = true := by decide +kernel
theorem checkL_239 : checks 239 (betaL 239) = true := by decide +kernel
theorem checkL_240 : checks 240 (betaL 240) = true := by decide +kernel
theorem checkL_241 : checks 241 (betaL 241) = true := by decide +kernel
theorem checkL_242 : checks 242 (betaL 242) = true := by decide +kernel
theorem checkL_243 : checks 243 (betaL 243) = true := by decide +kernel
theorem checkL_244 : checks 244 (betaL 244) = true := by decide +kernel
theorem checkL_245 : checks 245 (betaL 245) = true := by decide +kernel
theorem checkL_246 : checks 246 (betaL 246) = true := by decide +kernel
theorem checkL_247 : checks 247 (betaL 247) = true := by decide +kernel
theorem checkL_248 : checks 248 (betaL 248) = true := by decide +kernel
theorem checkL_249 : checks 249 (betaL 249) = true := by decide +kernel
theorem checkL_250 : checks 250 (betaL 250) = true := by decide +kernel
theorem checkL_251 : checks 251 (betaL 251) = true := by decide +kernel
theorem checkL_252 : checks 252 (betaL 252) = true := by decide +kernel
theorem checkL_253 : checks 253 (betaL 253) = true := by decide +kernel
theorem checkL_254 : checks 254 (betaL 254) = true := by decide +kernel
theorem checkL_255 : checks 255 (betaL 255) = true := by decide +kernel
theorem checkL_256 : checks 256 (betaL 256) = true := by decide +kernel
theorem checkL_257 : checks 257 (betaL 257) = true := by decide +kernel
theorem checkL_258 : checks 258 (betaL 258) = true := by decide +kernel
theorem checkL_259 : checks 259 (betaL 259) = true := by decide +kernel
theorem checkL_260 : checks 260 (betaL 260) = true := by decide +kernel
theorem checkL_261 : checks 261 (betaL 261) = true := by decide +kernel
theorem checkL_262 : checks 262 (betaL 262) = true := by decide +kernel
theorem checkL_263 : checks 263 (betaL 263) = true := by decide +kernel
theorem checkL_264 : checks 264 (betaL 264) = true := by decide +kernel
theorem checkL_265 : checks 265 (betaL 265) = true := by decide +kernel
theorem checkL_266 : checks 266 (betaL 266) = true := by decide +kernel
theorem checkL_267 : checks 267 (betaL 267) = true := by decide +kernel
theorem checkL_268 : checks 268 (betaL 268) = true := by decide +kernel
theorem checkL_269 : checks 269 (betaL 269) = true := by decide +kernel
theorem checkL_270 : checks 270 (betaL 270) = true := by decide +kernel
theorem checkL_271 : checks 271 (betaL 271) = true := by decide +kernel
theorem checkL_272 : checks 272 (betaL 272) = true := by decide +kernel
theorem checkL_273 : checks 273 (betaL 273) = true := by decide +kernel
theorem checkL_274 : checks 274 (betaL 274) = true := by decide +kernel
theorem checkL_275 : checks 275 (betaL 275) = true := by decide +kernel
theorem checkL_276 : checks 276 (betaL 276) = true := by decide +kernel
theorem checkL_277 : checks 277 (betaL 277) = true := by decide +kernel
theorem checkL_278 : checks 278 (betaL 278) = true := by decide +kernel
theorem checkL_279 : checks 279 (betaL 279) = true := by decide +kernel
theorem checkL_280 : checks 280 (betaL 280) = true := by decide +kernel
theorem checkL_281 : checks 281 (betaL 281) = true := by decide +kernel
theorem checkL_282 : checks 282 (betaL 282) = true := by decide +kernel
theorem checkL_283 : checks 283 (betaL 283) = true := by decide +kernel
theorem checkL_284 : checks 284 (betaL 284) = true := by decide +kernel
theorem checkL_285 : checks 285 (betaL 285) = true := by decide +kernel
theorem checkL_286 : checks 286 (betaL 286) = true := by decide +kernel
theorem checkL_287 : checks 287 (betaL 287) = true := by decide +kernel
theorem checkL_288 : checks 288 (betaL 288) = true := by decide +kernel
theorem checkL_289 : checks 289 (betaL 289) = true := by decide +kernel
theorem checkL_290 : checks 290 (betaL 290) = true := by decide +kernel
theorem checkL_291 : checks 291 (betaL 291) = true := by decide +kernel
theorem checkL_292 : checks 292 (betaL 292) = true := by decide +kernel
theorem checkL_293 : checks 293 (betaL 293) = true := by decide +kernel
theorem checkL_294 : checks 294 (betaL 294) = true := by decide +kernel
theorem checkL_295 : checks 295 (betaL 295) = true := by decide +kernel
theorem checkL_296 : checks 296 (betaL 296) = true := by decide +kernel
theorem checkL_297 : checks 297 (betaL 297) = true := by decide +kernel
theorem checkL_298 : checks 298 (betaL 298) = true := by decide +kernel
theorem checkL_299 : checks 299 (betaL 299) = true := by decide +kernel

/-- A certificate of Lemma 4 for every order from 4 to 299. -/
theorem cert_4_299 (n : ℕ) (h1 : 4 ≤ n) (h2 : n ≤ 299) : ∃ β : ℕ → ℝ, BetaCert n β := by
  interval_cases n
  · exact ⟨_, cert_small (by norm_num) checkS_4⟩
  · exact ⟨_, cert_small (by norm_num) checkS_5⟩
  · exact ⟨_, cert_small (by norm_num) checkS_6⟩
  · exact ⟨_, cert_small (by norm_num) checkS_7⟩
  · exact ⟨_, cert_small (by norm_num) checkS_8⟩
  · exact ⟨_, cert_small (by norm_num) checkS_9⟩
  · exact ⟨_, cert_small (by norm_num) checkS_10⟩
  · exact ⟨_, cert_small (by norm_num) checkS_11⟩
  · exact ⟨_, cert_small (by norm_num) checkS_12⟩
  · exact ⟨_, cert_small (by norm_num) checkS_13⟩
  · exact ⟨_, cert_small (by norm_num) checkS_14⟩
  · exact ⟨_, cert_small (by norm_num) checkS_15⟩
  · exact ⟨_, cert_small (by norm_num) checkS_16⟩
  · exact ⟨_, cert_small (by norm_num) checkS_17⟩
  · exact ⟨_, cert_small (by norm_num) checkS_18⟩
  · exact ⟨_, cert_small (by norm_num) checkS_19⟩
  · exact ⟨_, cert_small (by norm_num) checkS_20⟩
  · exact ⟨_, cert_small (by norm_num) checkS_21⟩
  · exact ⟨_, cert_small (by norm_num) checkS_22⟩
  · exact ⟨_, cert_small (by norm_num) checkS_23⟩
  · exact ⟨_, cert_small (by norm_num) checkS_24⟩
  · exact ⟨_, cert_small (by norm_num) checkS_25⟩
  · exact ⟨_, cert_large (by norm_num) checkL_26⟩
  · exact ⟨_, cert_large (by norm_num) checkL_27⟩
  · exact ⟨_, cert_large (by norm_num) checkL_28⟩
  · exact ⟨_, cert_large (by norm_num) checkL_29⟩
  · exact ⟨_, cert_large (by norm_num) checkL_30⟩
  · exact ⟨_, cert_large (by norm_num) checkL_31⟩
  · exact ⟨_, cert_large (by norm_num) checkL_32⟩
  · exact ⟨_, cert_large (by norm_num) checkL_33⟩
  · exact ⟨_, cert_large (by norm_num) checkL_34⟩
  · exact ⟨_, cert_large (by norm_num) checkL_35⟩
  · exact ⟨_, cert_large (by norm_num) checkL_36⟩
  · exact ⟨_, cert_large (by norm_num) checkL_37⟩
  · exact ⟨_, cert_large (by norm_num) checkL_38⟩
  · exact ⟨_, cert_large (by norm_num) checkL_39⟩
  · exact ⟨_, cert_large (by norm_num) checkL_40⟩
  · exact ⟨_, cert_large (by norm_num) checkL_41⟩
  · exact ⟨_, cert_large (by norm_num) checkL_42⟩
  · exact ⟨_, cert_large (by norm_num) checkL_43⟩
  · exact ⟨_, cert_large (by norm_num) checkL_44⟩
  · exact ⟨_, cert_large (by norm_num) checkL_45⟩
  · exact ⟨_, cert_large (by norm_num) checkL_46⟩
  · exact ⟨_, cert_large (by norm_num) checkL_47⟩
  · exact ⟨_, cert_large (by norm_num) checkL_48⟩
  · exact ⟨_, cert_large (by norm_num) checkL_49⟩
  · exact ⟨_, cert_large (by norm_num) checkL_50⟩
  · exact ⟨_, cert_large (by norm_num) checkL_51⟩
  · exact ⟨_, cert_large (by norm_num) checkL_52⟩
  · exact ⟨_, cert_large (by norm_num) checkL_53⟩
  · exact ⟨_, cert_large (by norm_num) checkL_54⟩
  · exact ⟨_, cert_large (by norm_num) checkL_55⟩
  · exact ⟨_, cert_large (by norm_num) checkL_56⟩
  · exact ⟨_, cert_large (by norm_num) checkL_57⟩
  · exact ⟨_, cert_large (by norm_num) checkL_58⟩
  · exact ⟨_, cert_large (by norm_num) checkL_59⟩
  · exact ⟨_, cert_large (by norm_num) checkL_60⟩
  · exact ⟨_, cert_large (by norm_num) checkL_61⟩
  · exact ⟨_, cert_large (by norm_num) checkL_62⟩
  · exact ⟨_, cert_large (by norm_num) checkL_63⟩
  · exact ⟨_, cert_large (by norm_num) checkL_64⟩
  · exact ⟨_, cert_large (by norm_num) checkL_65⟩
  · exact ⟨_, cert_large (by norm_num) checkL_66⟩
  · exact ⟨_, cert_large (by norm_num) checkL_67⟩
  · exact ⟨_, cert_large (by norm_num) checkL_68⟩
  · exact ⟨_, cert_large (by norm_num) checkL_69⟩
  · exact ⟨_, cert_large (by norm_num) checkL_70⟩
  · exact ⟨_, cert_large (by norm_num) checkL_71⟩
  · exact ⟨_, cert_large (by norm_num) checkL_72⟩
  · exact ⟨_, cert_large (by norm_num) checkL_73⟩
  · exact ⟨_, cert_large (by norm_num) checkL_74⟩
  · exact ⟨_, cert_large (by norm_num) checkL_75⟩
  · exact ⟨_, cert_large (by norm_num) checkL_76⟩
  · exact ⟨_, cert_large (by norm_num) checkL_77⟩
  · exact ⟨_, cert_large (by norm_num) checkL_78⟩
  · exact ⟨_, cert_large (by norm_num) checkL_79⟩
  · exact ⟨_, cert_large (by norm_num) checkL_80⟩
  · exact ⟨_, cert_large (by norm_num) checkL_81⟩
  · exact ⟨_, cert_large (by norm_num) checkL_82⟩
  · exact ⟨_, cert_large (by norm_num) checkL_83⟩
  · exact ⟨_, cert_large (by norm_num) checkL_84⟩
  · exact ⟨_, cert_large (by norm_num) checkL_85⟩
  · exact ⟨_, cert_large (by norm_num) checkL_86⟩
  · exact ⟨_, cert_large (by norm_num) checkL_87⟩
  · exact ⟨_, cert_large (by norm_num) checkL_88⟩
  · exact ⟨_, cert_large (by norm_num) checkL_89⟩
  · exact ⟨_, cert_large (by norm_num) checkL_90⟩
  · exact ⟨_, cert_large (by norm_num) checkL_91⟩
  · exact ⟨_, cert_large (by norm_num) checkL_92⟩
  · exact ⟨_, cert_large (by norm_num) checkL_93⟩
  · exact ⟨_, cert_large (by norm_num) checkL_94⟩
  · exact ⟨_, cert_large (by norm_num) checkL_95⟩
  · exact ⟨_, cert_large (by norm_num) checkL_96⟩
  · exact ⟨_, cert_large (by norm_num) checkL_97⟩
  · exact ⟨_, cert_large (by norm_num) checkL_98⟩
  · exact ⟨_, cert_large (by norm_num) checkL_99⟩
  · exact ⟨_, cert_large (by norm_num) checkL_100⟩
  · exact ⟨_, cert_large (by norm_num) checkL_101⟩
  · exact ⟨_, cert_large (by norm_num) checkL_102⟩
  · exact ⟨_, cert_large (by norm_num) checkL_103⟩
  · exact ⟨_, cert_large (by norm_num) checkL_104⟩
  · exact ⟨_, cert_large (by norm_num) checkL_105⟩
  · exact ⟨_, cert_large (by norm_num) checkL_106⟩
  · exact ⟨_, cert_large (by norm_num) checkL_107⟩
  · exact ⟨_, cert_large (by norm_num) checkL_108⟩
  · exact ⟨_, cert_large (by norm_num) checkL_109⟩
  · exact ⟨_, cert_large (by norm_num) checkL_110⟩
  · exact ⟨_, cert_large (by norm_num) checkL_111⟩
  · exact ⟨_, cert_large (by norm_num) checkL_112⟩
  · exact ⟨_, cert_large (by norm_num) checkL_113⟩
  · exact ⟨_, cert_large (by norm_num) checkL_114⟩
  · exact ⟨_, cert_large (by norm_num) checkL_115⟩
  · exact ⟨_, cert_large (by norm_num) checkL_116⟩
  · exact ⟨_, cert_large (by norm_num) checkL_117⟩
  · exact ⟨_, cert_large (by norm_num) checkL_118⟩
  · exact ⟨_, cert_large (by norm_num) checkL_119⟩
  · exact ⟨_, cert_large (by norm_num) checkL_120⟩
  · exact ⟨_, cert_large (by norm_num) checkL_121⟩
  · exact ⟨_, cert_large (by norm_num) checkL_122⟩
  · exact ⟨_, cert_large (by norm_num) checkL_123⟩
  · exact ⟨_, cert_large (by norm_num) checkL_124⟩
  · exact ⟨_, cert_large (by norm_num) checkL_125⟩
  · exact ⟨_, cert_large (by norm_num) checkL_126⟩
  · exact ⟨_, cert_large (by norm_num) checkL_127⟩
  · exact ⟨_, cert_large (by norm_num) checkL_128⟩
  · exact ⟨_, cert_large (by norm_num) checkL_129⟩
  · exact ⟨_, cert_large (by norm_num) checkL_130⟩
  · exact ⟨_, cert_large (by norm_num) checkL_131⟩
  · exact ⟨_, cert_large (by norm_num) checkL_132⟩
  · exact ⟨_, cert_large (by norm_num) checkL_133⟩
  · exact ⟨_, cert_large (by norm_num) checkL_134⟩
  · exact ⟨_, cert_large (by norm_num) checkL_135⟩
  · exact ⟨_, cert_large (by norm_num) checkL_136⟩
  · exact ⟨_, cert_large (by norm_num) checkL_137⟩
  · exact ⟨_, cert_large (by norm_num) checkL_138⟩
  · exact ⟨_, cert_large (by norm_num) checkL_139⟩
  · exact ⟨_, cert_large (by norm_num) checkL_140⟩
  · exact ⟨_, cert_large (by norm_num) checkL_141⟩
  · exact ⟨_, cert_large (by norm_num) checkL_142⟩
  · exact ⟨_, cert_large (by norm_num) checkL_143⟩
  · exact ⟨_, cert_large (by norm_num) checkL_144⟩
  · exact ⟨_, cert_large (by norm_num) checkL_145⟩
  · exact ⟨_, cert_large (by norm_num) checkL_146⟩
  · exact ⟨_, cert_large (by norm_num) checkL_147⟩
  · exact ⟨_, cert_large (by norm_num) checkL_148⟩
  · exact ⟨_, cert_large (by norm_num) checkL_149⟩
  · exact ⟨_, cert_large (by norm_num) checkL_150⟩
  · exact ⟨_, cert_large (by norm_num) checkL_151⟩
  · exact ⟨_, cert_large (by norm_num) checkL_152⟩
  · exact ⟨_, cert_large (by norm_num) checkL_153⟩
  · exact ⟨_, cert_large (by norm_num) checkL_154⟩
  · exact ⟨_, cert_large (by norm_num) checkL_155⟩
  · exact ⟨_, cert_large (by norm_num) checkL_156⟩
  · exact ⟨_, cert_large (by norm_num) checkL_157⟩
  · exact ⟨_, cert_large (by norm_num) checkL_158⟩
  · exact ⟨_, cert_large (by norm_num) checkL_159⟩
  · exact ⟨_, cert_large (by norm_num) checkL_160⟩
  · exact ⟨_, cert_large (by norm_num) checkL_161⟩
  · exact ⟨_, cert_large (by norm_num) checkL_162⟩
  · exact ⟨_, cert_large (by norm_num) checkL_163⟩
  · exact ⟨_, cert_large (by norm_num) checkL_164⟩
  · exact ⟨_, cert_large (by norm_num) checkL_165⟩
  · exact ⟨_, cert_large (by norm_num) checkL_166⟩
  · exact ⟨_, cert_large (by norm_num) checkL_167⟩
  · exact ⟨_, cert_large (by norm_num) checkL_168⟩
  · exact ⟨_, cert_large (by norm_num) checkL_169⟩
  · exact ⟨_, cert_large (by norm_num) checkL_170⟩
  · exact ⟨_, cert_large (by norm_num) checkL_171⟩
  · exact ⟨_, cert_large (by norm_num) checkL_172⟩
  · exact ⟨_, cert_large (by norm_num) checkL_173⟩
  · exact ⟨_, cert_large (by norm_num) checkL_174⟩
  · exact ⟨_, cert_large (by norm_num) checkL_175⟩
  · exact ⟨_, cert_large (by norm_num) checkL_176⟩
  · exact ⟨_, cert_large (by norm_num) checkL_177⟩
  · exact ⟨_, cert_large (by norm_num) checkL_178⟩
  · exact ⟨_, cert_large (by norm_num) checkL_179⟩
  · exact ⟨_, cert_large (by norm_num) checkL_180⟩
  · exact ⟨_, cert_large (by norm_num) checkL_181⟩
  · exact ⟨_, cert_large (by norm_num) checkL_182⟩
  · exact ⟨_, cert_large (by norm_num) checkL_183⟩
  · exact ⟨_, cert_large (by norm_num) checkL_184⟩
  · exact ⟨_, cert_large (by norm_num) checkL_185⟩
  · exact ⟨_, cert_large (by norm_num) checkL_186⟩
  · exact ⟨_, cert_large (by norm_num) checkL_187⟩
  · exact ⟨_, cert_large (by norm_num) checkL_188⟩
  · exact ⟨_, cert_large (by norm_num) checkL_189⟩
  · exact ⟨_, cert_large (by norm_num) checkL_190⟩
  · exact ⟨_, cert_large (by norm_num) checkL_191⟩
  · exact ⟨_, cert_large (by norm_num) checkL_192⟩
  · exact ⟨_, cert_large (by norm_num) checkL_193⟩
  · exact ⟨_, cert_large (by norm_num) checkL_194⟩
  · exact ⟨_, cert_large (by norm_num) checkL_195⟩
  · exact ⟨_, cert_large (by norm_num) checkL_196⟩
  · exact ⟨_, cert_large (by norm_num) checkL_197⟩
  · exact ⟨_, cert_large (by norm_num) checkL_198⟩
  · exact ⟨_, cert_large (by norm_num) checkL_199⟩
  · exact ⟨_, cert_large (by norm_num) checkL_200⟩
  · exact ⟨_, cert_large (by norm_num) checkL_201⟩
  · exact ⟨_, cert_large (by norm_num) checkL_202⟩
  · exact ⟨_, cert_large (by norm_num) checkL_203⟩
  · exact ⟨_, cert_large (by norm_num) checkL_204⟩
  · exact ⟨_, cert_large (by norm_num) checkL_205⟩
  · exact ⟨_, cert_large (by norm_num) checkL_206⟩
  · exact ⟨_, cert_large (by norm_num) checkL_207⟩
  · exact ⟨_, cert_large (by norm_num) checkL_208⟩
  · exact ⟨_, cert_large (by norm_num) checkL_209⟩
  · exact ⟨_, cert_large (by norm_num) checkL_210⟩
  · exact ⟨_, cert_large (by norm_num) checkL_211⟩
  · exact ⟨_, cert_large (by norm_num) checkL_212⟩
  · exact ⟨_, cert_large (by norm_num) checkL_213⟩
  · exact ⟨_, cert_large (by norm_num) checkL_214⟩
  · exact ⟨_, cert_large (by norm_num) checkL_215⟩
  · exact ⟨_, cert_large (by norm_num) checkL_216⟩
  · exact ⟨_, cert_large (by norm_num) checkL_217⟩
  · exact ⟨_, cert_large (by norm_num) checkL_218⟩
  · exact ⟨_, cert_large (by norm_num) checkL_219⟩
  · exact ⟨_, cert_large (by norm_num) checkL_220⟩
  · exact ⟨_, cert_large (by norm_num) checkL_221⟩
  · exact ⟨_, cert_large (by norm_num) checkL_222⟩
  · exact ⟨_, cert_large (by norm_num) checkL_223⟩
  · exact ⟨_, cert_large (by norm_num) checkL_224⟩
  · exact ⟨_, cert_large (by norm_num) checkL_225⟩
  · exact ⟨_, cert_large (by norm_num) checkL_226⟩
  · exact ⟨_, cert_large (by norm_num) checkL_227⟩
  · exact ⟨_, cert_large (by norm_num) checkL_228⟩
  · exact ⟨_, cert_large (by norm_num) checkL_229⟩
  · exact ⟨_, cert_large (by norm_num) checkL_230⟩
  · exact ⟨_, cert_large (by norm_num) checkL_231⟩
  · exact ⟨_, cert_large (by norm_num) checkL_232⟩
  · exact ⟨_, cert_large (by norm_num) checkL_233⟩
  · exact ⟨_, cert_large (by norm_num) checkL_234⟩
  · exact ⟨_, cert_large (by norm_num) checkL_235⟩
  · exact ⟨_, cert_large (by norm_num) checkL_236⟩
  · exact ⟨_, cert_large (by norm_num) checkL_237⟩
  · exact ⟨_, cert_large (by norm_num) checkL_238⟩
  · exact ⟨_, cert_large (by norm_num) checkL_239⟩
  · exact ⟨_, cert_large (by norm_num) checkL_240⟩
  · exact ⟨_, cert_large (by norm_num) checkL_241⟩
  · exact ⟨_, cert_large (by norm_num) checkL_242⟩
  · exact ⟨_, cert_large (by norm_num) checkL_243⟩
  · exact ⟨_, cert_large (by norm_num) checkL_244⟩
  · exact ⟨_, cert_large (by norm_num) checkL_245⟩
  · exact ⟨_, cert_large (by norm_num) checkL_246⟩
  · exact ⟨_, cert_large (by norm_num) checkL_247⟩
  · exact ⟨_, cert_large (by norm_num) checkL_248⟩
  · exact ⟨_, cert_large (by norm_num) checkL_249⟩
  · exact ⟨_, cert_large (by norm_num) checkL_250⟩
  · exact ⟨_, cert_large (by norm_num) checkL_251⟩
  · exact ⟨_, cert_large (by norm_num) checkL_252⟩
  · exact ⟨_, cert_large (by norm_num) checkL_253⟩
  · exact ⟨_, cert_large (by norm_num) checkL_254⟩
  · exact ⟨_, cert_large (by norm_num) checkL_255⟩
  · exact ⟨_, cert_large (by norm_num) checkL_256⟩
  · exact ⟨_, cert_large (by norm_num) checkL_257⟩
  · exact ⟨_, cert_large (by norm_num) checkL_258⟩
  · exact ⟨_, cert_large (by norm_num) checkL_259⟩
  · exact ⟨_, cert_large (by norm_num) checkL_260⟩
  · exact ⟨_, cert_large (by norm_num) checkL_261⟩
  · exact ⟨_, cert_large (by norm_num) checkL_262⟩
  · exact ⟨_, cert_large (by norm_num) checkL_263⟩
  · exact ⟨_, cert_large (by norm_num) checkL_264⟩
  · exact ⟨_, cert_large (by norm_num) checkL_265⟩
  · exact ⟨_, cert_large (by norm_num) checkL_266⟩
  · exact ⟨_, cert_large (by norm_num) checkL_267⟩
  · exact ⟨_, cert_large (by norm_num) checkL_268⟩
  · exact ⟨_, cert_large (by norm_num) checkL_269⟩
  · exact ⟨_, cert_large (by norm_num) checkL_270⟩
  · exact ⟨_, cert_large (by norm_num) checkL_271⟩
  · exact ⟨_, cert_large (by norm_num) checkL_272⟩
  · exact ⟨_, cert_large (by norm_num) checkL_273⟩
  · exact ⟨_, cert_large (by norm_num) checkL_274⟩
  · exact ⟨_, cert_large (by norm_num) checkL_275⟩
  · exact ⟨_, cert_large (by norm_num) checkL_276⟩
  · exact ⟨_, cert_large (by norm_num) checkL_277⟩
  · exact ⟨_, cert_large (by norm_num) checkL_278⟩
  · exact ⟨_, cert_large (by norm_num) checkL_279⟩
  · exact ⟨_, cert_large (by norm_num) checkL_280⟩
  · exact ⟨_, cert_large (by norm_num) checkL_281⟩
  · exact ⟨_, cert_large (by norm_num) checkL_282⟩
  · exact ⟨_, cert_large (by norm_num) checkL_283⟩
  · exact ⟨_, cert_large (by norm_num) checkL_284⟩
  · exact ⟨_, cert_large (by norm_num) checkL_285⟩
  · exact ⟨_, cert_large (by norm_num) checkL_286⟩
  · exact ⟨_, cert_large (by norm_num) checkL_287⟩
  · exact ⟨_, cert_large (by norm_num) checkL_288⟩
  · exact ⟨_, cert_large (by norm_num) checkL_289⟩
  · exact ⟨_, cert_large (by norm_num) checkL_290⟩
  · exact ⟨_, cert_large (by norm_num) checkL_291⟩
  · exact ⟨_, cert_large (by norm_num) checkL_292⟩
  · exact ⟨_, cert_large (by norm_num) checkL_293⟩
  · exact ⟨_, cert_large (by norm_num) checkL_294⟩
  · exact ⟨_, cert_large (by norm_num) checkL_295⟩
  · exact ⟨_, cert_large (by norm_num) checkL_296⟩
  · exact ⟨_, cert_large (by norm_num) checkL_297⟩
  · exact ⟨_, cert_large (by norm_num) checkL_298⟩
  · exact ⟨_, cert_large (by norm_num) checkL_299⟩

/-- The inequality of Theorem 1 for the orders 2 to 299. -/
theorem isDiffBound_upto_299 (n : ℕ) (h1 : 2 ≤ n) (h2 : n ≤ 299) : IsDiffBound n 1 := by
  rcases Nat.lt_or_ge n 4 with h4 | h4
  · interval_cases n
    · exact order_two
    · exact order_three
  · obtain ⟨β, hβ⟩ := cert_4_299 n h4 h2
    exact isDiffBound_of_cert (by omega) hβ

/-- Theorem 1 for the orders 2 to 299: the best constant is one. -/
theorem theorem1_upto_299 (n : ℕ) (h1 : 2 ≤ n) (h2 : n ≤ 299) :
    IsLeast {K : ENNReal | IsDiffBound n K} 1 :=
  ⟨isDiffBound_upto_299 n h1 h2, fun _ hK => one_le_of_isDiffBound h1 hK⟩

/-- What is left of Theorem 1: certificates for the orders `n ≥ 300` (Section 4). -/
theorem theorem1_of_large (h : ∀ n : ℕ, 300 ≤ n → ∃ β : ℕ → ℝ, BetaCert n β) : Theorem1 :=
  theorem1_of_certs fun n hn => by
    rcases Nat.lt_or_ge n 300 with h3 | h3
    · exact cert_4_299 n hn (by omega)
    · exact h n h3

end Whitney.Second
