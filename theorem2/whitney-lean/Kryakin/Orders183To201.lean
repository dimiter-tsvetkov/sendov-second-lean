import WhitneyLean
import Kryakin.Packed

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/- The rational bound of Lemma 9 with the two comparison products. -/
set_option maxHeartbeats 24000000

theorem packed_order_183 : fastPair 183 < 93/100 := by decide +kernel
theorem packed_order_184 : fastPair 184 < 93/100 := by decide +kernel
theorem packed_order_185 : fastPair 185 < 93/100 := by decide +kernel
theorem packed_order_186 : fastPair 186 < 93/100 := by decide +kernel
theorem packed_order_187 : fastPair 187 < 93/100 := by decide +kernel
theorem packed_order_188 : fastPair 188 < 93/100 := by decide +kernel
theorem packed_order_189 : fastPair 189 < 93/100 := by decide +kernel
theorem packed_order_190 : fastPair 190 < 93/100 := by decide +kernel
theorem packed_order_191 : fastPair 191 < 93/100 := by decide +kernel
theorem packed_order_192 : fastPair 192 < 93/100 := by decide +kernel
theorem packed_order_193 : fastPair 193 < 93/100 := by decide +kernel
theorem packed_order_194 : fastPair 194 < 93/100 := by decide +kernel
theorem packed_order_195 : fastPair 195 < 93/100 := by decide +kernel
theorem packed_order_196 : fastPair 196 < 93/100 := by decide +kernel
theorem packed_order_197 : fastPair 197 < 93/100 := by decide +kernel
theorem packed_order_198 : fastPair 198 < 93/100 := by decide +kernel
theorem packed_order_199 : fastPair 199 < 93/100 := by decide +kernel
theorem packed_order_200 : fastPair 200 < 93/100 := by decide +kernel
theorem packed_order_201 : fastPair 201 < 93/100 := by decide +kernel

theorem packed_range_183_201 (hl : 183 ≤ n) (hu : n ≤ 201) : fastPair n < 93/100 := by
  interval_cases n
  · exact packed_order_183
  · exact packed_order_184
  · exact packed_order_185
  · exact packed_order_186
  · exact packed_order_187
  · exact packed_order_188
  · exact packed_order_189
  · exact packed_order_190
  · exact packed_order_191
  · exact packed_order_192
  · exact packed_order_193
  · exact packed_order_194
  · exact packed_order_195
  · exact packed_order_196
  · exact packed_order_197
  · exact packed_order_198
  · exact packed_order_199
  · exact packed_order_200
  · exact packed_order_201

end Whitney.Kryakin
