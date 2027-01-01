import WhitneyLean
import Kryakin.Packed

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/- The rational bound of Lemma 9 with the two comparison products. -/
set_option maxHeartbeats 24000000

theorem packed_order_202 : fastPair 202 < 93/100 := by decide +kernel
theorem packed_order_203 : fastPair 203 < 93/100 := by decide +kernel
theorem packed_order_204 : fastPair 204 < 93/100 := by decide +kernel
theorem packed_order_205 : fastPair 205 < 93/100 := by decide +kernel
theorem packed_order_206 : fastPair 206 < 93/100 := by decide +kernel
theorem packed_order_207 : fastPair 207 < 93/100 := by decide +kernel
theorem packed_order_208 : fastPair 208 < 93/100 := by decide +kernel
theorem packed_order_209 : fastPair 209 < 93/100 := by decide +kernel
theorem packed_order_210 : fastPair 210 < 93/100 := by decide +kernel
theorem packed_order_211 : fastPair 211 < 93/100 := by decide +kernel
theorem packed_order_212 : fastPair 212 < 93/100 := by decide +kernel
theorem packed_order_213 : fastPair 213 < 93/100 := by decide +kernel
theorem packed_order_214 : fastPair 214 < 93/100 := by decide +kernel
theorem packed_order_215 : fastPair 215 < 93/100 := by decide +kernel
theorem packed_order_216 : fastPair 216 < 93/100 := by decide +kernel

theorem packed_range_202_216 (hl : 202 ≤ n) (hu : n ≤ 216) : fastPair n < 93/100 := by
  interval_cases n
  · exact packed_order_202
  · exact packed_order_203
  · exact packed_order_204
  · exact packed_order_205
  · exact packed_order_206
  · exact packed_order_207
  · exact packed_order_208
  · exact packed_order_209
  · exact packed_order_210
  · exact packed_order_211
  · exact packed_order_212
  · exact packed_order_213
  · exact packed_order_214
  · exact packed_order_215
  · exact packed_order_216

end Whitney.Kryakin
