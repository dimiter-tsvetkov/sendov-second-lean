import WhitneyLean
import Kryakin.Packed

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/- The rational bound of Lemma 9 with the two comparison products. -/
set_option maxHeartbeats 24000000

theorem packed_order_230 : fastPair 230 < 93/100 := by decide +kernel
theorem packed_order_231 : fastPair 231 < 93/100 := by decide +kernel
theorem packed_order_232 : fastPair 232 < 93/100 := by decide +kernel
theorem packed_order_233 : fastPair 233 < 93/100 := by decide +kernel
theorem packed_order_234 : fastPair 234 < 93/100 := by decide +kernel
theorem packed_order_235 : fastPair 235 < 93/100 := by decide +kernel
theorem packed_order_236 : fastPair 236 < 93/100 := by decide +kernel
theorem packed_order_237 : fastPair 237 < 93/100 := by decide +kernel
theorem packed_order_238 : fastPair 238 < 93/100 := by decide +kernel
theorem packed_order_239 : fastPair 239 < 93/100 := by decide +kernel
theorem packed_order_240 : fastPair 240 < 93/100 := by decide +kernel

theorem packed_range_230_240 (hl : 230 ≤ n) (hu : n ≤ 240) : fastPair n < 93/100 := by
  interval_cases n
  · exact packed_order_230
  · exact packed_order_231
  · exact packed_order_232
  · exact packed_order_233
  · exact packed_order_234
  · exact packed_order_235
  · exact packed_order_236
  · exact packed_order_237
  · exact packed_order_238
  · exact packed_order_239
  · exact packed_order_240

end Whitney.Kryakin
