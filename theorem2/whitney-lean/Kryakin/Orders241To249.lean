import WhitneyLean
import Kryakin.Packed

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/- The rational bound of Lemma 9 with the two comparison products. -/
set_option maxHeartbeats 24000000

theorem packed_order_241 : fastPair 241 < 93/100 := by decide +kernel
theorem packed_order_242 : fastPair 242 < 93/100 := by decide +kernel
theorem packed_order_243 : fastPair 243 < 93/100 := by decide +kernel
theorem packed_order_244 : fastPair 244 < 93/100 := by decide +kernel
theorem packed_order_245 : fastPair 245 < 93/100 := by decide +kernel
theorem packed_order_246 : fastPair 246 < 93/100 := by decide +kernel
theorem packed_order_247 : fastPair 247 < 93/100 := by decide +kernel
theorem packed_order_248 : fastPair 248 < 93/100 := by decide +kernel
theorem packed_order_249 : fastPair 249 < 93/100 := by decide +kernel

theorem packed_range_241_249 (hl : 241 ≤ n) (hu : n ≤ 249) : fastPair n < 93/100 := by
  interval_cases n
  · exact packed_order_241
  · exact packed_order_242
  · exact packed_order_243
  · exact packed_order_244
  · exact packed_order_245
  · exact packed_order_246
  · exact packed_order_247
  · exact packed_order_248
  · exact packed_order_249

end Whitney.Kryakin
