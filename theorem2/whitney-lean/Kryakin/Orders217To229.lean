import WhitneyLean
import Kryakin.Packed

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/- The rational bound of Lemma 9 with the two comparison products. -/
set_option maxHeartbeats 24000000

theorem packed_order_217 : fastPair 217 < 93/100 := by decide +kernel
theorem packed_order_218 : fastPair 218 < 93/100 := by decide +kernel
theorem packed_order_219 : fastPair 219 < 93/100 := by decide +kernel
theorem packed_order_220 : fastPair 220 < 93/100 := by decide +kernel
theorem packed_order_221 : fastPair 221 < 93/100 := by decide +kernel
theorem packed_order_222 : fastPair 222 < 93/100 := by decide +kernel
theorem packed_order_223 : fastPair 223 < 93/100 := by decide +kernel
theorem packed_order_224 : fastPair 224 < 93/100 := by decide +kernel
theorem packed_order_225 : fastPair 225 < 93/100 := by decide +kernel
theorem packed_order_226 : fastPair 226 < 93/100 := by decide +kernel
theorem packed_order_227 : fastPair 227 < 93/100 := by decide +kernel
theorem packed_order_228 : fastPair 228 < 93/100 := by decide +kernel
theorem packed_order_229 : fastPair 229 < 93/100 := by decide +kernel

theorem packed_range_217_229 (hl : 217 ≤ n) (hu : n ≤ 229) : fastPair n < 93/100 := by
  interval_cases n
  · exact packed_order_217
  · exact packed_order_218
  · exact packed_order_219
  · exact packed_order_220
  · exact packed_order_221
  · exact packed_order_222
  · exact packed_order_223
  · exact packed_order_224
  · exact packed_order_225
  · exact packed_order_226
  · exact packed_order_227
  · exact packed_order_228
  · exact packed_order_229

end Whitney.Kryakin
