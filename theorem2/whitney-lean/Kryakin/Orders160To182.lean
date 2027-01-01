import WhitneyLean
import Kryakin.Packed

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/- The rational bound of Lemma 9 with the two comparison products. -/
set_option maxHeartbeats 24000000

theorem packed_order_160 : fastPair 160 < 93/100 := by decide +kernel
theorem packed_order_161 : fastPair 161 < 93/100 := by decide +kernel
theorem packed_order_162 : fastPair 162 < 93/100 := by decide +kernel
theorem packed_order_163 : fastPair 163 < 93/100 := by decide +kernel
theorem packed_order_164 : fastPair 164 < 93/100 := by decide +kernel
theorem packed_order_165 : fastPair 165 < 93/100 := by decide +kernel
theorem packed_order_166 : fastPair 166 < 93/100 := by decide +kernel
theorem packed_order_167 : fastPair 167 < 93/100 := by decide +kernel
theorem packed_order_168 : fastPair 168 < 93/100 := by decide +kernel
theorem packed_order_169 : fastPair 169 < 93/100 := by decide +kernel
theorem packed_order_170 : fastPair 170 < 93/100 := by decide +kernel
theorem packed_order_171 : fastPair 171 < 93/100 := by decide +kernel
theorem packed_order_172 : fastPair 172 < 93/100 := by decide +kernel
theorem packed_order_173 : fastPair 173 < 93/100 := by decide +kernel
theorem packed_order_174 : fastPair 174 < 93/100 := by decide +kernel
theorem packed_order_175 : fastPair 175 < 93/100 := by decide +kernel
theorem packed_order_176 : fastPair 176 < 93/100 := by decide +kernel
theorem packed_order_177 : fastPair 177 < 93/100 := by decide +kernel
theorem packed_order_178 : fastPair 178 < 93/100 := by decide +kernel
theorem packed_order_179 : fastPair 179 < 93/100 := by decide +kernel
theorem packed_order_180 : fastPair 180 < 93/100 := by decide +kernel
theorem packed_order_181 : fastPair 181 < 93/100 := by decide +kernel
theorem packed_order_182 : fastPair 182 < 93/100 := by decide +kernel

theorem packed_range_160_182 (hl : 160 ≤ n) (hu : n ≤ 182) : fastPair n < 93/100 := by
  interval_cases n
  · exact packed_order_160
  · exact packed_order_161
  · exact packed_order_162
  · exact packed_order_163
  · exact packed_order_164
  · exact packed_order_165
  · exact packed_order_166
  · exact packed_order_167
  · exact packed_order_168
  · exact packed_order_169
  · exact packed_order_170
  · exact packed_order_171
  · exact packed_order_172
  · exact packed_order_173
  · exact packed_order_174
  · exact packed_order_175
  · exact packed_order_176
  · exact packed_order_177
  · exact packed_order_178
  · exact packed_order_179
  · exact packed_order_180
  · exact packed_order_181
  · exact packed_order_182

end Whitney.Kryakin
