import WhitneyLean
import Kryakin.Packed

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/- The rational bound of Lemma 9 with the two comparison products. -/
set_option maxHeartbeats 24000000

theorem packed_order_127 : fastPair 127 < 93/100 := by decide +kernel
theorem packed_order_128 : fastPair 128 < 93/100 := by decide +kernel
theorem packed_order_129 : fastPair 129 < 93/100 := by decide +kernel
theorem packed_order_130 : fastPair 130 < 93/100 := by decide +kernel
theorem packed_order_131 : fastPair 131 < 93/100 := by decide +kernel
theorem packed_order_132 : fastPair 132 < 93/100 := by decide +kernel
theorem packed_order_133 : fastPair 133 < 93/100 := by decide +kernel
theorem packed_order_134 : fastPair 134 < 93/100 := by decide +kernel
theorem packed_order_135 : fastPair 135 < 93/100 := by decide +kernel
theorem packed_order_136 : fastPair 136 < 93/100 := by decide +kernel
theorem packed_order_137 : fastPair 137 < 93/100 := by decide +kernel
theorem packed_order_138 : fastPair 138 < 93/100 := by decide +kernel
theorem packed_order_139 : fastPair 139 < 93/100 := by decide +kernel
theorem packed_order_140 : fastPair 140 < 93/100 := by decide +kernel
theorem packed_order_141 : fastPair 141 < 93/100 := by decide +kernel
theorem packed_order_142 : fastPair 142 < 93/100 := by decide +kernel
theorem packed_order_143 : fastPair 143 < 93/100 := by decide +kernel
theorem packed_order_144 : fastPair 144 < 93/100 := by decide +kernel
theorem packed_order_145 : fastPair 145 < 93/100 := by decide +kernel
theorem packed_order_146 : fastPair 146 < 93/100 := by decide +kernel
theorem packed_order_147 : fastPair 147 < 93/100 := by decide +kernel
theorem packed_order_148 : fastPair 148 < 93/100 := by decide +kernel
theorem packed_order_149 : fastPair 149 < 93/100 := by decide +kernel
theorem packed_order_150 : fastPair 150 < 93/100 := by decide +kernel
theorem packed_order_151 : fastPair 151 < 93/100 := by decide +kernel
theorem packed_order_152 : fastPair 152 < 93/100 := by decide +kernel
theorem packed_order_153 : fastPair 153 < 93/100 := by decide +kernel
theorem packed_order_154 : fastPair 154 < 93/100 := by decide +kernel
theorem packed_order_155 : fastPair 155 < 93/100 := by decide +kernel
theorem packed_order_156 : fastPair 156 < 93/100 := by decide +kernel
theorem packed_order_157 : fastPair 157 < 93/100 := by decide +kernel
theorem packed_order_158 : fastPair 158 < 93/100 := by decide +kernel
theorem packed_order_159 : fastPair 159 < 93/100 := by decide +kernel

theorem packed_range_127_159 (hl : 127 ≤ n) (hu : n ≤ 159) : fastPair n < 93/100 := by
  interval_cases n
  · exact packed_order_127
  · exact packed_order_128
  · exact packed_order_129
  · exact packed_order_130
  · exact packed_order_131
  · exact packed_order_132
  · exact packed_order_133
  · exact packed_order_134
  · exact packed_order_135
  · exact packed_order_136
  · exact packed_order_137
  · exact packed_order_138
  · exact packed_order_139
  · exact packed_order_140
  · exact packed_order_141
  · exact packed_order_142
  · exact packed_order_143
  · exact packed_order_144
  · exact packed_order_145
  · exact packed_order_146
  · exact packed_order_147
  · exact packed_order_148
  · exact packed_order_149
  · exact packed_order_150
  · exact packed_order_151
  · exact packed_order_152
  · exact packed_order_153
  · exact packed_order_154
  · exact packed_order_155
  · exact packed_order_156
  · exact packed_order_157
  · exact packed_order_158
  · exact packed_order_159

end Whitney.Kryakin
