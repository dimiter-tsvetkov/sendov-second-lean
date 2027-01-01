import WhitneyLean
import Kryakin.Basic
import Kryakin.Primitive
import Kryakin.Reduction
import Kryakin.Orders
import Kryakin.Means
import Kryakin.Three
import Kryakin.Four
import Kryakin.Saving
import Kryakin.Grid
import Kryakin.Five
import Kryakin.Six
import Kryakin.SevenToNine
import Kryakin.TenEleven
import Kryakin.Twelve
import Kryakin.Thirteen
import Kryakin.Fourteen
import Kryakin.Results
import Kryakin.Adjacent
import Kryakin.Weights
import Kryakin.Inside
import Kryakin.Scale
import Kryakin.Deviation
import Kryakin.Bernstein
import Kryakin.BernsteinOps
import Kryakin.Numeric
import Kryakin.Finite
import Kryakin.TwentyFiveToThirty
import Kryakin.Pair
import Kryakin.ThirtyOneToFifty
import Kryakin.FiftyOneToSixty
import Kryakin.Theorem
import Kryakin.Packed
import Kryakin.Orders61To126
import Kryakin.Orders127To159
import Kryakin.Orders160To182
import Kryakin.Orders183To201
import Kryakin.Orders202To216
import Kryakin.Orders217To229
import Kryakin.Orders230To240
import Kryakin.Orders241To249
import Kryakin.PackingProof

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/-! Finite part of Theorem 1 of V5. -/

theorem fastPair_lt_93 (hl : 61 ≤ n) (hu : n ≤ 249) : fastPair n < 93/100 := by
  rcases le_or_gt n 126 with h126|h126
  · exact packed_range_61_126 (by omega) h126
  rcases le_or_gt n 159 with h159|h159
  · exact packed_range_127_159 (by omega) h159
  rcases le_or_gt n 182 with h182|h182
  · exact packed_range_160_182 (by omega) h182
  rcases le_or_gt n 201 with h201|h201
  · exact packed_range_183_201 (by omega) h201
  rcases le_or_gt n 216 with h216|h216
  · exact packed_range_202_216 (by omega) h216
  rcases le_or_gt n 229 with h229|h229
  · exact packed_range_217_229 (by omega) h229
  rcases le_or_gt n 240 with h240|h240
  · exact packed_range_230_240 (by omega) h240
  exact packed_range_241_249 (by omega) hu

theorem kernelBound_lt_93_61_249 (hl : 61 ≤ n) (hu : n ≤ 249) :
    kernelBound n < 93/100 := by
  have he : (fastPair n : ℝ) < ((93/100:ℚ) : ℝ) := Rat.cast_lt.mpr (fastPair_lt_93 hl hu)
  rw [fastPair_eq (by omega)] at he
  push_cast at he
  exact (kernelBound_le_qPair (by omega)).trans_lt he

theorem kernelBound_lt_99_31_249 (hl : 31 ≤ n) (hu : n ≤ 249) :
    kernelBound n < 99/100 := by
  rcases le_or_gt n 60 with h|h
  · exact kernelBound_lt_99_31_60 hl h
  · exact (kernelBound_lt_93_61_249 h hu).trans (by norm_num)

theorem kernelBound_lt_one_15_249 (hl : 15 ≤ n) (hu : n ≤ 249) : kernelBound n < 1 := by
  rcases le_or_gt n 30 with h|h
  · exact kernelBound_lt_one_15_30 hl h
  · exact (kernelBound_lt_99_31_249 h hu).trans (by norm_num)

/-- The exact constant and strict inequality below the analytic range. -/
theorem theorem_one_through_249 (hn : 0 < n) (hu : n ≤ 249) :
    IsLeast {K : ℝ≥0∞ | IsMeanBound n K} 1 ∧
    ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) →
      ¬ EqOn g (fun t => (meanPoly n g).eval t) (Icc 0 1) →
      supDist g (fun t => (meanPoly n g).eval t) (Icc 0 1) < modulus n g (Icc 0 1) := by
  rcases le_or_gt n 14 with h|h
  · exact theorem_one_through_fourteen hn h
  · exact theorem_one_of_kernel h (kernelBound_lt_one_15_249 h hu)

end Whitney.Kryakin
