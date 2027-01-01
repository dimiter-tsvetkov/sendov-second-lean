import WhitneyLean
import Kryakin.Numeric

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/-- Only the products omitting 1 and 2 are needed to bound the sum over j. -/
def qPair (n : ℕ) :=
  let a := qArea (mainIndices n)
  let b := gapIndices n 1
  let c := gapIndices n 2
  let A := qArea b / 2 + 2*qGap b 1
  let B := qArea c / 2 + 2*qGap c 1 + 2*(qArea c - a)
  (1-a)/2 + qMain (n-2) (mainIndices n) 1 + (7/6:ℚ)*max A B

end Whitney.Kryakin
