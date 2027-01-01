import WhitneyLean
import Kryakin.AllOrders

open scoped ENNReal

namespace Whitney.Kryakin

/-- The mean interpolant is one of the polynomials in the infimum
defining the error of best uniform approximation. -/
theorem W_le_of_meanBound {n : ℕ} (hn : 0 < n) {K : ℝ≥0∞}
    (hK : IsMeanBound n K) : W n ≤ K := by
  apply whitneyConst_le
  intro f hf _
  exact (bestApprox_le (meanPoly_degree hn f)).trans (hK f hf)

/-- Sendov's first conjecture, as a consequence of Kryakin's conjecture. -/
theorem sendov_first {n : ℕ} (hn : 0 < n) : W n ≤ 1 :=
  W_le_of_meanBound hn (theorem_one_v5 hn).1.1

end Whitney.Kryakin
