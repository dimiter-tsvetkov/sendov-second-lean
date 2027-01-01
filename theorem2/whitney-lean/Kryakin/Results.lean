import WhitneyLean
import Kryakin.Four
import Kryakin.Five
import Kryakin.Six
import Kryakin.SevenToNine
import Kryakin.TenEleven
import Kryakin.Twelve
import Kryakin.Thirteen
import Kryakin.Fourteen

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ}

/-- Both conclusions of Theorem 1 for each positive order at most five. -/
theorem theorem_one_through_five (hn : 0 < n) (hn' : n ≤ 5) :
    IsLeast {K : ℝ≥0∞ | IsMeanBound n K} 1 ∧
    ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) →
      ¬ EqOn g (fun t => (meanPoly n g).eval t) (Icc 0 1) →
      supDist g (fun t => (meanPoly n g).eval t) (Icc 0 1) < modulus n g (Icc 0 1) := by
  by_cases he : n = 5
  · subst n
    exact ⟨order_five, fun _ hg hne => strict_of_excludesPeak hn excludesPeak_five hg hne⟩
  · exact theorem_one_through_four hn (by omega)

/-- Both conclusions of Theorem 1 for each positive order at most six. -/
theorem theorem_one_through_six (hn : 0 < n) (hn' : n ≤ 6) :
    IsLeast {K : ℝ≥0∞ | IsMeanBound n K} 1 ∧
    ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) →
      ¬ EqOn g (fun t => (meanPoly n g).eval t) (Icc 0 1) →
      supDist g (fun t => (meanPoly n g).eval t) (Icc 0 1) < modulus n g (Icc 0 1) := by
  by_cases he : n = 6
  · subst n
    exact ⟨order_six, fun _ hg hne => strict_of_excludesPeak hn excludesPeak_six hg hne⟩
  · exact theorem_one_through_five hn (by omega)


/-- Exclusion of a normalized maximum in all the finite cases of V5. -/
theorem excludesPeak_through_fourteen (hn : 0 < n) (hu : n ≤ 14) : ExcludesPeak n := by
  interval_cases n
  · exact excludesPeak_one
  · exact excludesPeak_two
  · exact excludesPeak_three
  · exact excludesPeak_four
  · exact excludesPeak_five
  · exact excludesPeak_six
  · exact excludesPeak_seven
  · exact excludesPeak_eight
  · exact excludesPeak_nine
  · exact excludesPeak_ten
  · exact excludesPeak_eleven
  · exact excludesPeak_twelve
  · exact excludesPeak_thirteen
  · exact excludesPeak_fourteen

/-- Both assertions of Theorem 1 for every positive order at most fourteen. -/
theorem theorem_one_through_fourteen (hn : 0 < n) (hu : n ≤ 14) :
    IsLeast {K : ℝ≥0∞ | IsMeanBound n K} 1 ∧
    ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) →
      ¬ EqOn g (fun t => (meanPoly n g).eval t) (Icc 0 1) →
      supDist g (fun t => (meanPoly n g).eval t) (Icc 0 1) < modulus n g (Icc 0 1) := by
  have hex := excludesPeak_through_fourteen hn hu
  exact ⟨exact_of_excludesPeak hn hex, fun _ hg hne => strict_of_excludesPeak hn hex hg hne⟩

end Whitney.Kryakin
