import WhitneyLean
import Kryakin.Numeric

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/-! Continuation of the rational comparison on the two half-intervals. -/

set_option maxHeartbeats 8000000 in
theorem bound_order_25 : qBound 25 1 < 1 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem bound_order_26 : qBound 26 1 < 1 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem bound_order_27 : qBound 27 1 < 1 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem bound_order_28 : qBound 28 1 < 1 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem bound_order_29 : qBound 29 1 < 1 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem bound_order_30 : qBound 30 1 < 1 := by decide +kernel

theorem rational_bound_25_30 (hl : 25 ≤ n) (hu : n ≤ 30) :
    ∃ m : ℕ, 0 < m ∧ qBound n m < 1 := by
  interval_cases n
  · exact ⟨1,by decide,bound_order_25⟩
  · exact ⟨1,by decide,bound_order_26⟩
  · exact ⟨1,by decide,bound_order_27⟩
  · exact ⟨1,by decide,bound_order_28⟩
  · exact ⟨1,by decide,bound_order_29⟩
  · exact ⟨1,by decide,bound_order_30⟩

end Whitney.Kryakin
