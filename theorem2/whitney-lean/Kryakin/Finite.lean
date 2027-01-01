import WhitneyLean
import Kryakin.Numeric

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/-! Each comparison is checked by reduction in the kernel.
Here m counts the cells on each half of the unit interval. -/

set_option maxHeartbeats 8000000 in
theorem bound_order_15 : qBound 15 4 < 1 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem bound_order_16 : qBound 16 3 < 1 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem bound_order_17 : qBound 17 1 < 1 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem bound_order_18 : qBound 18 1 < 1 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem bound_order_19 : qBound 19 1 < 1 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem bound_order_20 : qBound 20 1 < 1 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem bound_order_21 : qBound 21 1 < 1 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem bound_order_22 : qBound 22 1 < 1 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem bound_order_23 : qBound 23 1 < 1 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem bound_order_24 : qBound 24 1 < 1 := by decide +kernel

theorem rational_bound_15_24 (hl : 15 ≤ n) (hu : n ≤ 24) :
    ∃ m : ℕ, 0 < m ∧ qBound n m < 1 := by
  interval_cases n
  · exact ⟨4,by decide,bound_order_15⟩
  · exact ⟨3,by decide,bound_order_16⟩
  · exact ⟨1,by decide,bound_order_17⟩
  · exact ⟨1,by decide,bound_order_18⟩
  · exact ⟨1,by decide,bound_order_19⟩
  · exact ⟨1,by decide,bound_order_20⟩
  · exact ⟨1,by decide,bound_order_21⟩
  · exact ⟨1,by decide,bound_order_22⟩
  · exact ⟨1,by decide,bound_order_23⟩
  · exact ⟨1,by decide,bound_order_24⟩

end Whitney.Kryakin
