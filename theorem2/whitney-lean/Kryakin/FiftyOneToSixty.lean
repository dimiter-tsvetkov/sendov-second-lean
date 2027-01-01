import WhitneyLean
import Kryakin.Pair

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/- Lemma 9 with two comparison products, orders 51 through 60. -/

set_option maxHeartbeats 8000000 in
theorem pair_order_51 : qPair 51 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_52 : qPair 52 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_53 : qPair 53 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_54 : qPair 54 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_55 : qPair 55 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_56 : qPair 56 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_57 : qPair 57 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_58 : qPair 58 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_59 : qPair 59 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_60 : qPair 60 < 99/100 := by decide +kernel

theorem pair_bound_51_60 (hl : 51 ≤ n) (hu : n ≤ 60) :
    qPair n < 99/100 := by
  interval_cases n
  · exact pair_order_51
  · exact pair_order_52
  · exact pair_order_53
  · exact pair_order_54
  · exact pair_order_55
  · exact pair_order_56
  · exact pair_order_57
  · exact pair_order_58
  · exact pair_order_59
  · exact pair_order_60

end Whitney.Kryakin
