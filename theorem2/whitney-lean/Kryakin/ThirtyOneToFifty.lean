import WhitneyLean
import Kryakin.Pair

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/- The two comparison products suffice for the threshold 99/100. -/

set_option maxHeartbeats 8000000 in
theorem pair_order_31 : qPair 31 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_32 : qPair 32 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_33 : qPair 33 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_34 : qPair 34 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_35 : qPair 35 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_36 : qPair 36 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_37 : qPair 37 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_38 : qPair 38 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_39 : qPair 39 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_40 : qPair 40 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_41 : qPair 41 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_42 : qPair 42 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_43 : qPair 43 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_44 : qPair 44 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_45 : qPair 45 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_46 : qPair 46 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_47 : qPair 47 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_48 : qPair 48 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_49 : qPair 49 < 99/100 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_order_50 : qPair 50 < 99/100 := by decide +kernel

theorem pair_bound_31_50 (hl : 31 ≤ n) (hu : n ≤ 50) :
    qPair n < 99/100 := by
  interval_cases n
  · exact pair_order_31
  · exact pair_order_32
  · exact pair_order_33
  · exact pair_order_34
  · exact pair_order_35
  · exact pair_order_36
  · exact pair_order_37
  · exact pair_order_38
  · exact pair_order_39
  · exact pair_order_40
  · exact pair_order_41
  · exact pair_order_42
  · exact pair_order_43
  · exact pair_order_44
  · exact pair_order_45
  · exact pair_order_46
  · exact pair_order_47
  · exact pair_order_48
  · exact pair_order_49
  · exact pair_order_50

end Whitney.Kryakin
