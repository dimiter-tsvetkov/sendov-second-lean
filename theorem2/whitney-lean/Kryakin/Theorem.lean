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

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

open scoped Topology

/-! Comparison with the two products V₁ and V₂. For j ≥ 2 the identity
(1 - v/j) Vⱼ = (1 - v/2) V₂ also controls 2 Vⱼ + v Vⱼ'. -/

theorem sum_weight_sixth (hn : 30 ≤ n) :
    ∑ j ∈ indices n, weight n j ≤ 7/6 := by
  have hh : harmonicSum n ≤ (n:ℝ)/6 := by
    induction hn with
    | refl => norm_num [harmonicSum,Finset.sum_range_succ]
    | @step n hn ih =>
      rw [harmonic_succ,Nat.cast_succ]
      have h : (30:ℝ) ≤ n := by exact_mod_cast hn
      have hb : 1/((n:ℝ)+1) ≤ 1/6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
  rw [sum_indices]
  apply le_trans (weight_sum (by omega))
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : harmonicSum n / (n:ℝ) ≤ 1/6 := (div_le_iff₀ hp).mpr (by linarith)
  linarith

theorem phi_le_kernel {j : ℕ} (hj : j ∈ indices n) (hne : j ≠ middle n)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : phi n v ≤ kernel n j v := by
  rw [phi_factor hj hne]
  exact mul_le_of_le_one_left (kernel_nonneg _ _ hv.2)
    (sub_le_self _ (div_nonneg hv.1 (Nat.cast_nonneg _)))

theorem kernel_two_factor (hn : 15 ≤ n) (v : ℝ) :
    phi n v = (1-v/2)*kernel n 2 v := by
  have hh : 2 ∈ indices n := mem_indices.mpr ⟨by omega,by omega⟩
  rw [phi_factor hh (by unfold middle; omega)]
  norm_num

theorem kernel_le_two (hn : 15 ≤ n) {j : ℕ} (hj : j ∈ indices n)
    (hne : j ≠ middle n) (hj' : 2 ≤ j) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    kernel n j v ≤ kernel n 2 v := by
  have hjr : (2:ℝ) ≤ j := by exact_mod_cast hj'
  have hu := div_le_div_of_nonneg_left hv.1 (by norm_num : (0:ℝ)<2) hjr
  apply le_of_mul_le_mul_left _ (show 0 < 1-v/2 by linarith [hv.2])
  rw [← kernel_two_factor hn, phi_factor hj hne]
  exact mul_le_mul_of_nonneg_right (by linarith) (kernel_nonneg _ _ hv.2)

theorem phi_point_identity {j : ℕ} (hj : j ∈ indices n)
    (hne : j ≠ middle n) (v : ℝ) :
    (1-v/(j:ℝ))*pointKernel n j v =
      (2*phi n v - v*psi n v) + v*(kernel n j v / j) := by
  have hd := ((hasDerivAt_const v (1:ℝ)).sub ((hasDerivAt_id' v).div_const (j:ℝ))).mul
    (((kernel_smooth n j).differentiable one_ne_zero v).hasDerivAt)
  have he := (phi_deriv n v).unique
    (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall (phi_factor hj hne)))
  change -psi n v = (0-1/(j:ℝ))*kernel n j v +
    (1-v/(j:ℝ))*deriv (kernel n j) v at he
  rw [phi_factor hj hne, pointKernel]
  linear_combination -v * he

theorem pointKernel_le_two (hn : 15 ≤ n) {j : ℕ} (hj : j ∈ indices n)
    (hne : j ≠ middle n) (hj' : 2 ≤ j) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    (1-v/(j:ℝ))*pointKernel n j v ≤ (1-v/2)*pointKernel n 2 v := by
  have hh : 2 ∈ indices n := mem_indices.mpr ⟨by omega,by omega⟩
  have he := phi_point_identity hh (by unfold middle; omega) v
  norm_num only [Nat.cast_ofNat] at he
  rw [phi_point_identity hj hne,he]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hv.1)
  exact (div_le_div_of_nonneg_left (kernel_nonneg n j hv.2) (by norm_num : (0:ℝ)<2)
    (by exact_mod_cast hj' : (2:ℝ) ≤ j)).trans
    (div_le_div_of_nonneg_right (kernel_le_two hn hj hne hj' hv) (by norm_num))

theorem shifted_point_le (hn : 15 ≤ n) {j : ℕ} (hj : j ∈ indices n)
    (hne : j ≠ middle n) (hj' : 2 ≤ j) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    pointKernel n j v - t ≤ max (pointKernel n 2 v - t) 0 := by
  rcases le_total (pointKernel n j v) 0 with he|he
  · exact le_max_of_le_right (by linarith)
  apply le_max_of_le_left
  refine sub_le_sub ?_ le_rfl
  have hjr : (2:ℝ) ≤ j := by exact_mod_cast hj'
  have hu := div_le_div_of_nonneg_left hv.1 (by norm_num : (0:ℝ)<2) hjr
  apply le_of_mul_le_mul_left _ (show 0 < 1-v/2 by linarith [hv.2])
  exact (mul_le_mul_of_nonneg_right (by linarith : 1-v/2 ≤ 1-v/(j:ℝ)) he).trans
    (pointKernel_le_two hn hj hne hj' hv)

theorem leftKernel_le_two (hn : 15 ≤ n) {j : ℕ} (hj : j ∈ indices n)
    (hne : j ≠ middle n) (hj' : 2 ≤ j) {v : ℝ} (hv : v ∈ Icc (0:ℝ) (1/2)) :
    max (leftKernel n j v) 0 ≤ max (leftKernel n 2 v) 0 +
      2*(kernel n 2 (2*v) - phi n (2*v)) := by
  have ht : 2*v ∈ Icc (0:ℝ) 1 := ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hp := kernel_nonneg n 2 ht.2
  have he := shifted_point_le hn hj hne hj' (v := v) ⟨hv.1,by linarith [hv.2]⟩
    (show 0 ≤ 2*kernel n 2 (2*v) by positivity)
  have hc := phi_le_kernel hj hne ht
  apply max_le
  · unfold leftKernel
    linarith only [he,hc]
  · apply add_nonneg (le_max_right _ _)
    rw [kernel_two_factor hn]
    nlinarith only [mul_nonneg ht.1 hp]

theorem split_le_two (hn : 15 ≤ n) {j : ℕ} (hj : j ∈ indices n)
    (hne : j ≠ middle n) (hj' : 2 ≤ j) :
    posSplit (leftKernel n j) (pointKernel n j) ≤
      posSplit (leftKernel n 2) (pointKernel n 2) +
      ((∫ v in (0:ℝ)..1, kernel n 2 v) - tailIntegral n 0) := by
  let g := fun t => kernel n 2 t - phi n t
  have hg : Continuous g := (kernel_smooth n 2).continuous.sub (phi_smooth n).continuous
  have hc : Continuous (fun r : ℝ => 2*g (2*r)) :=
    continuous_const.mul (hg.comp (continuous_const.mul continuous_id))
  have hl := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1/2)
    (((leftKernel_cont n j).max continuous_const).intervalIntegrable _ _)
    ((((leftKernel_cont n 2).max continuous_const).intervalIntegrable _ _).add
      (hc.intervalIntegrable _ _)) (fun v hv => leftKernel_le_two hn hj hne hj' hv)
  rw [intervalIntegral.integral_add
    (((leftKernel_cont n 2).max continuous_const).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),scale_two,mul_zero] at hl
  have hg' : (∫ v in (0:ℝ)..1, g v) =
      (∫ v in (0:ℝ)..1, kernel n 2 v) - tailIntegral n 0 :=
    intervalIntegral.integral_sub
      ((kernel_smooth n 2).continuous.intervalIntegrable _ _)
      ((phi_smooth n).continuous.intervalIntegrable _ _)
  rw [hg'] at hl
  have hr : posIntegral (pointKernel n j) (1/2) 1 ≤ posIntegral (pointKernel n 2) (1/2) 1 := by
    refine intervalIntegral.integral_mono_on (by norm_num : (1/2:ℝ) ≤ 1)
      (((pointKernel_cont n j).max continuous_const).intervalIntegrable _ _)
      (((pointKernel_cont n 2).max continuous_const).intervalIntegrable _ _) ?_
    intro r hr
    apply max_le _ (le_max_right _ _)
    simpa using shifted_point_le hn hj hne hj' (v := r) ⟨by linarith [hr.1],hr.2⟩
      (le_refl (0:ℝ))
  rw [posSplit,posSplit,add_right_comm]
  exact add_le_add hl hr

def kernelCost (n j : ℕ) :=
  (∫ v in (0:ℝ)..1, kernel n j v)/2 + 2*posSplit (leftKernel n j) (pointKernel n j)

def pairCost (n : ℕ) :=
  max (kernelCost n 1)
    (kernelCost n 2 + 2*((∫ v in (0:ℝ)..1, kernel n 2 v) - tailIntegral n 0))

theorem pairCost_nonneg (n : ℕ) : 0 ≤ pairCost n := by
  apply le_max_of_le_left
  have ha : 0 ≤ ∫ v in (0:ℝ)..1, kernel n 1 v :=
    intervalIntegral.integral_nonneg zero_le_one fun v hv => kernel_nonneg _ _ hv.2
  have hp (f : ℝ → ℝ) (a b : ℝ) (h : a ≤ b) : 0 ≤ posIntegral f a b :=
    intervalIntegral.integral_nonneg h fun _ _ => le_max_right _ _
  unfold kernelCost posSplit
  exact add_nonneg (by positivity) (mul_nonneg (by norm_num)
    (add_nonneg (hp _ _ _ (by norm_num)) (hp _ _ _ (by norm_num))))

theorem kernelCost_le_pair (hn : 15 ≤ n) {j : ℕ} (hj : j ∈ indices n)
    (hne : j ≠ middle n) : kernelCost n j ≤ pairCost n := by
  by_cases he : j = 1
  · subst j
    exact le_max_left _ _
  have hj' : 2 ≤ j := by have := (mem_indices.mp hj).1; omega
  have ha := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one : (0:ℝ) ≤ 1)
    ((kernel_smooth n j).continuous.intervalIntegrable _ _)
    ((kernel_smooth n 2).continuous.intervalIntegrable _ _)
    (fun v hv => kernel_le_two hn hj hne hj' hv)
  apply le_max_of_le_right
  unfold kernelCost
  linarith only [ha,split_le_two hn hj hne hj']

theorem kernelErrors_le_pair (hn : 30 ≤ n) :
    meanError n / 2 + errorR n ≤ (7/6)*pairCost n := by
  rw [meanError,errorR,Finset.sum_div,Finset.mul_sum, ← Finset.sum_add_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_weight_sixth hn) (pairCost_nonneg n))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  by_cases he : j = middle n
  · simp [he,weight]
  have hb := mul_le_mul_of_nonneg_left (kernelCost_le_pair (by omega) hj he) (weight_nonneg n j)
  unfold kernelCost at hb
  linarith only [hb]

theorem kernelBound_le_qPair (hn : 30 ≤ n) : kernelBound n ≤ (qPair n : ℝ) := by
  have hn' : 15 ≤ n := by omega
  have hM := errorM_le_qMain hn' (show 0 < 1 by decide)
  have he := kernelErrors_le_pair hn
  unfold qPair kernelBound upperMean
  dsimp only
  push_cast
  rw [qArea_phi,qArea_kernel,qArea_kernel]
  refine le_trans (b := (1-tailIntegral n 0)/2 + (qMain (n-2) (mainIndices n) 1 : ℝ) +
    7/6*pairCost n) (by linarith only [he,hM]) ?_
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold pairCost kernelCost
  exact max_le_max
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (split_le_qGap hn' (by decide) 1) (by norm_num)))
    (add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (split_le_qGap hn' (by decide) 2)
        (by norm_num))) le_rfl)

theorem theorem_one_of_pair (hn : 30 ≤ n) (hq : qPair n < 1) :
    IsLeast {K : ℝ≥0∞ | IsMeanBound n K} 1 ∧
    ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) →
      ¬ EqOn g (fun t => (meanPoly n g).eval t) (Icc 0 1) →
      supDist g (fun t => (meanPoly n g).eval t) (Icc 0 1) < modulus n g (Icc 0 1) :=
  theorem_one_of_kernel (by omega) ((kernelBound_le_qPair hn).trans_lt (by exact_mod_cast hq))

theorem kernelBound_lt_one_15_30 (hl : 15 ≤ n) (hu : n ≤ 30) : kernelBound n < 1 := by
  have hx : ∃ m : ℕ, 0 < m ∧ qBound n m < 1 := by
    rcases le_or_gt n 24 with h|h
    · exact rational_bound_15_24 hl h
    · exact rational_bound_25_30 (by omega) hu
  obtain ⟨m,hm,hq⟩ := hx
  exact (kernelBound_le_qBound hl hm).trans_lt (by exact_mod_cast hq)

/-- The stronger threshold in Lemma 9 holds on this range. -/
theorem kernelBound_lt_99_31_50 (hl : 31 ≤ n) (hu : n ≤ 50) : kernelBound n < 99/100 := by
  have he : (qPair n : ℝ) < ((99/100:ℚ) : ℝ) := Rat.cast_lt.mpr (pair_bound_31_50 hl hu)
  push_cast at he
  exact (kernelBound_le_qPair (by omega)).trans_lt he

theorem kernelBound_lt_one_15_50 (hl : 15 ≤ n) (hu : n ≤ 50) : kernelBound n < 1 := by
  rcases le_or_gt n 30 with h|h
  · exact kernelBound_lt_one_15_30 hl h
  · exact (kernelBound_lt_99_31_50 (by omega) hu).trans (by norm_num)

/-- The sharp constant and the strict inequality in Theorem 1 of V5. -/
theorem theorem_one_through_fifty (hn : 0 < n) (hu : n ≤ 50) :
    IsLeast {K : ℝ≥0∞ | IsMeanBound n K} 1 ∧
    ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) →
      ¬ EqOn g (fun t => (meanPoly n g).eval t) (Icc 0 1) →
      supDist g (fun t => (meanPoly n g).eval t) (Icc 0 1) < modulus n g (Icc 0 1) := by
  rcases le_or_gt n 14 with h|h
  · exact theorem_one_through_fourteen hn h
  · exact theorem_one_of_kernel h (kernelBound_lt_one_15_50 h hu)

theorem kernelBound_lt_99_31_60 (hl : 31 ≤ n) (hu : n ≤ 60) : kernelBound n < 99/100 := by
  rcases le_or_gt n 50 with h|h
  · exact kernelBound_lt_99_31_50 hl h
  · have he : (qPair n : ℝ) < ((99/100:ℚ) : ℝ) :=
      Rat.cast_lt.mpr (pair_bound_51_60 (by omega) hu)
    push_cast at he
    exact (kernelBound_le_qPair (by omega)).trans_lt he

/-- Both assertions hold unconditionally at all positive orders through sixty. -/
theorem theorem_one_through_sixty (hn : 0 < n) (hu : n ≤ 60) :
    IsLeast {K : ℝ≥0∞ | IsMeanBound n K} 1 ∧
    ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) →
      ¬ EqOn g (fun t => (meanPoly n g).eval t) (Icc 0 1) →
      supDist g (fun t => (meanPoly n g).eval t) (Icc 0 1) < modulus n g (Icc 0 1) := by
  rcases le_or_gt n 30 with h|h
  · exact theorem_one_through_fifty hn (by omega)
  · exact theorem_one_of_kernel (by omega)
      ((kernelBound_lt_99_31_60 h hu).trans (by norm_num))

end Whitney.Kryakin
