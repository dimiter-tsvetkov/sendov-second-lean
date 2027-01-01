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

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/-! Bounds on the harmonic sums and the first mean in Lemma 8 of V5. -/

theorem harmonic_250 :
    61/10 ≤ harmonicSum 250 ∧ harmonicSum 250 ≤ 25/4 := by
  let s := ∑ i ∈ Finset.range 250, 1/((i:ℚ)+1)
  have he : (61:ℚ)/10 ≤ s ∧ s ≤ 25/4 := by unfold s; decide +kernel
  have hc : (s:ℝ) = harmonicSum 250 := by simp [s,harmonicSum]
  have hl := (Rat.cast_le (K := ℝ)).mpr he.1
  have hu := (Rat.cast_le (K := ℝ)).mpr he.2
  push_cast at hl hu
  rw [← hc]
  exact ⟨hl,hu⟩

theorem harmonic_large (hn : 250 ≤ n) :
    61/10 ≤ harmonicSum n ∧ harmonicSum n ≤ (n:ℝ)/40 := by
  refine ⟨harmonic_250.1.trans (harmonic_mono hn),?_⟩
  induction hn with
  | refl => norm_num; linarith only [harmonic_250.2]
  | @step n hn ih =>
    rw [harmonic_succ,Nat.cast_succ]
    have h : (250:ℝ) ≤ n := by exact_mod_cast hn
    have hu : 1/((n:ℝ)+1) ≤ 1/40 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith

theorem weight_large (hn : 250 ≤ n) : ∑ j ∈ indices n, weight n j ≤ 41/40 := by
  rw [sum_indices]
  apply le_trans (weight_sum (by omega))
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : harmonicSum n / (n:ℝ) ≤ 1/40 := (div_le_iff₀ hp).mpr
    (by linarith only [(harmonic_large hn).2])
  linarith

theorem middle_large (hn : 250 ≤ n) : recip (middle n) ≤ 1/125 := by
  have he := recip_anti (i := 125) (j := middle n) (by omega) (by unfold middle; omega)
  norm_num [recip] at he ⊢
  exact he

theorem phi_sum_large (hn : 250 ≤ n) :
    6 ≤ ∑ i ∈ (indices n).erase (middle n), recip i := by
  have hh := erase_sum_lower (indices n) (middle n)
  rw [harmonic_indices] at hh
  linarith only [hh,(harmonic_large hn).1,middle_large hn]

theorem kernel_sum_large (hn : 250 ≤ n) {j : ℕ} (hj : 0 < j) :
    5 ≤ ∑ i ∈ ((indices n).erase j).erase (middle n), recip i := by
  have he := recip_anti (i := 1) (j := j) (by omega) hj
  rw [show recip 1 = 1 by norm_num [recip] ] at he
  rw [Finset.erase_right_comm]
  linarith only [erase_sum_lower ((indices n).erase (middle n)) j,phi_sum_large hn,he]

theorem kernel_decay_large (hn : 250 ≤ n) {j : ℕ} (hj : 0 < j)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    5*kernel n j v ≤ -deriv (kernel n j) v := by
  refine (mul_le_mul_of_nonneg_right (kernel_sum_large hn hj) (kernel_nonneg n j hv.2)).trans ?_
  exact grid_decay (s := ((indices n).erase j).erase (middle n))
    (fun _ hi => (mem_indices.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))).1)
    hv.1 hv.2

/-- Integrating the two inequalities for -V' and -vV' avoids any
comparison of the first mean with the exponential. -/
theorem area_and_moment {V : ℝ → ℝ} (hc : ContDiff ℝ 1 V)
    (h0 : V 0 = 1) (h1 : 0 ≤ V 1) {s : ℝ}
    (hd : ∀ v ∈ Icc (0:ℝ) 1, s * V v ≤ -deriv V v) :
    s * (∫ v in (0:ℝ)..1, V v) ≤ 1 ∧
    s * (∫ v in (0:ℝ)..1, v*V v) ≤ (∫ v in (0:ℝ)..1, V v) := by
  have ha := hc.continuous.intervalIntegrable (μ := volume) 0 1
  have hb := (hc.continuous_deriv le_rfl).intervalIntegrable (μ := volume) 0 1
  have hs := hc.differentiable one_ne_zero
  have hh := intervalIntegral.integral_mono_on zero_le_one (ha.const_mul s) hb.neg hd
  simp only [Pi.neg_apply] at hh
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_neg,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hs x) hb,h0] at hh
  refine ⟨by linarith only [hh,h1],?_⟩
  have hu : Continuous (fun x : ℝ => x*V x) := continuous_id.mul hc.continuous
  have hv : Continuous (fun x : ℝ => x*deriv V x) :=
    continuous_id.mul (hc.continuous_deriv le_rfl)
  have he := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one : (0:ℝ) ≤ 1)
    ((hu.intervalIntegrable _ _).const_mul s) (hv.intervalIntegrable _ _).neg
    (fun x hx => by
      change s*(x*V x) ≤ -(x*deriv V x)
      rw [mul_left_comm,← mul_neg]
      exact mul_le_mul_of_nonneg_left (hd x hx) hx.1)
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x : ℝ => x) (u' := fun _ => 1) (v := V) (v' := deriv V)
    (fun x _ => hasDerivAt_id' x) (fun x _ => (hs x).hasDerivAt)
    (intervalIntegrable_const) hb
  simp only [one_mul,zero_mul,sub_zero] at hi
  simp only [Pi.neg_apply] at he
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_neg,hi] at he
  linarith only [he,h1]

theorem area_large (hn : 250 ≤ n) {j : ℕ} (hj : j ∈ indices n)
    (hne : j ≠ middle n) :
    (41/40) * (∫ v in (0:ℝ)..1, kernel n j v) ≤ tailIntegral n 0 + 9/200 := by
  have hs := area_and_moment (kernel_smooth n j) (by simp [kernel])
    (kernel_nonneg n j (v := 1) le_rfl) (s := 5)
    (fun _ hv => kernel_decay_large hn (mem_indices.mp hj).1 hv)
  have hk := (kernel_smooth n j).continuous
  have hm : Continuous (fun x : ℝ => x*kernel n j x) := continuous_id.mul hk
  have hu : (∫ v in (0:ℝ)..1, kernel n j v) - tailIntegral n 0 ≤
      (∫ v in (0:ℝ)..1, v*kernel n j v) := by
    rw [tailIntegral,← intervalIntegral.integral_sub
      (hk.intervalIntegrable _ _) ((phi_smooth n).continuous.intervalIntegrable _ _)]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hk.sub (phi_smooth n).continuous).intervalIntegrable _ _) (hm.intervalIntegrable _ _) ?_
    intro v hv
    rw [phi_factor hj hne,sub_mul,one_mul,sub_sub_cancel]
    exact mul_le_mul_of_nonneg_right
      (div_le_self hv.1 (by exact_mod_cast (mem_indices.mp hj).1)) (kernel_nonneg _ _ hv.2)
  linarith only [hu,hs.1,hs.2]

theorem upperMean_large (hn : 250 ≤ n) : upperMean n ≤ 209/400 := by
  let c := (tailIntegral n 0 + 9/200) / (41/40)
  have hc : 0 ≤ c := by
    have := tail_nonneg n (t := 0) zero_le_one
    unfold c
    positivity
  have hu : meanError n ≤ (41/40)*c := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (weight_large hn) hc)
    rw [meanError,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    by_cases he : j = middle n
    · simp [he,weight]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg _ _)
    unfold c
    linarith only [area_large hn hj he]
  unfold upperMean
  unfold c at hu
  linarith only [hu]

end Whitney.Kryakin
