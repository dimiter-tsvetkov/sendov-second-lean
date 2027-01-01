import WhitneyLean
import Kryakin.Scale
import Kryakin.Numeric

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

open scoped Topology

/-! The exceptional term at the first node in Lemma 6. -/

theorem slope_one_nonneg (hn : 3 ≤ n) : 0 ≤ slope n 1 :=
  sub_nonneg.mpr (recip_anti (by omega) (by unfold middle; omega))

theorem weighted_endpoint (hn : 3 ≤ n) {j : ℕ} (hj : j ∈ indices n) :
    weight n j * kernel n j 1 = if j = 1 then alpha n 1 / n else 0 := by
  have he := factor_split hj 1
  rw [phi_one hn, zero_add, mul_one, one_mul] at he
  change alpha n j * |slope n j| * kernel n j 1 = _
  split_ifs with h
  · subst j
    rw [abs_of_nonneg (slope_one_nonneg hn), mul_assoc, ← he, factor_one (by omega)]
    push_cast
    ring
  · have hz := factor_zero (n := n) (i := 1) (j := j) (by omega) (Ne.symm h)
    rw [Nat.cast_one] at hz
    rw [hz, mul_zero] at he
    rw [mul_assoc, ← abs_of_nonneg (kernel_nonneg n j (v := 1) le_rfl),
      ← abs_mul, ← he, abs_zero, mul_zero]

theorem endpoint_sum (hn : 3 ≤ n) :
    ∑ j ∈ indices n, weight n j * kernel n j 1 = alpha n 1 / n := by
  rw [Finset.sum_eq_single_of_mem 1 (mem_indices.mpr ⟨by omega,by omega⟩)]
  · simpa using weighted_endpoint hn (j := 1) (mem_indices.mpr ⟨by omega,by omega⟩)
  · intro j hj h
    simp [weighted_endpoint hn hj, h]

/-- On the two half intervals we use the appropriate polynomial pieces.
No convention at the jump is needed. -/
def leftKernel (n j : ℕ) (r : ℝ) := pointKernel n j r - 2*kernel n j (2*r)

theorem leftKernel_cont (n j : ℕ) : Continuous (leftKernel n j) :=
  (pointKernel_cont n j).sub (continuous_const.mul
    ((kernel_smooth n j).continuous.comp (continuous_const.mul continuous_id)))

theorem point_integral (n j : ℕ) :
    (∫ r in (0:ℝ)..1, pointKernel n j r) =
      kernel n j 1 + ∫ r in (0:ℝ)..1, kernel n j r := by
  have hd (v : ℝ) :
      HasDerivAt (fun r => r*kernel n j r) (pointKernel n j v - kernel n j v) v := by
    convert (hasDerivAt_id' v).fun_mul
      (((kernel_smooth n j).differentiable one_ne_zero v).hasDerivAt) using 1
    unfold pointKernel
    ring
  have hp := (pointKernel_cont n j).intervalIntegrable (μ := volume) 0 1
  have hk := (kernel_smooth n j).continuous.intervalIntegrable (μ := volume) 0 1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hp.sub hk)
  rw [intervalIntegral.integral_sub hp hk, one_mul, zero_mul, sub_zero] at he
  linarith only [he]

theorem scale_two (g : ℝ → ℝ) (x : ℝ) :
    (∫ r in x..(1/2:ℝ), 2*g (2*r)) = ∫ v in 2*x..1, g v := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left g (by norm_num : (2:ℝ) ≠ 0),
    smul_eq_mul, mul_inv_cancel_left₀ (by norm_num : (2:ℝ) ≠ 0)]
  norm_num

theorem jump_integral (n j : ℕ) :
    (∫ r in (0:ℝ)..1/2, leftKernel n j r) +
      (∫ r in (1/2:ℝ)..1, pointKernel n j r) = kernel n j 1 := by
  have hp := pointKernel_cont n j
  have hk : Continuous (fun r => 2 * kernel n j (2*r)) :=
    continuous_const.mul ((kernel_smooth n j).continuous.comp
      (continuous_const.mul continuous_id))
  unfold leftKernel
  rw [intervalIntegral.integral_sub (hp.intervalIntegrable _ _) (hk.intervalIntegrable _ _),
    scale_two, mul_zero, sub_add_eq_add_sub,
    intervalIntegral.integral_add_adjacent_intervals (hp.intervalIntegrable _ _)
      (hp.intervalIntegrable _ _), point_integral, add_sub_cancel_right]

def posIntegral (k : ℝ → ℝ) (a b : ℝ) := ∫ r in a..b, max (k r) 0

def posSplit (k l : ℝ → ℝ) :=
  posIntegral k 0 (1/2) + posIntegral l (1/2) 1

theorem abs_positive {k : ℝ → ℝ} (hk : Continuous k) (a b : ℝ) :
    (∫ r in a..b, |k r|) = 2*posIntegral k a b - ∫ r in a..b, k r := by
  have hp : Continuous (fun r => max (k r) 0) := hk.max continuous_const
  rw [posIntegral, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((hp.intervalIntegrable a b).const_mul _) (hk.intervalIntegrable a b)]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  by_cases h : 0 ≤ k r
  · rw [abs_of_nonneg h, max_eq_left h]; ring
  · rw [abs_of_nonpos (le_of_not_ge h), max_eq_right (le_of_not_ge h)]; ring

theorem against_le {k g : ℝ → ℝ} {a x b M : ℝ} (hax : a ≤ x) (hxb : x ≤ b)
    (hk : Continuous k) (hg : ContinuousOn g (Icc x b)) (hM : 0 ≤ M)
    (h : ∀ r ∈ Icc x b, |g r| ≤ M) :
    |∫ r in x..b, k r*g r| ≤ M*(2*posIntegral k a b - ∫ r in a..b, k r) := by
  rw [← abs_positive hk]
  have ha : IntervalIntegrable (fun r => k r*g r) volume x b :=
    (hk.continuousOn.mul hg).intervalIntegrable_of_Icc hxb
  have hb : (∫ r in x..b, |k r|) ≤ ∫ r in a..b, |k r| := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hk.abs.intervalIntegrable a x) (hk.abs.intervalIntegrable x b)]
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg hax (fun _ _ => abs_nonneg _))
  refine (intervalIntegral.abs_integral_le_integral_abs hxb).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hM)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hxb ha.abs
    ((hk.abs.intervalIntegrable x b).const_mul _) fun r hr => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h r hr) (abs_nonneg _)

def pairedIntegral (x : ℝ) (k l g : ℝ → ℝ) :=
  (∫ r in x..1/2, k r*g r) + (∫ r in (1/2:ℝ)..1, l r*g r)

theorem paired_le {x M : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    {k l g : ℝ → ℝ} (hk : Continuous k) (hl : Continuous l)
    (hg : ContinuousOn g (Icc x 1)) (hM : 0 ≤ M) (h : ∀ r ∈ Icc x 1, |g r| ≤ M) :
    |pairedIntegral x k l g| ≤ M * (2*posSplit k l -
      ((∫ r in (0:ℝ)..1/2, k r) + ∫ r in (1/2:ℝ)..1, l r)) := by
  have hh : (1/2:ℝ) ≤ 1 := by norm_num
  have ha := against_le hx hx' hk (hg.mono (Icc_subset_Icc_right hh)) hM
    (fun r hr => h r ⟨hr.1,hr.2.trans hh⟩)
  have hb := against_le le_rfl hh hl (hg.mono (Icc_subset_Icc_left hx')) hM
    (fun r hr => h r ⟨hx'.trans hr.1,hr.2⟩)
  unfold pairedIntegral posSplit
  refine (abs_add_le _ _).trans ((add_le_add ha hb).trans ?_)
  exact le_of_eq (by ring)

def rowGap (n : ℕ) (f : ℝ → ℝ) (x : ℝ) (j : ℕ) :=
  (∫ r in x..1, pointKernel n j r*row n f (x/r) j) -
    ∫ v in 2*x..1, kernel n j v*row n f (2*x/v) j

theorem ZeroMeans.rowGap_eq (H : ZeroMeans n f) {x : ℝ} (hx : 0 < x)
    (hx' : x ≤ 1/2) {j : ℕ} (hj : j ≤ n) :
    rowGap n f x j = pairedIntegral x (leftKernel n j) (pointKernel n j)
      (fun r => row n f (x/r) j) := by
  let g (r : ℝ) := row n f (x/r) j
  have hh : (1/2:ℝ) ≤ 1 := by norm_num
  have hg : ContinuousOn g (Icc x 1) := H.row_cont hx hj
  have hp : ContinuousOn (fun r => pointKernel n j r*g r) (Icc x 1) :=
    (pointKernel_cont n j).continuousOn.mul hg
  have hl := (hp.mono (Icc_subset_Icc_right hh)).intervalIntegrable_of_Icc
    (μ := volume) hx'
  have hr := (hp.mono (Icc_subset_Icc_left hx')).intervalIntegrable_of_Icc
    (μ := volume) hh
  have hu : Continuous (fun r => 2 * kernel n j (2*r)) :=
    continuous_const.mul ((kernel_smooth n j).continuous.comp
      (continuous_const.mul continuous_id))
  have hk : IntervalIntegrable (fun r => 2*kernel n j (2*r)*g r) volume x (1/2) :=
    (hu.continuousOn.mul (hg.mono (Icc_subset_Icc_right hh))).intervalIntegrable_of_Icc hx'
  have he : (∫ r in x..1/2, 2*kernel n j (2*r)*g r) =
      ∫ v in 2*x..1, kernel n j v*row n f (2*x/v) j := by
    rw [← scale_two (fun v => kernel n j v*row n f (2*x/v) j) x]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [g]
    rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0), mul_assoc]
  change ((∫ r in x..1, pointKernel n j r*g r) - _) =
    ((∫ r in x..1/2, (pointKernel n j r - 2*kernel n j (2*r))*g r) +
      (∫ r in (1/2:ℝ)..1, pointKernel n j r*g r))
  simp only [sub_mul]
  rw [← he, ← intervalIntegral.integral_add_adjacent_intervals hl hr,
    intervalIntegral.integral_sub hl hk]
  ring

theorem Normalized.rowGap_le (H : Normalized n f) {x : ℝ} (hx : 0 < x)
    (hx' : x ≤ 1/2) {j : ℕ} (hj : j ≤ n) :
    |slope n j * rowGap n f x j| ≤
      weight n j * (2 * posSplit (leftKernel n j) (pointKernel n j) - kernel n j 1) := by
  have he := paired_le hx.le hx' (leftKernel_cont n j) (pointKernel_cont n j)
    (H.row_cont hx hj) (alpha_bounds n j).1 (fun _ hv => H.row_alpha hx hv hj)
  rw [jump_integral] at he
  rw [abs_mul, H.rowGap_eq hx hx' hj, weight, mul_assoc, mul_left_comm (alpha n j)]
  exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

def errorR (n : ℕ) :=
  2 * ∑ j ∈ indices n, weight n j * posSplit (leftKernel n j) (pointKernel n j)

def weightedGap (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :=
  (∑ j ∈ indices n, slope n j * rowGap n f x j) - row n f x 1 / n

/-- The contribution bounded by R_n in Lemma 6, including the node at j=1. -/
theorem Normalized.weightedGap_le (H : Normalized n f) (hn : 3 ≤ n)
    {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) : |weightedGap n f x| ≤ errorR n := by
  have hs : (∑ j ∈ indices n, |slope n j * rowGap n f x j|) ≤
      ∑ j ∈ indices n, weight n j *
        (2 * posSplit (leftKernel n j) (pointKernel n j) - kernel n j 1) :=
    Finset.sum_le_sum fun _ hj => H.rowGap_le hx hx' (mem_indices.mp hj).2
  simp only [mul_sub, Finset.sum_sub_distrib, endpoint_sum hn] at hs
  have he : |row n f x 1 / n| ≤ alpha n 1 / n := by
    rw [abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right
      (H.fixed_alpha (origin_fits hx (by linarith) (show 1 ≤ n by omega))) (Nat.cast_nonneg _)
  unfold weightedGap
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  refine le_trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans hs) he) ?_
  rw [sub_add_cancel, errorR, Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => by ring)

def mainGap (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :=
  (∫ v in x..1, psi n v * (f 0 - diff n (x/v) f 0)) -
    (phi n (2*x)*f 0 - ∫ v in 2*x..1, psi n v * row n f (2*x/v) 0)

theorem ZeroMeans.gap_eq (H : ZeroMeans n f) (hn : 3 ≤ n)
    {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) :
    f x - lineMean f 0 (2*x) = mainGap n f x + weightedGap n f x := by
  rw [H.scale_point hn hx (by linarith), H.scale_mean hn (by positivity : 0 < 2*x)
    (by linarith)]
  unfold mainGap weightedGap rowGap
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

theorem Normalized.deviation_le (H : Normalized n f) (hn : 3 ≤ n)
    {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) :
    |f x - lineMean f 0 (2*x)| ≤ |mainGap n f x| + errorR n := by
  rw [H.gap_eq hn hx hx']
  exact (abs_add_le _ _).trans (add_le_add le_rfl (H.weightedGap_le hn hx hx'))

/-! The main kernel of Lemma 6. Write B for the average subtracted
from ψ, and b(r) = r B(r). Only 0 ≤ r ≤ 1 is needed. -/

def moment (n : ℕ) (u : ℝ) := ∫ v in (0:ℝ)..u, v*psi n v

def averageL (n : ℕ) (r : ℝ) := ∫ u in (0:ℝ)..1, 2*u*psi n (2*r*u)

def averageR (n : ℕ) (r : ℝ) := moment n 1 / (2*(max r (1/2))^2)

def mainL (n : ℕ) (r : ℝ) := psi n r - averageL n r

def mainR (n : ℕ) (r : ℝ) := psi n r - averageR n r

def errorM (n : ℕ) := 2 * posSplit (mainL n) (mainR n)

theorem averageL_cont (n : ℕ) : Continuous (averageL n) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun r u : ℝ => 2*u*psi n (2*r*u))
  unfold Function.uncurry
  have hp := psi_cont n
  fun_prop

theorem averageR_cont (n : ℕ) : Continuous (averageR n) := by
  have hc : Continuous (fun r : ℝ => 2*(max r (1/2))^2) := by fun_prop
  unfold averageR
  refine continuous_const.div hc ?_
  intro x
  have hx : 0 < max x (1/2:ℝ) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  exact mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (pow_ne_zero 2 hx.ne')

theorem mainL_cont (n : ℕ) : Continuous (mainL n) := (psi_cont n).sub (averageL_cont n)

theorem mainR_cont (n : ℕ) : Continuous (mainR n) := (psi_cont n).sub (averageR_cont n)

theorem averageL_eq (n : ℕ) {r : ℝ} (hr : 0 < r) :
    averageL n r = moment n (2*r)/(2*r^2) := by
  have he := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun v => v*psi n v) (by positivity : 2*r ≠ 0)
  rw [mul_zero, mul_one, smul_eq_mul] at he
  have hd : (fun u => 2*r*u*psi n (2*r*u)) = fun u => r*(2*u*psi n (2*r*u)) := by
    funext u
    ring
  rw [hd, intervalIntegral.integral_const_mul] at he
  change r * averageL n r = (2*r)⁻¹ * moment n (2*r) at he
  field_simp at he ⊢
  linarith only [he]

theorem averageR_eq (n : ℕ) {r : ℝ} (hr : 1/2 ≤ r) :
    averageR n r = moment n 1/(2*r^2) := by
  rw [averageR, max_eq_left hr]

theorem average_mid (n : ℕ) : averageL n (1/2) = averageR n (1/2) := by
  rw [averageL_eq n (by norm_num), averageR_eq n le_rfl]
  norm_num

theorem averageR_nonneg (n : ℕ) : 0 ≤ averageR n 1 := by
  apply div_nonneg _ (by positivity)
  exact intervalIntegral.integral_nonneg zero_le_one fun v hv =>
    mul_nonneg hv.1 (psi_nonneg n hv.2)

theorem averageL_diff (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun z => z*averageL n z) (2*psi n (2*r)-averageL n r) r := by
  have hp : Continuous (fun v => v*psi n v) := continuous_id.mul (psi_cont n)
  have hc := (hasDerivAt_id' r).const_mul (2:ℝ)
  have hd : HasDerivAt (fun z => moment n (2*z)) (2*r*psi n (2*r)*(2*1)) r :=
    ((hp.integral_hasStrictDerivAt 0 (2*r)).hasDerivAt.comp r hc)
  have hq := hd.div hc (by positivity : 2*r ≠ 0)
  have he : 2*psi n (2*r)-averageL n r =
      (2*r*psi n (2*r)*(2*1)*(2*r)-moment n (2*r)*(2*1))/(2*r)^2 := by
    rw [averageL_eq n hr]
    field_simp
  rw [he]
  apply hq.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with z hz
  change z*averageL n z = moment n (2*z)/(2*z)
  rw [averageL_eq n hz]
  field_simp

theorem averageR_diff (n : ℕ) {r : ℝ} (hr : 1/2 < r) :
    HasDerivAt (fun z => z*averageR n z) (0-averageR n r) r := by
  have hr0 : 0 < r := by linarith
  have hq := (hasDerivAt_const r (moment n 1)).div ((hasDerivAt_id' r).const_mul (2:ℝ))
    (by positivity : 2*r ≠ 0)
  have he : 0-averageR n r =
      (0*(2*r)-moment n 1*(2*1))/(2*r)^2 := by
    rw [averageR_eq n hr.le]
    field_simp
    ring
  rw [he]
  apply hq.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with z hz
  have hz0 : 0 < z := by linarith
  change z*averageR n z = moment n 1/(2*z)
  rw [averageR_eq n hz.le]
  field_simp

theorem phi_deriv (n : ℕ) (r : ℝ) : HasDerivAt (phi n) (-psi n r) r := by
  rw [psi, neg_neg]
  exact ((phi_smooth n).differentiable one_ne_zero r).hasDerivAt

theorem psi_integral (n : ℕ) (a b : ℝ) :
    (∫ r in a..b, psi n r) = phi n a - phi n b := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun r => -psi n r) (fun r _ => phi_deriv n r)
    ((psi_cont n).neg.intervalIntegrable a b)
  rw [intervalIntegral.integral_neg] at he
  linarith only [he]

theorem mainL_integral (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∫ r in (0:ℝ)..x, mainL n r) = phi n (2*x) - phi n x + x*averageL n x := by
  let g (r : ℝ) := phi n (2*r) - phi n r + r*averageL n r
  have hc : Continuous g := by
    have hp := (phi_smooth n).continuous
    have ha := averageL_cont n
    unfold g
    fun_prop
  have hd (r : ℝ) (hr : r ∈ Ioo (0:ℝ) x) : HasDerivAt g (mainL n r) r := by
    have hp := (phi_deriv n (2*r)).comp r ((hasDerivAt_id' r).const_mul (2:ℝ))
    have he := (hp.sub (phi_deriv n r)).add (averageL_diff n hr.1)
    convert he using 1
    · rfl
    unfold mainL
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hc.continuousOn hd
    ((mainL_cont n).intervalIntegrable _ _)]
  simp [g]

theorem mainR_integral (n : ℕ) :
    (∫ r in (1/2:ℝ)..1, mainR n r) =
      averageR n 1 - phi n 1 - ((1/2)*averageR n (1/2) - phi n (1/2)) := by
  let g (r : ℝ) := r*averageR n r - phi n r
  have hc : Continuous g :=
    (continuous_id.mul (averageR_cont n)).sub (phi_smooth n).continuous
  have hd (r : ℝ) (hr : r ∈ Ioo (1/2:ℝ) 1) : HasDerivAt g (mainR n r) r := by
    convert (averageR_diff n hr.1).sub (phi_deriv n r) using 1
    unfold mainR
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (1/2:ℝ) ≤ 1)
    hc.continuousOn hd ((mainR_cont n).intervalIntegrable _ _)]
  simp [g]

theorem main_total (n : ℕ) :
    (∫ r in (0:ℝ)..1/2, mainL n r) + (∫ r in (1/2:ℝ)..1, mainR n r) = averageR n 1 := by
  rw [mainL_integral n (by norm_num), mainR_integral, average_mid, show (2:ℝ)*(1/2) = 1 by norm_num]
  ring

/-- Integrating (r B(r) A₀(x/r))' on one of the two intervals
replaces an integral of A₀ by one of S. -/
theorem ZeroMeans.average_transfer (H : ZeroMeans n f) {x a b : ℝ} (hx : 0 < x)
    (ha : x ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {B p : ℝ → ℝ}
    (hc : Continuous B) (hp : Continuous p)
    (hd : ∀ r ∈ Ioo a b, HasDerivAt (fun z => z*B z) (p r - B r) r) :
    (∫ r in a..b, p r * row n f (x/r) 0) =
      b*B b*row n f (x/b) 0 - a*B a*row n f (x/a) 0 +
        ∫ r in a..b, B r*diff n (x/r) f 0 := by
  let g (r : ℝ) := r*B r*row n f (x/r) 0
  have hA := (H.row_cont hx (Nat.zero_le n)).mono (Icc_subset_Icc ha hb)
  have hS := (H.diff_cont hx).mono (Icc_subset_Icc ha hb)
  have hg : ContinuousOn g (Icc a b) := (continuous_id.mul hc).continuousOn.mul hA
  have h₁ : IntervalIntegrable (fun r => p r*row n f (x/r) 0) volume a b :=
    (hp.continuousOn.mul hA).intervalIntegrable_of_Icc hab
  have h₂ : IntervalIntegrable (fun r => B r*diff n (x/r) f 0) volume a b :=
    (hc.continuousOn.mul hS).intervalIntegrable_of_Icc hab
  have hder (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt g (p r*row n f (x/r) 0 - B r*diff n (x/r) f 0) r := by
    have hrx := ha.trans_lt hr.1
    have hr0 := hx.trans hrx
    convert (hd r hr).fun_mul (H.origin_diff hx hrx) using 1
    field_simp
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hg hder (h₁.sub h₂)
  rw [intervalIntegral.integral_sub h₁ h₂] at he
  exact (sub_eq_iff_eq_add.mp he)

theorem ZeroMeans.average_identity (H : ZeroMeans n f) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) :
    (∫ v in 2*x..1, psi n v*row n f (2*x/v) 0) =
      averageR n 1*row n f x 0 - x*averageL n x*f 0 +
        pairedIntegral x (averageL n) (averageR n) (fun r => diff n (x/r) f 0) := by
  have hh : (1/2:ℝ) ≤ 1 := by norm_num
  have hp : Continuous (fun r => 2 * psi n (2*r)) :=
    continuous_const.mul ((psi_cont n).comp (continuous_const.mul continuous_id))
  have hl := H.average_transfer hx le_rfl hx' hh (averageL_cont n) hp
    (fun _ hr => averageL_diff n (hx.trans hr.1))
  have hr := H.average_transfer hx hx' hh le_rfl (averageR_cont n)
    (continuous_const (y := (0:ℝ))) (fun _ hr => averageR_diff n hr.1)
  have he : (∫ v in 2*x..1, psi n v*row n f (2*x/v) 0) =
      ∫ r in x..1/2, 2 * psi n (2*r)*row n f (x/r) 0 := by
    rw [← scale_two (fun v => psi n v*row n f (2*x/v) 0) x]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0), mul_assoc]
  rw [he, hl, average_mid, div_self hx.ne', H.origin_one]
  simp only [zero_mul, intervalIntegral.integral_zero, one_mul, div_one] at hr
  unfold pairedIntegral
  linarith only [hr]

theorem paired_diff {x : ℝ} (hx' : x ≤ 1/2) {k l m g : ℝ → ℝ}
    (hk : Continuous k) (hl : Continuous l) (hm : Continuous m)
    (hg : ContinuousOn g (Icc x 1)) :
    pairedIntegral x (fun r => k r - l r) (fun r => k r - m r) g =
      (∫ r in x..1, k r*g r) - pairedIntegral x l m g := by
  have hh : (1/2:ℝ) ≤ 1 := by norm_num
  have ha (u : ℝ → ℝ) (hu : Continuous u) :
      IntervalIntegrable (fun r => u r*g r) volume x (1/2) :=
    (hu.continuousOn.mul (hg.mono (Icc_subset_Icc_right hh))).intervalIntegrable_of_Icc hx'
  have hb (u : ℝ → ℝ) (hu : Continuous u) :
      IntervalIntegrable (fun r => u r*g r) volume (1/2) 1 :=
    (hu.continuousOn.mul (hg.mono (Icc_subset_Icc_left hx'))).intervalIntegrable_of_Icc hh
  unfold pairedIntegral
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub (ha k hk) (ha l hl),
    intervalIntegral.integral_sub (hb k hk) (hb m hm),
    ← intervalIntegral.integral_add_adjacent_intervals (ha k hk) (hb k hk)]
  ring

theorem ZeroMeans.mainGap_eq (H : ZeroMeans n f) (hn : 3 ≤ n)
    {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) :
    mainGap n f x =
      averageR n 1 * row n f x 0 -
        ((∫ r in (0:ℝ)..x, mainL n r) * f 0 +
          pairedIntegral x (mainL n) (mainR n) (fun r => diff n (x/r) f 0)) := by
  have h₁ := ((psi_cont n).intervalIntegrable (μ := volume) x 1).mul_const (f 0)
  have h₂ : IntervalIntegrable (fun v => psi n v*diff n (x/v) f 0) volume x 1 :=
    ((psi_cont n).continuousOn.mul (H.diff_cont hx)).intervalIntegrable_of_Icc (by linarith)
  have he : pairedIntegral x (mainL n) (mainR n) (fun r => diff n (x/r) f 0) = _ :=
    paired_diff hx' (psi_cont n) (averageL_cont n) (averageR_cont n) (H.diff_cont hx)
  rw [mainGap, H.average_identity hx hx', mainL_integral n hx.le, he]
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_mul_const,
    psi_integral, phi_one hn]
  ring

theorem prefix_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    {k l g : ℝ → ℝ} (hk : Continuous k) (hl : Continuous l)
    (hg : ContinuousOn g (Icc x 1)) (h : ∀ r ∈ Icc x 1, |g r| ≤ 1)
    {c : ℝ} (hc : |c| ≤ 1) :
    |(∫ r in (0:ℝ)..x, k r)*c + pairedIntegral x k l g| ≤
      2*posSplit k l - ((∫ r in (0:ℝ)..1/2, k r) + ∫ r in (1/2:ℝ)..1, l r) := by
  have hh : (1/2:ℝ) ≤ 1 := by norm_num
  have hp : |(∫ r in (0:ℝ)..x, k r)*c| ≤ ∫ r in (0:ℝ)..x, |k r| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hc).trans
      (intervalIntegral.abs_integral_le_integral_abs hx)
  have ha := against_le (le_refl x) hx' hk (hg.mono (Icc_subset_Icc_right hh)) zero_le_one
    (fun r hr => h r ⟨hr.1,hr.2.trans hh⟩)
  have hb := against_le le_rfl hh hl (hg.mono (Icc_subset_Icc_left hx')) zero_le_one
    (fun r hr => h r ⟨hx'.trans hr.1,hr.2⟩)
  rw [one_mul, ← abs_positive hk] at ha
  rw [one_mul, ← abs_positive hl] at hb
  unfold pairedIntegral posSplit
  refine (abs_add_le _ _).trans ((add_le_add hp
    ((abs_add_le _ _).trans (add_le_add ha hb))).trans ?_)
  rw [← add_assoc, intervalIntegral.integral_add_adjacent_intervals
    (hk.abs.intervalIntegrable 0 x) (hk.abs.intervalIntegrable x (1/2)), abs_positive hk, abs_positive hl]
  exact le_of_eq (by ring)

theorem Normalized.mainGap_le (H : Normalized n f) (hn : 3 ≤ n)
    {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) : |mainGap n f x| ≤ errorM n := by
  have ha (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) : |row n f s 0| ≤ 1 :=
    H.fixed_bound (origin_fits hs hs' (Nat.zero_le n))
  have h0 := ha 1 zero_lt_one le_rfl
  rw [H.origin_one] at h0
  have hp := prefix_le hx.le hx' (mainL_cont n) (mainR_cont n)
    (H.diff_cont hx) (fun _ hr => H.step_zero (scale_mem hx hr).1.le (scale_mem hx hr).2) h0
  rw [main_total] at hp
  have hb : |averageR n 1 * row n f x 0| ≤ averageR n 1 := by
    rw [abs_mul, abs_of_nonneg (averageR_nonneg n)]
    exact mul_le_of_le_one_right (averageR_nonneg n) (ha x hx (by linarith))
  rw [H.mainGap_eq hn hx hx', sub_eq_add_neg, errorM]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact (add_le_add hb hp).trans (le_of_eq (by ring))

/-- Lemma 6. The kernels defining M_n and R_n are integrated separately
on either side of the jump at 1/2. -/
theorem lemma_six (H : Normalized n f) (hn : 3 ≤ n)
    {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) :
    |f x - lineMean f 0 (2*x)| ≤ errorM n + errorR n :=
  (H.deviation_le hn hx hx').trans (add_le_add (H.mainGap_le hn hx hx') le_rfl)

/-! Bounds on the second half of the first cell. All constants
in this argument are rational. -/

theorem sum_indices (g : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ indices n, g i = ∑ i ∈ Finset.range n, g (i+1) := by
  have he := split_indices n g
  rw [Finset.sum_range_succ'] at he
  exact (add_right_cancel he).symm

theorem harmonic_indices (n : ℕ) :
    ∑ i ∈ indices n, recip i = harmonicSum n := by
  rw [sum_indices]
  exact partial_harmonic n

theorem harmonic_fifteen (hn : 15 ≤ n) :
    25/8 ≤ harmonicSum n ∧ harmonicSum n ≤ (n:ℝ)/4 := by
  induction hn with
  | refl => norm_num [harmonicSum, Finset.sum_range_succ]
  | @step n hn ih =>
    rw [harmonicSum, Finset.sum_range_succ, Nat.cast_succ]
    have hn' : 15 ≤ (n:ℝ) := by exact_mod_cast hn
    have hh : 1/((n:ℝ)+1) ≤ 1/4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    unfold harmonicSum at ih
    exact ⟨ih.1.trans (le_add_of_nonneg_right (by positivity)), by linarith [ih.2]⟩

theorem weight_fifteen (hn : 15 ≤ n) : ∑ j ∈ indices n, weight n j ≤ 5/4 := by
  rw [sum_indices]
  refine (weight_sum (by omega : 4 ≤ n)).trans ?_
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : harmonicSum n / (n:ℝ) ≤ 1/4 := by
    rw [div_le_iff₀ hn']
    linarith only [(harmonic_fifteen hn).2]
  linarith only [he]

theorem middle_small (hn : 15 ≤ n) : recip (middle n) ≤ 1/8 := by
  have he := recip_anti (i := 8) (j := middle n) (by omega) (by unfold middle; omega)
  norm_num [recip] at he ⊢
  exact he

theorem erase_sum_lower (s : Finset ℕ) (j : ℕ) :
    (∑ i ∈ s, recip i) - recip j ≤ ∑ i ∈ s.erase j, recip i := by
  by_cases hj : j ∈ s
  · rw [← Finset.sum_erase_add _ _ hj, add_sub_cancel_right]
  · rw [Finset.erase_eq_of_notMem hj]
    exact sub_le_self _ (by unfold recip; positivity)

theorem kernel_sum_lower (hn : 15 ≤ n) {j : ℕ} (hj : 0 < j) :
    2 ≤ ∑ i ∈ ((indices n).erase j).erase (middle n), recip i := by
  have he := recip_anti (i := 1) (j := j) (by omega) hj
  rw [show recip 1 = 1 by norm_num [recip] ] at he
  have hh := erase_sum_lower (indices n) j
  rw [harmonic_indices] at hh
  linarith only [erase_sum_lower ((indices n).erase j) (middle n), he, hh,
    middle_small hn, (harmonic_fifteen hn).1]

def fullProduct (n : ℕ) (v : ℝ) := ∏ i ∈ indices n, (1 - v/(i:ℝ))

theorem full_range (n : ℕ) (v : ℝ) : fullProduct n v =
    ∏ i ∈ Finset.range n, (1-v/((i:ℝ)+1)) := by
  symm
  refine Finset.prod_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_indices.mpr ⟨by omega, Finset.mem_range.mp hi⟩
  · intro i _ k _ he
    omega
  · intro i hi
    obtain ⟨hi0,hi'⟩ := mem_indices.mp hi
    exact ⟨i-1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    simp

theorem full_omitted {j : ℕ} (hj : j ∈ indices n) (v : ℝ) :
    fullProduct n v = (1-v/(j:ℝ))*omitted n j v :=
  (Finset.mul_prod_erase _ (fun i : ℕ => 1-v/(i:ℝ)) hj).symm

theorem omitted_nonneg (n j : ℕ) {v : ℝ} (hv : v ≤ 1) : 0 ≤ omitted n j v :=
  Finset.prod_nonneg fun _ hi => unit_factor_nonneg hv
    (mem_indices.mp (Finset.mem_of_mem_erase hi)).1

theorem full_nonneg (n : ℕ) {v : ℝ} (hv : v ≤ 1) : 0 ≤ fullProduct n v :=
  Finset.prod_nonneg fun _ hi => unit_factor_nonneg hv (mem_indices.mp hi).1

theorem phi_le_half {x : ℝ} (hx : 1/2 ≤ x) (hx' : x ≤ 1) (n : ℕ) :
    phi n x ≤ phi n (1/2) := by
  refine Finset.prod_le_prod₀ (fun i hi => unit_factor_nonneg hx'
    (mem_indices.mp (Finset.mem_of_mem_erase hi)).1) ?_
  exact fun i _ => sub_le_sub_left (div_le_div_of_nonneg_right hx (Nat.cast_nonneg i)) _

theorem full_half (hn : 15 ≤ n) : fullProduct n (1/2) ≤ 29/200 := by
  induction hn with
  | refl => norm_num [full_range, Finset.prod_range_succ]
  | @step n hn ih =>
    rw [full_range, Finset.prod_range_succ, ← full_range]
    exact (mul_le_of_le_one_right (full_nonneg _ (by norm_num))
      (sub_le_self _ (by positivity))).trans ih

theorem middle_mem (hn : 1 ≤ n) : middle n ∈ indices n :=
  mem_indices.mpr (by unfold middle; omega)

theorem phi_half (hn : 15 ≤ n) : 2*phi n (1/2) ≤ 31/100 := by
  have he := full_half hn
  rw [full_omitted (middle_mem (by omega : 1 ≤ n))] at he
  have hc : 15/16 ≤ 1 - (1/2)/(middle n:ℝ) := by
    have hh := middle_small hn
    rw [show (1/2:ℝ)/(middle n:ℝ) = (1/(middle n:ℝ))/2 by ring]
    unfold recip at hh
    linarith only [hh]
  have hp := mul_le_mul_of_nonneg_right hc (omitted_nonneg n (middle n) (v := 1/2) (by norm_num))
  unfold phi
  linarith only [hp, he]

theorem phi_factor {j : ℕ} (hj : j ∈ indices n) (hne : j ≠ middle n) (v : ℝ) :
    phi n v = (1-v/(j:ℝ))*kernel n j v := by
  unfold phi omitted kernel
  rw [Finset.erase_right_comm (a := j) (b := middle n)]
  exact (Finset.mul_prod_erase _ (fun i : ℕ => 1-v/(i:ℝ))
    (Finset.mem_erase.mpr ⟨hne,hj⟩)).symm

theorem kernel_half (hn : 15 ≤ n) {j : ℕ} (hj : j ∈ indices n) :
    kernel n j (1/2) ≤ 31/100 := by
  have hh := phi_half hn
  by_cases he : j = middle n
  · have hid : kernel n j (1/2) = phi n (1/2) := by
      simp [kernel, he, phi, omitted]
    rw [hid]
    linarith only [hh]
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast (mem_indices.mp hj).1
  have hq : (1/2:ℝ)/j ≤ 1/2 :=
    div_le_self (by norm_num) hj'
  rw [phi_factor hj he] at hh
  have hp := mul_le_mul_of_nonneg_right (show (1/2:ℝ) ≤ 1 - (1/2)/(j:ℝ) by linarith)
    (kernel_nonneg n j (v := 1/2) (by norm_num))
  linarith only [hp, hh]

def gridProduct (s : Finset ℕ) (v : ℝ) := ∏ i ∈ s, (1-v/(i:ℝ))

theorem grid_deriv (s : Finset ℕ) (v : ℝ) :
    HasDerivAt (gridProduct s) (-(∑ i ∈ s, recip i * gridProduct (s.erase i) v)) v := by
  have he := HasDerivAt.finsetProd (u := s)
    (f := fun i z => 1-z/(i:ℝ)) (f' := fun i => -(1/(i:ℝ)))
    (fun i _ => ((hasDerivAt_id' v).div_const (i:ℝ)).const_sub 1)
  convert he using 1
  · funext z
    simp [gridProduct, Finset.prod_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, mul_neg, mul_comm, recip]
  rfl

theorem grid_decay {s : Finset ℕ} (hs : ∀ i ∈ s, 0 < i)
    {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (∑ i ∈ s, recip i) * gridProduct s v ≤ -deriv (gridProduct s) v := by
  rw [(grid_deriv s v).deriv, neg_neg, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  apply mul_le_mul_of_nonneg_left _ (by unfold recip; positivity)
  unfold gridProduct
  rw [← Finset.mul_prod_erase _ _ hi]
  exact mul_le_of_le_one_left
    (Finset.prod_nonneg (fun j hj => unit_factor_nonneg hv' (hs j (Finset.mem_of_mem_erase hj))))
    (sub_le_self _ (by positivity))

theorem kernel_decay (hn : 15 ≤ n) {j : ℕ} (hj : 0 < j) {v : ℝ}
    (hv : 1/2 ≤ v) (hv' : v ≤ 1) :
    2*kernel n j v ≤ -deriv (kernel n j) v := by
  refine (mul_le_mul_of_nonneg_right (kernel_sum_lower hn hj) (kernel_nonneg n j hv')).trans ?_
  exact grid_decay (s := ((indices n).erase j).erase (middle n))
    (fun _ hi => (mem_indices.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))).1)
    (by linarith) hv'

theorem point_decay (hn : 15 ≤ n) {j : ℕ} (hj : 0 < j) {v : ℝ}
    (hv : 1/2 ≤ v) (hv' : v ≤ 1) :
    |pointKernel n j v| ≤ -deriv (kernel n j) v := by
  have he := kernel_decay hn hj hv hv'
  have hk := kernel_nonneg n j hv'
  have hd : deriv (kernel n j) v ≤ 0 := by linarith
  unfold pointKernel
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem kernel_decreasing (hn : 15 ≤ n) {j : ℕ} (hj : 0 < j) :
    AntitoneOn (kernel n j) (Icc (1/2) 1) := by
  have hc := kernel_smooth n j
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuous.continuousOn
    (hc.differentiable one_ne_zero).differentiableOn ?_
  intro v hv
  obtain ⟨h,h'⟩ := interior_subset hv
  exact neg_nonneg.mp ((abs_nonneg _).trans (point_decay hn hj h h'))

theorem compare_integrals {x a : ℝ} (hx : x ≤ 1) {u v g : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hg : ContinuousOn g (Icc x 1))
    (h : ∀ r ∈ Icc x 1, |u r| ≤ v r) (ha : ∀ r ∈ Icc x 1, |g r| ≤ a) :
    |∫ r in x..1, u r*g r| ≤ a * ∫ r in x..1, v r := by
  have hi : IntervalIntegrable (fun r => u r*g r) volume x 1 :=
    (hu.continuousOn.mul hg).intervalIntegrable_of_Icc hx
  refine (intervalIntegral.abs_integral_le_integral_abs hx).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hx hi.abs
    ((hv.intervalIntegrable x 1).const_mul _) fun r hr => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul (ha r hr) (h r hr) (abs_nonneg _) ((abs_nonneg _).trans (ha r hr))

theorem negative_integral {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (x : ℝ) :
    (∫ v in x..1, -deriv g v) = g x - g 1 := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := deriv g) (fun v _ => (hg.differentiable one_ne_zero v).hasDerivAt)
    ((hg.continuous_deriv le_rfl).intervalIntegrable (μ := volume) x 1)
  rw [intervalIntegral.integral_neg, he, neg_sub]

theorem Normalized.outer_main (H : Normalized n f) (hn : 15 ≤ n)
    {x : ℝ} (hx : 1/2 ≤ x) (hx' : x ≤ 1) :
    |∫ v in x..1, psi n v*(f 0 - diff n (x/v) f 0)| ≤ 31/100 := by
  have hx0 : 0 < x := by linarith
  have h0 : |row n f 1 0| ≤ 1 :=
    H.fixed_bound (origin_fits zero_lt_one le_rfl (Nat.zero_le n))
  rw [H.origin_one] at h0
  have hg : ContinuousOn (fun v => f 0 - diff n (x/v) f 0) (Icc x 1) :=
    continuousOn_const.sub (H.diff_cont hx0)
  have he := compare_integrals (a := 2) hx' (psi_cont n) (psi_cont n) hg
    (fun _ hv => (abs_of_nonneg (psi_nonneg n hv.2)).le) (by
      intro v hv
      have hh := H.step_zero (scale_mem hx0 hv).1.le (scale_mem hx0 hv).2
      rw [sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      linarith only [h0,hh])
  have hi : (∫ v in x..1, psi n v) = phi n x := by
    unfold psi
    simpa only [phi_one (by omega : 3 ≤ n), sub_zero] using negative_integral (phi_smooth n) x
  rw [hi] at he
  linarith only [he, phi_le_half hx hx' n, phi_half hn]

theorem Normalized.outer_term (H : Normalized n f) (hn : 15 ≤ n)
    {x : ℝ} (hx : 1/2 ≤ x) (hx' : x ≤ 1) {j : ℕ} (hj : j ∈ indices n) :
    |slope n j * ∫ v in x..1, pointKernel n j v * row n f (x/v) j| ≤
      weight n j * (31/100 - kernel n j 1) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨hj0,hj'⟩ := mem_indices.mp hj
  have hd : Continuous (fun v => -deriv (kernel n j) v) :=
    ((kernel_smooth n j).continuous_deriv le_rfl).neg
  have he := compare_integrals hx' (pointKernel_cont n j) hd (H.row_cont hx0 hj')
    (fun _ hv => point_decay hn hj0 (hx.trans hv.1) hv.2) (fun _ hv => H.row_alpha hx0 hv hj')
  rw [negative_integral (kernel_smooth n j)] at he
  have hl := (kernel_decreasing hn hj0 (left_mem_Icc.mpr (hx.trans hx')) ⟨hx,hx'⟩ hx).trans
    (kernel_half hn hj)
  rw [abs_mul, weight, mul_assoc, mul_left_comm (alpha n j)]
  exact mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_left (sub_le_sub hl le_rfl) (alpha_bounds n j).1)) (abs_nonneg _)

theorem weight_nonneg (n j : ℕ) : 0 ≤ weight n j :=
  mul_nonneg (alpha_bounds n j).1 (abs_nonneg _)

/-- On the outer half of the first cell we can replace the exponential
estimate of Theorem 1 by the product at v = 1/2. -/
theorem Normalized.outer_bound (H : Normalized n f) (hn : 15 ≤ n)
    {x : ℝ} (hx : 1/2 ≤ x) (hx' : x ≤ 1) :
    |f x| < 7/10 := by
  have hx0 : 0 < x := by linarith
  have h₀ := H.outer_main hn hx hx'
  have h₁ : |row n f x 1 / n| ≤ alpha n 1 / n := by
    rw [abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right
      (H.fixed_alpha (origin_fits hx0 hx' (show 1 ≤ n by omega))) (Nat.cast_nonneg _)
  have hs : |∑ j ∈ indices n, slope n j *
      ∫ v in x..1, pointKernel n j v * row n f (x/v) j| ≤
      (∑ j ∈ indices n, weight n j) * (31/100) -
        ∑ j ∈ indices n, weight n j * kernel n j 1 := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [← mul_sub]
    exact H.outer_term hn hx hx' hj
  rw [H.scale_point (by omega) hx0 hx', sub_eq_add_neg]
  refine (abs_add_le _ _).trans_lt ((add_le_add (abs_add_le _ _) hs).trans_lt ?_)
  rw [abs_neg]
  linarith only [h₀,h₁,endpoint_sum (by omega : 3 ≤ n),weight_fifteen hn]

theorem Peak.first_half {x : ℝ} (H : Peak n f x) (hn : 15 ≤ n) :
    0 < x ∧ x < 1/2 := by
  refine ⟨H.pos (by omega), ?_⟩
  by_contra! h
  have he := H.outer_bound hn h (H.first_cell (by omega)).le
  rw [H.value, abs_one] at he
  norm_num at he

/-! Bounds for the coefficients of the translated interpolant. -/

theorem omitted_max (hn : 1 ≤ n) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    {i : ℕ} (hi : i ∈ indices n) : omitted n i v ≤ omitted n 1 v := by
  by_cases he : i = 1
  · rw [he]
  have h1 : 1 ∈ indices n := mem_indices.mpr ⟨by omega,hn⟩
  unfold omitted
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm he,h1⟩ : 1 ∈ (indices n).erase i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨he,hi⟩ : i ∈ (indices n).erase 1),
    Finset.erase_right_comm (a := i) (b := 1), Nat.cast_one, div_one]
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_left (div_le_self hv (by exact_mod_cast (mem_indices.mp hi).1)) _)
    (Finset.prod_nonneg fun _ hj => unit_factor_nonneg hv'
      (mem_indices.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))).1)

theorem harmonic_middle (hn : 15 ≤ n) : harmonicSum n * recip (middle n) ≤ 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc := middle_recip (by omega : 0 < n)
  have hσ := harmonic_fifteen hn
  refine (mul_le_mul hσ.2 hc (by unfold recip; positivity) (by positivity)).trans ?_
  unfold recip
  field_simp
  linarith

theorem full_smooth (n : ℕ) : ContDiff ℝ 1 (fullProduct n) := by
  unfold fullProduct
  fun_prop

theorem omitted_smooth (n i : ℕ) : ContDiff ℝ 1 (omitted n i) := by
  unfold omitted
  fun_prop

theorem full_deriv (n : ℕ) (v : ℝ) :
    -deriv (fullProduct n) v = ∑ i ∈ indices n, recip i * omitted n i v := by
  change -deriv (gridProduct (indices n)) v = _
  rw [(grid_deriv _ _).deriv, neg_neg]
  rfl

theorem full_deriv_zero (n : ℕ) :
    deriv (fullProduct n) 0 = -harmonicSum n := by
  have he := full_deriv n 0
  simp only [omitted, zero_div, sub_zero, Finset.prod_const_one, mul_one, harmonic_indices] at he
  linarith only [he]

/-- Keep the term i=1 in the positive sum after expanding P_i once.
This avoids logarithmic derivatives even at v=1. -/
theorem full_slope (hn : 15 ≤ n) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    harmonicSum n * phi n v ≤ -deriv (fullProduct n) v := by
  have hm := middle_mem (by omega : 1 ≤ n)
  have h1 : 1 ∈ indices n := mem_indices.mpr ⟨by omega,by omega⟩
  let a (i : ℕ) := recip i * (recip i * omitted n i v)
  have hsum : phi n v ≤ ∑ i ∈ indices n, a i := by
    refine le_trans ?_ (Finset.single_le_sum (f := a)
      (fun i _ => mul_nonneg (by unfold recip; positivity)
        (mul_nonneg (by unfold recip; positivity) (omitted_nonneg _ _ hv'))) h1)
    simpa [a,recip,phi] using omitted_max (by omega : 1 ≤ n) hv hv' hm
  have he : -deriv (fullProduct n) v =
      harmonicSum n * fullProduct n v + v * ∑ i ∈ indices n, a i := by
    rw [full_deriv, ← harmonic_indices, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [full_omitted hi]
    unfold a recip
    ring
  rw [he, full_omitted hm]
  have hh := (mul_le_of_le_one_left (show 0 ≤ phi n v from omitted_nonneg _ _ hv')
    (harmonic_middle hn)).trans hsum
  have hp := mul_le_mul_of_nonneg_left hh hv
  unfold phi at hp ⊢
  unfold recip at hp
  linear_combination hp

theorem full_drop (hn : 15 ≤ n) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    harmonicSum n * (∫ v in a..b, phi n v) ≤ fullProduct n a - fullProduct n b := by
  have hc := (full_smooth n).continuous_deriv le_rfl
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := deriv (fullProduct n)) (fun v _ => ((full_smooth n).differentiable one_ne_zero v).hasDerivAt)
    (hc.intervalIntegrable (μ := volume) a b)
  have he : (∫ v in a..b, -deriv (fullProduct n) v) = fullProduct n a - fullProduct n b := by
    rw [intervalIntegral.integral_neg, hd, neg_sub]
  rw [← he, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hab
    (((phi_smooth n).continuous.intervalIntegrable a b).const_mul _) (hc.neg.intervalIntegrable a b)
    (fun _ hv => full_slope hn (ha.trans hv.1) (hv.2.trans hb))

theorem start_coefficient (hn : 15 ≤ n) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ fullProduct n t - harmonicSum n * tailIntegral n t := by
  have he := full_drop hn ht ht' le_rfl
  unfold tailIntegral
  linarith only [he, full_nonneg n (v := 1) le_rfl]

theorem first_omitted_slope (hn : 15 ≤ n) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    omitted n 1 v + v*deriv (omitted n 1) v ≤ phi n v := by
  have hσ := erase_sum_lower (indices n) 1
  rw [harmonic_indices, show recip 1 = 1 by norm_num [recip] ] at hσ
  have hs : 1 ≤ ∑ i ∈ (indices n).erase 1, recip i := by
    linarith only [hσ,(harmonic_fifteen hn).1]
  have h := grid_decay (s := (indices n).erase 1)
    (fun _ hi => (mem_indices.mp (Finset.mem_of_mem_erase hi)).1) hv hv'
  have he : omitted n 1 v ≤ -deriv (omitted n 1) v :=
    (le_mul_of_one_le_left (omitted_nonneg _ _ hv') hs).trans h
  have h₁ : 1 ∈ indices n := mem_indices.mpr ⟨by omega,by omega⟩
  have hp : fullProduct n v ≤ phi n v := by
    rw [full_omitted (middle_mem (by omega : 1 ≤ n))]
    exact mul_le_of_le_one_left (omitted_nonneg _ _ hv') (sub_le_self _ (by positivity))
  rw [full_omitted h₁, Nat.cast_one, div_one] at hp
  linarith only [hp, mul_le_mul_of_nonneg_left he hv]

theorem first_omitted_integral (hn : 15 ≤ n) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t*omitted n 1 t ≤ ∫ v in (0:ℝ)..t, phi n v := by
  let g (v : ℝ) := v * omitted n 1 v
  have hc : ContDiff ℝ 1 g := contDiff_id.mul (omitted_smooth n 1)
  have hi := (hc.continuous_deriv le_rfl).intervalIntegrable (μ := volume) 0 t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := deriv g) (fun v _ => (hc.differentiable one_ne_zero v).hasDerivAt) hi
  change _ = t*omitted n 1 t - 0*omitted n 1 0 at he
  rw [zero_mul, sub_zero] at he
  rw [← he]
  refine intervalIntegral.integral_mono_on ht hi
    ((phi_smooth n).continuous.intervalIntegrable 0 t) fun v hv => ?_
  have hd : HasDerivAt g (1*omitted n 1 v + v*deriv (omitted n 1) v) v :=
    (hasDerivAt_id' v).fun_mul (((omitted_smooth n 1).differentiable one_ne_zero v).hasDerivAt)
  rw [hd.deriv, one_mul]
  exact first_omitted_slope hn hv.1 (hv.2.trans ht')

theorem bracket_le (hn : 15 ≤ n) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    fullProduct n t - tailIntegral n t + (harmonicSum n - 1)*t*omitted n 1 t ≤
      1 - tailIntegral n 0 := by
  have h0 : fullProduct n 0 = 1 := by simp [fullProduct]
  have he := full_drop hn le_rfl ht ht'
  rw [h0] at he
  have hσ : 0 ≤ harmonicSum n - 1 := by linarith only [(harmonic_fifteen hn).1]
  have hp := mul_le_mul_of_nonneg_left (first_omitted_integral hn ht ht') hσ
  have hc := (phi_smooth n).continuous
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 t) (hc.intervalIntegrable t 1)
  unfold tailIntegral
  linarith only [he,hp,hi]

/-! Interpolation of Φ at x + hj. We use the variable v = (y-x)/h
in the polynomial, so its derivative at zero includes the factor h. -/

theorem factor_diagonal {j : ℕ} (hj : j ≤ n) : coeff n j * factor n j j = 1 := by
  let G (v : ℝ) := ∑ i ∈ Finset.range (n+1), coeff n i * factor n v i
  have hc : Continuous G :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (factor_cont n i)
  have he : G =ᶠ[𝓝[>] (j:ℝ)] (fun _ => 1) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (j:ℝ) < j+1 by linarith))] with v hv hv'
    have hne (i : ℕ) (_ : i ≤ n) : v ≠ (i:ℝ) := by
      change (j:ℝ) < v at hv
      change v < (j:ℝ)+1 at hv'
      rcases le_or_gt i j with hi|hi
      · exact ne_of_gt ((show (i:ℝ) ≤ j by exact_mod_cast hi).trans_lt hv)
      · exact ne_of_lt (hv'.trans_le (by exact_mod_cast hi))
    change G v = 1
    rw [← partial_fractions hne, fractions, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← factor_mul hi' v]
    unfold coeff
    field_simp [sub_ne_zero.mpr (hne i hi')]
  have hz : G j = 1 :=
    tendsto_nhds_unique ((hc.tendsto (j:ℝ)).mono_left nhdsWithin_le_nhds)
      (Filter.Tendsto.congr' he.symm tendsto_const_nhds)
  unfold G at hz
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))] at hz
  · exact hz
  · intro i _ hi
    rw [factor_zero hj (Ne.symm hi), mul_zero]

theorem factor_origin (n : ℕ) (v : ℝ) : factor n v 0 = fullProduct n v := by
  by_cases hv : v = 0
  · subst v
    simpa [coeff,fullProduct] using factor_diagonal (Nat.zero_le n)
  have he := factor_mul (Nat.zero_le n) v
  rw [Nat.cast_zero, sub_zero, nodal, ← full_range] at he
  exact mul_left_cancel₀ hv he

def basisFactor (n j : ℕ) : ℝ[X] :=
  C (∏ i ∈ Finset.range n, (-1:ℝ)/((i:ℝ)+1)) *
  ∏ i ∈ (Finset.range (n+1)).erase j, (X-C (i:ℝ))

theorem basisFactor_eval (n j : ℕ) (v : ℝ) :
    (basisFactor n j).eval v = factor n v j := by
  simp [basisFactor,eval_prod,factor]

theorem basisFactor_degree {j : ℕ} (hj : j ≤ n) : (basisFactor n j).natDegree ≤ n := by
  unfold basisFactor
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  simp only [natDegree_X_sub_C, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)), Finset.card_range]
  simp

def shiftedMass (n : ℕ) (f : ℝ → ℝ) (x h : ℝ) (j : ℕ) :=
  coeff n j * prim f (x + h*j)

def interpolant (n : ℕ) (p : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n+1), C (p j) * basisFactor n j

theorem interpolant_degree (n : ℕ) (p : ℕ → ℝ) :
    (interpolant n p).degree ≤ (n : WithBot ℕ) := by
  apply degree_le_of_natDegree_le
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  exact (natDegree_C_mul_le _ _).trans (basisFactor_degree
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

theorem interpolant_eval (n : ℕ) (p : ℕ → ℝ) (v : ℝ) :
    (interpolant n p).eval v = ∑ j ∈ Finset.range (n+1), p j * factor n v j := by
  simp [interpolant,eval_finsetSum,basisFactor_eval]

theorem interpolate_grid (f : ℝ → ℝ) (x h : ℝ) {j : ℕ} (hj : j ≤ n) :
    (interpolant n (shiftedMass n f x h)).eval (j:ℝ) = prim f (x + h*j) := by
  rw [interpolant_eval, Finset.sum_eq_single_of_mem j
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
  · rw [shiftedMass, mul_right_comm, factor_diagonal hj, one_mul]
  · intro i _ hi
    rw [factor_zero hj (Ne.symm hi), mul_zero]

theorem interpolant_formula (n : ℕ) (p : ℕ → ℝ) (v : ℝ) :
    (interpolant n p).eval v = fullProduct n v * p 0 -
      ∑ i ∈ indices n, p i / (i:ℝ) * (v * omitted n i v) := by
  rw [interpolant_eval, split_indices, factor_origin, add_comm, mul_comm (p 0),
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi0 := (mem_indices.mp hi).1
  rw [← factor_omitted v hi]
  field_simp

theorem interpolant_derivative (n : ℕ) (p : ℕ → ℝ) :
    (derivative (interpolant n p)).eval 0 =
      -harmonicSum n * p 0 - ∑ i ∈ indices n, p i / (i:ℝ) := by
  have ha := ((full_smooth n).differentiable one_ne_zero 0).hasDerivAt
  rw [full_deriv_zero] at ha
  have hb : HasDerivAt (fun v => ∑ i ∈ indices n, p i / (i:ℝ) * (v * omitted n i v))
      (∑ i ∈ indices n, p i/(i:ℝ)) 0 := by
    refine HasDerivAt.fun_sum (A := fun i v => p i/(i:ℝ)*(v * omitted n i v)) ?_
    intro i _
    have hd := ((hasDerivAt_id' (0:ℝ)).fun_mul
      (((omitted_smooth n i).differentiable one_ne_zero 0).hasDerivAt)).const_mul (p i / (i:ℝ))
    simpa only [zero_mul, add_zero, show omitted n i 0 = 1 by simp [omitted], one_mul, mul_one] using hd
  have he := (ha.mul_const (p 0)).fun_sub hb
  exact ((interpolant n p).hasDerivAt 0).unique
    (he.congr_of_eventuallyEq (Filter.Eventually.of_forall (interpolant_formula n p)))

theorem interpolant_both (n : ℕ) (p : ℕ → ℝ) (t : ℝ) :
    (interpolant n p).eval t + (derivative (interpolant n p)).eval 0 * tailIntegral n t =
      (fullProduct n t - harmonicSum n * tailIntegral n t)*p 0 -
        ∑ i ∈ indices n, p i / (i:ℝ) * (t * omitted n i t + tailIntegral n t) := by
  rw [interpolant_formula, interpolant_derivative]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

def translated (f : ℝ → ℝ) (x h : ℝ) (P : ℝ[X]) (v : ℝ) :=
  f (x + h*v) - (derivative P).eval v / h

theorem translated_modulus (H : Normalized n f) {x h : ℝ} (hh : 0 < h)
    (hgrid : MapsTo (fun v => x + h*v) (Icc 0 (n:ℝ)) (Icc 0 (n:ℝ)))
    {P : ℝ[X]} (hp : P.degree ≤ (n : WithBot ℕ)) :
    modulus n (translated f x h P) (Icc 0 n) ≤ 1 := by
  have hd : (derivative P).degree < (n : WithBot ℕ) := by
    by_cases hz : P = 0
    · simp [hz]
    exact (degree_derivative_lt hz).trans_le hp
  have hq := (degree_smul_le h⁻¹ (derivative P)).trans_lt hd
  have he : translated f x h P =
      fun v => f (h*v + x) - (h⁻¹ • derivative P).eval v := by
    funext v
    rw [translated, eval_smul, smul_eq_mul, add_comm x, div_eq_mul_inv, mul_comm _ h⁻¹]
  have hsub : Icc (0:ℝ) n ⊆ (fun v => h*v+x) ⁻¹' Icc (0:ℝ) n := by
    intro v hv
    change h*v+x ∈ Icc 0 (n:ℝ)
    rw [add_comm]
    exact hgrid hv
  rw [he, modulus_sub_polynomial hq]
  exact (modulus_mono hsub).trans ((modulus_comp_affine hh.ne' x).le.trans H.bound)

theorem ZeroMeans.translated_prim (H : ZeroMeans n f) {x h : ℝ} (hh : 0 < h)
    (hgrid : MapsTo (fun v => x + h*v) (Icc 0 (n:ℝ)) (Icc 0 (n:ℝ)))
    {P : ℝ[X]} (h0 : P.eval 0 = prim f x) {t : ℝ} (ht : t ∈ Icc 0 (n:ℝ)) :
    h * prim (translated f x h P) t = prim f (x+h*t) - P.eval t := by
  have hc : ContinuousOn (fun v => f (x + h*v)) (Icc 0 (n:ℝ)) :=
    H.cont.comp (by fun_prop) hgrid
  have hx : x ∈ Icc 0 (n:ℝ) := by
    simpa using hgrid (show (0:ℝ) ∈ Icc 0 (n:ℝ) from ⟨le_rfl,by positivity⟩)
  have h₁ := (hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
    (μ := volume) ht.1
  have h₂ := (derivative P).continuous.intervalIntegrable (μ := volume) 0 t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun v => P.eval v) (f' := fun v => (derivative P).eval v)
    (fun v _ => P.hasDerivAt v) h₂
  unfold prim translated
  rw [intervalIntegral.integral_sub h₁ (h₂.div_const h),
    intervalIntegral.integral_comp_add_mul f hh.ne' x, mul_zero, add_zero,
    smul_eq_mul, H.segment hx (hgrid ht), intervalIntegral.integral_div, he, h0]
  change _ = prim f (x+h*t) - P.eval t
  field_simp
  ring

theorem Normalized.translated_grid (H : Normalized n f) {x h : ℝ} (hh : 0 < h)
    (hgrid : MapsTo (fun v => x + h*v) (Icc 0 (n:ℝ)) (Icc 0 (n:ℝ))) :
    Normalized n (translated f x h (interpolant n (shiftedMass n f x h))) := by
  let P := interpolant n (shiftedMass n f x h)
  have h0 : P.eval 0 = prim f x := by simpa [P] using interpolate_grid f x h (Nat.zero_le n)
  refine ⟨⟨?_,?_⟩, translated_modulus H hh hgrid (interpolant_degree n _)⟩
  · exact (H.cont.comp (by fun_prop) hgrid).sub ((derivative P).continuous.div_const h).continuousOn
  intro i hi
  have hv := H.translated_prim hh hgrid h0 (t := (i:ℝ))
    ⟨Nat.cast_nonneg _,by exact_mod_cast hi⟩
  unfold P at hv
  rw [interpolate_grid _ _ _ hi, sub_self] at hv
  exact (mul_eq_zero.mp hv).resolve_left hh.ne'

theorem Peak.prim_le {x : ℝ} (H : Peak n f x) : prim f x ≤ x := by
  have hx : x ≤ (n:ℝ) := by linarith [H.loc.2,Nat.cast_nonneg (α := ℝ) n]
  have hi := (H.cont.mono (Icc_subset_Icc_right hx)).intervalIntegrable_of_Icc
    (μ := volume) H.loc.1
  have he := intervalIntegral.integral_mono_on H.loc.1 hi
    (g := fun _ => (1:ℝ)) intervalIntegrable_const
    (fun v hv => (le_abs_self _).trans (H.maxAbs v ⟨hv.1,hv.2.trans hx⟩))
  simpa [prim] using he

theorem tail_nonneg (n : ℕ) {t : ℝ} (ht : t ≤ 1) : 0 ≤ tailIntegral n t :=
  intervalIntegral.integral_nonneg ht fun _ hv => omitted_nonneg _ _ hv.2

theorem shifted_edge (n : ℕ) (f : ℝ → ℝ) (x : ℝ) (i : ℕ) :
    |shiftedMass n f x (1-x/n) i / (i:ℝ)| = edge n f x i := by
  rw [shiftedMass, abs_div, abs_mul, coeff_abs, Nat.abs_cast, mul_comm (1-x/n), edge]

theorem Normalized.translated_sum_le (H : Normalized n f) (hn : 15 ≤ n)
    {x t : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    -(∑ i ∈ indices n, shiftedMass n f x (1-x/n) i / (i:ℝ) *
        (t*omitted n i t + tailIntegral n t)) ≤
      x*(harmonicSum n-1)*(t*omitted n 1 t + tailIntegral n t) := by
  have hs : ∑ i ∈ indices n, edge n f x i ≤ x*(harmonicSum n-1) := by
    rw [sum_indices]
    exact H.saving (by omega) hx hx'
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs
    (add_nonneg (mul_nonneg ht (omitted_nonneg _ _ ht')) (tail_nonneg _ ht')))
  rw [← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← neg_mul, ← shifted_edge]
  exact mul_le_mul (neg_le_abs _)
    (add_le_add (mul_le_mul_of_nonneg_left (omitted_max (by omega) ht ht' hi) ht) le_rfl)
    (add_nonneg (mul_nonneg ht (omitted_nonneg _ _ ht')) (tail_nonneg _ ht')) (abs_nonneg _)

theorem Peak.interpolant_le {x : ℝ} (H : Peak n f x) (hn : 15 ≤ n)
    (hx : x ≤ 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let P := interpolant n (shiftedMass n f x (1-x/n))
    P.eval t + (derivative P).eval 0 * tailIntegral n t ≤ x*(1-tailIntegral n 0) := by
  have ha : shiftedMass n f x (1-x/n) 0 ≤ x := by
    simpa [shiftedMass,coeff] using H.prim_le
  have h₀ := mul_le_mul_of_nonneg_left ha (start_coefficient hn ht ht')
  have h₁ := H.translated_sum_le hn H.loc.1 hx ht ht'
  have h₂ := mul_le_mul_of_nonneg_left (bracket_le hn ht ht') H.loc.1
  dsimp only
  rw [interpolant_both,sub_eq_add_neg]
  refine (add_le_add h₀ h₁).trans ?_
  linarith only [h₂]

theorem shifted_grid (hn : 15 ≤ n) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    0 < 1-x/(n:ℝ) ∧ x ≤ 1-x/(n:ℝ) ∧
    MapsTo (fun v => x + (1-x/(n:ℝ))*v) (Icc 0 (n:ℝ)) (Icc 0 (n:ℝ)) := by
  have hn' : 15 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hdiv := div_le_self hx (show (1:ℝ) ≤ n by linarith)
  have hh : 0 < 1-x/(n:ℝ) := by linarith
  refine ⟨hh,by linarith,?_⟩
  intro v hv
  refine ⟨add_nonneg hx (mul_nonneg hh.le hv.1), ?_⟩
  change x + (1-x/(n:ℝ))*v ≤ (n:ℝ)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.2 hh.le)).trans_eq ?_
  field_simp
  ring

theorem Peak.translate {x h : ℝ} (H : Peak n f x) (hn : 15 ≤ n) (hh : 0 < h) (hxh : x ≤ h)
    (hgrid : MapsTo (fun v => x + h*v) (Icc 0 (n:ℝ)) (Icc 0 (n:ℝ))) :
    let P := interpolant n (shiftedMass n f x h)
    prim f (2*x) ≤ P.eval (x/h) + (derivative P).eval 0*tailIntegral n (x/h) + x*meanError n := by
  let P := interpolant n (shiftedMass n f x h)
  let g := translated f x h P
  have ht := div_pos (H.pos (by omega)) hh
  have ht' := (div_le_one hh).mpr hxh
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have h0 : P.eval 0 = prim f x := by simpa [P] using interpolate_grid f x h (Nat.zero_le n)
  have hg : Normalized n g := H.translated_grid hh hgrid
  have he := H.translated_prim hh hgrid h0 ⟨ht.le,ht'.trans hn'⟩
  rw [mul_div_cancel₀ _ hh.ne', ← two_mul] at he
  have h7 : prim g (x/h) ≤ (1-g 0)*tailIntegral n (x/h) + (x/h)*meanError n :=
    lemma_seven hg (by omega) ht ht'
  have hv : h*(1-g 0) = (derivative P).eval 0 := by
    unfold g translated
    rw [mul_zero,add_zero,H.value]
    field_simp
    ring
  have hu := mul_le_mul_of_nonneg_left h7 hh.le
  rw [mul_add, ← mul_assoc, hv, ← mul_assoc, mul_div_cancel₀ _ hh.ne'] at hu
  change h * prim g (x/h) = _ at he
  rw [he] at hu
  change prim f (2*x) ≤ P.eval (x/h) + (derivative P).eval 0*tailIntegral n (x/h) + x*meanError n
  linarith only [hu]

def upperMean (n : ℕ) := (1 - tailIntegral n 0 + meanError n)/2

/-- U_n in the proof of Theorem 1 bounds the mean at any putative peak. -/
theorem Peak.mean_bound {x : ℝ} (H : Peak n f x) (hn : 15 ≤ n) :
    lineMean f 0 (2*x) ≤ upperMean n := by
  obtain ⟨hx,hx'⟩ := H.first_half hn
  obtain ⟨hh,hxh,hgrid⟩ := shifted_grid hn hx.le hx'.le
  have he := H.translate hn hh hxh hgrid
  have hl := H.interpolant_le hn (by linarith) (div_pos hx hh).le ((div_le_one hh).mpr hxh)
  have hn' : 15 ≤ (n:ℝ) := by exact_mod_cast hn
  have hm := H.lineMean_mul (a := 0) (b := 2*x) ⟨le_rfl,by positivity⟩
    ⟨by positivity,by linarith⟩
  rw [sub_zero, show prim f 0 = 0 by simp [prim], sub_zero] at hm
  dsimp only at he hl
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*x by positivity)
  rw [hm,upperMean]
  linarith only [he,hl]

def kernelBound (n : ℕ) := upperMean n + errorM n + errorR n

theorem Peak.kernel_obstruction {x : ℝ} (H : Peak n f x) (hn : 15 ≤ n) :
    1 ≤ kernelBound n := by
  obtain ⟨hx,hx'⟩ := H.first_half hn
  have hd := (abs_le.mp (lemma_six H.toNormalized (by omega) hx hx'.le)).2
  rw [H.value] at hd
  unfold kernelBound
  linarith only [hd,H.mean_bound hn]

theorem excludesPeak_of_kernel (hn : 15 ≤ n) (hk : kernelBound n < 1) : ExcludesPeak n :=
  fun _ _ H => hk.not_ge (H.kernel_obstruction hn)

/-- The remaining hypothesis is an inequality in n alone. -/
theorem theorem_one_of_kernel (hn : 15 ≤ n) (hk : kernelBound n < 1) :
    IsLeast {K : ℝ≥0∞ | IsMeanBound n K} 1 ∧
    ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) →
      ¬ EqOn g (fun t => (meanPoly n g).eval t) (Icc 0 1) →
      supDist g (fun t => (meanPoly n g).eval t) (Icc 0 1) < modulus n g (Icc 0 1) := by
  have hp := excludesPeak_of_kernel hn hk
  exact ⟨exact_of_excludesPeak (by omega) hp,
    fun _ hg hne => strict_of_excludesPeak (by omega) hp hg hne⟩

/-! Identification of the rational bounds with the kernels in Lemma 6. -/

theorem mainIndices_nodup (n : ℕ) : (mainIndices n).Nodup :=
  (List.nodup_range.erase 0).erase _

theorem mainIndices_set (n : ℕ) : (mainIndices n).toFinset = (indices n).erase (middle n) := by
  ext i
  simp only [mainIndices,List.mem_toFinset,(List.nodup_range.erase 0).mem_erase_iff,
    List.nodup_range.mem_erase_iff,List.mem_range,indices,Finset.mem_erase,Finset.mem_range,middle]

theorem gapIndices_nodup (n j : ℕ) : (gapIndices n j).Nodup :=
  (mainIndices_nodup n).erase j

theorem gapIndices_set (n j : ℕ) :
    (gapIndices n j).toFinset = ((indices n).erase j).erase (middle n) := by
  rw [Finset.erase_right_comm, ← mainIndices_set]
  ext i
  simp only [gapIndices,List.mem_toFinset,(mainIndices_nodup n).mem_erase_iff,Finset.mem_erase]

theorem mainIndices_length (hn : 15 ≤ n) : (mainIndices n).length = n-2+1 := by
  rw [← List.toFinset_card_of_nodup (mainIndices_nodup n),mainIndices_set,
    Finset.card_erase_of_mem (middle_mem (by omega)),indices,
    Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)),Finset.card_range]
  omega

theorem gapIndices_pos (hn : 15 ≤ n) (j : ℕ) : 0 < (gapIndices n j).length := by
  apply lt_of_lt_of_le _ List.le_length_erase
  rw [mainIndices_length hn]
  omega

theorem mainIndices_prod (n : ℕ) : productValue (mainIndices n).toFinset = phi n := by
  rw [mainIndices_set]
  rfl

theorem gapIndices_prod (n j : ℕ) : productValue (gapIndices n j).toFinset = kernel n j := by
  rw [gapIndices_set]
  rfl

theorem qArea_phi (n : ℕ) : (qArea (mainIndices n) : ℝ) = tailIntegral n 0 := by
  rw [qArea_cast, ← slice_eq (mainIndices_nodup n),mainIndices_prod]
  rfl

theorem qArea_kernel (n j : ℕ) :
    (qArea (gapIndices n j) : ℝ) = ∫ v in (0:ℝ)..1, kernel n j v := by
  rw [qArea_cast, ← slice_eq (gapIndices_nodup n j),gapIndices_prod]

theorem moment_one_area (hn : 15 ≤ n) : moment n 1 = sliceArea (mainIndices n) := by
  have he := first_moment_area (mainIndices_nodup n)
    (by rw [mainIndices_prod,phi_one (by omega)])
  rw [mainIndices_prod] at he
  exact he

theorem errorM_le_qMain (hn : 15 ≤ n) {m : ℕ} (hm : 0 < m) :
    errorM n ≤ (qMain (n-2) (mainIndices n) m : ℝ) := by
  have hp (r : ℝ) : psi n r = -deriv (productValue (mainIndices n).toFinset) r := by
    rw [mainIndices_prod]
    rfl
  have hL := bound_left_valid (mainIndices_nodup n) (mainIndices_length hn)
    (by omega) hp (mainL_cont n) (fun _ => rfl)
  have hR := bound_right_valid (mainIndices_nodup n) (mainIndices_length hn)
    hm hp (mainR_cont n) (fun r hr => by rw [mainR, averageR_eq n hr,moment_one_area hn])
  rw [qMain_cast,boundM,errorM]
  exact mul_le_mul_of_nonneg_left (add_le_add hL hR) (by norm_num)

theorem split_le_qGap (hn : 15 ≤ n) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    posSplit (leftKernel n j) (pointKernel n j) ≤ (qGap (gapIndices n j) m : ℝ) := by
  have he := bound_gap_valid (gapIndices_nodup n j) (gapIndices_pos hn j) hm
  rw [gapIndices_prod] at he
  rw [qGap_cast]
  exact he

theorem qLeftWeight_cast (n j k : ℕ) : (qLeftWeight n j k : ℝ) = leftWeight n j k := by
  induction k generalizing j with
  | zero => simp [qLeftWeight,leftWeight]
  | succ k ih => simp [qLeftWeight,leftWeight,ih]

theorem qWeight_cast (n j : ℕ) : (qWeight n j : ℝ) = weight n j := by
  simp [qWeight,qLeftWeight_cast,weight,alpha,recip,middle]

theorem qTerm_cast (n m j : ℕ) :
    (qTerm n m j : ℝ) =
    weight n j * ((∫ v in (0:ℝ)..1, kernel n j v)/2 + 2*(qGap (gapIndices n j) m : ℝ)) := by
  unfold qTerm
  dsimp only
  split
  · next hw => rw [← qWeight_cast,hw]; simp
  · push_cast
    rw [qWeight_cast,qArea_kernel]

theorem errors_le_qTerms (hn : 15 ≤ n) {m : ℕ} (hm : 0 < m) :
    meanError n / 2 + errorR n ≤
      ∑ i ∈ Finset.range n, (qTerm n m (i+1) : ℝ) := by
  rw [← sum_indices (fun j => (qTerm n m j : ℝ)) n,
    meanError,errorR,Finset.sum_div,Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [qTerm_cast,mul_add,← mul_div_assoc]
  apply add_le_add le_rfl
  calc
    _ ≤ 2 * (weight n j * (qGap (gapIndices n j) m : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (split_le_qGap hn hm j) (weight_nonneg n j)) (by norm_num)
    _ = _ := mul_left_comm _ _ _

/-- A sufficient condition for Theorem 1 involving only rational numbers. -/
theorem kernelBound_le_qBound (hn : 15 ≤ n) {m : ℕ} (hm : 0 < m) :
    kernelBound n ≤ (qBound n m : ℝ) := by
  unfold kernelBound upperMean qBound
  dsimp only
  push_cast
  rw [qArea_phi]
  linarith only [errors_le_qTerms hn hm,errorM_le_qMain hn hm]

theorem excludesPeak_of_rational (hn : 15 ≤ n) {m : ℕ} (hm : 0 < m)
    (hq : qBound n m < 1) : ExcludesPeak n :=
  excludesPeak_of_kernel hn ((kernelBound_le_qBound hn hm).trans_lt (by exact_mod_cast hq))

theorem theorem_one_of_rational (hn : 15 ≤ n) {m : ℕ} (hm : 0 < m)
    (hq : qBound n m < 1) :
    IsLeast {K : ℝ≥0∞ | IsMeanBound n K} 1 ∧
    ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) →
      ¬ EqOn g (fun t => (meanPoly n g).eval t) (Icc 0 1) →
      supDist g (fun t => (meanPoly n g).eval t) (Icc 0 1) < modulus n g (Icc 0 1) :=
  theorem_one_of_kernel hn ((kernelBound_le_qBound hn hm).trans_lt (by exact_mod_cast hq))

end Whitney.Kryakin
