import WhitneyLean
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp

open scoped ENNReal Interval
open Polynomial Set MeasureTheory Filter
noncomputable section
namespace Whitney.Kryakin

/-!
Interpolation in the mean on the unit interval. The error and modulus
are the ones from WhitneyLean. No extra definition of a Whitney constant
is needed. The bound is stated as a predicate on the possible factors.
-/

open scoped Topology
variable {n : ℕ} {f : ℝ → ℝ} {K : ℝ≥0∞}

/-- Endpoints of the equal cells on the original interval. -/
def node (n i : ℕ) : ℝ := (i : ℝ) / n

theorem node_mem {i : ℕ} (hi : i ≤ n) : node n i ∈ Icc (0 : ℝ) 1 :=
  ⟨by unfold node; positivity, div_le_one_of_le₀ (by exact_mod_cast hi) (by positivity)⟩

theorem node_injective (hn : 0 < n) : Function.Injective (node n) := by
  intro i j hij
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have he : (i : ℝ) = j := (div_left_inj₀ hn').mp hij
  exact_mod_cast he

@[simp] theorem node_zero (n : ℕ) : node n 0 = 0 := by simp [node]

theorem node_last (hn : 0 < n) : node n n = 1 :=
  div_self (by positivity : (n : ℝ) ≠ 0)

/-- Interpolation of the primitive, followed by differentiation. -/
def primitivePoly (n : ℕ) (f : ℝ → ℝ) : ℝ[X] :=
  Lagrange.interpolate (Finset.range (n+1)) (node n)
    (fun j => ∫ t in (0:ℝ)..node n j, f t)

def meanPoly (n : ℕ) (f : ℝ → ℝ) : ℝ[X] :=
  derivative (primitivePoly n f)

theorem meanPoly_degree (hn : 0 < n) (f : ℝ → ℝ) :
    (meanPoly n f).degree < (n : WithBot ℕ) := by
  have hdeg : (primitivePoly n f).degree ≤ (n : WithBot ℕ) := by
    unfold primitivePoly
    simpa only [Finset.card_range, Nat.add_sub_cancel] using
      Lagrange.degree_interpolate_le (s := Finset.range (n+1))
        (fun j => ∫ t in (0:ℝ)..node n j, f t) (node_injective hn).injOn
  unfold meanPoly
  by_cases hz : primitivePoly n f = 0
  · rw [hz, map_zero, degree_zero]
    exact WithBot.bot_lt_coe _
  exact lt_of_lt_of_le (degree_derivative_lt hz) hdeg

theorem primitivePoly_at (hn : 0 < n) (f : ℝ → ℝ) {j : ℕ} (hj : j ≤ n) :
    (primitivePoly n f).eval (node n j) = ∫ t in (0:ℝ)..node n j, f t := by
  exact Lagrange.eval_interpolate_at_node
    (fun k => ∫ t in (0:ℝ)..node n k, f t)
    (node_injective hn).injOn (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- The derivative polynomial has exactly the prescribed cumulative integrals. -/
theorem meanPoly_integral (hn : 0 < n) (f : ℝ → ℝ) {j : ℕ} (hj : j ≤ n) :
    (∫ t in (0:ℝ)..node n j, (meanPoly n f).eval t) =
       ∫ t in (0:ℝ)..node n j, f t := by
  have h0 := primitivePoly_at hn f (Nat.zero_le n)
  simp only [node_zero, intervalIntegral.integral_same] at h0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => (primitivePoly n f).eval t) (f' := fun t => (meanPoly n f).eval t)
        (fun t _ => (primitivePoly n f).hasDerivAt t)
        ((meanPoly n f).continuous.intervalIntegrable _ _),
      primitivePoly_at hn f hj, h0, sub_zero]

/-- The residual in the paper before dilation. -/
def residual (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x - (meanPoly n f).eval x

theorem residual_continuous (n : ℕ) (hf : ContinuousOn f (Icc 0 1)) :
    ContinuousOn (residual n f) (Icc 0 1) :=
  hf.sub (meanPoly n f).continuous.continuousOn

theorem residual_modulus (hn : 0 < n) (f : ℝ → ℝ) :
    modulus n (residual n f) (Icc 0 1) = modulus n f (Icc 0 1) :=
  modulus_sub_polynomial (meanPoly_degree hn f)

theorem integrable_on_segment (hf : ContinuousOn f (Icc 0 1))
    {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable f volume x y :=
  (hf.mono (uIcc_subset_Icc hx hy)).intervalIntegrable

theorem residual_primitive_zero (hn : 0 < n) (hf : ContinuousOn f (Icc 0 1))
    {j : ℕ} (hj : j ≤ n) : (∫ t in (0:ℝ)..node n j, residual n f t) = 0 := by
  unfold residual
  rw [intervalIntegral.integral_sub
      (integrable_on_segment hf ⟨le_rfl, zero_le_one⟩ (node_mem hj))
      ((meanPoly n f).continuous.intervalIntegrable _ _),
      meanPoly_integral hn f hj, sub_self]

theorem residual_cell_zero (hn : 0 < n) (hf : ContinuousOn f (Icc 0 1))
    {j : ℕ} (hj : j < n) :
    (∫ t in node n j..node n (j+1), residual n f t) = 0 := by
  have hc := residual_continuous n hf
  have h := intervalIntegral.integral_add_adjacent_intervals
    (integrable_on_segment hc ⟨le_rfl, zero_le_one⟩ (node_mem hj.le))
    (integrable_on_segment hc (node_mem hj.le) (node_mem (Nat.succ_le_of_lt hj)))
  rwa [residual_primitive_zero hn hf hj.le, zero_add,
    residual_primitive_zero hn hf (Nat.succ_le_of_lt hj)] at h

/-- Admissibility in (1.1) of the article. -/
def IsMeanBound (n : ℕ) (K : ℝ≥0∞) : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
    supDist f (fun x => (meanPoly n f).eval x) (Icc 0 1) ≤ K * modulus n f (Icc 0 1)

/-! Sharpness, the exponential example at the end of Theorem 1. -/

def spike (k x : ℝ) : ℝ := Real.exp (-k * x)

theorem spike_diff (n : ℕ) (k x h : ℝ) :
    diff n h (spike k) x = spike k x * (1 - Real.exp (-k*h))^n := by
  rw [sub_eq_add_neg, add_comm (1:ℝ), add_pow, Finset.mul_sum, diff]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold spike
  rw [show -k * (x + (j:ℝ)*h) = -k*x + (j:ℝ)*(-k*h) by ring,
      Real.exp_add, Real.exp_natCast_mul, neg_pow, one_pow]
  ring

/-- Both signs of the step occur in the definition of the modulus. -/
theorem spike_modulus (n : ℕ) {k : ℝ} (hk : 0 ≤ k) :
    modulus n (spike k) (Icc 0 1) ≤ 1 := by
  refine modulus_le_iff.mpr fun x h hx => ?_
  have h0 : 0 ≤ x := by simpa using (hx 0 (Nat.zero_le n)).1
  have hn : 0 ≤ x + n*h := (hx n le_rfl).1
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_one, spike_diff, abs_mul,
    abs_pow, spike, abs_of_pos (Real.exp_pos _)]
  rcases le_total (Real.exp (-k*h)) 1 with hz | hz
  · rw [abs_of_nonneg (sub_nonneg.mpr hz)]
    exact (mul_le_of_le_one_left (pow_nonneg (sub_nonneg.mpr hz) n)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hk) h0))).trans
      (pow_le_one₀ (sub_nonneg.mpr hz) (sub_le_self _ (Real.exp_pos _).le))
  · rw [abs_of_nonpos (sub_nonpos.mpr hz), neg_sub]
    calc
      _ ≤ Real.exp (-k*x) * Real.exp (-k*h)^n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hz)
          (sub_le_self _ zero_le_one) _) (Real.exp_pos _).le
      _ = Real.exp (-k * (x+n*h)) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1
        ring
      _ ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) hn)

theorem spike_integral_limit {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun k : ℝ => ∫ t in (0:ℝ)..x, spike k t) atTop (𝓝 0) := by
  have small : Tendsto (fun k : ℝ => 1 / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply squeeze_zero' _ _ small
  · exact Eventually.of_forall fun k =>
      intervalIntegral.integral_nonneg hx (fun t _ => (Real.exp_pos _).le)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    unfold spike
    rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hk.ne'),
      integral_exp, mul_zero, Real.exp_zero, smul_eq_mul, inv_neg, one_div]
    nlinarith [mul_pos (inv_pos.mpr hk) (Real.exp_pos (-k*x))]

theorem spike_meanPoly_limit (n : ℕ) (x : ℝ) :
    Tendsto (fun k : ℝ => (meanPoly n (spike k)).eval x) atTop (𝓝 0) := by
  simp only [meanPoly, primitivePoly, Lagrange.interpolate_apply, derivative_sum,
    derivative_C_mul, eval_finsetSum, eval_mul, eval_C]
  have h : Tendsto (fun k : ℝ => ∑ j ∈ Finset.range (n+1),
       (∫ t in (0:ℝ)..node n j, spike k t) *
         (derivative (Lagrange.basis (Finset.range (n+1)) (node n) j)).eval x)
      atTop (𝓝 (∑ _j ∈ Finset.range (n+1), (0:ℝ))) := by
    refine tendsto_finsetSum _ fun j hj => ?_
    have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simpa only [zero_mul] using
      (spike_integral_limit (node_mem hj').1).mul_const
        ((derivative (Lagrange.basis (Finset.range (n+1)) (node n) j)).eval x)
  simpa only [Finset.sum_const_zero] using h

/-- No factor strictly smaller than one works in (1.1), at any positive order. -/
theorem one_le_of_isMeanBound (hK : IsMeanBound n K) : 1 ≤ K := by
  by_cases htop : K = ∞
  · exact htop ▸ le_top
  have hlim : Tendsto (fun k : ℝ => 1 - (meanPoly n (spike k)).eval 0) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).sub (spike_meanPoly_limit n 0)
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_iff_le_toReal htop]
  apply le_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
  have hc : Continuous (spike k) := by unfold spike; fun_prop
  have h := (le_supDist (f := spike k) (g := fun x => (meanPoly n (spike k)).eval x)
    (left_mem_Icc.mpr zero_le_one)).trans (hK _ hc.continuousOn)
  have he := h.trans (mul_le_of_le_one_right' (spike_modulus n hk.le))
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_iff_le_toReal htop] at he
  simpa only [spike, mul_zero, Real.exp_zero] using (le_abs_self _).trans he

/-! The fixed-node part of Lemma 1, in the coordinates of the unit interval. -/

theorem abs_average_lt {u : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hu : ContinuousOn u (Icc 0 1)) (h0 : u 0 = 0)
    (hub : ∀ t ∈ Icc (0:ℝ) 1, |u t| ≤ M) :
    |∫ t in (0:ℝ)..1, u t| < M := by
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun t => |u t|) (g := fun _ => M) zero_lt_one hu.abs continuousOn_const
    (fun t ht => hub t ⟨ht.1.le, ht.2⟩) ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [h0]⟩
  have ha := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (f := u) zero_le_one
  simp only [Real.norm_eq_abs] at ha
  exact ha.trans_lt (by simpa using h)

def ray (x y r : ℝ) : ℝ := x + (y-x)*r

theorem ray_mem {x y r : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) :
    ray x y r ∈ Icc (0:ℝ) 1 := by
  unfold ray
  constructor
  · nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hr.2), mul_nonneg hy.1 hr.1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hr.2),
      mul_nonneg (sub_nonneg.mpr hy.2) hr.1]

def contracted (n : ℕ) (f : ℝ → ℝ) (x r : ℝ) : ℝ :=
  diff n (r / n) f (x - x*r)

theorem contracted_sum (n : ℕ) (f : ℝ → ℝ) (x r : ℝ) :
    contracted n f x r = ∑ j ∈ Finset.range (n+1),
      (-1:ℝ)^j * (n.choose j : ℝ) * f (ray x (node n j) r) := by
  unfold contracted diff
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show x - x*r + (j:ℝ)*(r/n) = ray x (node n j) r by unfold ray node; ring]

theorem contracted_term_continuous (hf : ContinuousOn f (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) {j : ℕ} (hj : j ≤ n) :
    ContinuousOn (fun r => (-1:ℝ)^j * (n.choose j : ℝ) * f (ray x (node n j) r))
      (Icc 0 1) := by
  refine continuousOn_const.mul (hf.comp (f := ray x (node n j)) ?_ ?_)
  · unfold ray; fun_prop
  · exact fun _ hr => ray_mem hx (node_mem hj) hr

theorem contracted_zero (hn : 0 < n) (f : ℝ → ℝ) (x : ℝ) :
    contracted n f x 0 = 0 := by
  have hs : (∑ j ∈ Finset.range (n+1), (-1:ℝ)^j * (n.choose j : ℝ)) = 0 := by
    simpa [zero_pow hn.ne'] using (add_pow (-1:ℝ) 1 n).symm
  simp only [contracted_sum, ray, mul_zero, add_zero, ← Finset.sum_mul, hs, zero_mul]

theorem contracted_strict (hn : 0 < n) (hf : ContinuousOn f (Icc 0 1))
    {M : ℝ} (hM : 0 < M) (hω : modulus n f (Icc 0 1) ≤ ENNReal.ofReal M)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |∫ r in (0:ℝ)..1, contracted n f x r| < M := by
  refine abs_average_lt hM ?_ (contracted_zero hn f x) ?_
  · change ContinuousOn (fun r => contracted n f x r) (Icc 0 1)
    simp only [contracted_sum]
    exact continuousOn_finsetSum _ fun _ hj =>
      contracted_term_continuous hf hx (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  · intro r hr
    have hc : ‖contracted n f x r‖ₑ ≤ modulus n f (Icc 0 1) := by
      refine le_modulus fun j hj => ?_
      rw [show x - x*r + (j:ℝ)*(r/n) = ray x (node n j) r by unfold node ray; ring]
      exact ray_mem hx (node_mem hj) hr
    rw [Real.eNorm_eq_ofReal_abs] at hc
    exact (ENNReal.ofReal_le_ofReal_iff hM.le).mp (hc.trans hω)

theorem contracted_at_node (hn : 0 < n) (hf : ContinuousOn f (Icc 0 1))
    (hz : ∀ j ≤ n, (∫ t in (0:ℝ)..node n j, f t) = 0) {i : ℕ} (hi : i ≤ n) :
    (∫ r in (0:ℝ)..1, contracted n f (node n i) r) =
      (-1:ℝ)^i * (n.choose i : ℝ) * f (node n i) := by
  have hcont := fun j (hj : j ∈ Finset.range (n+1)) =>
    contracted_term_continuous hf (node_mem hi) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  simp only [contracted_sum]
  rw [intervalIntegral.integral_finsetSum
    (f := fun j r => (-1:ℝ)^j * (n.choose j : ℝ) * f (ray (node n i) (node n j) r))
    (fun j hj => ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le zero_le_one]; exact hcont j hj))]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))]
  · simp [ray]
  · intro j hj hji
    have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (integrable_on_segment hf ⟨le_rfl, zero_le_one⟩ (node_mem hi))
      (integrable_on_segment hf (node_mem hi) (node_mem hj'))
    rw [hz i hi, hz j hj', zero_add] at ha
    have hc := sub_ne_zero.mpr ((node_injective hn).ne hji)
    unfold ray
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_mul f hc]
    simp [ha]

/-- At every mesh node the binomially weighted value is strictly below M. -/
theorem node_strict (hn : 0 < n) (hf : ContinuousOn f (Icc 0 1))
    (hz : ∀ j ≤ n, (∫ t in (0:ℝ)..node n j, f t) = 0)
    {M : ℝ} (hM : 0 < M) (hω : modulus n f (Icc 0 1) ≤ ENNReal.ofReal M)
    {i : ℕ} (hi : i ≤ n) :
    (n.choose i : ℝ) * |f (node n i)| < M := by
  have h := contracted_strict hn hf hM hω (node_mem hi)
  rw [contracted_at_node hn hf hz hi, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)] at h
  exact h

end Whitney.Kryakin

