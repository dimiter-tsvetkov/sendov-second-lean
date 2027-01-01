import SendovSecond.Means
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-! # Interpolation in the mean.

`meanPoly n f` is the polynomial `M_n[f]` of the paper: its degree is at most `n-1` and it has the
integrals of `f` over the intervals `[(j-1)/n, j/n]`, see `meanPoly_degree` and `meanPoly_cell`.
By `meanPoly_unique` there is no other such polynomial. -/

open Finset Polynomial MeasureTheory Filter
open scoped ENNReal Interval Topology
namespace Sendov

/-- The point `i/n`. -/
noncomputable def node (n i : ℕ) : ℝ := (i : ℝ) / n

theorem node_zero (n : ℕ) : node n 0 = 0 := by simp [node]

theorem node_last {n : ℕ} (hn : 0 < n) : node n n = 1 := by
  unfold node
  exact div_self (by positivity)

theorem node_mem {n i : ℕ} (hi : i ≤ n) : node n i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by unfold node; positivity, div_le_one_of_le₀ (by exact_mod_cast hi) (Nat.cast_nonneg n)⟩

theorem node_inj {n : ℕ} (hn : 0 < n) : Set.InjOn (node n) (range (n + 1)) := by
  intro i _ j _ h
  have h0 : (n : ℝ) ≠ 0 := by positivity
  exact_mod_cast (div_left_inj₀ h0).mp h

/-- The polynomial of degree at most `n` with the values of the primitive of `f` at the `n+1`
points `j/n`. -/
noncomputable def primitivePoly (n : ℕ) (f : ℝ → ℝ) : ℝ[X] :=
  Lagrange.interpolate (range (n + 1)) (node n) fun j => ∫ t in (0 : ℝ)..node n j, f t

/-- `M_n[f]`, the derivative of `primitivePoly n f`. -/
noncomputable def meanPoly (n : ℕ) (f : ℝ → ℝ) : ℝ[X] := derivative (primitivePoly n f)

theorem meanPoly_degree {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ) : (meanPoly n f).degree < n := by
  have h1 : (primitivePoly n f).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
    have h := Lagrange.degree_interpolate_lt (s := range (n + 1))
      (fun j => ∫ t in (0 : ℝ)..node n j, f t) (node_inj hn)
    rwa [card_range] at h
  rw [degree_lt_iff_coeff_zero] at h1 ⊢
  intro m hm
  rw [meanPoly, coeff_derivative, h1 (m + 1) (by omega), zero_mul]

theorem meanPoly_primitive {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ) {j : ℕ} (hj : j ≤ n) :
    (∫ t in (0 : ℝ)..node n j, (meanPoly n f).eval t) = ∫ t in (0 : ℝ)..node n j, f t := by
  have value : ∀ i : ℕ, i ≤ n →
      (primitivePoly n f).eval (node n i) = ∫ t in (0 : ℝ)..node n i, f t := fun i hi =>
    Lagrange.eval_interpolate_at_node (fun k => ∫ t in (0 : ℝ)..node n k, f t) (node_inj hn)
      (mem_range.mpr (Nat.lt_succ_of_le hi))
  have h0 : (primitivePoly n f).eval 0 = 0 := by
    have h := value 0 (Nat.zero_le n)
    rwa [node_zero, intervalIntegral.integral_same] at h
  unfold meanPoly
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (primitivePoly n f).hasDerivAt t)
    ((derivative (primitivePoly n f)).continuous.intervalIntegrable _ _), value j hj, h0, sub_zero]

theorem integrable_unit {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) : IntervalIntegrable f volume a b :=
  (hf.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

/-- `M_n[f]` has the integrals of `f` over the intervals `[j/n, (j+1)/n]`. -/
theorem meanPoly_cell {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {j : ℕ} (hj : j < n) :
    (∫ t in (j : ℝ) / n..((j : ℝ) + 1) / n, (meanPoly n f).eval t) =
      ∫ t in (j : ℝ) / n..((j : ℝ) + 1) / n, f t := by
  have e : ((j : ℝ) + 1) / n = node n (j + 1) := by simp [node]
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hc := (meanPoly n f).continuous.continuousOn (s := Set.Icc 0 1)
  rw [e]
  change (∫ t in node n j..node n (j + 1), (meanPoly n f).eval t) =
    ∫ t in node n j..node n (j + 1), f t
  rw [← intervalIntegral.integral_interval_sub_left (integrable_unit hc h0 (node_mem hj))
      (integrable_unit hc h0 (node_mem hj.le)),
    ← intervalIntegral.integral_interval_sub_left (integrable_unit hf h0 (node_mem hj))
      (integrable_unit hf h0 (node_mem hj.le)),
    meanPoly_primitive hn f hj, meanPoly_primitive hn f hj.le]

/-- `f - M_n[f]`. -/
noncomputable def residual (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ := f x - (meanPoly n f).eval x

theorem residual_continuous {f : ℝ → ℝ} (n : ℕ) (hf : ContinuousOn f (Set.Icc 0 1)) :
    ContinuousOn (residual n f) (Set.Icc 0 1) :=
  hf.sub (meanPoly n f).continuous.continuousOn

theorem residual_modulus {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ) :
    modulus n (residual n f) (Set.Icc 0 1) = modulus n f (Set.Icc 0 1) :=
  modulus_sub_poly (meanPoly_degree hn f) f _

theorem residual_primitive_zero {n : ℕ} {f : ℝ → ℝ} (hn : 0 < n)
    (hf : ContinuousOn f (Set.Icc 0 1)) {j : ℕ} (hj : j ≤ n) :
    (∫ t in (0 : ℝ)..node n j, residual n f t) = 0 := by
  unfold residual
  rw [intervalIntegral.integral_sub (integrable_unit hf ⟨le_rfl, zero_le_one⟩ (node_mem hj))
    ((meanPoly n f).continuous.intervalIntegrable _ _), meanPoly_primitive hn f hj, sub_self]

/-! ## From `[0,1]` to `[0,n]` -/

theorem div_mem {n : ℕ} (hn : 0 < n) {x : ℝ} :
    x / n ∈ Set.Icc (0 : ℝ) 1 ↔ x ∈ Set.Icc (0 : ℝ) n := by
  have h0 : (0 : ℝ) < n := by positivity
  simp only [Set.mem_Icc, le_div_iff₀ h0, div_le_iff₀ h0, zero_mul, one_mul]

theorem scaled_modulus {n : ℕ} (hn : 0 < n) (g : ℝ → ℝ) (c : ℝ) :
    modulus n (fun t => c * g (t / n)) (Set.Icc 0 n) =
      ENNReal.ofReal |c| * modulus n g (Set.Icc 0 1) := by
  have h0 : (n : ℝ) ≠ 0 := by positivity
  have e : ∀ x h : ℝ, diff n h (fun t => c * g (t / n)) x = c * diff n (h / n) g (x / n) := by
    intro x h
    unfold diff
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    change (-1 : ℝ) ^ j * (n.choose j : ℝ) * (c * g ((x + j * h) / n)) = _
    rw [show (x + j * h) / n = x / n + j * (h / n) by ring]
    ring
  rw [← Real.eNorm_eq_ofReal_abs]
  apply le_antisymm
  · refine modulus_le fun x h hx => ?_
    rw [e, eNorm_mul]
    refine mul_le_mul_right (le_modulus fun j hj => ?_) _
    have h1 := (div_mem hn).mpr (hx j hj)
    rwa [show (x + j * h) / n = x / n + j * (h / n) by ring] at h1
  · unfold modulus
    simp only [ENNReal.mul_iSup]
    refine iSup_le fun x => iSup_le fun h => iSup_le fun hx => ?_
    have h1 : ‖diff n (n * h) (fun t => c * g (t / n)) (n * x)‖ₑ ≤
        modulus n (fun t => c * g (t / n)) (Set.Icc 0 n) := by
      refine le_modulus fun j hj => (div_mem hn).mp ?_
      rw [show ((n : ℝ) * x + j * (n * h)) / n = x + j * h by field_simp]
      exact hx j hj
    rwa [e, mul_div_cancel_left₀ h h0, mul_div_cancel_left₀ x h0, eNorm_mul] at h1

theorem dilate_modulus {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ) (c : ℝ) :
    modulus n (fun t => c * residual n f (t / n)) (Set.Icc 0 n) =
      ENNReal.ofReal |c| * modulus n f (Set.Icc 0 1) := by
  rw [scaled_modulus hn, residual_modulus hn]

theorem scaled_zeroMeans {n : ℕ} {g : ℝ → ℝ} (hn : 0 < n) (hg : ContinuousOn g (Set.Icc 0 1))
    (hz : ∀ j : ℕ, j ≤ n → (∫ t in (0 : ℝ)..node n j, g t) = 0) (c : ℝ) :
    ZeroMeans n fun t => c * g (t / n) := by
  have h0 : (n : ℝ) ≠ 0 := by positivity
  refine ⟨continuousOn_const.mul (hg.comp (by fun_prop) fun x hx => (div_mem hn).mpr hx), ?_⟩
  intro j hj
  have h := hz j hj
  unfold node at h
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div g h0, zero_div, h,
    smul_zero, mul_zero]

theorem dilate_residual {n : ℕ} {f : ℝ → ℝ} (hn : 0 < n) (hf : ContinuousOn f (Set.Icc 0 1))
    (c : ℝ) : ZeroMeans n fun t => c * residual n f (t / n) :=
  scaled_zeroMeans hn (residual_continuous n hf) (fun _ hj => residual_primitive_zero hn hf hj) c

theorem node_strict {n : ℕ} {f : ℝ → ℝ} (hn : 0 < n) (hf : ContinuousOn f (Set.Icc 0 1))
    (hz : ∀ j : ℕ, j ≤ n → (∫ t in (0 : ℝ)..node n j, f t) = 0) {M : ℝ} (hM : 0 < M)
    (hω : modulus n f (Set.Icc 0 1) ≤ ENNReal.ofReal M) {i : ℕ} (hi : i ≤ n) :
    (n.choose i : ℝ) * |f (node n i)| < M := by
  have h1 : modulus n (fun t => M⁻¹ * f (t / n)) (Set.Icc 0 n) ≤ 1 := by
    rw [scaled_modulus hn, abs_of_pos (inv_pos.mpr hM)]
    refine (mul_le_mul_right hω _).trans ?_
    rw [← ENNReal.ofReal_mul (inv_pos.mpr hM).le, inv_mul_cancel₀ hM.ne', ENNReal.ofReal_one]
  have h2 := Normalized.node_bound ⟨scaled_zeroMeans hn hf hz M⁻¹, h1⟩ hn hi
  rw [abs_mul, abs_of_pos (inv_pos.mpr hM)] at h2
  have h3 : M⁻¹ * ((n.choose i : ℝ) * |f (node n i)|) < 1 := by
    unfold node
    linarith [h2]
  rwa [inv_mul_lt_iff₀ hM, mul_one] at h3

/-- `M_n[f]` is the only polynomial of degree less than `n` with these integrals. -/
theorem meanPoly_unique {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {P : ℝ[X]} (hP : P.degree < n)
    (h : ∀ j : ℕ, j < n → (∫ t in (j : ℝ) / n..((j : ℝ) + 1) / n, P.eval t) =
      ∫ t in (j : ℝ) / n..((j : ℝ) + 1) / n, f t) : P = meanPoly n f := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set Q : ℝ[X] := P - meanPoly n f with hQ
  have hQd : Q.degree < n := (degree_sub_le _ _).trans_lt (max_lt hP (meanPoly_degree hn f))
  have hQc : ContinuousOn (fun t => Q.eval t) (Set.Icc 0 1) := Q.continuous.continuousOn
  have hz : ∀ j : ℕ, j ≤ n → (∫ t in (0 : ℝ)..node n j, Q.eval t) = 0 := by
    intro j
    induction j with
    | zero => intro _; rw [node_zero, intervalIntegral.integral_same]
    | succ j ih =>
      intro hj
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (integrable_unit hQc h0 (node_mem (Nat.le_of_succ_le hj)))
        (integrable_unit hQc (node_mem (Nat.le_of_succ_le hj)) (node_mem hj)),
        ih (Nat.le_of_succ_le hj), zero_add]
      have e : node n (j + 1) = ((j : ℝ) + 1) / n := by simp [node]
      rw [e]
      change (∫ t in (j : ℝ) / n..((j : ℝ) + 1) / n, Q.eval t) = 0
      simp only [hQ, eval_sub]
      rw [intervalIntegral.integral_sub (P.continuous.intervalIntegrable _ _)
        ((meanPoly n f).continuous.intervalIntegrable _ _), h j hj, meanPoly_cell hn hf hj, sub_self]
  have hn0 : (0 : ℝ) < n := by positivity
  have H := scaled_zeroMeans hn hQc hz 1
  have hzero : ∀ x ∈ Set.Icc (0 : ℝ) 1, (∫ t in (0 : ℝ)..x, Q.eval t) = 0 := by
    intro x hx
    have hx' : (n : ℝ) * x ∈ Set.Icc (0 : ℝ) n := ⟨mul_nonneg hn0.le hx.1, by nlinarith [hx.2]⟩
    have h1 := primitive_identity hn H hx'
    have h2 : ∀ r : ℝ, contracted n (fun t : ℝ => (fun t : ℝ => 1 * Q.eval (t / n)) (n * t))
        ((n : ℝ) * x / n) r = 0 := by
      intro r
      have h3 : (fun t : ℝ => (fun t : ℝ => 1 * Q.eval (t / n)) (n * t)) = fun t : ℝ => Q.eval t := by
        funext t
        simp only [one_mul, mul_div_cancel_left₀ t hn0.ne']
      rw [contracted, h3, diff_poly hQd]
    simp only [h2, intervalIntegral.integral_zero, mul_zero] at h1
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div (fun t => Q.eval t) hn0.ne', zero_div,
      mul_div_cancel_left₀ x hn0.ne', one_mul, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hn0.ne'
  have hroots : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Q.eval x = 0 := by
    intro x hx
    have h1 := intervalIntegral.integral_hasDerivAt_right (Q.continuous.intervalIntegrable 0 x)
      Q.continuous.stronglyMeasurable.stronglyMeasurableAtFilter Q.continuous.continuousAt
    have h2 : (fun u => ∫ t in (0 : ℝ)..u, Q.eval t) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact hzero y ⟨hy.1.le, hy.2.le⟩
    exact h1.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h2)
  have hQ0 : Q = 0 := eq_zero_of_infinite_isRoot Q
    ((Set.Ioo_infinite (zero_lt_one (α := ℝ))).mono hroots)
  exact sub_eq_zero.mp hQ0

/-! ## The example for the sharpness: `e^{-kx}` -/

/-- `e^{-kx}`. -/
noncomputable def spike (k x : ℝ) : ℝ := Real.exp (-k * x)

theorem spike_diff (n : ℕ) (k h x : ℝ) :
    diff n h (spike k) x = spike k x * (1 - Real.exp (-k * h)) ^ n := by
  have h1 := add_pow (-Real.exp (-k * h)) 1 n
  rw [show 1 - Real.exp (-k * h) = -Real.exp (-k * h) + 1 by ring, h1, diff, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h2 : spike k (x + j * h) = spike k x * Real.exp (-k * h) ^ j := by
    unfold spike
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    ring_nf
  rw [h2, neg_pow]
  ring

theorem spike_modulus (n : ℕ) {k : ℝ} (hk : 0 ≤ k) : modulus n (spike k) (Set.Icc 0 1) ≤ 1 := by
  have small : ∀ x h : ℝ, 0 ≤ x → 0 ≤ h → |diff n h (spike k) x| ≤ 1 := by
    intro x h hx hh
    have h1 : Real.exp (-k * h) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : spike k x ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h3 := Real.exp_pos (-k * h)
    have h4 : 0 ≤ spike k x := (Real.exp_pos _).le
    have h5 : 0 ≤ (1 - Real.exp (-k * h)) ^ n := pow_nonneg (by linarith) n
    rw [spike_diff, abs_of_nonneg (mul_nonneg h4 h5)]
    exact (mul_le_of_le_one_left h5 h2).trans (pow_le_one₀ (by linarith) (by linarith))
  refine modulus_le fun x h hx => ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_one]
  rcases le_total 0 h with hh | hh
  · exact small x h (by simpa using (hx 0 (Nat.zero_le n)).1) hh
  · rw [diff_reverse, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact small _ _ (hx n le_rfl).1 (by linarith)

theorem spike_integral_limit {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun k : ℝ => ∫ t in (0 : ℝ)..x, spike k t) atTop (𝓝 0) := by
  have value : ∀ k : ℝ, 0 < k → (∫ t in (0 : ℝ)..x, spike k t) = (1 - Real.exp (-k * x)) * k⁻¹ := by
    intro k hk
    unfold spike
    rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hk.ne'), integral_exp,
      mul_zero, Real.exp_zero, smul_eq_mul, inv_neg]
    ring
  refine squeeze_zero' (g := fun k : ℝ => k⁻¹) ?_ ?_ tendsto_inv_atTop_zero
  · exact Eventually.of_forall fun k =>
      intervalIntegral.integral_nonneg hx fun t _ => (Real.exp_pos _).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    rw [value k hk]
    exact mul_le_of_le_one_left (inv_pos.mpr hk).le (by linarith [Real.exp_pos (-k * x)])

theorem spike_meanPoly_limit (n : ℕ) (x : ℝ) :
    Tendsto (fun k : ℝ => (meanPoly n (spike k)).eval x) atTop (𝓝 0) := by
  have e : ∀ k : ℝ, (meanPoly n (spike k)).eval x = ∑ j ∈ range (n + 1),
      (∫ t in (0 : ℝ)..node n j, spike k t) *
        (derivative (Lagrange.basis (range (n + 1)) (node n) j)).eval x := by
    intro k
    simp only [meanPoly, primitivePoly, Lagrange.interpolate_apply, derivative_sum,
      derivative_C_mul, eval_finsetSum, eval_mul, eval_C]
  simp only [e]
  have h := tendsto_finsetSum (range (n + 1)) fun j hj => (spike_integral_limit
    (node_mem (Nat.lt_succ_iff.mp (mem_range.mp hj))).1).mul_const
      ((derivative (Lagrange.basis (range (n + 1)) (node n) j)).eval x)
  simpa only [zero_mul, sum_const_zero] using h

end Sendov
