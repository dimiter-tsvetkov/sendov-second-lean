import SendovSecond.Reconstruction

/-! # The bound (P1a) of Proposition 1: `|g(x) - φ(x) g(0)| ≤ φ(x) + B_n(x)` on the first cell.
Note, Section 5. -/

open Finset MeasureTheory
namespace Sendov

variable {n : ℕ} {g : ℝ → ℝ}

theorem midIdx_bounds {n : ℕ} (hn : 2 ≤ n) : 2 ≤ midIdx n ∧ midIdx n ≤ n := by
  unfold midIdx
  omega

theorem diffgrid_abs_le (H : Normalized n g) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    |diff n s g 0| ≤ 1 :=
  H.step fun j hj => by
    rw [zero_add]
    exact grid_mem hj ⟨hs, hs1⟩

theorem wI_cast (n j : ℕ) : ((wI n j : ℚ) : ℝ) =
    ((alphaN n j : ℚ) : ℝ) * |((cI j (midIdx n) : ℚ) : ℝ)| := by
  simp [wI]

theorem wI_cast_nonneg (n j : ℕ) : (0:ℝ) ≤ ((wI n j : ℚ) : ℝ) := by
  rw [wI_cast]
  exact mul_nonneg (alphaN_cast_nonneg n j) (abs_nonneg _)

/-- `∫_x^1 |φ'| = φ(x)`, since `φ` does not increase on `[0,1]` and `φ(1) = 0`. -/
theorem phiI_integral_deriv {m : ℕ} (hn : 1 ≤ n) (hm : m ≠ 1) (x : ℝ) :
    ∫ u in x..1, -deriv (phiI n m) u = phiI n m x := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := phiI n m)
    (f' := deriv (phiI n m)) (a := x) (b := 1)
    (fun u _ => (prodI_differentiable _ u).hasDerivAt)
    ((prodI_deriv_continuous _).intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg, h, phiI_one_eq_zero hn hm]
  ring

/-- (P1a): `|g(x) - φ(x) g(0)| ≤ φ(x) + B_n(x)` for `0 < x ≤ 1`, with `m = ⌊n/2⌋ + 1`. -/
theorem first_cell_phi (hn : 2 ≤ n) (H : Normalized n g) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    |g x - phiI n (midIdx n) x * g 0| ≤ phiI n (midIdx n) x + BnFun n x := by
  obtain ⟨hm, hmn⟩ := midIdx_bounds hn
  have hw := wI_cast n
  unfold BnFun
  set m := midIdx n with hmdef
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0:ℝ) < n := by positivity
  have hrec := reconstruction H.toZeroMeans hm hmn hx hx1
  have hφ'c : Continuous (deriv (phiI n m)) := prodI_deriv_continuous _
  -- the integral with `φ'`
  have hI1 : |∫ u in x..1, deriv (phiI n m) u * diff n (x / u) g 0| ≤ phiI n m x := by
    have hcS : ContinuousOn (fun u : ℝ => diff n (x / u) g 0) (Set.Icc x 1) :=
      scale_comp hx ((diffgrid_continuousOn H.toZeroMeans).mono Set.Ioc_subset_Icc_self)
    have hc1 : ContinuousOn (fun u : ℝ => |deriv (phiI n m) u * diff n (x / u) g 0|)
        (Set.Icc x 1) := (hφ'c.continuousOn.mul hcS).abs
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun u : ℝ => deriv (phiI n m) u * diff n (x / u) g 0) hx1
    have h2 : ∫ u in x..1, |deriv (phiI n m) u * diff n (x / u) g 0| ≤
        ∫ u in x..1, -deriv (phiI n m) u :=
      intervalIntegral.integral_mono_on hx1 (hc1.intervalIntegrable_of_Icc hx1)
        (hφ'c.neg.intervalIntegrable _ _) fun u hu => by
          have hd : deriv (phiI n m) u ≤ 0 :=
            prodI_deriv_nonpos (fun i hi => mem_Icc_erase hi) hu.2
          have hs := scale_mem hx hu
          rw [abs_mul, abs_of_nonpos hd]
          exact mul_le_of_le_one_right (neg_nonneg.mpr hd)
            (diffgrid_abs_le H (hx.le.trans hs.1) hs.2)
    rw [phiI_integral_deriv hn1 (by omega) x] at h2
    exact h1.trans h2
  -- the term with `A_1`
  have hA1 : |Agrid n g 1 x / n| ≤ ((alphaN n 1 : ℚ) : ℝ) / n := by
    rw [abs_div, abs_of_pos hnpos]
    exact div_le_div_of_nonneg_right (Agrid_abs_le H hn1 hx hx1) hnpos.le
  -- the integrals with the kernels
  have hIj : ∀ j ∈ (Icc 1 n).erase m,
      |((cI j m : ℚ) : ℝ) * ∫ u in x..1, fker n j m u * Agrid n g j (x / u)| ≤
        ((wI n j : ℚ) : ℝ) * ∫ u in x..1, |fker n j m u| := by
    intro j hj
    have hjn : j ≤ n := (mem_Icc.mp (mem_of_mem_erase hj)).2
    have hcA : ContinuousOn (fun u : ℝ => fker n j m u * Agrid n g j (x / u)) (Set.Icc x 1) :=
      (fker_continuous n j m).continuousOn.mul
        (scale_comp hx (Agrid_continuousOn H.toZeroMeans hjn))
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun u : ℝ => fker n j m u * Agrid n g j (x / u)) hx1
    have h2 : ∫ u in x..1, |fker n j m u * Agrid n g j (x / u)| ≤
        ∫ u in x..1, |fker n j m u| * ((alphaN n j : ℚ) : ℝ) :=
      intervalIntegral.integral_mono_on hx1 (hcA.abs.intervalIntegrable_of_Icc hx1)
        (((fker_continuous n j m).abs.mul continuous_const).intervalIntegrable _ _)
        fun u hu => by
          have hs := scale_mem hx hu
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (Agrid_abs_le H hjn (hx.trans_le hs.1) hs.2)
            (abs_nonneg _)
    rw [intervalIntegral.integral_mul_const] at h2
    rw [abs_mul, hw j]
    calc |((cI j m : ℚ) : ℝ)| * |∫ u in x..1, fker n j m u * Agrid n g j (x / u)|
        ≤ |((cI j m : ℚ) : ℝ)| * ((∫ u in x..1, |fker n j m u|) * ((alphaN n j : ℚ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)
      _ = ((alphaN n j : ℚ) : ℝ) * |((cI j m : ℚ) : ℝ)| * ∫ u in x..1, |fker n j m u| := by ring
  have hsum := (abs_sum_le_sum_abs (fun j => ((cI j m : ℚ) : ℝ) *
    ∫ u in x..1, fker n j m u * Agrid n g j (x / u)) ((Icc 1 n).erase m)).trans (sum_le_sum hIj)
  have e : g x - phiI n m x * g 0 =
      ((∫ u in x..1, deriv (phiI n m) u * diff n (x / u) g 0) - Agrid n g 1 x / n) +
        ∑ j ∈ (Icc 1 n).erase m,
          ((cI j m : ℚ) : ℝ) * ∫ u in x..1, fker n j m u * Agrid n g j (x / u) := by
    linarith
  rw [e]
  have t1 := abs_add_le ((∫ u in x..1, deriv (phiI n m) u * diff n (x / u) g 0) -
    Agrid n g 1 x / n) (∑ j ∈ (Icc 1 n).erase m,
      ((cI j m : ℚ) : ℝ) * ∫ u in x..1, fker n j m u * Agrid n g j (x / u))
  have t2 := abs_sub (∫ u in x..1, deriv (phiI n m) u * diff n (x / u) g 0) (Agrid n g 1 x / n)
  linarith

end Sendov
