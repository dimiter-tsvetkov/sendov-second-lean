import WhitneyLean
import Kryakin.Primitive

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/-! The two-progressions identity (2.1). -/

def lineMean (f : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ r in (0:ℝ)..1, f (ray a b r)

theorem lineMean_self (f : ℝ → ℝ) (a : ℝ) : lineMean f a a = f a := by
  simp [lineMean, ray]

theorem ZeroMeans.lineMean_mul (H : ZeroMeans n f) {a b : ℝ}
    (ha : a ∈ Icc (0:ℝ) n) (hb : b ∈ Icc (0:ℝ) n) :
    (b-a)*lineMean f a b = prim f b - prim f a := by
  by_cases hab : b = a
  · simp [hab]
  unfold lineMean ray
  rw [intervalIntegral.integral_comp_add_mul f (sub_ne_zero.mpr hab),
      mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul, H.segment ha hb,
      mul_inv_cancel_left₀ (sub_ne_zero.mpr hab)]

theorem ray_mem_segment {a b r : ℝ} (ha : a ∈ Icc (0:ℝ) n)
    (hb : b ∈ Icc (0:ℝ) n) (hr : r ∈ Icc (0:ℝ) 1) :
    ray a b r ∈ Icc (0:ℝ) n := by
  unfold ray
  constructor
  · nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr hr.2), mul_nonneg hb.1 hr.1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hr.2),
      mul_nonneg (sub_nonneg.mpr hb.2) hr.1]

def meanDifference (n : ℕ) (f : ℝ → ℝ) (a h b k : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), (-1:ℝ)^j * (n.choose j : ℝ) *
    lineMean f (a+j*h) (b+j*k)

theorem ray_step (a h b k r t : ℝ) :
    ray a b r + t * ray h k r = ray (a+t*h) (b+t*k) r := by
  unfold ray
  ring

theorem meanDifference_eq (H : ZeroMeans n f) {a h b k : ℝ}
    (ha : ∀ j : ℕ, j ≤ n → a+j*h ∈ Icc (0:ℝ) n)
    (hb : ∀ j : ℕ, j ≤ n → b+j*k ∈ Icc (0:ℝ) n) :
    meanDifference n f a h b k =
      ∫ r in (0:ℝ)..1, diff n (ray h k r) f (ray a b r) := by
  have hc : ∀ j ∈ Finset.range (n+1), ContinuousOn
      (fun r => (-1:ℝ)^j * (n.choose j : ℝ) * f (ray (a+j*h) (b+j*k) r)) (Icc 0 1) := by
    intro j hj
    have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine continuousOn_const.mul (H.cont.comp (f := ray (a+j*h) (b+j*k)) ?_ ?_)
    · unfold ray; fun_prop
    · exact fun _ hr => ray_mem_segment (ha j hj') (hb j hj') hr
  simp only [diff, ray_step]
  rw [intervalIntegral.integral_finsetSum
    (f := fun j r => (-1:ℝ)^j * (n.choose j : ℝ) * f (ray (a+j*h) (b+j*k) r))
    (fun j hj => ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le zero_le_one]; exact hc j hj))]
  simp only [intervalIntegral.integral_const_mul, meanDifference, lineMean]

theorem Normalized.meanDifference_bound (H : Normalized n f) {a h b k : ℝ}
    (ha : ∀ j : ℕ, j ≤ n → a+j*h ∈ Icc (0:ℝ) n)
    (hb : ∀ j : ℕ, j ≤ n → b+j*k ∈ Icc (0:ℝ) n) :
    |meanDifference n f a h b k| ≤ 1 := by
  rw [meanDifference_eq H.toZeroMeans ha hb]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun r => diff n (ray h k r) f (ray a b r)) (a := 0) (b := 1) (C := 1) (by
      intro r hr
      rw [uIoc_of_le zero_le_one] at hr
      rw [Real.norm_eq_abs]
      refine H.step fun j hj => ?_
      rw [ray_step]
      exact ray_mem_segment (ha j hj) (hb j hj) ⟨hr.1.le, hr.2⟩)
  simpa [Real.norm_eq_abs] using hi

theorem Normalized.means_three (H : Normalized 3 f) (a h b k : ℝ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (he : a+3*h ≤ 3)
    (hb : 0 ≤ b) (hk : 0 ≤ k) (hf : b+3*k ≤ 3) :
    |lineMean f a b - 3*lineMean f (a+h) (b+k) +
      3*lineMean f (a+2*h) (b+2*k) - lineMean f (a+3*h) (b+3*k)| ≤ 1 := by
  have ht := H.meanDifference_bound (a := a) (h := h) (b := b) (k := k)
    (by intro j hj; interval_cases j <;> norm_num <;> constructor <;> linarith)
    (by intro j hj; interval_cases j <;> norm_num <;> constructor <;> linarith)
  norm_num [meanDifference, Finset.sum_range_succ, Nat.choose] at ht
  convert ht using 1

/-! The expression A(s) of Section 6. The difference at two steps is
given by one mean difference. No differentiability of f is required. -/

def stepPrimitive (n : ℕ) (f : ℝ → ℝ) (x s : ℝ) : ℝ :=
  -∑ j ∈ Finset.range n, (-1:ℝ)^(j+1) * (n.choose (j+1) : ℝ) /
    ((j:ℝ)+1) * prim f (x+((j:ℝ)+1)*s)

theorem progression_mem {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (he : x+n*h ≤ n)
    (j : ℕ) (hj : j ≤ n) : x+j*h ∈ Icc (0:ℝ) n :=
  ⟨by positivity, (add_le_add_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j:ℝ) ≤ n) hh) _).trans he⟩

theorem stepPrimitive_sub (H : ZeroMeans n f) {x s t : ℝ}
    (hx : 0 ≤ x) (hs : 0 ≤ s) (hst : s ≤ t) (ht : x+n*t ≤ n) :
    stepPrimitive n f x t - stepPrimitive n f x s =
      (t-s)*(f x-meanDifference n f x s x t) := by
  have he := (add_le_add_right (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n : (0:ℝ) ≤ n)) x).trans ht
  unfold stepPrimitive meanDifference
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_mul,
    add_zero, one_mul, lineMean_self, Nat.cast_add]
  rw [show ∀ u v : ℝ, u-(v+u) = -v by intros; ring, mul_neg,
      show ∀ u v : ℝ, -u - -v = -(u-v) by intros; ring, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := H.lineMean_mul (progression_mem hx hs he (j+1) (Finset.mem_range.mp hj))
    (progression_mem hx (hs.trans hst) ht (j+1) (Finset.mem_range.mp hj))
  push_cast at h
  have hjp : (j:ℝ)+1 ≠ 0 := by positivity
  rw [← mul_sub, ← h]
  field_simp
  ring

theorem Peak.stepPrimitive_bounds {x s t : ℝ} (H : Peak n f x)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : x+n*t ≤ n) :
    0 ≤ stepPrimitive n f x t - stepPrimitive n f x s ∧
    stepPrimitive n f x t - stepPrimitive n f x s ≤ 2*(t-s) := by
  have he := (add_le_add_right (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n : (0:ℝ) ≤ n)) x).trans ht
  have hb := abs_le.mp (H.toNormalized.meanDifference_bound (progression_mem H.loc.1 hs he)
    (progression_mem H.loc.1 (hs.trans hst) ht))
  rw [stepPrimitive_sub H.toZeroMeans H.loc.1 hs hst ht, H.value, mul_comm 2]
  exact ⟨mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hb.2),
    mul_le_mul_of_nonneg_left (by linarith [hb.1]) (sub_nonneg.mpr hst)⟩

end Whitney.Kryakin
