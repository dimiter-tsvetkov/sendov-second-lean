import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Finite differences

`diff n h f x = ∑ j ≤ n, (-1)^j * (n choose j) * f (x + j * h)`.

With this sign the coefficient of `f x` is one. Mathlib's iterated forward
difference `Δ_[h]^[n] f x` has the opposite sign for odd `n`, see
`Whitney.diff_eq_fwdDiff`.
-/

open Finset Polynomial

namespace Whitney

/-- The `n`th difference of `f` with step `h`, anchored at `x`. -/
def diff (n : ℕ) (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), (-1) ^ j * (n.choose j : ℝ) * f (x + j * h)

variable (n : ℕ) (h x : ℝ) (f g : ℝ → ℝ)

/-- Comparison with the iterated forward difference of Mathlib. -/
theorem diff_eq_fwdDiff : diff n h f x = (-1) ^ n * (fwdDiff h)^[n] f x := by
  rw [fwdDiff_iter_eq_sum_shift, diff, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hs : ((-1 : ℝ)) ^ n * (-1) ^ (n - j) = (-1) ^ j := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjn
    rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, ← mul_pow]
    norm_num
  rw [zsmul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [← hs]
  ring

@[simp] theorem diff_one : diff 1 h f x = f x - f (x + h) := by
  simp [diff, sum_range_succ]
  ring

theorem diff_add : diff n h (fun t => f t + g t) x = diff n h f x + diff n h g x := by
  simp only [diff, mul_add, sum_add_distrib]

theorem diff_sub : diff n h (fun t => f t - g t) x = diff n h f x - diff n h g x := by
  simp only [diff, mul_sub, sum_sub_distrib]

theorem diff_const_mul (c : ℝ) : diff n h (fun t => c * f t) x = c * diff n h f x := by
  simp only [diff, mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- Differences commute with affine changes of variable; the step is rescaled. -/
theorem diff_comp_affine (a b : ℝ) :
    diff n h (fun t => f (a * t + b)) x = diff n (a * h) f (a * x + b) := by
  simp only [diff]
  refine sum_congr rfl fun j _ => ?_
  congr 2
  ring

/-- The `n`th differences of a polynomial of degree less than `n` vanish. -/
theorem diff_polynomial {P : ℝ[X]} (hP : P.degree < n) :
    diff n h (fun t => P.eval t) x = 0 := by
  rcases eq_or_ne P 0 with rfl | h0
  · simp [diff]
  have hn : P.natDegree < n := (natDegree_lt_iff_degree_lt h0).mpr hP
  set Q : ℝ[X] := P.comp (C h * X + C x)
  have hQ : Q.natDegree < n := by
    refine lt_of_le_of_lt (natDegree_comp_le.trans ?_) hn
    simpa using Nat.mul_le_mul_left P.natDegree (natDegree_linear_le (a := h) (b := x))
  have key := congrFun (fwdDiff_iter_eq_zero_of_degree_lt hQ) 0
  have h1 : diff n 1 (fun t => Q.eval t) 0 = 0 := by
    rw [diff_eq_fwdDiff]
    rw [show (fwdDiff (1 : ℝ))^[n] (fun t => Q.eval t) 0 = 0 from key, mul_zero]
  rw [← h1]
  simp only [diff, Q, eval_comp, eval_add, eval_mul, eval_C, eval_X]
  refine sum_congr rfl fun j _ => ?_
  congr 2
  ring

/-- Subtracting a polynomial of degree less than `n` does not change `n`th differences. -/
theorem diff_sub_polynomial {P : ℝ[X]} (hP : P.degree < n) :
    diff n h (fun t => f t - P.eval t) x = diff n h f x := by
  rw [diff_sub, diff_polynomial n h x hP, sub_zero]

/-- An `n`th difference is at most `2 ^ n` times the largest value at its nodes. -/
theorem abs_diff_le {M : ℝ} (hM : ∀ j ≤ n, |f (x + j * h)| ≤ M) :
    |diff n h f x| ≤ 2 ^ n * M := by
  calc |diff n h f x|
      ≤ ∑ j ∈ range (n + 1), |(-1) ^ j * (n.choose j : ℝ) * f (x + j * h)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (n + 1), (n.choose j : ℝ) * M := by
        refine sum_le_sum fun j hj => ?_
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left
          (hM j (Nat.lt_succ_iff.mp (mem_range.mp hj))) (Nat.cast_nonneg _)
    _ = 2 ^ n * M := by
        rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        ring

end Whitney
