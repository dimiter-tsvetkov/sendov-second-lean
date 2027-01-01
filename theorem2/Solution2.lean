import SendovSecond.Explicit
import SendovTheorem2

/-! # The proof of the statement in `Challenge2.lean`. -/

open Polynomial Set

theorem sendov_second_conjecture (n : ℕ) (hn : 2 ≤ n) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1))
    (L : ℝ[X])
    (hL : L.degree < n ∧ ∀ m : ℕ, m < n →
      L.eval ((m : ℝ) / ((n : ℝ) - 1)) = f ((m : ℝ) / ((n : ℝ) - 1)))
    (ω : ℝ)
    (hω : ∀ x h : ℝ, 0 < h → 0 ≤ x → x + n * h ≤ 1 →
      |∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * f (x + j * h)| ≤ ω) :
    ∀ x ∈ Icc (0 : ℝ) 1, |f x - L.eval x| ≤ 2 * ω := by
  intro x hx
  rw [Sendov.interp_unique hn hL.1 hL.2]
  have h1 := (Sendov.le_supDist (f := f) (g := fun x => (Sendov.interp n f).eval x) hx).trans
    (Sendov.sendov_second n hn f hf)
  have h2 := h1.trans (mul_le_mul_right (Sendov.modulus_le_of_bounds (by omega) hω) 2)
  have h3 := Sendov.bounds_nonneg (by omega) hω
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
