import SendovSecond.Explicit
import SendovSecond.Theorem2

/-! # The proofs of the statements in `Challenge.lean`. -/

open Polynomial Set

/-- Theorem 1, the inequality: `|L(x) - M(x)| ≤ ω` on `[0,1]`. -/
theorem theorem1_inequality (n : ℕ) (hn : 2 ≤ n) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1))
    (L M : ℝ[X])
    (hL : L.degree < n ∧ ∀ m : ℕ, m < n →
      L.eval ((m : ℝ) / ((n : ℝ) - 1)) = f ((m : ℝ) / ((n : ℝ) - 1)))
    (hM : M.degree < n ∧ ∀ j : ℕ, j < n →
      ∫ x in (j : ℝ) / n..((j : ℝ) + 1) / n, M.eval x = ∫ x in (j : ℝ) / n..((j : ℝ) + 1) / n, f x)
    (ω : ℝ)
    (hω : ∀ x h : ℝ, 0 < h → 0 ≤ x → x + n * h ≤ 1 →
      |∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * f (x + j * h)| ≤ ω) :
    ∀ x ∈ Icc (0 : ℝ) 1, |L.eval x - M.eval x| ≤ ω := by
  intro x hx
  rw [Sendov.interp_unique hn hL.1 hL.2, Sendov.meanPoly_unique (by omega) hf hM.1 hM.2]
  exact Sendov.theorem1_point hn hf hω hx

/-- Theorem 1, the sharpness: for no `n ≥ 2` can `ω` be replaced by `K * ω` with `K < 1`. -/
theorem theorem1_sharp (n : ℕ) (hn : 2 ≤ n) (K : ℝ) (hK : K < 1) :
    ∃ (f : ℝ → ℝ) (L M : ℝ[X]) (ω : ℝ), ContinuousOn f (Icc 0 1) ∧
      (L.degree < n ∧ ∀ m : ℕ, m < n →
        L.eval ((m : ℝ) / ((n : ℝ) - 1)) = f ((m : ℝ) / ((n : ℝ) - 1))) ∧
      (M.degree < n ∧ ∀ j : ℕ, j < n →
        ∫ x in (j : ℝ) / n..((j : ℝ) + 1) / n, M.eval x =
          ∫ x in (j : ℝ) / n..((j : ℝ) + 1) / n, f x) ∧
      (∀ x h : ℝ, 0 < h → 0 ≤ x → x + n * h ≤ 1 →
        |∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * f (x + j * h)| ≤ ω) ∧
      ∃ x ∈ Icc (0 : ℝ) 1, K * ω < |L.eval x - M.eval x| := by
  obtain ⟨f, hf, x, hx, h⟩ := Sendov.theorem1_sharp_point hn hK
  have h0 : 0 < n := by omega
  exact ⟨f, Sendov.interp n f, Sendov.meanPoly n f, _, hf,
    ⟨Sendov.interp_degree hn f, fun m hm => Sendov.interp_eval hn hm f⟩,
    ⟨Sendov.meanPoly_degree h0 f, fun j hj => Sendov.meanPoly_cell h0 hf hj⟩,
    Sendov.bounds_modulus hf, x, hx, h⟩

/-- Theorem 2, Sendov's second conjecture: `|f(x) - L(x)| ≤ 2 ω` on `[0,1]`, that is, `W'_n ≤ 2`. -/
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
