import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange

/-! # The two theorems written with the notions of Mathlib only.

This file contains the statements that are proved in `Solution.lean`. Here `sorry` stands in place of
the proofs. There are no definitions of our own, so this page is all that has to be read.

* `n ≥ 2`, and `f` is continuous on `[0,1]`.
* `L` is the polynomial of degree less than `n` with the values of `f` at the points `m/(n-1)`.
* `M` is the polynomial of degree less than `n` with the integrals of `f` over `[j/n, (j+1)/n]`.
* `ω` is an upper bound of the absolute values of all `n`th differences of `f` in `[0,1]`.
  The smallest such `ω` is `ω_n(f)`. -/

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
  sorry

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
  sorry

/-- Theorem 2, Sendov's second conjecture: `|f(x) - L(x)| ≤ 2 ω` on `[0,1]`, that is, `W'_n ≤ 2`. -/
theorem sendov_second_conjecture (n : ℕ) (hn : 2 ≤ n) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1))
    (L : ℝ[X])
    (hL : L.degree < n ∧ ∀ m : ℕ, m < n →
      L.eval ((m : ℝ) / ((n : ℝ) - 1)) = f ((m : ℝ) / ((n : ℝ) - 1)))
    (ω : ℝ)
    (hω : ∀ x h : ℝ, 0 < h → 0 ≤ x → x + n * h ≤ 1 →
      |∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * f (x + j * h)| ≤ ω) :
    ∀ x ∈ Icc (0 : ℝ) 1, |f x - L.eval x| ≤ 2 * ω := by
  sorry
