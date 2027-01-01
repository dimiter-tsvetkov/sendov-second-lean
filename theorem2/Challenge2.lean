import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange

/-! # Sendov's second conjecture written with the notions of Mathlib only.

This file contains the statement that is proved in `Solution2.lean`. Here `sorry` stands in place of
the proof. There are no definitions of our own, so this page is all that has to be read.

* `n ≥ 2`, and `f` is continuous on `[0,1]`.
* `L` is the polynomial of degree less than `n` with the values of `f` at the points `m/(n-1)`.
* `ω` is an upper bound of the absolute values of all `n`th differences of `f` in `[0,1]`.
  The smallest such `ω` is `ω_n(f)`.

The conclusion is `|f(x) - L(x)| ≤ 2 ω` on `[0,1]`, that is, `W'_n ≤ 2`. -/

open Polynomial Set

theorem sendov_second_conjecture (n : ℕ) (hn : 2 ≤ n) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1))
    (L : ℝ[X])
    (hL : L.degree < n ∧ ∀ m : ℕ, m < n →
      L.eval ((m : ℝ) / ((n : ℝ) - 1)) = f ((m : ℝ) / ((n : ℝ) - 1)))
    (ω : ℝ)
    (hω : ∀ x h : ℝ, 0 < h → 0 ≤ x → x + n * h ≤ 1 →
      |∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * f (x + j * h)| ≤ ω) :
    ∀ x ∈ Icc (0 : ℝ) 1, |f x - L.eval x| ≤ 2 * ω := by
  sorry
