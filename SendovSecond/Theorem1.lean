import SendovSecond.FiniteRun
import SendovSecond.Large9

/-! # Theorem 1, and Theorem 2 from inequality (1.1).

Everything in this file and in the files that it imports rests on Mathlib only. -/

open Finset Set Polynomial
open scoped ENNReal
namespace Sendov

/-- Theorem 1: for every `n ≥ 2` the best constant in `‖L_n[f] - M_n[f]‖ ≤ K ω_n(f)` is one. -/
theorem theorem1 : Theorem1 := theorem1_of_large cert_ge_300

/-- `K` is admissible in `‖f - M_n[f]‖ ≤ K ω_n(f)` for all `f ∈ C[0,1]`.
Inequality (1.1) of the paper is `IsMeanBound n 1`. -/
def IsMeanBound (n : ℕ) (K : ℝ≥0∞) : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
    supDist f (fun x => (meanPoly n f).eval x) (Icc 0 1) ≤ K * modulus n f (Icc 0 1)

/-- Inequality (1.1) for the order `n` and Theorem 1 give `‖f - L_n[f]‖ ≤ 2 ω_n(f)`. -/
theorem interpBound_two {n : ℕ} (hn : 2 ≤ n) (h11 : IsMeanBound n 1) : IsInterpBound n 2 := by
  intro f hf
  have a := h11 f hf
  have b := (theorem1 n hn).1 f hf
  rw [one_mul] at a b
  rw [two_mul]
  refine iSup₂_le fun x hx => ?_
  have a' := (le_supDist (f := f) (g := fun x => (meanPoly n f).eval x) hx).trans a
  have b' := (le_supDist (f := fun x => (interp n f).eval x)
    (g := fun x => (meanPoly n f).eval x) hx).trans b
  have e : f x - (interp n f).eval x = (f x - (meanPoly n f).eval x)
      - ((interp n f).eval x - (meanPoly n f).eval x) := by ring
  rw [e]
  exact eNorm_sub_le.trans (add_le_add a' b')

/-- Theorem 2 under the assumption (1.1). -/
theorem theorem2_of_mean (h11 : ∀ n : ℕ, 2 ≤ n → IsMeanBound n 1) : Theorem2 :=
  fun n hn => sInf_le (interpBound_two hn (h11 n hn))

end Sendov
