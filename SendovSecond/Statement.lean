import SendovSecond.MeanInterpolation

/-! # Sendov's second conjecture on the Whitney constants: definitions and statements. -/

open Finset Set Polynomial
open scoped ENNReal
namespace Sendov

/-- `L_n[f]`: the polynomial of degree at most `n-1` with the values of `f`
at the `n` points `m/(n-1)`, `0 ≤ m ≤ n-1`. -/
noncomputable def interp (n : ℕ) (f : ℝ → ℝ) : ℝ[X] :=
  Lagrange.interpolate (Finset.range n) (fun m : ℕ => (m : ℝ) / ((n : ℝ) - 1))
    (fun m : ℕ => f ((m : ℝ) / ((n : ℝ) - 1)))

/-- `K` is admissible in `‖f - L_n[f]‖ ≤ K ω_n(f)` for all `f ∈ C[0,1]`. -/
def IsInterpBound (n : ℕ) (K : ℝ≥0∞) : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
    supDist f (fun x => (interp n f).eval x) (Icc 0 1) ≤ K * modulus n f (Icc 0 1)

/-- Whitney's interpolation constant `W'_n`. -/
noncomputable def WPrime (n : ℕ) : ℝ≥0∞ := sInf {K | IsInterpBound n K}

/-- `K` is admissible in `‖L_n[f] - M_n[f]‖ ≤ K ω_n(f)` for all `f ∈ C[0,1]`. -/
def IsDiffBound (n : ℕ) (K : ℝ≥0∞) : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
    supDist (fun x => (interp n f).eval x) (fun x => (meanPoly n f).eval x) (Icc 0 1)
      ≤ K * modulus n f (Icc 0 1)

/-- Theorem 1: the best constant for the difference of the two polynomials is one. -/
def Theorem1 : Prop := ∀ n : ℕ, 2 ≤ n → IsLeast {K : ℝ≥0∞ | IsDiffBound n K} 1

/-- Theorem 2, Sendov's second conjecture. -/
def Theorem2 : Prop := ∀ n : ℕ, 2 ≤ n → WPrime n ≤ 2

theorem node_injOn {n : ℕ} (hn : 2 ≤ n) :
    Set.InjOn (fun m : ℕ => (m : ℝ) / ((n : ℝ) - 1)) (Finset.range n) := by
  have h : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  intro a _ b _ hab
  have := (div_left_inj₀ h.ne').mp hab
  exact_mod_cast this

/-- `L_n[f]` has degree at most `n-1`. -/
theorem interp_degree {n : ℕ} (hn : 2 ≤ n) (f : ℝ → ℝ) : (interp n f).degree < n := by
  simpa [interp] using Lagrange.degree_interpolate_lt (s := Finset.range n)
    (fun m : ℕ => f ((m : ℝ) / ((n : ℝ) - 1))) (node_injOn hn)

/-- `L_n[f]` takes the values of `f` at the points `m/(n-1)`. -/
theorem interp_eval {n m : ℕ} (hn : 2 ≤ n) (hm : m < n) (f : ℝ → ℝ) :
    (interp n f).eval ((m : ℝ) / ((n : ℝ) - 1)) = f ((m : ℝ) / ((n : ℝ) - 1)) :=
  Lagrange.eval_interpolate_at_node (s := Finset.range n)
    (v := fun m : ℕ => (m : ℝ) / ((n : ℝ) - 1))
    (fun m : ℕ => f ((m : ℝ) / ((n : ℝ) - 1))) (node_injOn hn) (Finset.mem_range.mpr hm)

end Sendov
