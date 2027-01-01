import SendovSecond.Assembly
import SendovSecond.KernelNumbers

/-! # Theorem 2 (Sendov's second conjecture on the Whitney constants) without inequality (1.1).

`‖f - L_n[f]‖ ≤ 2 ω_n(f)` for every `n ≥ 2` and every `f ∈ C[0,1]`.  The proof is that of the note
`notes/theorem2.tex`: Theorem 1 of the paper in the split form (`interp_split`), the averages with a fixed
node (`fixed_le_alpha`), the reconstruction along the scales (`reconstruction`), Proposition 1
(`first_cell`), the numbers `B_n < 1` (`BnBound_lt_one`), the inner cells (`inner_bound`) and the
orders `2`, `3`, `4` (`order2_point`, `order3_point`, `order_four_ends`, `four_number`).
The files `FirstCellDefs`, `FixedNode`-`Theorem2` and `KernelIntegral`-`KernelRun2` contain this proof.
Everything rests on Mathlib only; inequality (1.1), `‖f - M_n[f]‖ ≤ ω_n(f)`, is not used. -/

open Finset Polynomial
open scoped ENNReal
namespace Sendov

/-- `|f - L_n[f]| ≤ 2 ω` on `[0,1]` for every bound `ω` of the `n`th differences of `f`. -/
theorem interp_two {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) {ω : ℝ}
    (hω : BoundsDiffs n f ω) : ∀ x ∈ Set.Icc (0:ℝ) 1, |f x - (interp n f).eval x| ≤ 2 * ω :=
  interp_two_point BnBound_lt_one four_number hn hf hω

/-- `‖f - L_n[f]‖ ≤ 2 ω_n(f)` for every `n ≥ 2`. -/
theorem isInterpBound_all (n : ℕ) (hn : 2 ≤ n) : IsInterpBound n 2 := by
  have h := isInterpBound_of_pointwise (n := n) zero_le_two
    fun f hf ω hω x hx => interp_two hn hf hω x hx
  have e : ENNReal.ofReal 2 = 2 := by simp
  rwa [e] at h

/-- Theorem 2, Sendov's second conjecture: `W'_n ≤ 2` for every `n ≥ 2`. -/
theorem theorem2 : Theorem2 := fun n hn => sInf_le (isInterpBound_all n hn)

/-- Sendov's second conjecture: `‖f - L_n[f]‖ ≤ 2 ω_n(f)` for every `n ≥ 2` and `f ∈ C[0,1]`. -/
theorem sendov_second (n : ℕ) (hn : 2 ≤ n) (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) :
    supDist f (fun x => (interp n f).eval x) (Set.Icc 0 1) ≤ 2 * modulus n f (Set.Icc 0 1) :=
  isInterpBound_all n hn f hf

end Sendov
