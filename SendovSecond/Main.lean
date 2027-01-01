import Kryakin.AllOrders
import SendovSecond.FiniteRun
import SendovSecond.Large9

/-! # Theorem 1 and Theorem 2 (Sendov's second conjecture).
-/

open Finset Set Polynomial
open scoped ENNReal
namespace Whitney.Second

/-- Theorem 1: for every `n ≥ 2` the best constant in `‖L_n[f] - M_n[f]‖ ≤ K ω_n(f)` is one. -/
theorem theorem1 : Theorem1 := theorem1_of_large cert_ge_300

/-- Theorem 2, Sendov's second conjecture: `W'_n ≤ 2` for every `n ≥ 2`. -/
theorem theorem2 : Theorem2 :=
  theorem2_of (fun _ hn => (Kryakin.theorem_one_v5 (by omega)).1.1) theorem1

/-- Theorem 2 in words: `‖f - L_n[f]‖ ≤ 2 ω_n(f)` for every continuous `f` on `[0,1]`, `n ≥ 2`. -/
theorem sendov_second (n : ℕ) (hn : 2 ≤ n) : IsInterpBound n 2 := by
  intro f hf
  have a := (Kryakin.theorem_one_v5 (n := n) (by omega)).1.1 f hf
  have b := (theorem1 n hn).1 f hf
  rw [one_mul] at a b
  rw [two_mul]
  refine iSup₂_le fun x hx => ?_
  have a' : ‖f x - (Kryakin.meanPoly n f).eval x‖ₑ ≤ modulus n f (Set.Icc 0 1) :=
    (le_iSup₂ (f := fun x (_ : x ∈ Set.Icc (0:ℝ) 1) => ‖f x - (Kryakin.meanPoly n f).eval x‖ₑ) x hx).trans a
  have b' : ‖(interp n f).eval x - (Kryakin.meanPoly n f).eval x‖ₑ ≤ modulus n f (Set.Icc 0 1) :=
    (le_iSup₂ (f := fun x (_ : x ∈ Set.Icc (0:ℝ) 1) =>
      ‖(interp n f).eval x - (Kryakin.meanPoly n f).eval x‖ₑ) x hx).trans b
  have e : f x - (interp n f).eval x = (f x - (Kryakin.meanPoly n f).eval x)
      - ((interp n f).eval x - (Kryakin.meanPoly n f).eval x) := by ring
  rw [e]
  exact eNorm_sub_le.trans (add_le_add a' b')

end Whitney.Second
