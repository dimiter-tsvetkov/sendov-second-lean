import SendovSecond.Theorem1
import Kryakin.AllOrders

/-! # Theorem 2 (Sendov's second conjecture): `W'_n ≤ 2` for every `n ≥ 2`.

Inequality (1.1), `‖f - M_n[f]‖ ≤ ω_n(f)`, is taken from the library `whitney-lean` of A. Solyanik,
where it is the theorem `Whitney.Kryakin.theorem_one_v5`. First we prove that the definitions of the
library and the definitions of this project give the same objects. -/

open scoped ENNReal
namespace Sendov

/-- The two moduli are the same. -/
theorem modulus_eq_library (n : ℕ) (f : ℝ → ℝ) (I : Set ℝ) :
    modulus n f I = Whitney.modulus n f I := rfl

/-- The two uniform distances are the same. -/
theorem supDist_eq_library (f g : ℝ → ℝ) (I : Set ℝ) : supDist f g I = Whitney.supDist f g I := rfl

/-- The two polynomials of interpolation in the mean are the same. -/
theorem meanPoly_eq_library (n : ℕ) (f : ℝ → ℝ) : meanPoly n f = Whitney.Kryakin.meanPoly n f := rfl

/-- Inequality (1.1) of the paper, by A. Solyanik's library. -/
theorem mean_bound {n : ℕ} (hn : 1 ≤ n) : IsMeanBound n 1 := by
  intro f hf
  rw [supDist_eq_library, modulus_eq_library, meanPoly_eq_library]
  exact (Whitney.Kryakin.theorem_one_v5 hn).1.1 f hf

/-- Theorem 2, Sendov's second conjecture: `W'_n ≤ 2` for every `n ≥ 2`. -/
theorem theorem2 : Theorem2 := theorem2_of_mean fun _ hn => mean_bound (by omega)

/-- The same in words: `‖f - L_n[f]‖ ≤ 2 ω_n(f)` for every continuous `f` on `[0,1]`, `n ≥ 2`. -/
theorem sendov_second (n : ℕ) (hn : 2 ≤ n) : IsInterpBound n 2 :=
  interpBound_two hn (mean_bound (by omega))

end Sendov
