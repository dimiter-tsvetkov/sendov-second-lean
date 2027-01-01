import WhitneyLean
import Kryakin.Sendov

/-!
# The Whitney constants of the half-line and of the line are at most one

`Kryakin.sendov_first` is Sendov's first conjecture, `W n ≤ 1` for every positive
order `n`. By Whitney's Theorem 2 the same bound holds on the half-line and on the
whole line. In particular the Whitney constants of all three sets are finite.
-/

namespace Whitney

/-- Beurling's constant, the Whitney constant of the half-line, is at most one. -/
theorem WStar_le_one {n : ℕ} (hn : 0 < n) : WStar n ≤ 1 :=
  (WStar_le_W n).trans (Kryakin.sendov_first hn)

/-- The Whitney constant of the whole line is at most one. -/
theorem WLine_le_one {n : ℕ} (hn : 0 < n) : WLine n ≤ 1 :=
  (WLine_le_WStar n).trans (WStar_le_one hn)

end Whitney
