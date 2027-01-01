import SendovSecond.KernelLarge

/-! # The two numerical facts of the first cell, collected for the assembly.

`B_n < 1` for every `n ≥ 5` (Proposition 2 of `notes/theorem2.tex`; `BnBound_lt_one` in `KernelLarge.lean`, with
the orders `5 ≤ n ≤ 21` in `KernelRun1.lean` and `KernelRun2.lean`) and `λ_0(3/40) + B_4(1/10) ≤ 2` for the
order four (`four_number` in `KernelRun1.lean`). -/

namespace Sendov

theorem first_cell_numbers :
    (∀ n : ℕ, 5 ≤ n → BnBound n < 1) ∧ lambda0 3 (3 / 40) + BnFun 4 (1 / 10) ≤ 2 :=
  ⟨BnBound_lt_one, four_number⟩

end Sendov
