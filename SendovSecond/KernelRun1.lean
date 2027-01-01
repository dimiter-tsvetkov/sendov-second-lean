import SendovSecond.KernelCert

/-! # Proposition 2 for `5 ≤ n ≤ 10`, and the number for the order four.

The upper bounds `BnUpQ` are evaluated in rational arithmetic by the kernel (`decide +kernel`).
The brackets for the changes of sign have the form `[a/64, (a+1)/64]`.
Note: Proposition 2, Tables 2 and 3 (there with the denominator `1024` and for
`5 ≤ n ≤ 8`), and Section 9 for the order four. -/

open Finset
namespace Sendov

/-- The bracket `[a/64, (a+1)/64]` for the index `j` if `(j, a)` is in the list; no change of sign
for the other indices. -/
def certOf (l : List (ℕ × ℕ)) (j : ℕ) : Option (ℚ × ℚ) :=
  match l.lookup j with
  | some a => some ((a : ℚ) / 64, ((a : ℚ) + 1) / 64)
  | none => none

def cert4 : ℕ → Option (ℚ × ℚ) := certOf [(2, 41), (4, 39)]
def cert5 : ℕ → Option (ℚ × ℚ) := certOf [(2, 40), (4, 37), (5, 37)]
def cert6 : ℕ → Option (ℚ × ℚ) := certOf [(2, 38), (3, 36), (5, 35), (6, 35)]
def cert7 : ℕ → Option (ℚ × ℚ) := certOf [(1, 61), (2, 37), (3, 36), (5, 35), (6, 34), (7, 34)]
def cert8 : ℕ → Option (ℚ × ℚ) :=
  certOf [(1, 57), (2, 36), (3, 34), (4, 34), (6, 33), (7, 33), (8, 33)]
def cert9 : ℕ → Option (ℚ × ℚ) :=
  certOf [(1, 55), (2, 35), (3, 34), (4, 33), (6, 33), (7, 33), (8, 32), (9, 32)]
def cert10 : ℕ → Option (ℚ × ℚ) :=
  certOf [(1, 53), (2, 35), (3, 33), (4, 33), (5, 32), (7, 32), (8, 32), (9, 32), (10, 32)]

set_option maxRecDepth 100000

theorem chk5 : BnChk 5 0 cert5 = true := by decide +kernel
theorem up5 : BnUpQ 5 0 cert5 < 1 := by decide +kernel
theorem chk6 : BnChk 6 0 cert6 = true := by decide +kernel
theorem up6 : BnUpQ 6 0 cert6 < 1 := by decide +kernel
theorem chk7 : BnChk 7 0 cert7 = true := by decide +kernel
theorem up7 : BnUpQ 7 0 cert7 < 1 := by decide +kernel
theorem chk8 : BnChk 8 0 cert8 = true := by decide +kernel
theorem up8 : BnUpQ 8 0 cert8 < 1 := by decide +kernel
theorem chk9 : BnChk 9 0 cert9 = true := by decide +kernel
theorem up9 : BnUpQ 9 0 cert9 < 1 := by decide +kernel
theorem chk10 : BnChk 10 0 cert10 = true := by decide +kernel
theorem up10 : BnUpQ 10 0 cert10 < 1 := by decide +kernel

/-- `B_n < 1` for `5 ≤ n ≤ 10`. -/
theorem BnBound_small {n : ℕ} (h5 : 5 ≤ n) (h10 : n ≤ 10) : BnBound n < 1 := by
  interval_cases n
  · exact BnBound_lt_of_check 5 cert5 chk5 up5
  · exact BnBound_lt_of_check 6 cert6 chk6 up6
  · exact BnBound_lt_of_check 7 cert7 chk7 up7
  · exact BnBound_lt_of_check 8 cert8 chk8 up8
  · exact BnBound_lt_of_check 9 cert9 chk9 up9
  · exact BnBound_lt_of_check 10 cert10 chk10 up10

theorem chk4 : BnChk 4 (1 / 10) cert4 = true := by decide +kernel
theorem up4 : BnUpQ 4 (1 / 10) cert4 ≤ 2 - 63649 / 64000 := by decide +kernel

/-- The number for the order four: `λ_0(3/40) + B_4(1/10) ≤ 2`
(`λ_0(3/40) = 63649/64000`, `B_4(1/10) < 0.9534`). -/
theorem four_number : lambda0 3 (3 / 40) + BnFun 4 (1 / 10) ≤ 2 := by
  have h1 : lambda0 3 (3 / 40) = 63649 / 64000 := by
    norm_num [lambda0, pp, Finset.prod_range_succ, Finset.sum_range_succ]
  have h2 := BnFun_le 4 (1 / 10) cert4 chk4
  have h3 : ((BnUpQ 4 (1 / 10) cert4 : ℚ) : ℝ) ≤ ((2 - 63649 / 64000 : ℚ) : ℝ) :=
    Rat.cast_le.mpr up4
  have e : (((1 / 10 : ℚ)) : ℝ) = 1 / 10 := by norm_num
  rw [e] at h2
  rw [h1]
  have e2 : ((2 - 63649 / 64000 : ℚ) : ℝ) = 2 - 63649 / 64000 := by norm_num
  rw [e2] at h3
  linarith

end Sendov
