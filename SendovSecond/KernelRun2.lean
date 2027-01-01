import SendovSecond.KernelRun1

/-! # Proposition 2 for `11 ≤ n ≤ 21`.

The same exact evaluation as in `KernelRun1.lean` (`decide +kernel` in rational arithmetic, brackets
`[a/64, (a+1)/64]` found by bisection of `σ(t) = 2`, as in the exact evaluation).  In the paper
 these orders are treated by the closed bound (6.1) for `n ≤ 14` and by the analytic
bound (6.2); here the exact evaluation goes up to `n = 21`, and the analytic bound is used from
`n = 22` on (`KernelLarge.lean`).  About 30 seconds. -/

open Finset
namespace Sendov

set_option maxRecDepth 100000

def cert11 : ℕ → Option (ℚ × ℚ) :=
  certOf [(1, 51), (2, 34), (3, 33), (4, 32), (5, 32), (7, 31), (8, 31), (9, 31), (10, 31),
    (11, 31)]

def cert12 : ℕ → Option (ℚ × ℚ) :=
  certOf [(1, 49), (2, 33), (3, 32), (4, 31), (5, 31), (6, 31), (8, 31), (9, 31), (10, 31),
    (11, 31), (12, 30)]

def cert13 : ℕ → Option (ℚ × ℚ) :=
  certOf [(1, 48), (2, 33), (3, 32), (4, 31), (5, 31), (6, 31), (8, 30), (9, 30), (10, 30),
    (11, 30), (12, 30), (13, 30)]

def cert14 : ℕ → Option (ℚ × ℚ) :=
  certOf [(1, 47), (2, 33), (3, 31), (4, 31), (5, 30), (6, 30), (7, 30), (9, 30), (10, 30),
    (11, 30), (12, 30), (13, 30), (14, 30)]

def cert15 : ℕ → Option (ℚ × ℚ) :=
  certOf [(1, 46), (2, 32), (3, 31), (4, 30), (5, 30), (6, 30), (7, 30), (9, 29), (10, 29),
    (11, 29), (12, 29), (13, 29), (14, 29), (15, 29)]

def cert16 : ℕ → Option (ℚ × ℚ) :=
  certOf [(1, 45), (2, 32), (3, 30), (4, 30), (5, 30), (6, 29), (7, 29), (8, 29), (10, 29),
    (11, 29), (12, 29), (13, 29), (14, 29), (15, 29), (16, 29)]

def cert17 : ℕ → Option (ℚ × ℚ) :=
  certOf [(1, 44), (2, 31), (3, 30), (4, 30), (5, 29), (6, 29), (7, 29), (8, 29), (10, 29),
    (11, 29), (12, 29), (13, 29), (14, 29), (15, 29), (16, 29), (17, 29)]

def cert18 : ℕ → Option (ℚ × ℚ) :=
  certOf [(1, 43), (2, 31), (3, 30), (4, 29), (5, 29), (6, 29), (7, 29), (8, 29), (9, 28),
    (11, 28), (12, 28), (13, 28), (14, 28), (15, 28), (16, 28), (17, 28), (18, 28)]

def cert19 : ℕ → Option (ℚ × ℚ) :=
  certOf [(1, 43), (2, 31), (3, 30), (4, 29), (5, 29), (6, 29), (7, 28), (8, 28), (9, 28),
    (11, 28), (12, 28), (13, 28), (14, 28), (15, 28), (16, 28), (17, 28), (18, 28), (19, 28)]

def cert20 : ℕ → Option (ℚ × ℚ) :=
  certOf [(1, 42), (2, 30), (3, 29), (4, 29), (5, 28), (6, 28), (7, 28), (8, 28), (9, 28),
    (10, 28), (12, 28), (13, 28), (14, 28), (15, 28), (16, 28), (17, 28), (18, 28), (19, 28),
    (20, 28)]

def cert21 : ℕ → Option (ℚ × ℚ) :=
  certOf [(1, 41), (2, 30), (3, 29), (4, 28), (5, 28), (6, 28), (7, 28), (8, 28), (9, 28),
    (10, 28), (12, 28), (13, 28), (14, 28), (15, 28), (16, 27), (17, 27), (18, 27), (19, 27),
    (20, 27), (21, 27)]

theorem chk11 : BnChk 11 0 cert11 = true := by decide +kernel
theorem up11 : BnUpQ 11 0 cert11 < 1 := by decide +kernel
theorem chk12 : BnChk 12 0 cert12 = true := by decide +kernel
theorem up12 : BnUpQ 12 0 cert12 < 1 := by decide +kernel
theorem chk13 : BnChk 13 0 cert13 = true := by decide +kernel
theorem up13 : BnUpQ 13 0 cert13 < 1 := by decide +kernel
theorem chk14 : BnChk 14 0 cert14 = true := by decide +kernel
theorem up14 : BnUpQ 14 0 cert14 < 1 := by decide +kernel
theorem chk15 : BnChk 15 0 cert15 = true := by decide +kernel
theorem up15 : BnUpQ 15 0 cert15 < 1 := by decide +kernel
theorem chk16 : BnChk 16 0 cert16 = true := by decide +kernel
theorem up16 : BnUpQ 16 0 cert16 < 1 := by decide +kernel
theorem chk17 : BnChk 17 0 cert17 = true := by decide +kernel
theorem up17 : BnUpQ 17 0 cert17 < 1 := by decide +kernel
theorem chk18 : BnChk 18 0 cert18 = true := by decide +kernel
theorem up18 : BnUpQ 18 0 cert18 < 1 := by decide +kernel
theorem chk19 : BnChk 19 0 cert19 = true := by decide +kernel
theorem up19 : BnUpQ 19 0 cert19 < 1 := by decide +kernel
theorem chk20 : BnChk 20 0 cert20 = true := by decide +kernel
theorem up20 : BnUpQ 20 0 cert20 < 1 := by decide +kernel
theorem chk21 : BnChk 21 0 cert21 = true := by decide +kernel
theorem up21 : BnUpQ 21 0 cert21 < 1 := by decide +kernel

/-- `B_n < 1` for `11 ≤ n ≤ 21`. -/
theorem BnBound_middle {n : ℕ} (h11 : 11 ≤ n) (h21 : n ≤ 21) : BnBound n < 1 := by
  interval_cases n
  · exact BnBound_lt_of_check 11 cert11 chk11 up11
  · exact BnBound_lt_of_check 12 cert12 chk12 up12
  · exact BnBound_lt_of_check 13 cert13 chk13 up13
  · exact BnBound_lt_of_check 14 cert14 chk14 up14
  · exact BnBound_lt_of_check 15 cert15 chk15 up15
  · exact BnBound_lt_of_check 16 cert16 chk16 up16
  · exact BnBound_lt_of_check 17 cert17 chk17 up17
  · exact BnBound_lt_of_check 18 cert18 chk18 up18
  · exact BnBound_lt_of_check 19 cert19 chk19 up19
  · exact BnBound_lt_of_check 20 cert20 chk20 up20
  · exact BnBound_lt_of_check 21 cert21 chk21 up21

end Sendov
