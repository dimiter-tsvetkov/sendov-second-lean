import SendovSecond.Lemma4

/-! # Theorem 2 without inequality (1.1): the shared definitions.

Notation of the note `notes/theorem2.tex` (Sections 3-5): the numbers `α_j` of (3.3), the products `φ`, `V_j`
and the numbers `c_j` of (4.1), the central index `m` of (5.1), the weights `w_j` and the function
`B_n(x)` of (5.2), and `λ_0` of (F4).  The index `j` runs over `1,…,n`; the sets of indices are
`(Finset.Icc 1 n).erase m` (for `j ≠ m`) and `((Finset.Icc 1 n).erase m).erase j` (for the factors
of `V_j`).  The rational numbers are in `ℚ`, so that they can be evaluated exactly, and they are
cast to `ℝ` in the analytic statements. -/

open Finset
namespace Sendov

/-- The central index `m = ⌊n/2⌋ + 1` of (5.1). -/
def midIdx (n : ℕ) : ℕ := n / 2 + 1

/-- One step of the recursion (3.3): `min {1, (n/(j+1) + j a)/(n-j)}`, where `a = α_{j+1}`. -/
def alphaStep (n j : ℕ) (a : ℚ) : ℚ := min 1 (((n : ℚ) / ((j : ℚ) + 1) + (j : ℚ) * a) / ((n : ℚ) - (j : ℚ)))

/-- `alphaAux n k = α_j` for `j = ⌊n/2⌋ - k`: the recursion (3.3) in descending order of `j`. -/
def alphaAux (n : ℕ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => alphaStep n (n / 2 - (k + 1)) (alphaAux n k)

/-- The numbers `α_j = α_{n-j}` of (3.3), `0 ≤ j ≤ n`: `α_j = 1` for `⌊n/2⌋ ≤ j ≤ ⌈n/2⌉` and
`α_j = min {1, (n/(j+1) + j α_{j+1})/(n-j)}` for `j < ⌊n/2⌋`. -/
def alphaN (n j : ℕ) : ℚ := alphaAux n (n / 2 - min j (n - j))

@[simp] theorem alphaAux_zero (n : ℕ) : alphaAux n 0 = 1 := rfl

theorem alphaAux_succ (n k : ℕ) :
    alphaAux n (k + 1) = alphaStep n (n / 2 - (k + 1)) (alphaAux n k) := rfl

/-- `c_j = 1/j - 1/m` of (4.1). -/
def cI (j m : ℕ) : ℚ := 1 / (j : ℚ) - 1 / (m : ℚ)

/-- The weight `w_j = α_j |c_j|` of (5.2), with `m = ⌊n/2⌋ + 1`. -/
def wI (n j : ℕ) : ℚ := alphaN n j * |cI j (midIdx n)|

/-- `φ(u) = ∏_{1 ≤ i ≤ n, i ≠ m} (1 - u/i)` of (4.1). -/
noncomputable def phiI (n m : ℕ) (u : ℝ) : ℝ := ∏ i ∈ (Finset.Icc 1 n).erase m, (1 - u / (i : ℝ))

/-- `V_j(u) = ∏_{1 ≤ i ≤ n, i ≠ j, m} (1 - u/i)` of (4.1). -/
noncomputable def Vker (n j m : ℕ) (u : ℝ) : ℝ :=
  ∏ i ∈ ((Finset.Icc 1 n).erase m).erase j, (1 - u / (i : ℝ))

/-- The kernel `2 V_j(u) + u V_j'(u)` of (4.2) and (5.2). -/
noncomputable def fker (n j m : ℕ) (u : ℝ) : ℝ := 2 * Vker n j m u + u * deriv (Vker n j m) u

/-- `B_n(x) = α_1/n + Σ_{j ≠ m} w_j ∫_x^1 |2 V_j + u V_j'| du` of (5.2), `m = ⌊n/2⌋ + 1`. -/
noncomputable def BnFun (n : ℕ) (x : ℝ) : ℝ :=
  (alphaN n 1 : ℝ) / n + ∑ j ∈ (Finset.Icc 1 n).erase (midIdx n),
    (wI n j : ℝ) * ∫ u in x..1, |fker n j (midIdx n) u|

/-- The number `B_n = B_n(0)`. -/
noncomputable def BnBound (n : ℕ) : ℝ := BnFun n 0

theorem BnBound_eq (n : ℕ) : BnBound n = (alphaN n 1 : ℝ) / n +
    ∑ j ∈ (Finset.Icc 1 n).erase (midIdx n),
      (wI n j : ℝ) * ∫ u in (0:ℝ)..1, |fker n j (midIdx n) u| := rfl

/-- `λ_0(v) = p(v) - v p'(v)` for `0 ≤ v < 1`, where `p(v) = ∏_{l=1}^N (1 - v/l)` is `pp N v`;
written as `p(v) (1 + v Σ_l 1/(l-v))`, as in `pp_bound`. -/
noncomputable def lambda0 (N : ℕ) (v : ℝ) : ℝ :=
  pp N v * (1 + v * ∑ i ∈ Finset.range N, 1 / ((i : ℝ) + 1 - v))

end Sendov
