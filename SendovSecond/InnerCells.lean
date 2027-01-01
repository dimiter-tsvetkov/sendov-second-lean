import SendovSecond.Lemma4

/-! # Lemma G: the inner cells.

`|g(x)| ≤ 1` for `1 ≤ x ≤ n-1`, `n ≥ 4`, for every normalized `g`.  The nodal identity for the grid
`z_j = j + (n-j)s` with `z_i = x`, and `|b_j G(z_j)| ≤ 1/2` for all `j`.
Note: Lemma G.  For `j > n/2` the bound `1/2` is obtained here from `block_chord`
(no logarithms). -/

open Finset Set Polynomial
open scoped ENNReal
namespace Sendov

variable {n : ℕ} {g : ℝ → ℝ}

/-- `H_k + 1 ≤ k` for `k ≥ 3`. -/
theorem harmonic_add_one_le {k : ℕ} (hk : 3 ≤ k) : harmonicSum k + 1 ≤ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [harmonicSum, Finset.sum_range_succ]
  | succ k hk ih =>
    rw [harmonic_succ]
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    push_cast
    linarith

/-- `|b_j G(z_j)| ≤ 1/2` at the points `z_j = j + (n-j)s`, `0 ≤ s ≤ 1/n`. -/
theorem weight_half (hn : 0 < n) (H : Normalized n g) {j : ℕ} (hj : j ≤ n) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : (n : ℝ) * s ≤ 1) :
    (n.choose j : ℝ) * |prim g ((j : ℝ) + ((n : ℝ) - j) * s)| ≤ 1 / 2 := by
  obtain ⟨k, hk⟩ : ∃ k, k + j = n := ⟨n - j, by omega⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hkr : (n : ℝ) - j = k := by
    rw [← hk]
    push_cast
    ring
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hkn : (k : ℝ) + j = n := by exact_mod_cast hk
  rw [hkr]
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (k : ℝ) * s := ⟨_, rfl⟩
  rw [← hu]
  have hu0 : 0 ≤ u := by rw [hu]; exact mul_nonneg hk0 hs0
  have hun : u * n ≤ k := by
    rw [hu]
    nlinarith
  have hu1 : u ≤ 1 := by nlinarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1 : s ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hn1 hs0]
  have huk : u ≤ k := by rw [hu]; nlinarith
  refine (H.weighted_prim hn hk hu0 hu1 (by linarith)).trans ?_
  rcases Nat.eq_zero_or_pos j with hj0' | hj0'
  · -- `j = 0`: the factor `1 - u`
    subst hj0'
    obtain ⟨k', rfl⟩ : ∃ k', k = 1 + k' := ⟨k - 1, by omega⟩
    have e0 : block 0 0 u = 1 := by simp [block]
    have e1 : block 0 1 (-u) = 1 - u := by simp [block]; ring
    have b0 := block_nonneg 1 k' (w := -u) (by linarith)
    have b1 := block_drop 1 k' hu0 hu1
    rw [block_split, e0, e1]
    nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu1), sq_nonneg (u - 1 / 2),
      mul_le_mul_of_nonneg_left b1 (mul_nonneg hu0 (sub_nonneg.mpr hu1))]
  · rcases Nat.le_total j k with hjk | hjk
    · -- `1 ≤ j ≤ n/2`: the pairs give `1 - u²`
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
      have a0 : 0 ≤ block 0 j u * block 0 j (-u) :=
        mul_nonneg (block_nonneg 0 j (by linarith)) (block_nonneg 0 j (by linarith))
      have a1 := block_pair_drop hj0' hu0 hu1
      have b0 := block_nonneg j d (w := -u) (by linarith)
      have b1 := block_drop j d hu0 hu1
      have c := cubic_bound hu0
      rw [block_split]
      have h1 : u * block 0 j u * (block 0 j (-u) * block j d (-u)) =
          u * ((block 0 j u * block 0 j (-u)) * block j d (-u)) := by ring
      rw [h1]
      have h2 : (block 0 j u * block 0 j (-u)) * block j d (-u) ≤ 1 - u ^ 2 :=
        (mul_le_of_le_one_right a0 b1).trans a1
      have h3 := mul_le_mul_of_nonneg_left h2 hu0
      norm_num at c
      linarith
    · -- `j ≥ n/2`: the pairs give `1`, the other factors are bounded by a chord
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have a0 : 0 ≤ block 0 k u * block 0 k (-u) :=
        mul_nonneg (block_nonneg 0 k (by linarith)) (block_nonneg 0 k (by linarith))
      have a1 := block_diagonal k (w := u) (by rw [abs_of_nonneg hu0]; exact hu1)
      have b0 := block_nonneg k d (w := u) (by linarith)
      have b1 := block_chord k d hu0 hu1
      rw [block_split]
      have h1 : u * (block 0 k u * block k d u) * block 0 k (-u) =
          u * ((block 0 k u * block 0 k (-u)) * block k d u) := by ring
      rw [h1]
      have h2 : (block 0 k u * block 0 k (-u)) * block k d u ≤ 1 + d * u / ((k : ℝ) + 1) :=
        (mul_le_of_le_one_left b0 a1).trans b1
      have h3 := mul_le_mul_of_nonneg_left h2 hu0
      have h4 : (d : ℝ) * u / ((k : ℝ) + 1) ≤ d / n := by
        rw [div_le_div_iff₀ (by positivity) hnpos]
        have : u * n ≤ (k : ℝ) + 1 := by linarith
        nlinarith
      have h5 : u * (1 + (d : ℝ) / n) ≤ 1 / 2 := by
        have e : u * (1 + (d : ℝ) / n) = u * n * ((n : ℝ) + d) / ((n : ℝ) * n) := by
          field_simp
        rw [e, div_le_iff₀ (by positivity)]
        push_cast at hkn
        have h6 : u * n * ((n : ℝ) + d) ≤ k * ((n : ℝ) + d) :=
          mul_le_mul_of_nonneg_right hun (by positivity)
        nlinarith [sq_nonneg ((d : ℝ))]
      have h7 : u * (1 + (d : ℝ) * u / ((k : ℝ) + 1)) ≤ u * (1 + (d : ℝ) / n) :=
        mul_le_mul_of_nonneg_left (by linarith) hu0
      linarith

/-- Lemma G when the point `x = i + w` is in the left part of its cell: `w ≤ (n-i)/n`. -/
theorem inner_half (hn : 4 ≤ n) (H : Normalized n g) {i : ℕ} (hi : 1 ≤ i) (hi' : i + 1 ≤ n)
    {w : ℝ} (hw0 : 0 ≤ w) (hw : (n : ℝ) * w ≤ (n : ℝ) - i) : |g ((i : ℝ) + w)| ≤ 1 := by
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hir : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi'
  have hi0 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hd : (0 : ℝ) < (n : ℝ) - i := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = w / ((n : ℝ) - i) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg hw0 hd.le
  have hsn : (n : ℝ) * s ≤ 1 := by
    rw [hs, ← mul_div_assoc, div_le_one hd]
    exact hw
  have hws : w = ((n : ℝ) - i) * s := by
    rw [hs]
    field_simp
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 1 - s := ⟨_, rfl⟩
  have hh1 : (n : ℝ) - 1 ≤ n * h := by rw [hh]; linarith
  have hpos : 0 < h := by nlinarith
  have hle : h ≤ 1 := by rw [hh]; linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (i : ℝ) + w := ⟨_, rfl⟩
  rw [← hx]
  have hz : ∀ j : ℕ, x - i * h + j * h = (j : ℝ) + ((n : ℝ) - j) * s := by
    intro j
    rw [hx, hh, hws]
    ring
  have F : Fits n i x h := by
    refine ⟨by omega, hpos, ?_, ?_⟩
    · have := hz 0
      simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, sub_zero] at this
      rw [this]
      positivity
    · have := hz n
      rw [this, sub_self, zero_mul, add_zero]
  have hid := node_identity H.toZeroMeans F
  have hfix := H.fixed_bound F
  have hP : ∀ j ∈ range (n + 1), |coeff n j * prim g (x - i * h + j * h)| ≤ 1 / 2 := by
    intro j hj
    rw [hz j, abs_mul, coeff_abs]
    exact weight_half (by omega) H (Nat.lt_succ_iff.mp (mem_range.mp hj)) hs0 hsn
  have hS : |∑ j ∈ range (n + 1), coeff n j * prim g (x - i * h + j * h) / ((j : ℝ) - i)| ≤
      1 / 2 * (harmonicSum i + harmonicSum (n - i)) := by
    rw [← node_row_sum (show i ≤ n by omega), mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    rw [abs_div, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (hP j hj) (by positivity)
  have hPi : |coeff n i * prim g x| ≤ 1 / 2 := by
    have := hP i (mem_range.mpr (by omega))
    rwa [sub_add_cancel] at this
  have hHi : harmonicSum i ≤ harmonicSum (n - 1) := harmonic_mono (by omega)
  have hHn : harmonicSum (n - i) ≤ harmonicSum (n - 1) := harmonic_mono (by omega)
  have hlast : |(harmonicSum (n - i) - harmonicSum i) * (coeff n i * prim g x)| ≤
      1 / 2 * (2 * harmonicSum (n - 1) - harmonicSum i - harmonicSum (n - i)) := by
    rw [abs_mul, mul_comm]
    refine mul_le_mul hPi ?_ (abs_nonneg _) (by norm_num)
    rw [abs_le]
    constructor <;> linarith
  have hmain : h * ((n.choose i : ℝ) * |g x|) ≤ h + harmonicSum (n - 1) := by
    have e1 : h * ((n.choose i : ℝ) * |g x|) = |h * coeff n i * g x| := by
      rw [abs_mul, abs_mul, abs_of_pos hpos, coeff_abs, mul_assoc]
    have e2 : h * coeff n i * g x = h * fixed n g i x h -
        (∑ j ∈ range (n + 1), coeff n j * prim g (x - i * h + j * h) / ((j : ℝ) - i)) -
        (harmonicSum (n - i) - harmonicSum i) * (coeff n i * prim g x) := by
      linarith only [hid]
    have e3 : |h * fixed n g i x h| ≤ h := by
      rw [abs_mul, abs_of_pos hpos]
      exact mul_le_of_le_one_right hpos.le hfix
    rw [e1, e2]
    refine (abs_sub _ _).trans ?_
    have := abs_sub (h * fixed n g i x h)
      (∑ j ∈ range (n + 1), coeff n j * prim g (x - i * h + j * h) / ((j : ℝ) - i))
    linarith
  have hch : (n : ℝ) ≤ n.choose i := by exact_mod_cast choose_inside (by omega) (by omega)
  have hH := harmonic_add_one_le (show 3 ≤ n - 1 by omega)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  rw [hcast] at hH
  have hg0 := abs_nonneg (g x)
  -- `(n-1) |g| ≤ n h |g| ≤ h C(n,i) |g| ≤ h + H_{n-1} ≤ 1 + H_{n-1} ≤ n - 1`
  have h1 : ((n : ℝ) - 1) * |g x| ≤ (n : ℝ) * h * |g x| := mul_le_mul_of_nonneg_right hh1 hg0
  have h2 : (n : ℝ) * h * |g x| ≤ h * ((n.choose i : ℝ) * |g x|) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hch hg0) hpos.le
    linarith
  have h3 : ((n : ℝ) - 1) * |g x| ≤ ((n : ℝ) - 1) * 1 := by linarith
  exact le_of_mul_le_mul_left h3 (by linarith)

/-- Lemma G: `|g(x)| ≤ 1` on the inner cells, `1 ≤ x ≤ n-1`, for `n ≥ 4`. -/
theorem inner_bound {n : ℕ} (hn : 4 ≤ n) {g : ℝ → ℝ} (H : Normalized n g) {x : ℝ} (h1 : 1 ≤ x)
    (h2 : x ≤ n - 1) : |g x| ≤ 1 := by
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨i, hi⟩ : ∃ i : ℕ, i = ⌊x⌋₊ := ⟨_, rfl⟩
  have hfl : (i : ℝ) ≤ x := by rw [hi]; exact Nat.floor_le (by linarith)
  have hfl' : x < (i : ℝ) + 1 := by rw [hi]; exact Nat.lt_floor_add_one x
  have hi1 : 1 ≤ i := by
    rw [hi]
    exact Nat.le_floor (by simpa using h1)
  have hin : i + 1 ≤ n := by
    have : (i : ℝ) + 1 ≤ n := by linarith
    exact_mod_cast this
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = x - i := ⟨_, rfl⟩
  have hxw : (i : ℝ) + w = x := by rw [hw]; ring
  by_cases hc : (n : ℝ) * w ≤ (n : ℝ) - i
  · have := inner_half hn H hi1 hin (by rw [hw]; linarith) hc
    rwa [hxw] at this
  · push Not at hc
    have hi2 : i + 2 ≤ n := by
      by_contra hcon
      have hieq : i + 1 = n := by omega
      have hieq' : (i : ℝ) + 1 = n := by exact_mod_cast hieq
      have hw0 : w ≤ 0 := by rw [hw]; linarith
      nlinarith
    have hcast : ((n - i - 1 : ℕ) : ℝ) = (n : ℝ) - i - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp
    have hr := inner_half hn H.reflect (i := n - i - 1) (w := 1 - w) (by omega) (by omega)
      (by rw [hw]; linarith) (by rw [hcast]; linarith)
    have e : (n : ℝ) - (((n - i - 1 : ℕ) : ℝ) + (1 - w)) = x := by
      rw [hcast, hw]
      ring
    have hr' : |g ((n : ℝ) - (((n - i - 1 : ℕ) : ℝ) + (1 - w)))| ≤ 1 := hr
    rwa [e] at hr'

end Sendov
