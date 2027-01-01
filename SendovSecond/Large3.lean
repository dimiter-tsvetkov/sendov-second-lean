import SendovSecond.Large2

/-! # The orders `n ≥ 300`, part 3: `T_m ≤ 1 + (3/2) H_n` and `e_m ≤ ε`.
-/

open Finset Set Polynomial
open scoped ENNReal
namespace Whitney.Second
open Kryakin

variable {n : ℕ}

theorem Wj_nonneg (n j : ℕ) (hj : j < n) : 0 ≤ Wj n j := by
  have hjr : (j:ℝ) + 1 ≤ n := by exact_mod_cast (show j + 1 ≤ n by omega)
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  unfold Wj
  split_ifs with h0 hl h2
  · norm_num
  · positivity
  · norm_num
  · have : (n:ℝ) ≤ 2*j := by exact_mod_cast (show n ≤ 2*j by omega)
    have : 0 ≤ (2*(j:ℝ) - n)/((n:ℝ)+1) := div_nonneg (by linarith) (by linarith)
    linarith

/-- `(1-j/n) κ_j ρ_j ≤ 3/4` for `1 ≤ j < n`. -/
theorem weight_le (hn : 300 ≤ n) {j : ℕ} (hj1 : 1 ≤ j) (hj : j < n) :
    (1 - (j:ℝ)/n) * Wj n j ≤ 3/4 := by
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  have hjr : (j:ℝ) + 1 ≤ n := by exact_mod_cast (show j + 1 ≤ n by omega)
  have hj1' : (1:ℝ) ≤ j := by exact_mod_cast hj1
  have hx0 : 0 ≤ (j:ℝ)/n := by positivity
  have hx1 : (j:ℝ)/n ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  unfold Wj
  have h0 : j ≠ 0 := by omega
  simp only [h0, ↓reduceIte]
  split_ifs with hl h2
  · have a1 : 1/((j:ℝ)+1) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have a2 : (9:ℝ)/n ≤ 0.03 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have a3 : 0 ≤ 1/((j:ℝ)+1) + 9/n := by positivity
    nlinarith
  · have hl' : n < j*4 := (Nat.div_lt_iff_lt_mul (by norm_num)).mp (by omega)
    have : (n:ℝ) < j*4 := by exact_mod_cast hl'
    have : (1:ℝ)/4 < (j:ℝ)/n := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    linarith
  · have hgt : (n:ℝ) ≤ 2*j := by exact_mod_cast (show n ≤ 2*j by omega)
    have a1 : (2*(j:ℝ) - n)/((n:ℝ)+1) ≤ 2*((j:ℝ)/n) - 1 := by
      rw [div_le_iff₀ (by linarith)]
      have e : (2*((j:ℝ)/n) - 1) * ((n:ℝ)+1) = (2*(j:ℝ) - n) + (2*(j:ℝ) - n)/n := by
        field_simp
      rw [e]
      have : 0 ≤ (2*(j:ℝ) - n)/n := div_nonneg (by linarith) (by linarith)
      linarith
    have a2 : 0 ≤ 1 - (j:ℝ)/n := by linarith
    nlinarith [sq_nonneg ((j:ℝ)/n - 1/2)]

/-- `T_m ≤ 1 + (3/2) H_n` for `1 ≤ m ≤ N/2`. -/
theorem Tm_le (hn : 300 ≤ n) {m : ℕ} (hm : 1 ≤ m) (hm2 : 2*m + 1 ≤ n) :
    0 ≤ Tm n m ∧ Tm n m ≤ 1 + 3/2 * harmonicSum n := by
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmn : (2:ℝ)*m + 1 ≤ n := by exact_mod_cast hm2
  have hdH : 0 ≤ harmonicSum (n-m) - harmonicSum m := sub_nonneg.mpr (harmonic_mono (by omega))
  have hfrac : ∀ j : ℕ, j < n → 0 ≤ 1 - (j:ℝ)/n := by
    intro j hj
    have : (j:ℝ) ≤ n := by exact_mod_cast hj.le
    rw [sub_nonneg, div_le_one (by linarith)]
    exact this
  have hterm0 : ∀ j ∈ Finset.range n, 0 ≤ Tterm n m j := by
    intro j hj
    have hjn := Finset.mem_range.mp hj
    unfold Tterm
    split_ifs with h
    · exact mul_nonneg (mul_nonneg (hfrac m (by omega)) hdH) (Wj_nonneg n m (by omega))
    · exact div_nonneg (mul_nonneg (hfrac j hjn) (Wj_nonneg n j hjn)) (abs_nonneg _)
  have hterm : ∀ j ∈ Finset.range n, Tterm n m j ≤
      3/4 * (1 / |(j:ℝ) - m|) + (if j = m then 3/4 * (harmonicSum (n-m) - harmonicSum m) else 0)
        + (if j = 0 then 1/4 else 0) := by
    intro j hj
    have hjn := Finset.mem_range.mp hj
    unfold Tterm
    by_cases hjm : j = m
    · subst hjm
      have h0 : j ≠ 0 := by omega
      simp only [↓reduceIte, h0, sub_self, abs_zero, div_zero, mul_zero, zero_add, add_zero]
      have hw := weight_le hn hm (show j < n by omega)
      calc (1 - (j:ℝ)/n) * (harmonicSum (n-j) - harmonicSum j) * Wj n j
          = (1 - (j:ℝ)/n) * Wj n j * (harmonicSum (n-j) - harmonicSum j) := by ring
        _ ≤ 3/4 * (harmonicSum (n-j) - harmonicSum j) := mul_le_mul_of_nonneg_right hw hdH
    · simp only [hjm, ↓reduceIte, add_zero]
      have hpos : (0:ℝ) ≤ 1 / |(j:ℝ) - m| := by positivity
      rw [div_eq_mul_one_div]
      by_cases h0 : j = 0
      · subst h0
        simp only [↓reduceIte]
        have e : Wj n 0 = 1 := by simp [Wj]
        have a1 : (1:ℝ) / |((0:ℕ):ℝ) - m| ≤ 1 := by
          rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_pos (by linarith), div_le_one (by linarith)]
          exact h1
        rw [e]
        simp only [Nat.cast_zero, zero_div, sub_zero, mul_one, one_mul]
        simp only [Nat.cast_zero] at a1 hpos
        linarith
      · simp only [h0, ↓reduceIte, add_zero]
        exact mul_le_mul_of_nonneg_right (weight_le hn (by omega) hjn) hpos
  refine ⟨Finset.sum_nonneg hterm0, ?_⟩
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq_of_mem' _ _ _ (Finset.mem_range.mpr (show m < n by omega)),
    Finset.sum_ite_eq_of_mem' _ _ _ (Finset.mem_range.mpr (show 0 < n by omega))] at hsum
  have hrow := node_row_sum (n := n-1) (i := m) (by omega)
  rw [show n - 1 + 1 = n by omega] at hrow
  rw [hrow] at hsum
  have b1 : harmonicSum (n-1-m) ≤ harmonicSum n := harmonic_mono (by omega)
  have b2 : harmonicSum (n-m) ≤ harmonicSum n := harmonic_mono (by omega)
  have b3 : 0 ≤ harmonicSum m := Finset.sum_nonneg fun i _ => by positivity
  unfold Tm
  linarith

/-- `ε = (1+2/N)(1+(3/2)H_n)/n`, an upper bound of every `e_m`. -/
noncomputable def epsA (n : ℕ) : ℝ := (1 + 2/((n:ℝ)-1)) * (1 + 3/2 * harmonicSum n) / n

theorem em_le (hn : 300 ≤ n) {m : ℕ} (hm : 1 ≤ m) (hm2 : 2*m + 1 ≤ n) :
    0 ≤ em n m ∧ em n m ≤ epsA n := by
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmn : (2:ℝ)*m + 1 ≤ n := by exact_mod_cast hm2
  obtain ⟨hT0, hT⟩ := Tm_le hn hm hm2
  have hc0 : 0 ≤ ((n:ℝ) - m) / (n * ((n:ℝ) - 1 - m)) :=
    div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  have hc : ((n:ℝ) - m) / (n * ((n:ℝ) - 1 - m)) ≤ (1 + 2/((n:ℝ)-1)) / n := by
    rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
    have e : (1 + 2/((n:ℝ)-1)) * (n * ((n:ℝ) - 1 - m)) =
        n * ((n:ℝ) - 1 - m) + 2 * n * ((n:ℝ) - 1 - m)/((n:ℝ)-1) := by
      have : (n:ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [e]
    have : (n:ℝ) ≤ 2 * n * ((n:ℝ) - 1 - m)/((n:ℝ)-1) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    nlinarith
  unfold em epsA
  refine ⟨mul_nonneg hc0 hT0, ?_⟩
  have hH : 0 ≤ harmonicSum n := Finset.sum_nonneg fun i _ => by positivity
  calc ((n:ℝ) - m) / (n * ((n:ℝ) - 1 - m)) * Tm n m
      ≤ (1 + 2/((n:ℝ)-1)) / n * (1 + 3/2 * harmonicSum n) :=
        mul_le_mul hc hT hT0 (div_nonneg (by
          have : (0:ℝ) ≤ 2/((n:ℝ)-1) := div_nonneg (by norm_num) (by linarith)
          linarith) (by linarith))
    _ = _ := by ring

end Whitney.Second
