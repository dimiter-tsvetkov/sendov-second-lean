import SendovSecond.Large6

/-! # The orders `n ≥ 300`, part 7: the bound of `E` by harmonic numbers.
Paper: Section 4, estimate (E); here all `j > k` get the
weight `2`, and no decay near the right end is used. -/

open Finset Set Polynomial
open scoped ENNReal
namespace Whitney.Second
open Kryakin

variable {n : ℕ}

theorem Wj_le_two {j : ℕ} (hj : j < n) (hj0 : j ≠ 0) (hl : ¬ j ≤ n/4) :
    Wj n j ≤ 2 := by
  have hjr : (j:ℝ) + 1 ≤ n := by exact_mod_cast (show j + 1 ≤ n by omega)
  unfold Wj
  simp only [hj0, hl, ↓reduceIte]
  split_ifs
  · norm_num
  · have : (2*(j:ℝ) - n)/((n:ℝ)+1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith

theorem Rj_nonneg {k j : ℕ} (hk : 2*k + 1 ≤ n) (hj : j ≤ n) : 0 ≤ Rj n k j :=
  Finset.sum_nonneg fun i hi =>
    Kq_nonneg (by have := Finset.mem_range.mp hi; omega) hj

/-- `(1 + m/(N-m)) e_m ≤ (c/n) Σ_j W_j Kq(m,j)`, `c = (n+1)²/(n(n-1))`. -/
theorem em_weighted (hn : 300 ≤ n) {m : ℕ} (hm : 1 ≤ m) (hm2 : 2*m + 1 ≤ n) :
    (1 + (m:ℝ)/((n:ℝ)-1-m)) * em n m ≤
      ((n:ℝ)+1)^2/(n*((n:ℝ)-1)) / n * ∑ j ∈ Finset.range n, Wj n j * Kq n m j := by
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmn : (2:ℝ)*m + 1 ≤ n := by exact_mod_cast hm2
  have hn0 : (n:ℝ) ≠ 0 := by linarith
  have hnm : (n:ℝ) - m ≠ 0 := by linarith
  have hD : (0:ℝ) < (n:ℝ) - 1 - m := by linarith
  have hT : Tm n m = ((n:ℝ) - m)/n * ∑ j ∈ Finset.range n, Wj n j * Kq n m j := by
    unfold Tm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn := Finset.mem_range.mp hj
    unfold Tterm Kq
    by_cases hjm : j = m
    · subst hjm
      simp only [↓reduceIte]
      field_simp
    · simp only [hjm, ↓reduceIte]
      have : |(j:ℝ) - m| ≠ 0 := by
        rw [abs_ne_zero, sub_ne_zero]
        exact_mod_cast hjm
      field_simp
  have hS : 0 ≤ ∑ j ∈ Finset.range n, Wj n j * Kq n m j :=
    Finset.sum_nonneg fun j hj => by
      have hjn := Finset.mem_range.mp hj
      exact mul_nonneg (Wj_nonneg n j hjn) (Kq_nonneg (by omega) (by omega))
  have hcoef : (1 + (m:ℝ)/((n:ℝ)-1-m)) * (((n:ℝ) - m) / (n * ((n:ℝ) - 1 - m))) * (((n:ℝ) - m)/n) ≤
      ((n:ℝ)+1)^2/(n*((n:ℝ)-1)) / n := by
    have e : (1 + (m:ℝ)/((n:ℝ)-1-m)) * (((n:ℝ) - m) / (n * ((n:ℝ) - 1 - m))) * (((n:ℝ) - m)/n) =
        ((n:ℝ)-1) * (((n:ℝ) - m)/((n:ℝ)-1-m))^2 / n / n := by
      field_simp
      ring
    have hr : ((n:ℝ) - m)/((n:ℝ)-1-m) ≤ ((n:ℝ)+1)/((n:ℝ)-1) := by
      rw [div_le_div_iff₀ hD (by linarith)]
      nlinarith
    have hr0 : 0 ≤ ((n:ℝ) - m)/((n:ℝ)-1-m) := div_nonneg (by linarith) hD.le
    have hsq : (((n:ℝ) - m)/((n:ℝ)-1-m))^2 ≤ (((n:ℝ)+1)/((n:ℝ)-1))^2 :=
      pow_le_pow_left₀ hr0 hr 2
    rw [e]
    have e2 : ((n:ℝ)+1)^2/(n*((n:ℝ)-1)) / n = ((n:ℝ)-1) * (((n:ℝ)+1)/((n:ℝ)-1))^2 / n / n := by
      have : (n:ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [e2]
    have hn1 : (0:ℝ) ≤ (n:ℝ) - 1 := by linarith
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq hn1) (by linarith)) (by linarith)
  unfold em
  rw [hT]
  calc (1 + (m:ℝ)/((n:ℝ)-1-m)) * (((n:ℝ) - m) / (n * ((n:ℝ) - 1 - m)) *
        (((n:ℝ) - m)/n * ∑ j ∈ Finset.range n, Wj n j * Kq n m j))
      = (1 + (m:ℝ)/((n:ℝ)-1-m)) * (((n:ℝ) - m) / (n * ((n:ℝ) - 1 - m))) * (((n:ℝ) - m)/n) *
        ∑ j ∈ Finset.range n, Wj n j * Kq n m j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hS

/-- The sum over `j` after the exchange. -/
theorem WR_sum (hn : 300 ≤ n) :
    ∑ j ∈ Finset.range n, Wj n j * Rj n ((n-1)/2) j ≤
      harmonicSum (n-1) * (2 * harmonicSum (n/4+1) + 3.5) +
      (((n-1)/2 - n/4 : ℕ):ℝ) * (3 * harmonicSum (n - n/4 - 1) - harmonicSum (n-1) -
        harmonicSum (n-1-(n-1)/2) + harmonicSum ((n-1)/2 - n/4) - 1) +
      2 * (((n-1)/2 : ℕ):ℝ) * (harmonicSum (n-1) - harmonicSum ((n-1)/2)) := by
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨k, hk⟩ : ∃ k, k = (n-1)/2 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = n/4 := ⟨_, rfl⟩
  rw [← hk, ← hl]
  have hk2 : 2*k + 1 ≤ n := by omega
  have hlk : l ≤ k := by omega
  have hkn : k + 1 ≤ n := by omega
  have hHN := harm_nonneg (n-1)
  have split : ∑ j ∈ Finset.range n, Wj n j * Rj n k j =
      Wj n 0 * Rj n k 0 + ∑ j ∈ Finset.Ico 1 (l+1), Wj n j * Rj n k j +
        ∑ j ∈ Finset.Ico (l+1) (k+1), Wj n j * Rj n k j +
        ∑ j ∈ Finset.Ico (k+1) n, Wj n j * Rj n k j := by
    rw [← Finset.sum_range_add_sum_Ico _ hkn,
      ← Finset.sum_range_add_sum_Ico _ (show l + 1 ≤ k + 1 by omega),
      ← Finset.sum_range_add_sum_Ico _ (show 1 ≤ l + 1 by omega), Finset.sum_range_one]
  have p0 : Wj n 0 * Rj n k 0 ≤ harmonicSum (n-1) := by
    have : Wj n 0 = 1 := by simp [Wj]
    rw [this, one_mul]
    exact Rj_zero hk2
  have p1 : ∑ j ∈ Finset.Ico 1 (l+1), Wj n j * Rj n k j ≤
      2 * harmonicSum (n-1) * (harmonicSum (l+1) - 1 + 9/4) := by
    have hterm : ∀ j ∈ Finset.Ico 1 (l+1), Wj n j * Rj n k j ≤
        (1/((j:ℝ)+1) + 9/n) * (2 * harmonicSum (n-1)) := by
      intro j hj
      have hj' := Finset.mem_Ico.mp hj
      have hW : Wj n j = 1/((j:ℝ)+1) + 9/n := by
        unfold Wj
        simp only [(show j ≠ 0 by omega), (show j ≤ n/4 by omega), ↓reduceIte]
      have hR := Rj_mid (n := n) (k := k) (j := j) hj'.1 (by omega) hk2
      have a1 : harmonicSum (n-j) ≤ harmonicSum (n-1) := harmonic_mono (by omega)
      have a2 : harmonicSum (k-j) ≤ harmonicSum (n-1-k) := harmonic_mono (by omega)
      rw [hW]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have e1 : ∑ j ∈ Finset.Ico 1 (l+1), 1/((j:ℝ)+1) = harmonicSum (l+1) - 1 := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      have h := Finset.sum_range_succ' (fun i : ℕ => 1/((i:ℝ)+1)) l
      have hh : harmonicSum (l+1) = ∑ i ∈ Finset.range (l+1), 1/((i:ℝ)+1) := rfl
      rw [hh, h]
      simp only [Nat.cast_zero, zero_add, div_one, add_sub_cancel_right]
      exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_comm]
    have e2 : ((l + 1 - 1 : ℕ):ℝ) * (9/(n:ℝ)) ≤ 9/4 := by
      rw [Nat.add_sub_cancel, hl]
      have : (((n/4 : ℕ)):ℝ) ≤ (n:ℝ)/4 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast Nat.div_mul_le_self n 4
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      linarith
    rw [e1]
    have := mul_le_mul_of_nonneg_right
      (show harmonicSum (l+1) - 1 + ((l + 1 - 1 : ℕ):ℝ) * (9/(n:ℝ)) ≤ harmonicSum (l+1) - 1 + 9/4
        by linarith) (show 0 ≤ 2 * harmonicSum (n-1) by linarith)
    linarith
  have p2 : ∑ j ∈ Finset.Ico (l+1) (k+1), Wj n j * Rj n k j ≤
      ((k - l : ℕ):ℝ) * (3 * harmonicSum (n-l-1) - harmonicSum (n-1) - harmonicSum (n-1-k)
        + harmonicSum (k-l) - 1) := by
    have hterm : ∀ j ∈ Finset.Ico (l+1) (k+1), Wj n j * Rj n k j ≤
        (3 * harmonicSum (n-l-1) - harmonicSum (n-1) - harmonicSum (n-1-k)) + harmonicSum (k-j) := by
      intro j hj
      have hj' := Finset.mem_Ico.mp hj
      have hW : Wj n j = 1 := by
        unfold Wj
        simp only [(show j ≠ 0 by omega), (show ¬ j ≤ n/4 by omega), (show 2*j ≤ n by omega),
          ↓reduceIte]
      have hR := Rj_mid (n := n) (k := k) (j := j) (by omega) (by omega) hk2
      have a1 : harmonicSum (n-j) ≤ harmonicSum (n-l-1) := harmonic_mono (by omega)
      rw [hW, one_mul]
      linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      show k + 1 - (l + 1) = k - l by omega]
    have e : ∑ j ∈ Finset.Ico (l+1) (k+1), harmonicSum (k-j) =
        ((k-l : ℕ):ℝ) * harmonicSum (k-l) - ((k-l : ℕ):ℝ) := by
      rw [Finset.sum_Ico_eq_sum_range, show k + 1 - (l + 1) = k - l by omega, ← sum_harm,
        ← Finset.sum_range_reflect (fun i => harmonicSum i) (k-l)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      congr 1
      omega
    rw [e]
    ring_nf
    exact le_rfl
  have p3 : ∑ j ∈ Finset.Ico (k+1) n, Wj n j * Rj n k j ≤
      2 * (k:ℝ) * (harmonicSum (n-1) - harmonicSum k) := by
    have hterm : ∀ j ∈ Finset.Ico (k+1) n, Wj n j * Rj n k j ≤ 2 * Rj n k j := by
      intro j hj
      have hj' := Finset.mem_Ico.mp hj
      exact mul_le_mul_of_nonneg_right
        (Wj_le_two hj'.2 (by omega) (by omega)) (Rj_nonneg hk2 (by omega))
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, Rj_high_sum (by omega)]
    ring_nf
    exact le_rfl
  rw [split]
  have e3 : n - l - 1 = n - l - 1 := rfl
  nlinarith [p0, p1, p2, p3]

end Whitney.Second
