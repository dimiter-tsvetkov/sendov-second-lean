import SendovSecond.Large5

/-! # The orders `n ≥ 300`, part 6: the sums `R_j` after the exchange of summation.
Paper: Section 4, "The sum of e_m". -/

open Finset Set Polynomial
open scoped ENNReal
namespace Whitney.Second
open Kryakin

variable {n : ℕ}

theorem harm_nonneg (k : ℕ) : 0 ≤ harmonicSum k := Finset.sum_nonneg fun i _ => by positivity

/-- `Σ_{l=a-k}^{a-1} 1/l = H_{a-1} - H_{a-1-k}`. -/
theorem sum_inv_sub (a : ℕ) : ∀ k : ℕ, k < a →
    ∑ i ∈ Finset.range k, 1/((a:ℝ) - ((i:ℝ)+1)) = harmonicSum (a-1) - harmonicSum (a-1-k) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [Finset.sum_range_succ, ih (by omega)]
    have e : a - 1 - k = (a - 1 - (k+1)) + 1 := by omega
    rw [e, harmonic_succ]
    have hc : ((a - 1 - (k+1) : ℕ):ℝ) + 1 = (a:ℝ) - ((k:ℝ)+1) := by
      have : a - 1 - (k+1) + 1 + (k + 1) = a := by omega
      have h2 : ((a - 1 - (k+1) + 1 + (k + 1) : ℕ):ℝ) = a := by exact_mod_cast this
      push_cast at h2
      linarith
    rw [hc]
    ring

/-- `Σ_{i<s} H_i = s H_s - s`. -/
theorem sum_harm (s : ℕ) : ∑ i ∈ Finset.range s, harmonicSum i = s * harmonicSum s - s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih, harmonic_succ]
    push_cast
    have : (s:ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- The kernel after division by `n-m`: `T_m/(n-m) = (1/n) Σ_j W_j Kq(m,j)`. -/
noncomputable def Kq (n m j : ℕ) : ℝ :=
  if j = m then harmonicSum (n-m) - harmonicSum m
  else ((n:ℝ) - j) / (((n:ℝ) - m) * |(j:ℝ) - m|)

theorem Kq_lt {m j : ℕ} (h : m < j) (hm : m < n) :
    Kq n m j = 1/((j:ℝ) - m) - 1/((n:ℝ) - m) := by
  have h1 : (0:ℝ) < (j:ℝ) - m := sub_pos.mpr (by exact_mod_cast h)
  have h2 : (0:ℝ) < (n:ℝ) - m := sub_pos.mpr (by exact_mod_cast hm)
  unfold Kq
  simp only [(show j ≠ m by omega), ↓reduceIte]
  rw [abs_of_pos h1]
  field_simp
  ring

theorem Kq_gt {m j : ℕ} (h : j < m) (hm : m < n) :
    Kq n m j = 1/((m:ℝ) - j) + 1/((n:ℝ) - m) := by
  have h1 : (0:ℝ) < (m:ℝ) - j := sub_pos.mpr (by exact_mod_cast h)
  have h2 : (0:ℝ) < (n:ℝ) - m := sub_pos.mpr (by exact_mod_cast hm)
  unfold Kq
  simp only [(show j ≠ m by omega), ↓reduceIte]
  rw [abs_sub_comm, abs_of_pos h1]
  field_simp
  ring

theorem Kq_nonneg {m j : ℕ} (hm : 2*m ≤ n) (hj : j ≤ n) : 0 ≤ Kq n m j := by
  unfold Kq
  split_ifs
  · exact sub_nonneg.mpr (harmonic_mono (by omega))
  · have h1 : (0:ℝ) ≤ (n:ℝ) - j := sub_nonneg.mpr (by exact_mod_cast hj)
    have h2 : (0:ℝ) ≤ (n:ℝ) - m := sub_nonneg.mpr (by exact_mod_cast (show m ≤ n by omega))
    positivity

/-- `R_j = Σ_{m ≤ k} Kq(m,j)`. -/
noncomputable def Rj (n k j : ℕ) : ℝ := ∑ i ∈ Finset.range k, Kq n (i+1) j

theorem Rj_zero {k : ℕ} (hk : 2*k + 1 ≤ n) : Rj n k 0 ≤ harmonicSum (n-1) := by
  have h : Rj n k 0 = harmonicSum k + (harmonicSum (n-1) - harmonicSum (n-1-k)) := by
    unfold Rj
    rw [← sum_inv_sub n k (by omega)]
    have hk' : harmonicSum k = ∑ i ∈ Finset.range k, 1/((i:ℝ)+1) := rfl
    rw [hk', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [Kq_gt (by omega) (by omega)]
    push_cast
    ring
  have := harmonic_mono (n := n-1-k) (j := k) (by omega)
  linarith

theorem Rj_high {k j : ℕ} (hkj : k < j) (hj : j < n) :
    Rj n k j = harmonicSum (j-1) - harmonicSum (j-1-k) - harmonicSum (n-1) + harmonicSum (n-1-k) := by
  unfold Rj
  have e1 := sum_inv_sub j k hkj
  have e2 := sum_inv_sub n k (by omega)
  have : ∑ i ∈ Finset.range k, Kq n (i+1) j =
      ∑ i ∈ Finset.range k, 1/((j:ℝ) - ((i:ℝ)+1)) - ∑ i ∈ Finset.range k, 1/((n:ℝ) - ((i:ℝ)+1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [Kq_lt (by omega) (by omega)]
    push_cast
    rfl
  rw [this, e1, e2]
  ring

theorem Rj_mid {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : 2*k + 1 ≤ n) :
    Rj n k j ≤ 3 * harmonicSum (n-j) + harmonicSum (k-j) - harmonicSum (n-1) -
      harmonicSum (n-1-k) := by
  unfold Rj
  obtain ⟨p, hp⟩ : ∃ p, j = p + 1 := ⟨j - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, k = j + q := ⟨k - j, by omega⟩
  rw [hq, Finset.sum_range_add]
  conv_lhs => rw [hp, Finset.sum_range_succ]
  rw [← hp]
  have s1 : ∑ i ∈ Finset.range p, Kq n (i+1) j =
      harmonicSum p - (harmonicSum (n-1) - harmonicSum (n-1-p)) := by
    have e1 := sum_inv_sub j p (by omega)
    have e2 := sum_inv_sub n p (by omega)
    have : ∑ i ∈ Finset.range p, Kq n (i+1) j =
        ∑ i ∈ Finset.range p, 1/((j:ℝ) - ((i:ℝ)+1)) -
          ∑ i ∈ Finset.range p, 1/((n:ℝ) - ((i:ℝ)+1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [Kq_lt (by omega) (by omega)]
      push_cast
      rfl
    rw [this, e1, e2, show j - 1 = p by omega, show p - p = 0 by omega]
    simp [harmonicSum]
  have s2 : Kq n j j = harmonicSum (n-j) - harmonicSum j := by
    unfold Kq
    simp only [↓reduceIte]
  have s3 : ∑ i ∈ Finset.range q, Kq n (j+i+1) j =
      harmonicSum q + (harmonicSum (n-j-1) - harmonicSum (n-j-1-q)) := by
    have e := sum_inv_sub (n-j) q (by omega)
    have hq' : harmonicSum q = ∑ i ∈ Finset.range q, 1/((i:ℝ)+1) := rfl
    rw [← e, hq', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [Kq_gt (by omega) (by omega)]
    push_cast [Nat.cast_sub (show j ≤ n by omega)]
    congr 1
    · congr 1; ring
    · congr 1; ring
  rw [s1, s2, s3]
  have a1 : harmonicSum p ≤ harmonicSum j := harmonic_mono (by omega)
  have a2 : harmonicSum (n-j-1) ≤ harmonicSum (n-j) := harmonic_mono (by omega)
  have e1 : n - 1 - p = n - j := by omega
  have e2 : n - j - 1 - q = n - 1 - (j + q) := by omega
  have e3 : j + q - j = q := by omega
  rw [e1, e2, e3]
  linarith

/-- `Σ_{j=k+1}^{n-1} R_j = k (H_N - H_k)`. -/
theorem Rj_high_sum {k : ℕ} (hk : k < n) :
    ∑ j ∈ Finset.Ico (k+1) n, Rj n k j = k * (harmonicSum (n-1) - harmonicSum k) := by
  have h1 : ∑ j ∈ Finset.Ico (k+1) n, Rj n k j = ∑ i ∈ Finset.range (n-1-k),
      (harmonicSum (k+i) - harmonicSum i - harmonicSum (n-1) + harmonicSum (n-1-k)) := by
    rw [Finset.sum_Ico_eq_sum_range, show n - (k+1) = n - 1 - k by omega]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [Rj_high (by omega) (by omega), show k + 1 + i - 1 = k + i by omega,
      show k + i - k = i by omega]
  have h2 : ∑ i ∈ Finset.range (n-1-k), harmonicSum (k+i) =
      ((n-1 : ℕ):ℝ) * harmonicSum (n-1) - ((n-1 : ℕ):ℝ) - (k * harmonicSum k - k) := by
    have := Finset.sum_range_add (fun i => harmonicSum i) k (n-1-k)
    rw [show k + (n-1-k) = n - 1 by omega, sum_harm, sum_harm] at this
    linarith
  rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, h2, sum_harm,
    Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
  have hc : ((n-1-k : ℕ):ℝ) = ((n-1 : ℕ):ℝ) - k := by
    rw [Nat.cast_sub (by omega)]
  rw [hc]
  ring

end Whitney.Second
