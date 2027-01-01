import SendovSecond.KernelRun2

/-! # Lemma F and Proposition 2: `B_n < 1` for every `n ≥ 5`.

Lemma F is proved in the weaker form `Σ_{j ≠ m} w_j ≤ 1 + 2 H_n/n` (the sum `Σ 1/((j+1)(n-j))` is
bounded by `(2/n)(H_n - 1)` instead of the partial fractions of the paper).  With Lemma E(c) and
`s_j ≥ H_n - 1 - 1/m` this gives `B_n ≤ 1/n + (1 + 2/e)(1 + 2 H_n/n)/(H_n - 1 - 1/m) < 1` for
`n ≥ 22`.  The orders `5 ≤ n ≤ 21` are in `KernelRun1.lean` and `KernelRun2.lean`.
Note: Lemma F and Proposition 2. -/

open Finset MeasureTheory Set
open scoped Interval
namespace Sendov

/-! ## Sums over `1,…,n` -/

theorem sum_Icc_one (n : ℕ) (F : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 n, F j = ∑ i ∈ Finset.range n, F (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem harmonic_eq_Icc (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, 1 / (i : ℝ) = harmonicSum n := by
  rw [sum_Icc_one]
  unfold harmonicSum
  exact sum_congr rfl fun i _ => by push_cast; rfl

/-- The pairs `(j, n-j)` for an odd number `n = 2q+1`. -/
theorem sum_pairs_odd (q : ℕ) (F : ℕ → ℝ) :
    ∑ i ∈ range (2 * q + 1), F (i + 1) =
      ∑ i ∈ range q, (F (i + 1) + F (2 * q + 1 - (i + 1))) + F (2 * q + 1) := by
  have h1 : ∑ i ∈ range (2 * q), F (i + 1) =
      ∑ i ∈ range q, F (i + 1) + ∑ i ∈ range q, F (q + i + 1) := by
    rw [two_mul]
    exact Finset.sum_range_add (fun i => F (i + 1)) q q
  have h2 : ∑ i ∈ range q, F (q + i + 1) = ∑ i ∈ range q, F (2 * q + 1 - (i + 1)) := by
    rw [← Finset.sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    congr 1
    omega
  rw [Finset.sum_range_succ, h1, h2, Finset.sum_add_distrib]

/-- The pairs `(j, n-j)` for an even number `n = 2p+2`; the index `p+1 = n/2` remains. -/
theorem sum_pairs_even (p : ℕ) (F : ℕ → ℝ) :
    ∑ i ∈ range (2 * p + 2), F (i + 1) =
      ∑ i ∈ range p, (F (i + 1) + F (2 * p + 2 - (i + 1))) + F (2 * p + 2) + F (p + 1) := by
  have h1 : ∑ i ∈ range (2 * p + 1), F (i + 1) =
      ∑ i ∈ range (p + 1), F (i + 1) + ∑ i ∈ range p, F (p + 1 + i + 1) := by
    have e : 2 * p + 1 = p + 1 + p := by omega
    rw [e]
    exact Finset.sum_range_add (fun i => F (i + 1)) (p + 1) p
  have h2 : ∑ i ∈ range p, F (p + 1 + i + 1) = ∑ i ∈ range p, F (2 * p + 2 - (i + 1)) := by
    rw [← Finset.sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    congr 1
    omega
  rw [Finset.sum_range_succ, h1, h2, Finset.sum_range_succ, Finset.sum_add_distrib]
  ring

theorem sum_tele (J : ℕ) :
    ∑ i ∈ range J, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((J : ℝ) + 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_shift_le {n J : ℕ} (hJ : J + 1 ≤ n) :
    ∑ i ∈ range J, 1 / ((i : ℝ) + 2) ≤ harmonicSum n - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 : harmonicSum (k + 1) = ∑ i ∈ range k, 1 / ((i : ℝ) + 2) + 1 := by
    unfold harmonicSum
    rw [Finset.sum_range_succ']
    congr 1
    · exact sum_congr rfl fun i _ => by push_cast; ring_nf
    · simp
  rw [h1, add_sub_cancel_right]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => by positivity

/-- Summation by parts for a nonnegative sequence and the increasing weights `1/(n-j)`. -/
theorem sum_abel (n : ℕ) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) : ∀ J : ℕ, J + 1 ≤ n →
    ∑ i ∈ range J, (a (i + 2) - a (i + 1)) / ((n : ℝ) - ((i : ℝ) + 1)) ≤
      a (J + 1) / ((n : ℝ) - J) := by
  intro J
  induction J with
  | zero =>
    intro _
    simp only [range_zero, sum_empty, Nat.cast_zero, sub_zero]
    exact div_nonneg (ha 1) (Nat.cast_nonneg n)
  | succ J ih =>
    intro hJ
    have hJr : ((J : ℝ) + 1) + 1 ≤ n := by exact_mod_cast hJ
    have hd1 : (0 : ℝ) < (n : ℝ) - ((J : ℝ) + 1) := by linarith
    have h1 := ih (by omega)
    have h2 : a (J + 1) / ((n : ℝ) - J) ≤ a (J + 1) / ((n : ℝ) - ((J : ℝ) + 1)) :=
      div_le_div_of_nonneg_left (ha _) hd1 (by linarith)
    rw [Finset.sum_range_succ, sub_div]
    push_cast
    linarith

/-! ## The numbers `α_j` and the weights -/

/-- The recursion (3.3) as an inequality, for `1 ≤ j < n/2`. -/
theorem alpha_rec_real {n j : ℕ} (h2 : 2 * j + 1 ≤ n) :
    ((n : ℝ) - j) * ((alphaN n j : ℚ) : ℝ) ≤
      (n : ℝ) / ((j : ℝ) + 1) + j * ((alphaN n (j + 1) : ℚ) : ℝ) := by
  by_cases hj : j < n / 2
  · have hlt : (j : ℚ) < n := by exact_mod_cast (show j < n by omega)
    have hpos : (0 : ℚ) < (n : ℚ) - j := by linarith
    have h : alphaN n j ≤
        ((n : ℚ) / ((j : ℚ) + 1) + (j : ℚ) * alphaN n (j + 1)) / ((n : ℚ) - (j : ℚ)) := by
      rw [alphaN_rec hj]
      exact min_le_right _ _
    rw [le_div_iff₀ hpos] at h
    have h' : ((n : ℚ) - j) * alphaN n j ≤
        (n : ℚ) / ((j : ℚ) + 1) + (j : ℚ) * alphaN n (j + 1) := by
      linarith
    have h'' : ((((n : ℚ) - j) * alphaN n j : ℚ) : ℝ) ≤
        (((n : ℚ) / ((j : ℚ) + 1) + (j : ℚ) * alphaN n (j + 1) : ℚ) : ℝ) := Rat.cast_le.mpr h'
    push_cast at h''
    exact h''
  · have hn : n = 2 * j + 1 := by omega
    have e1 : alphaN n j = 1 := alphaN_mid (by omega) (by omega)
    have e2 : alphaN n (j + 1) = 1 := alphaN_mid (by omega) (by omega)
    have hnr : (n : ℝ) = 2 * j + 1 := by exact_mod_cast hn
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rw [e1, e2, hnr, Rat.cast_one, mul_one, mul_one]
    have h3 : (1 : ℝ) ≤ (2 * (j : ℝ) + 1) / ((j : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith

/-- One pair of weights, estimated with the recursion. -/
theorem pair_term_le {n j : ℕ} (h1 : 1 ≤ j) (h2 : 2 * j + 1 ≤ n) :
    ((alphaN n j : ℚ) : ℝ) * (1 / (j : ℝ) - 1 / ((n : ℝ) - j)) ≤
      1 / ((j : ℝ) * ((j : ℝ) + 1)) + 2 / (n : ℝ) * (1 / ((j : ℝ) + 1)) +
        (((alphaN n (j + 1) : ℚ) : ℝ) - ((alphaN n j : ℚ) : ℝ)) / ((n : ℝ) - j) := by
  have hrec := alpha_rec_real h2
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((alphaN n j : ℚ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ((alphaN n (j + 1) : ℚ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (j : ℝ) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (n : ℝ) := ⟨_, rfl⟩
  rw [← hA, ← hB, ← hx, ← hN] at hrec ⊢
  have hx1 : 1 ≤ x := by rw [hx]; exact_mod_cast h1
  have hNx : 2 * x + 1 ≤ N := by rw [hx, hN]; exact_mod_cast h2
  have hx0 : 0 < x := by linarith
  have hd : 0 < N - x := by linarith
  have hN0 : 0 < N := by linarith
  have hx2 : 0 < x + 1 := by linarith
  -- `A/x - B/d ≤ N/(x (x+1) d)`
  have k1 : A / x - B / (N - x) ≤ N / (x * (x + 1) * (N - x)) := by
    have e : N / (x * (x + 1) * (N - x)) - (A / x - B / (N - x)) =
        (N / (x + 1) + x * B - (N - x) * A) / (x * (N - x)) := by
      field_simp
      ring
    have : 0 ≤ (N / (x + 1) + x * B - (N - x) * A) / (x * (N - x)) :=
      div_nonneg (by linarith) (mul_pos hx0 hd).le
    linarith
  have k2 : N / (x * (x + 1) * (N - x)) = 1 / (x * (x + 1)) + 1 / ((x + 1) * (N - x)) := by
    field_simp
    ring
  have k3 : 1 / ((x + 1) * (N - x)) ≤ 2 / N * (1 / (x + 1)) := by
    have e : 2 / N * (1 / (x + 1)) = 2 / ((x + 1) * N) := by
      field_simp
    rw [e, div_le_div_iff₀ (mul_pos hx2 hd) (mul_pos hx2 hN0)]
    nlinarith
  have k4 : A * (1 / x - 1 / (N - x)) - (B - A) / (N - x) = A / x - B / (N - x) := by
    field_simp
    ring
  linarith

/-- The sum of the pairs. -/
theorem pair_sum_le {n J : ℕ} (hJ : 2 * J + 1 ≤ n) :
    ∑ i ∈ range J, ((alphaN n (i + 1) : ℚ) : ℝ) *
        (1 / (((i + 1 : ℕ) : ℝ)) - 1 / ((n : ℝ) - ((i + 1 : ℕ) : ℝ))) ≤
      1 + 2 / (n : ℝ) * (harmonicSum n - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hterm : ∀ i ∈ range J, ((alphaN n (i + 1) : ℚ) : ℝ) *
      (1 / (((i + 1 : ℕ) : ℝ)) - 1 / ((n : ℝ) - ((i + 1 : ℕ) : ℝ))) ≤
      1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) + 2 / (n : ℝ) * (1 / ((i : ℝ) + 2)) +
        (((alphaN n (i + 2) : ℚ) : ℝ) - ((alphaN n (i + 1) : ℚ) : ℝ)) /
          ((n : ℝ) - ((i : ℝ) + 1)) := by
    intro i hi
    have := mem_range.mp hi
    have h := pair_term_le (n := n) (j := i + 1) (by omega) (by omega)
    push_cast at h ⊢
    have e : (i : ℝ) + 1 + 1 = (i : ℝ) + 2 := by ring
    rw [e] at h
    exact h
  refine (sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_tele]
  have h1 := sum_shift_le (n := n) (J := J) (by omega)
  have h2 := sum_abel n (fun j => ((alphaN n j : ℚ) : ℝ)) (fun j => alphaN_cast_nonneg n j) J
    (by omega)
  have hJr : 2 * (J : ℝ) + 1 ≤ n := by exact_mod_cast hJ
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have h3 : ((alphaN n (J + 1) : ℚ) : ℝ) / ((n : ℝ) - J) ≤ 1 / ((J : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have := alphaN_cast_le_one n (J + 1)
    have := alphaN_cast_nonneg n (J + 1)
    nlinarith
  have h4 : 2 / (n : ℝ) * ∑ i ∈ range J, 1 / ((i : ℝ) + 2) ≤ 2 / (n : ℝ) * (harmonicSum n - 1) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

/-- `w_j` as a real number. -/
theorem wI_real (n j : ℕ) : ((wI n j : ℚ) : ℝ) =
    ((alphaN n j : ℚ) : ℝ) * |1 / (j : ℝ) - 1 / ((midIdx n : ℕ) : ℝ)| := by
  simp [wI, cI]

/-- Two weights with the indices `j < m ≤ n - j`. -/
theorem wI_pair {n j : ℕ} (h1 : 1 ≤ j) (h2 : 2 * j + 1 ≤ n) :
    ((wI n j : ℚ) : ℝ) + ((wI n (n - j) : ℚ) : ℝ) =
      ((alphaN n j : ℚ) : ℝ) * (1 / (((j : ℕ) : ℝ)) - 1 / ((n : ℝ) - ((j : ℕ) : ℝ))) := by
  have hm : midIdx n = n / 2 + 1 := rfl
  have hjm : j < midIdx n := by omega
  have hmj : midIdx n ≤ n - j := by omega
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hm0 : (0 : ℝ) < ((midIdx n : ℕ) : ℝ) := by exact_mod_cast (show 0 < midIdx n by omega)
  have hjm' : (j : ℝ) ≤ ((midIdx n : ℕ) : ℝ) := by exact_mod_cast hjm.le
  have hmj' : ((midIdx n : ℕ) : ℝ) ≤ ((n - j : ℕ) : ℝ) := by exact_mod_cast hmj
  have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := by
    rw [Nat.cast_sub (by omega)]
  have a1 : |1 / (j : ℝ) - 1 / ((midIdx n : ℕ) : ℝ)| = 1 / (j : ℝ) - 1 / ((midIdx n : ℕ) : ℝ) :=
    abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hj0 hjm'))
  have a2 : |1 / ((n - j : ℕ) : ℝ) - 1 / ((midIdx n : ℕ) : ℝ)| =
      1 / ((midIdx n : ℕ) : ℝ) - 1 / ((n - j : ℕ) : ℝ) := by
    rw [abs_of_nonpos (sub_nonpos.mpr (one_div_le_one_div_of_le hm0 hmj'))]
    ring
  rw [wI_real, wI_real, alphaN_symm (show j ≤ n by omega), a1, a2, hcast]
  ring

/-- A weight is at most `|1/j - 1/m|`. -/
theorem wI_le (n j : ℕ) : ((wI n j : ℚ) : ℝ) ≤ |1 / (j : ℝ) - 1 / ((midIdx n : ℕ) : ℝ)| := by
  rw [wI_real]
  exact mul_le_of_le_one_left (abs_nonneg _) (alphaN_cast_le_one n j)

/-- Lemma F in the form `Σ_{j ≠ m} w_j ≤ 1 + 2 H_n/n`. -/
theorem weight_sum_le {n : ℕ} (hn : 3 ≤ n) :
    ∑ j ∈ (Finset.Icc 1 n).erase (midIdx n), ((wI n j : ℚ) : ℝ) ≤ 1 + 2 * harmonicSum n / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hH1 : 1 ≤ harmonicSum n := by
    have := harmonic_mono (show 1 ≤ n by omega)
    simpa [harmonicSum] using this
  have hzero : ((wI n (midIdx n) : ℚ) : ℝ) = 0 := by
    rw [wI_real, sub_self, abs_zero, mul_zero]
  rw [Finset.sum_erase (Finset.Icc 1 n) (f := fun j => ((wI n j : ℚ) : ℝ)) hzero, sum_Icc_one]
  have hgoal : ∀ P E : ℝ, P ≤ 1 + 2 / (n : ℝ) * (harmonicSum n - 1) → E ≤ 1 / (n : ℝ) →
      P + E ≤ 1 + 2 * harmonicSum n / n := by
    intro P E hP hE
    have e : 1 + 2 / (n : ℝ) * (harmonicSum n - 1) + 1 / (n : ℝ) =
        1 + 2 * harmonicSum n / n - 1 / (n : ℝ) := by
      field_simp
      ring
    have : 0 < 1 / (n : ℝ) := by positivity
    linarith
  rcases Nat.even_or_odd' n with ⟨q, hq | hq⟩
  · -- `n = 2q`, `q = p + 1`
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have hn' : n = 2 * p + 2 := by omega
    subst hn'
    have hm : midIdx (2 * p + 2) = p + 2 := by unfold midIdx; omega
    rw [sum_pairs_even p (fun j => ((wI (2 * p + 2) j : ℚ) : ℝ)), add_assoc]
    refine hgoal _ _ ?_ ?_
    · have h := pair_sum_le (n := 2 * p + 2) (J := p) (by omega)
      refine le_trans (le_of_eq ?_) h
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      exact wI_pair (by omega) (by omega)
    · have h1 := wI_le (2 * p + 2) (2 * p + 2)
      have h2 := wI_le (2 * p + 2) (p + 1)
      rw [hm] at h1 h2
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      have a1 : |1 / (((2 * p + 2 : ℕ) : ℝ)) - 1 / (((p + 2 : ℕ) : ℝ))| =
          1 / ((p : ℝ) + 2) - 1 / (2 * (p : ℝ) + 2) := by
        push_cast
        rw [abs_of_nonpos (sub_nonpos.mpr (one_div_le_one_div_of_le (by positivity) (by linarith)))]
        ring
      have a2 : |1 / (((p + 1 : ℕ) : ℝ)) - 1 / (((p + 2 : ℕ) : ℝ))| =
          1 / ((p : ℝ) + 1) - 1 / ((p : ℝ) + 2) := by
        push_cast
        rw [abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith)))]
      rw [a1] at h1
      rw [a2] at h2
      have e : 1 / ((p : ℝ) + 2) - 1 / (2 * (p : ℝ) + 2) + (1 / ((p : ℝ) + 1) - 1 / ((p : ℝ) + 2)) =
          1 / (((2 * p + 2 : ℕ) : ℝ)) := by
        push_cast
        field_simp
        ring
      linarith
  · -- `n = 2q + 1`
    subst hq
    have hm : midIdx (2 * q + 1) = q + 1 := by unfold midIdx; omega
    rw [sum_pairs_odd q (fun j => ((wI (2 * q + 1) j : ℚ) : ℝ))]
    refine hgoal _ _ ?_ ?_
    · have h := pair_sum_le (n := 2 * q + 1) (J := q) (by omega)
      refine le_trans (le_of_eq ?_) h
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      exact wI_pair (by omega) (by omega)
    · have h1 := wI_le (2 * q + 1) (2 * q + 1)
      rw [hm] at h1
      have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      have a1 : |1 / (((2 * q + 1 : ℕ) : ℝ)) - 1 / (((q + 1 : ℕ) : ℝ))| =
          1 / ((q : ℝ) + 1) - 1 / (2 * (q : ℝ) + 1) := by
        push_cast
        rw [abs_of_nonpos (sub_nonpos.mpr (one_div_le_one_div_of_le (by positivity) (by linarith)))]
        ring
      rw [a1] at h1
      have e : 1 / ((q : ℝ) + 1) - 1 / (2 * (q : ℝ) + 1) ≤ 1 / (((2 * q + 1 : ℕ) : ℝ)) := by
        push_cast
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
        have : (1 / (2 * (q : ℝ) + 1) + 1 / (2 * (q : ℝ) + 1)) * ((q : ℝ) + 1) =
            (2 * (q : ℝ) + 2) / (2 * (q : ℝ) + 1) := by
          field_simp
          ring
        rw [this, le_div_iff₀ (by positivity)]
        linarith
      linarith

/-! ## The analytic bound -/

/-- `s_j = Σ_{i ≠ j, m} 1/i = H_n - 1/m - 1/j`. -/
theorem sum_inv_idx {n j : ℕ} (hj : j ∈ (Finset.Icc 1 n).erase (midIdx n))
    (hm : midIdx n ∈ Finset.Icc 1 n) :
    ∑ i ∈ ((Finset.Icc 1 n).erase (midIdx n)).erase j, 1 / (i : ℝ) =
      harmonicSum n - 1 / ((midIdx n : ℕ) : ℝ) - 1 / (j : ℝ) := by
  rw [Finset.sum_erase_eq_sub hj, Finset.sum_erase_eq_sub hm, harmonic_eq_Icc]

/-- Lemma E(c) for the kernels of `B_n`, with `s_j ≥ H_n - 1 - 1/m`. -/
theorem kernel_le_of_harmonic {n j : ℕ} (hn : 2 ≤ n)
    (hj : j ∈ (Finset.Icc 1 n).erase (midIdx n))
    (hs : 0 < harmonicSum n - 1 - 1 / ((midIdx n : ℕ) : ℝ)) :
    ∫ u in (0 : ℝ)..1, |fker n j (midIdx n) u| ≤
      (1 + 2 / Real.exp 1) / (harmonicSum n - 1 - 1 / ((midIdx n : ℕ) : ℝ)) := by
  have hm : midIdx n ∈ Finset.Icc 1 n := by
    rw [Finset.mem_Icc]
    unfold midIdx
    omega
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℕ, S = ((Finset.Icc 1 n).erase (midIdx n)).erase j := ⟨_, rfl⟩
  have hS : ∀ i ∈ S, 1 ≤ i := by
    intro i hi
    rw [hSdef] at hi
    exact (Finset.mem_Icc.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))).1
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)).1
  have hsum := sum_inv_idx hj hm
  rw [← hSdef] at hsum
  have hj' : 1 / (j : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hj1
  have hs' : 0 < ∑ i ∈ S, 1 / (i : ℝ) := by rw [hsum]; linarith
  have h1 := kernel_integral_le hS hs'
  have h2 : 0 ≤ kV S 1 := kV_nonneg hS zero_le_one le_rfl
  have hc : 0 < 1 + 2 / Real.exp 1 := by positivity
  have h3 : (1 + 2 / Real.exp 1) / (∑ i ∈ S, 1 / (i : ℝ)) ≤
      (1 + 2 / Real.exp 1) / (harmonicSum n - 1 - 1 / ((midIdx n : ℕ) : ℝ)) :=
    div_le_div_of_nonneg_left hc.le hs (by rw [hsum]; linarith)
  simp only [fker_eq_kF]
  rw [← hSdef]
  linarith

/-- `B_n ≤ 1/n + (1 + 2/e)(1 + 2 H_n/n)/(H_n - 1 - 1/m)`. -/
theorem BnBound_le_analytic {n : ℕ} (hn : 3 ≤ n)
    (hs : 0 < harmonicSum n - 1 - 1 / ((midIdx n : ℕ) : ℝ)) :
    BnBound n ≤ 1 / (n : ℝ) +
      (1 + 2 / Real.exp 1) / (harmonicSum n - 1 - 1 / ((midIdx n : ℕ) : ℝ)) *
        (1 + 2 * harmonicSum n / n) := by
  rw [BnBound_eq]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : ((alphaN n 1 : ℚ) : ℝ) / n ≤ 1 / (n : ℝ) :=
    div_le_div_of_nonneg_right (alphaN_cast_le_one n 1) hn0.le
  have h2 : ∑ j ∈ (Finset.Icc 1 n).erase (midIdx n),
      ((wI n j : ℚ) : ℝ) * ∫ u in (0 : ℝ)..1, |fker n j (midIdx n) u| ≤
      ∑ j ∈ (Finset.Icc 1 n).erase (midIdx n), ((wI n j : ℚ) : ℝ) *
        ((1 + 2 / Real.exp 1) / (harmonicSum n - 1 - 1 / ((midIdx n : ℕ) : ℝ))) :=
    Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (kernel_le_of_harmonic (by omega) hj hs) (by exact_mod_cast wIq_nonneg n j)
  rw [← Finset.sum_mul] at h2
  have h3 := weight_sum_le hn
  have hc : 0 ≤ (1 + 2 / Real.exp 1) / (harmonicSum n - 1 - 1 / ((midIdx n : ℕ) : ℝ)) :=
    div_nonneg (by positivity) hs.le
  have h4 := mul_le_mul_of_nonneg_right h3 hc
  linarith

theorem harmonic_div_succ {k : ℕ} (hk : 1 ≤ k) :
    harmonicSum (k + 1) / ((k + 1 : ℕ) : ℝ) ≤ harmonicSum k / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hH : 1 ≤ harmonicSum k := by
    have := harmonic_mono hk
    simpa [harmonicSum] using this
  rw [harmonic_succ, div_le_div_iff₀ (by positivity) hk0]
  push_cast
  have h1 : 1 / ((k : ℝ) + 1) * k ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  nlinarith

theorem harmonic_div_le {n : ℕ} (hn : 22 ≤ n) : harmonicSum n / n ≤ harmonicSum 22 / 22 := by
  induction n, hn using Nat.le_induction with
  | base => exact le_of_eq (by norm_num)
  | succ k hk ih => exact (harmonic_div_succ (by omega)).trans ih

/-- `B_n < 1` for `n ≥ 22`. -/
theorem BnBound_large {n : ℕ} (hn : 22 ≤ n) : BnBound n < 1 := by
  have hn0 : (22 : ℝ) ≤ n := by exact_mod_cast hn
  have h22lo : (3.69 : ℝ) ≤ harmonicSum 22 := by
    norm_num [harmonicSum, Finset.sum_range_succ]
  have h22hi : harmonicSum 22 ≤ (3.691 : ℝ) := by
    norm_num [harmonicSum, Finset.sum_range_succ]
  have hH := harmonic_mono hn
  have hHn := harmonic_div_le hn
  have hm : (12 : ℝ) ≤ ((midIdx n : ℕ) : ℝ) := by
    exact_mod_cast (show 12 ≤ midIdx n by unfold midIdx; omega)
  have hm' : 1 / ((midIdx n : ℕ) : ℝ) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) hm
  have hs : (2.606 : ℝ) ≤ harmonicSum n - 1 - 1 / ((midIdx n : ℕ) : ℝ) := by
    norm_num at hm' ⊢
    linarith
  have hb := BnBound_le_analytic (show 3 ≤ n by omega) (by linarith)
  have he := one_add_two_div_e
  have hH0 : 0 ≤ harmonicSum n := by linarith
  have hX0 : 0 ≤ 1 + 2 * harmonicSum n / n := by positivity
  have hX : 1 + 2 * harmonicSum n / n ≤ 1.3356 := by
    have e : 2 * harmonicSum n / n = 2 * (harmonicSum n / n) := by ring
    rw [e]
    norm_num at h22hi ⊢
    linarith
  have hC : (1 + 2 / Real.exp 1) / (harmonicSum n - 1 - 1 / ((midIdx n : ℕ) : ℝ)) ≤
      1.7357589 / 2.606 :=
    div_le_div₀ (by norm_num) he.le (by norm_num) hs
  have h1n : 1 / (n : ℝ) ≤ 1 / 22 := one_div_le_one_div_of_le (by norm_num) hn0
  have hprod : (1 + 2 / Real.exp 1) / (harmonicSum n - 1 - 1 / ((midIdx n : ℕ) : ℝ)) *
      (1 + 2 * harmonicSum n / n) ≤ 1.7357589 / 2.606 * 1.3356 :=
    mul_le_mul hC hX hX0 (by norm_num)
  have hnum : (1.7357589 / 2.606 * 1.3356 : ℝ) + 1 / 22 < 1 := by norm_num
  linarith

/-! ## Proposition 2 -/

/-- Proposition 2: `B_n < 1` for every `n ≥ 5`. -/
theorem BnBound_lt_one (n : ℕ) (hn : 5 ≤ n) : BnBound n < 1 := by
  rcases Nat.lt_or_ge n 11 with h | h
  · exact BnBound_small hn (by omega)
  · rcases Nat.lt_or_ge n 22 with h' | h'
    · exact BnBound_middle h (by omega)
    · exact BnBound_large h'

end Sendov
