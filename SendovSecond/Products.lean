import SendovSecond.Differences

/-! # Products, binomial coefficients and harmonic numbers. -/

open Finset
namespace Sendov

/-- The harmonic number `1 + 1/2 + … + 1/n`. -/
noncomputable def harmonicSum (n : ℕ) : ℝ := ∑ i ∈ range n, 1 / ((i : ℝ) + 1)

theorem harmonic_succ (n : ℕ) : harmonicSum (n + 1) = harmonicSum n + 1 / ((n : ℝ) + 1) :=
  sum_range_succ _ _

theorem harmonic_mono {n j : ℕ} (h : j ≤ n) : harmonicSum j ≤ harmonicSum n :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => by positivity

/-- The coefficient `(-1)^i C(n,i)`. -/
def coeff (n i : ℕ) : ℝ := (-1 : ℝ) ^ i * n.choose i

theorem coeff_abs (n i : ℕ) : |coeff n i| = n.choose i := by
  rw [coeff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]

theorem choose_step {n i : ℕ} (hi : i ≤ n + 1) :
    ((n + 1).choose i : ℝ) * ((n : ℝ) + 1 - i) = (n.choose i : ℝ) * ((n : ℝ) + 1) := by
  have h := Nat.choose_mul_succ_eq n i
  have h' : ((n.choose i * (n + 1) : ℕ) : ℝ) = ((n + 1).choose i * (n + 1 - i) : ℕ) := by
    exact_mod_cast h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hi] at h'
  push_cast at h'
  exact h'.symm

theorem coeff_step {n i : ℕ} (hi : i ≤ n + 1) :
    coeff (n + 1) i * ((n : ℝ) + 1 - i) = coeff n i * ((n : ℝ) + 1) := by
  unfold coeff
  linear_combination ((-1 : ℝ) ^ i) * choose_step hi

theorem choose_inside {n i : ℕ} (h0 : 0 < i) (hi : i < n) : n ≤ n.choose i := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [Nat.choose_succ_succ']
    rcases Nat.lt_or_ge (k + 1) n with h | h
    · have h1 := ih h
      have h2 : 0 < n.choose k := Nat.choose_pos (by omega)
      omega
    · obtain rfl : n = k + 1 := by omega
      simp

theorem coeff_sum {n : ℕ} (hn : 0 < n) : ∑ j ∈ range (n + 1), coeff n j = 0 := by
  have h := add_pow (-1 : ℝ) 1 n
  simp only [one_pow, mul_one, neg_add_cancel, zero_pow hn.ne'] at h
  exact h.symm

/-- `v (1-v)(1-v/2)⋯(1-v/n)`. -/
noncomputable def nodal (n : ℕ) (v : ℝ) : ℝ := v * ∏ i ∈ range n, (1 - v / ((i : ℝ) + 1))

theorem nodal_succ (n : ℕ) (v : ℝ) : nodal (n + 1) v = nodal n v * (1 - v / ((n : ℝ) + 1)) := by
  rw [nodal, nodal, prod_range_succ, mul_assoc]

theorem nodal_node {n i : ℕ} (hi : i ≤ n) : nodal n (i : ℝ) = 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · simp [nodal]
  · refine mul_eq_zero_of_right _ (prod_eq_zero (i := i - 1) (mem_range.mpr (by omega)) ?_)
    have : ((i - 1 : ℕ) : ℝ) + 1 = i := by exact_mod_cast Nat.sub_add_cancel h
    rw [this, div_self (by positivity), sub_self]

/-- `∑_j (-1)^j C(n,j)/(v-j)`. -/
noncomputable def fractions (n : ℕ) (v : ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) / (v - (j : ℝ))

theorem partial_fractions {n : ℕ} {v : ℝ} (hv : ∀ j : ℕ, j ≤ n → v ≠ (j : ℝ)) :
    nodal n v * fractions n v = 1 := by
  induction n with
  | zero =>
    have h := hv 0 le_rfl
    simp only [Nat.cast_zero] at h
    simp [nodal, fractions, h]
  | succ n ih =>
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have key : (1 - v / ((n : ℝ) + 1)) * fractions (n + 1) v = fractions n v := by
      have e : ∀ j ∈ range (n + 1 + 1),
          (1 - v / ((n : ℝ) + 1)) * ((-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) / (v - j)) =
            (-1 : ℝ) ^ j * (n.choose j : ℝ) / (v - j) - coeff (n + 1) j / ((n : ℝ) + 1) := by
        intro j hj
        have hj' : j ≤ n + 1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
        have h1 := choose_step hj'
        have h2 := sub_ne_zero.mpr (hv j hj')
        unfold coeff
        field_simp
        linear_combination h1
      rw [fractions, mul_sum, sum_congr rfl e, sum_sub_distrib, ← sum_div,
        coeff_sum (Nat.succ_pos n), zero_div, sub_zero, sum_range_succ]
      simp [fractions]
    rw [nodal_succ, mul_assoc, key, ih fun j hj => hv j (by omega)]

/-- `∏_{i<k} (1 + w/(j+i+1))`. -/
noncomputable def block (j k : ℕ) (w : ℝ) : ℝ := ∏ i ∈ range k, (1 + w / ((j : ℝ) + i + 1))

theorem block_succ (j k : ℕ) (w : ℝ) :
    block j (k + 1) w = block j k w * (1 + w / ((j : ℝ) + k + 1)) :=
  prod_range_succ _ _

theorem block_split (j k : ℕ) (w : ℝ) : block 0 (j + k) w = block 0 j w * block j k w := by
  rw [block, prod_range_add]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  push_cast
  ring_nf

theorem factor_bounds (j i : ℕ) {w : ℝ} (h1 : -1 ≤ w) (h2 : w ≤ 0) :
    0 ≤ 1 + w / ((j : ℝ) + i + 1) ∧ 1 + w / ((j : ℝ) + i + 1) ≤ 1 := by
  have hp : (0 : ℝ) < (j : ℝ) + i + 1 := by positivity
  have h3 : -1 ≤ w / ((j : ℝ) + i + 1) := by
    rw [le_div_iff₀ hp]
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j), (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  exact ⟨by linarith, by linarith [div_nonpos_of_nonpos_of_nonneg h2 hp.le]⟩

theorem block_nonneg (j k : ℕ) {w : ℝ} (hw : -1 ≤ w) : 0 ≤ block j k w := by
  refine prod_nonneg fun i _ => ?_
  rcases le_total w 0 with h | h
  · exact (factor_bounds j i hw h).1
  · positivity

theorem block_drop (j k : ℕ) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : block j k (-u) ≤ 1 :=
  prod_le_one₀ (fun i _ => (factor_bounds j i (by linarith) (by linarith)).1)
    fun i _ => (factor_bounds j i (by linarith) (by linarith)).2

theorem block_chord (j k : ℕ) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    block j k u ≤ 1 + k * u / ((j : ℝ) + 1) := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hk : (0 : ℝ) < (j : ℝ) + k + 1 := by positivity
    rw [block_succ]
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
    have h2 : (1 + k * u / ((j : ℝ) + 1)) / ((j : ℝ) + k + 1) ≤ 1 / ((j : ℝ) + 1) := by
      rw [div_le_div_iff₀ hk hj]
      have : (1 + k * u / ((j : ℝ) + 1)) * ((j : ℝ) + 1) = (j : ℝ) + 1 + k * u := by field_simp
      rw [this]
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have h3 := mul_le_mul_of_nonneg_left h2 h0
    push_cast
    calc (1 + k * u / ((j : ℝ) + 1)) * (1 + u / ((j : ℝ) + k + 1))
        = 1 + k * u / ((j : ℝ) + 1) + u * ((1 + k * u / ((j : ℝ) + 1)) / ((j : ℝ) + k + 1)) := by
          ring
      _ ≤ 1 + k * u / ((j : ℝ) + 1) + u * (1 / ((j : ℝ) + 1)) := by linarith
      _ = 1 + ((k : ℝ) + 1) * u / ((j : ℝ) + 1) := by ring

theorem pair_factor (i : ℕ) (w : ℝ) :
    (1 + w / (((0 : ℕ) : ℝ) + i + 1)) * (1 + -w / (((0 : ℕ) : ℝ) + i + 1)) =
      1 - (w / ((i : ℝ) + 1)) ^ 2 := by
  push_cast
  ring

theorem pair_bounds (i : ℕ) {w : ℝ} (hw : |w| ≤ 1) :
    0 ≤ 1 - (w / ((i : ℝ) + 1)) ^ 2 ∧ 1 - (w / ((i : ℝ) + 1)) ^ 2 ≤ 1 := by
  have h : |w / ((i : ℝ) + 1)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 1)]
    exact div_le_one_of_le₀ (hw.trans (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]))
      (by positivity)
  have h2 := (sq_le_one_iff_abs_le_one _).mpr h
  exact ⟨by linarith, by nlinarith [sq_nonneg (w / ((i : ℝ) + 1))]⟩

theorem block_pair (j : ℕ) (w : ℝ) :
    block 0 j w * block 0 j (-w) = ∏ i ∈ range j, (1 - (w / ((i : ℝ) + 1)) ^ 2) := by
  rw [block, block, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => pair_factor i w

theorem block_diagonal (j : ℕ) {w : ℝ} (hw : |w| ≤ 1) : block 0 j w * block 0 j (-w) ≤ 1 := by
  rw [block_pair]
  exact prod_le_one₀ (fun i _ => (pair_bounds i hw).1) fun i _ => (pair_bounds i hw).2

theorem block_pair_drop {j : ℕ} (hj : 0 < j) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    block 0 j u * block 0 j (-u) ≤ 1 - u ^ 2 := by
  have hu : |u| ≤ 1 := abs_le.mpr ⟨by linarith, h1⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [block_pair, prod_range_succ']
  have h2 : ∏ i ∈ range k, (1 - (u / (((i + 1 : ℕ) : ℝ) + 1)) ^ 2) ≤ 1 :=
    prod_le_one₀ (fun i _ => (pair_bounds (i + 1) hu).1) fun i _ => (pair_bounds (i + 1) hu).2
  have h3 : (0 : ℝ) ≤ 1 - u ^ 2 := by nlinarith
  calc _ ≤ 1 * (1 - (u / (((0 : ℕ) : ℝ) + 1)) ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (by simpa using h3)
    _ = 1 - u ^ 2 := by simp

theorem nodal_left (j : ℕ) (u : ℝ) : nodal j ((j : ℝ) + u) = (-1) ^ j * u * block 0 j u := by
  have h1 : ∏ i ∈ range j, (1 - ((j : ℝ) + u) / ((i : ℝ) + 1)) =
      (-1) ^ j * (∏ i ∈ range j, ((i : ℝ) + u)) / ∏ i ∈ range j, ((i : ℝ) + 1) := by
    have e : ∀ i ∈ range j, 1 - ((j : ℝ) + u) / ((i : ℝ) + 1) =
        ((i : ℝ) + 1 - j - u) / ((i : ℝ) + 1) := fun i _ => by
      have : (i : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [prod_congr rfl e, prod_div_distrib]
    congr 1
    rw [← prod_range_reflect]
    have e2 : ∀ i ∈ range j, (((j - 1 - i : ℕ) : ℝ) + 1 - j - u) = -1 * ((i : ℝ) + u) := by
      intro i hi
      have hi' := mem_range.mp hi
      have : ((j - 1 - i : ℕ) : ℝ) = (j : ℝ) - 1 - i := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        simp
      rw [this]
      ring
    rw [prod_congr rfl e2, prod_mul_distrib, prod_const, card_range]
  have h2 : ((j : ℝ) + u) * ∏ i ∈ range j, ((i : ℝ) + u) =
      u * ∏ i ∈ range j, ((i : ℝ) + 1 + u) := by
    have a := prod_range_succ (fun i : ℕ => (i : ℝ) + u) j
    have b := prod_range_succ' (fun i : ℕ => (i : ℝ) + u) j
    rw [a] at b
    push_cast at b
    linear_combination b
  have h3 : block 0 j u = (∏ i ∈ range j, ((i : ℝ) + 1 + u)) / ∏ i ∈ range j, ((i : ℝ) + 1) := by
    rw [block, ← prod_div_distrib]
    refine prod_congr rfl fun i _ => ?_
    have : (i : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [zero_add]
    field_simp
  rw [nodal, h1, h3]
  linear_combination ((-1 : ℝ) ^ j / ∏ i ∈ range j, ((i : ℝ) + 1)) * h2

theorem nodal_product (j m : ℕ) (u : ℝ) :
    ((m + j).choose j : ℝ) * nodal (m + j) ((j : ℝ) + u) =
      (-1) ^ j * u * block 0 j u * block 0 m (-u) := by
  induction m with
  | zero => simp [nodal_left, block]
  | succ m ih =>
    have h1 := choose_step (n := m + j) (i := j) (by omega)
    have e : m + 1 + j = m + j + 1 := by omega
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    have hmj : (m : ℝ) + j + 1 ≠ 0 := by positivity
    rw [e, nodal_succ, block_succ]
    push_cast at h1 ⊢
    have h2 : ((m + j + 1).choose j : ℝ) = ((m + j).choose j : ℝ) * (((m : ℝ) + j + 1) / (m + 1)) := by
      rw [mul_div_assoc', eq_div_iff hm]
      linear_combination h1
    have h3 : ((m : ℝ) + j + 1) / (m + 1) * (1 - ((j : ℝ) + u) / ((m : ℝ) + j + 1)) =
        1 + -u / (0 + (m : ℝ) + 1) := by
      rw [zero_add]
      field_simp
      ring
    rw [h2]
    linear_combination (1 + -u / (0 + (m : ℝ) + 1)) * ih +
      ((m + j).choose j : ℝ) * nodal (m + j) ((j : ℝ) + u) * h3

/-- `∑_j (-1)^j C(n,j)/(j-i)` without the term `j = i`. -/
theorem coeff_fraction_sum {n i : ℕ} (hi : i ≤ n) :
    ∑ j ∈ range (n + 1), coeff n j / ((j : ℝ) - i) =
      (harmonicSum i - harmonicSum (n - i)) * coeff n i := by
  have step : ∀ n i : ℕ, i ≤ n →
      ∑ j ∈ range (n + 1), coeff n j / ((j : ℝ) - i) = (harmonicSum i - harmonicSum (n - i)) * coeff n i →
      ∑ j ∈ range (n + 1 + 1), coeff (n + 1) j / ((j : ℝ) - i) =
        (harmonicSum i - harmonicSum (n + 1 - i)) * coeff (n + 1) i := by
    intro n i hi ih
    have hp : (n : ℝ) + 1 - i ≠ 0 := by
      have : (i : ℝ) ≤ n := by exact_mod_cast hi
      linarith
    have e : ∀ j ∈ range (n + 1 + 1), ((n : ℝ) + 1 - i) * (coeff (n + 1) j / ((j : ℝ) - i)) =
        ((n : ℝ) + 1) * (coeff n j / ((j : ℝ) - i)) +
          (coeff (n + 1) j - if j = i then coeff (n + 1) i else 0) := by
      intro j hj
      have h1 := coeff_step (Nat.lt_succ_iff.mp (mem_range.mp hj))
      split_ifs with hji
      · subst hji
        simp
      · have h2 : (j : ℝ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hji)
        field_simp
        linear_combination h1
    have h0 : coeff n (n + 1) = 0 := by simp [coeff]
    have h3 : ((n : ℝ) + 1 - i) * ∑ j ∈ range (n + 1 + 1), coeff (n + 1) j / ((j : ℝ) - i) =
        ((n : ℝ) + 1) * ((harmonicSum i - harmonicSum (n - i)) * coeff n i) - coeff (n + 1) i := by
      rw [mul_sum, sum_congr rfl e, sum_add_distrib, sum_sub_distrib, coeff_sum (Nat.succ_pos n),
        ← mul_sum, sum_range_succ, h0, zero_div, add_zero, ih, sum_ite_eq' (range (n + 1 + 1)) i,
        ite_eq_left (mem_range.mpr (by omega))]
      ring
    have h4 := coeff_step (n := n) (i := i) (by omega)
    have h5 : harmonicSum (n + 1 - i) = harmonicSum (n - i) + 1 / ((n : ℝ) + 1 - i) := by
      rw [show n + 1 - i = n - i + 1 by omega, harmonic_succ, Nat.cast_sub hi]
      ring_nf
    apply mul_left_cancel₀ hp
    rw [h3, h5]
    field_simp
    linear_combination (-(harmonicSum i - harmonicSum (n - i))) * h4
  have zero : ∀ n : ℕ, ∑ j ∈ range (n + 1), coeff n j / ((j : ℝ) - (0 : ℕ)) =
      (harmonicSum 0 - harmonicSum (n - 0)) * coeff n 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => exact step n 0 (Nat.zero_le n) ih
  have diag : ∑ j ∈ range (i + 1), coeff i j / ((j : ℝ) - i) =
      (harmonicSum i - harmonicSum (i - i)) * coeff i i := by
    have h := zero i
    rw [← sum_range_reflect] at h ⊢
    have e : ∀ j ∈ range (i + 1), coeff i (i + 1 - 1 - j) / (((i + 1 - 1 - j : ℕ) : ℝ) - i) =
        -(-1) ^ i * (coeff i j / ((j : ℝ) - (0 : ℕ))) := by
      intro j hj
      have hj' : j ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hj)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj'
      have s : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
      rw [show j + k + 1 - 1 - j = k by omega, coeff, coeff, pow_add,
        show (j + k).choose k = (j + k).choose j from (Nat.choose_symm_add).symm]
      push_cast
      rw [show (k : ℝ) - (j + k) = -j by ring, sub_zero, div_neg]
      linear_combination ((-1 : ℝ) ^ k * ((j + k).choose j : ℝ) / j) * s
    rw [sum_congr rfl e, ← mul_sum, ← sum_range_reflect, h]
    simp [coeff, harmonicSum, mul_comm]
  induction n, hi using Nat.le_induction with
  | base => exact diag
  | succ n hn ih => exact step n i hn ih

theorem node_row_sum {n i : ℕ} (hi : i ≤ n) :
    ∑ j ∈ range (n + 1), 1 / |(j : ℝ) - i| = harmonicSum i + harmonicSum (n - i) := by
  induction n, hi using Nat.le_induction with
  | base =>
    rw [sum_range_succ, sub_self, abs_zero, div_zero, add_zero, Nat.sub_self, ← sum_range_reflect]
    simp only [harmonicSum, range_zero, sum_empty, add_zero]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    have : ((i - 1 - j : ℕ) : ℝ) = (i : ℝ) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp
    rw [this, show (i : ℝ) - 1 - j - i = -((j : ℝ) + 1) by ring, abs_neg, abs_of_pos (by positivity)]
  | succ n hn ih =>
    have h1 : (i : ℝ) ≤ n := by exact_mod_cast hn
    rw [sum_range_succ, ih, show n + 1 - i = n - i + 1 by omega, harmonic_succ, Nat.cast_sub hn]
    push_cast
    rw [abs_of_pos (by linarith), add_assoc]
    ring_nf

/-- A sum by parts for neighbouring coefficients. -/
theorem adjacent_cancel (n : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ range (n + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) *
      (((n : ℝ) - i) * g (i + 1) + i * g i) = 0 := by
  have h : ∀ i ∈ range (n + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) *
      (((n : ℝ) - i) * g (i + 1) + i * g i) =
        coeff n i * i * g i - coeff n (i + 1) * ((i + 1 : ℕ) : ℝ) * g (i + 1) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have h1 : ((n.choose (i + 1) * (i + 1) : ℕ) : ℝ) = (n.choose i * (n - i) : ℕ) := by
      exact_mod_cast Nat.choose_succ_right_eq n i
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hi'] at h1
    unfold coeff
    rw [pow_succ]
    linear_combination (-(-1 : ℝ) ^ i * g (i + 1)) * h1
  rw [sum_congr rfl h, sum_range_sub' (fun i : ℕ => coeff n i * (i : ℝ) * g i)]
  simp [coeff]

end Sendov
