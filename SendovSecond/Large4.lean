import SendovSecond.Large3

/-! # The orders `n ≥ 300`, part 4: reduction of (c1) and (c2) to three scalar inequalities.
Paper: Section 4, "Condition (c1)" and "Condition (c2)". -/

open Finset Set Polynomial
open scoped ENNReal
namespace Whitney.Second
open Kryakin

variable {n : ℕ}

/-- If the terms decrease and the whole sum is nonnegative, every partial sum is nonnegative. -/
theorem partial_nonneg (f : ℕ → ℝ) (L : ℕ) (hanti : ∀ i : ℕ, i + 1 < L → f (i+1) ≤ f i)
    (hsum : 0 ≤ ∑ i ∈ Finset.range L, f i) :
    ∀ M : ℕ, M ≤ L → 0 ≤ ∑ i ∈ Finset.range M, f i := by
  have mono : ∀ i j : ℕ, i ≤ j → j < L → f j ≤ f i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j _ ih => intro hj; exact (hanti j hj).trans (ih (by omega))
  intro M hM
  rcases Nat.eq_zero_or_pos M with h0 | h0
  · subst h0; simp
  by_cases hf : 0 ≤ f (M-1)
  · exact Finset.sum_nonneg fun i hi =>
      hf.trans (mono i (M-1) (by have := Finset.mem_range.mp hi; omega) (by omega))
  · have hsplit := Finset.sum_range_add_sum_Ico f hM
    have hneg : ∑ i ∈ Finset.Ico M L, f i ≤ 0 := Finset.sum_nonpos fun i hi => by
      have hi' := Finset.mem_Ico.mp hi
      have := mono (M-1) i (by omega) hi'.2
      linarith
    linarith

/-- If `g ≤ d`, `g ≤ 0` from `a` on, and the whole sum of `g` is nonnegative, then the partial
sums of `d` from `a` on are nonnegative. -/
theorem tail_nonneg (d g : ℕ → ℝ) (a N : ℕ) (hgd : ∀ i : ℕ, i < N → g i ≤ d i)
    (hg0 : ∀ i : ℕ, a ≤ i → i < N → g i ≤ 0) (hsum : 0 ≤ ∑ i ∈ Finset.range N, g i) :
    ∀ M : ℕ, a ≤ M → M ≤ N → 0 ≤ ∑ i ∈ Finset.range M, d i := by
  intro M haM hM
  have h1 : ∑ i ∈ Finset.range M, g i ≤ ∑ i ∈ Finset.range M, d i :=
    Finset.sum_le_sum fun i hi => hgd i (by have := Finset.mem_range.mp hi; omega)
  have hsplit := Finset.sum_range_add_sum_Ico g hM
  have hneg : ∑ i ∈ Finset.Ico M N, g i ≤ 0 := Finset.sum_nonpos fun i hi => by
    have hi' := Finset.mem_Ico.mp hi
    exact hg0 i (by omega) hi'.2
  linarith

theorem sum_ind (x : ℕ → ℝ) {a N : ℕ} (h : a ≤ N) :
    ∑ i ∈ Finset.range N, (if i < a then x i else 0) = ∑ i ∈ Finset.range a, x i := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem telescope_le (L : ℕ) : ∑ i ∈ Finset.range L, 1/(((i:ℝ)+1)*((i:ℝ)+2)) ≤ 1 := by
  have key : ∑ i ∈ Finset.range L, 1/(((i:ℝ)+1)*((i:ℝ)+2)) = 1 - 1/((L:ℝ)+1) := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (L:ℝ) + 1 ≠ 0 := by positivity
      have h2 : (L:ℝ) + 2 ≠ 0 := by positivity
      have h3 : (L:ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp
      ring
  rw [key]
  have : (0:ℝ) ≤ 1/((L:ℝ)+1) := by positivity
  linarith

/-- The terms that bound `(β_m - 1)/m` for `m > N/2` (index `m' = N-m`). -/
noncomputable def hfun (n m : ℕ) : ℝ :=
  (m:ℝ)/((n:ℝ)-1-m) * em n m +
    (if m ≤ n/4 then (1/((m:ℝ)+1) + 9/n)/((n:ℝ)-1-((n/4 : ℕ):ℝ)) else 0)

/-- The three scalar inequalities to which (c1) and (c2) are reduced. -/
structure LargeScalars (n : ℕ) : Prop where
  s3 : 0 ≤ ∑ i ∈ Finset.range (n/4), (1/((i:ℝ)+2) - 9/(n*((i:ℝ)+1)) - epsA n)
  key : ∑ i ∈ Finset.range ((n-1)/2), (em n (i+1) + hfun n (i+1)) ≤
    (1 - 9/(n:ℝ)) * harmonicSum (n/4) - 1
  c2 : (1 + (n:ℝ)/2 * epsA n) / ((n:ℝ)-1) * (2 + 0.77 * harmonicSum ((n-1)/2)) ≤ 1

theorem betaA_low {m : ℕ} (hm : 1 ≤ m) (hm2 : 2*m + 1 ≤ n) : betaA n m = betaA0 n m := by
  unfold betaA
  have h1 : m ≠ n - 1 := by omega
  have h2 : min m (n-1-m) = m := Nat.min_eq_left (by omega)
  simp only [h1, ↓reduceIte, h2]

theorem betaA_high {m : ℕ} (hm : n < 2*m + 1) (hm' : m + 2 ≤ n) :
    betaA n m = betaA0 n (n-1-m) := by
  unfold betaA
  have h1 : m ≠ n - 1 := by omega
  have h2 : min m (n-1-m) = n-1-m := Nat.min_eq_right (by omega)
  simp only [h1, ↓reduceIte, h2]

theorem am_facts (hn : 300 ≤ n) {m : ℕ} (hm : 1 ≤ m) (hm2 : 2*m + 1 ≤ n) :
    0 ≤ am n m ∧ (m:ℝ) * am n m ≤ 1 ∧
    (m ≤ n/4 → am n m ≤ 1/((m:ℝ)*((m:ℝ)+1)) + 9/(n*(m:ℝ)) ∧
      (m:ℝ) * am n m ≤ 1/((m:ℝ)+1) + 9/n) ∧
    (¬ m ≤ n/4 → 1/(m:ℝ) - am n m = 1/n) := by
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmn : (2:ℝ)*m + 1 ≤ n := by exact_mod_cast hm2
  have hm0 : (m:ℝ) ≠ 0 := by linarith
  have hn0 : (n:ℝ) ≠ 0 := by linarith
  have hfr : 0 ≤ 1/(m:ℝ) - 1/n := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hfr' : 1/(m:ℝ) - 1/n ≤ 1/(m:ℝ) := by
    have : (0:ℝ) ≤ 1/n := by positivity
    linarith
  have hA0 : 0 ≤ Abm n m := by unfold Abm; split_ifs <;> positivity
  have hA1 : Abm n m ≤ 1 := by
    unfold Abm
    split_ifs
    · have a1 : 1/((m:ℝ)+1) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      have a2 : (9:ℝ)/n ≤ 0.03 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
    · exact le_rfl
  have hmul : (m:ℝ) * am n m ≤ Abm n m := by
    unfold am
    have : (m:ℝ) * (1/(m:ℝ) - 1/n) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hfr' (show (0:ℝ) ≤ m by linarith)
      rwa [mul_one_div, div_self hm0] at this
    calc (m:ℝ) * ((1/(m:ℝ) - 1/n) * Abm n m) = (m:ℝ) * (1/(m:ℝ) - 1/n) * Abm n m := by ring
      _ ≤ 1 * Abm n m := mul_le_mul_of_nonneg_right this hA0
      _ = Abm n m := one_mul _
  refine ⟨mul_nonneg hfr hA0, hmul.trans hA1, ?_, ?_⟩
  · intro hl
    have hAb : Abm n m = 1/((m:ℝ)+1) + 9/n := by unfold Abm; simp [hl]
    refine ⟨?_, hAb ▸ hmul⟩
    unfold am
    rw [hAb]
    have hpos : (0:ℝ) ≤ 1/((m:ℝ)+1) + 9/n := by positivity
    calc (1/(m:ℝ) - 1/n) * (1/((m:ℝ)+1) + 9/n) ≤ 1/(m:ℝ) * (1/((m:ℝ)+1) + 9/n) :=
          mul_le_mul_of_nonneg_right hfr' hpos
      _ = _ := by
        have : (m:ℝ) + 1 ≠ 0 := by linarith
        field_simp
  · intro hl
    have hAb : Abm n m = 1 := by unfold Abm; simp [hl]
    unfold am
    rw [hAb]
    ring

end Whitney.Second
