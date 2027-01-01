import SendovSecond.Large4

/-! # The orders `n ≥ 300`, part 5: a certificate from the three scalar inequalities.
-/

open Finset Set Polynomial
open scoped ENNReal
namespace Whitney.Second
open Kryakin

variable {n : ℕ}

theorem hfun_nonneg (hn : 300 ≤ n) {m : ℕ} (hm : 1 ≤ m) (hm2 : 2*m + 1 ≤ n) : 0 ≤ hfun n m := by
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmn : (2:ℝ)*m + 1 ≤ n := by exact_mod_cast hm2
  have hl : (((n/4 : ℕ)):ℝ) ≤ (n:ℝ)/4 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self n 4
  unfold hfun
  refine add_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith)) (em_le hn hm hm2).1) ?_
  split_ifs
  · exact div_nonneg (by positivity) (by linarith)
  · exact le_rfl

theorem betaA_le (hn : 300 ≤ n) {m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ n - 1) :
    betaA n m ≤ 1 + (n:ℝ)/2 * epsA n := by
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  have hε0 : 0 ≤ epsA n := (em_le hn (m := 1) le_rfl (by omega)).1.trans
    (em_le hn (m := 1) le_rfl (by omega)).2
  by_cases hlast : m = n - 1
  · unfold betaA
    simp only [hlast, ↓reduceIte]
    nlinarith
  · have key : ∀ m' : ℕ, 1 ≤ m' → 2*m' + 1 ≤ n → betaA0 n m' ≤ 1 + (n:ℝ)/2 * epsA n := by
      intro m' h1 h2
      have h1' : (1:ℝ) ≤ m' := by exact_mod_cast h1
      have h2' : (2:ℝ)*m' + 1 ≤ n := by exact_mod_cast h2
      have ha := (am_facts hn h1 h2).2.1
      have he := (em_le hn h1 h2).2
      unfold betaA0
      rw [mul_add]
      have : (m':ℝ) * em n m' ≤ (n:ℝ)/2 * epsA n :=
        mul_le_mul (by linarith) he (em_le hn h1 h2).1 (by linarith)
      linarith
    unfold betaA
    simp only [hlast, ↓reduceIte]
    rcases le_total m (n-1-m) with h | h
    · rw [Nat.min_eq_left h]
      exact key m hm (by omega)
    · rw [Nat.min_eq_right h]
      exact key (n-1-m) (by omega) (by omega)

/-- The numbers `β_m` form a certificate as soon as the three scalar inequalities hold. -/
theorem cert_of_scalars (hn : 300 ≤ n) (h : LargeScalars n) : BetaCert n (betaA n) := by
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  have hε0 : 0 ≤ epsA n := (em_le hn (m := 1) le_rfl (by omega)).1.trans
    (em_le hn (m := 1) le_rfl (by omega)).2
  have dlow : ∀ i : ℕ, i < (n-1)/2 → (1 - betaA n (i+1))/((i:ℝ)+1) =
      1/((i:ℝ)+1) - am n (i+1) - em n (i+1) := by
    intro i hi
    rw [betaA_low (by omega) (by omega)]
    unfold betaA0
    push_cast
    have : (i:ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨by simp [betaA], fun g H m hm hm' => betaA_bound hn H hm hm', ?_, ?_⟩
  · intro M hM
    show 0 ≤ ∑ i ∈ Finset.range M, (1 - betaA n (i+1))/((i:ℝ)+1)
    rcases le_total M (n/4) with hML | hML
    · -- M ≤ λ
      have hterm : ∀ i ∈ Finset.range M, 1/((i:ℝ)+2) - 9/(n*((i:ℝ)+1)) - epsA n ≤
          (1 - betaA n (i+1))/((i:ℝ)+1) := by
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [dlow i (by omega)]
        have hf := ((am_facts hn (m := i+1) (by omega) (by omega)).2.2.1 (by omega)).1
        have he := (em_le hn (m := i+1) (by omega) (by omega)).2
        push_cast at hf
        have e : 1/((i:ℝ)+1) - 1/(((i:ℝ)+1)*((i:ℝ)+1+1)) = 1/((i:ℝ)+2) := by
          have h1 : (i:ℝ)+1 ≠ 0 := by positivity
          have h2 : (i:ℝ)+2 ≠ 0 := by positivity
          have h3 : (i:ℝ)+1+1 ≠ 0 := by positivity
          field_simp
          ring
        linarith
      have anti : ∀ i : ℕ, i + 1 < n/4 →
          1/(((i+1 : ℕ):ℝ)+2) - 9/(n*(((i+1 : ℕ):ℝ)+1)) - epsA n ≤
            1/((i:ℝ)+2) - 9/(n*((i:ℝ)+1)) - epsA n := by
        intro i _
        push_cast
        have ha : (0:ℝ) < (i:ℝ) + 1 := by positivity
        have h1 : 9/((n:ℝ)*((i:ℝ)+1)) - 9/((n:ℝ)*((i:ℝ)+1+1)) = 9/((n:ℝ)*((i:ℝ)+1)*((i:ℝ)+1+1)) := by
          field_simp
          ring
        have h2 : 1/((i:ℝ)+2) - 1/((i:ℝ)+1+2) = 1/(((i:ℝ)+2)*((i:ℝ)+1+2)) := by
          field_simp
          ring
        have h3 : 9/((n:ℝ)*((i:ℝ)+1)*((i:ℝ)+1+1)) ≤ 1/(((i:ℝ)+2)*((i:ℝ)+1+2)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h4 : 9*((i:ℝ)+1+2) ≤ n*((i:ℝ)+1) := by nlinarith
          have h5 := mul_le_mul_of_nonneg_right h4 (show (0:ℝ) ≤ (i:ℝ)+2 by positivity)
          nlinarith
        linarith
      exact (partial_nonneg _ (n/4) anti h.s3 M hML).trans (Finset.sum_le_sum hterm)
    · -- M ≥ λ
      refine tail_nonneg (fun i => (1 - betaA n (i+1))/((i:ℝ)+1))
        (fun i => (if i < n/4 then 1/((i:ℝ)+1) - am n (i+1) else 0)
          - (if i < (n-1)/2 then em n (i+1) else 0)
          - (if (n-1)/2 ≤ i ∧ i + 1 < n - 1 then hfun n (n-1-1-i) else 0))
        (n/4) (n-1) ?_ ?_ ?_ M hML hM
      · -- g ≤ d
        intro i hi
        show _ ≤ (1 - betaA n (i+1))/((i:ℝ)+1)
        by_cases h1 : i < (n-1)/2
        · have hC : ¬ ((n-1)/2 ≤ i ∧ i + 1 < n - 1) := by omega
          rw [dlow i h1]
          simp only [h1, hC, ↓reduceIte, sub_zero]
          by_cases h2 : i < n/4
          · simp only [h2, ↓reduceIte]
            exact le_rfl
          · simp only [h2, ↓reduceIte]
            have hf := (am_facts hn (m := i+1) (by omega) (by omega)).2.2.2 (by omega)
            push_cast at hf
            have : (0:ℝ) ≤ 1/(n:ℝ) := by positivity
            linarith
        · have hA : ¬ i < n/4 := by omega
          simp only [hA, h1, ↓reduceIte, sub_zero, zero_sub]
          by_cases h3 : i + 1 < n - 1
          · have hC : (n-1)/2 ≤ i ∧ i + 1 < n - 1 := ⟨by omega, h3⟩
            simp only [hC, and_self, ↓reduceIte]
            obtain ⟨m', hm'⟩ : ∃ m', m' = n-1-1-i := ⟨_, rfl⟩
            have hm1 : 1 ≤ m' := by omega
            have hm2 : 2*m' + 1 ≤ n := by omega
            rw [betaA_high (m := i+1) (by omega) (by omega),
              show n - 1 - (i+1) = m' by omega, ← hm']
            have hcast : (i:ℝ) + 1 = (n:ℝ) - 1 - m' := by
              have : i + 1 + m' + 1 = n := by omega
              have : ((i + 1 + m' + 1 : ℕ):ℝ) = n := by exact_mod_cast this
              push_cast at this
              linarith
            have h1' : (1:ℝ) ≤ m' := by exact_mod_cast hm1
            have h2' : (2:ℝ)*m' + 1 ≤ n := by exact_mod_cast hm2
            have hD : (0:ℝ) < (n:ℝ) - 1 - m' := by linarith
            have hl : (((n/4 : ℕ)):ℝ) ≤ (n:ℝ)/4 := by
              rw [le_div_iff₀ (by norm_num)]
              exact_mod_cast Nat.div_mul_le_self n 4
            obtain ⟨-, ham1, hamL, -⟩ := am_facts hn hm1 hm2
            rw [hcast]
            unfold hfun betaA0
            have e : (1 - (m':ℝ) * (am n m' + em n m'))/((n:ℝ) - 1 - m') =
                (1 - (m':ℝ) * am n m')/((n:ℝ) - 1 - m') - (m':ℝ)/((n:ℝ) - 1 - m') * em n m' := by
              field_simp
              ring
            rw [e]
            split_ifs with hl4
            · have hab := (hamL hl4).2
              have hl4' : (m':ℝ) ≤ ((n/4 : ℕ):ℝ) := by exact_mod_cast hl4
              have hpos : (0:ℝ) ≤ 1/((m':ℝ)+1) + 9/n := by positivity
              have b1 : -((1/((m':ℝ)+1) + 9/n)/((n:ℝ) - 1 - m')) ≤
                  (1 - (m':ℝ) * am n m')/((n:ℝ) - 1 - m') := by
                rw [← neg_div]
                exact div_le_div_of_nonneg_right (by linarith) hD.le
              have b2 : (1/((m':ℝ)+1) + 9/n)/((n:ℝ) - 1 - m') ≤
                  (1/((m':ℝ)+1) + 9/n)/((n:ℝ) - 1 - ((n/4 : ℕ):ℝ)) :=
                div_le_div_of_nonneg_left hpos (by linarith) (by linarith)
              linarith
            · have : 0 ≤ (1 - (m':ℝ) * am n m')/((n:ℝ) - 1 - m') :=
                div_nonneg (by linarith) hD.le
              linarith
          · have hC : ¬ ((n-1)/2 ≤ i ∧ i + 1 < n - 1) := by omega
            have hi1 : i + 1 = n - 1 := by omega
            simp only [hC, ↓reduceIte, neg_zero]
            have : betaA n (i+1) = 1 := by rw [hi1]; simp [betaA]
            rw [this, sub_self, zero_div]
      · -- g ≤ 0 from λ on
        intro i hia hi
        have hA : ¬ i < n/4 := by omega
        simp only [hA, ↓reduceIte, zero_sub]
        have hB : 0 ≤ (if i < (n-1)/2 then em n (i+1) else 0) := by
          split_ifs with hb
          · exact (em_le hn (m := i+1) (by omega) (by omega)).1
          · exact le_rfl
        have hCn : 0 ≤ (if (n-1)/2 ≤ i ∧ i + 1 < n - 1 then hfun n (n-1-1-i) else 0) := by
          split_ifs with hc
          · exact hfun_nonneg hn (by omega) (by omega)
          · exact le_rfl
        linarith
      · -- the whole sum
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          sum_ind (fun i => 1/((i:ℝ)+1) - am n (i+1)) (show n/4 ≤ n-1 by omega),
          sum_ind (fun i => em n (i+1)) (show (n-1)/2 ≤ n-1 by omega)]
        have hAsum : harmonicSum (n/4) - 1 - 9/(n:ℝ) * harmonicSum (n/4) ≤
            ∑ i ∈ Finset.range (n/4), (1/((i:ℝ)+1) - am n (i+1)) := by
          rw [Finset.sum_sub_distrib]
          have hle : ∑ i ∈ Finset.range (n/4), am n (i+1) ≤
              ∑ i ∈ Finset.range (n/4), (1/(((i:ℝ)+1)*((i:ℝ)+2)) + 9/(n:ℝ) * (1/((i:ℝ)+1))) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' := Finset.mem_range.mp hi
            have hf := ((am_facts hn (m := i+1) (by omega) (by omega)).2.2.1 (by omega)).1
            push_cast at hf
            refine hf.trans (le_of_eq ?_)
            have h1 : (i:ℝ)+1 ≠ 0 := by positivity
            have h2 : (i:ℝ)+1+1 ≠ 0 := by positivity
            have h3 : (i:ℝ)+2 ≠ 0 := by positivity
            have h4 : (n:ℝ) ≠ 0 := by linarith
            field_simp
            ring
          rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hle
          have ht := telescope_le (n/4)
          have hH : harmonicSum (n/4) = ∑ i ∈ Finset.range (n/4), 1/((i:ℝ)+1) := rfl
          rw [← hH] at hle ⊢
          linarith
        have hCsum : ∑ i ∈ Finset.range (n-1),
            (if (n-1)/2 ≤ i ∧ i + 1 < n - 1 then hfun n (n-1-1-i) else 0) ≤
            ∑ i ∈ Finset.range ((n-1)/2), hfun n (i+1) := by
          rw [← Finset.sum_range_reflect]
          have step : ∀ j ∈ Finset.range (n-1),
              (if (n-1)/2 ≤ n-1-1-j ∧ n-1-1-j + 1 < n - 1 then hfun n (n-1-1-(n-1-1-j)) else 0) ≤
              (if 1 ≤ j ∧ j ≤ (n-1)/2 then hfun n j else 0) := by
            intro j hj
            have hj' := Finset.mem_range.mp hj
            by_cases hc : (n-1)/2 ≤ n-1-1-j ∧ n-1-1-j + 1 < n - 1
            · have hd : 1 ≤ j ∧ j ≤ (n-1)/2 := by omega
              have e : n-1-1-(n-1-1-j) = j := by omega
              simp only [hc, hd, and_self, ↓reduceIte, e]
              exact le_rfl
            · simp only [hc, ↓reduceIte]
              split_ifs with hd
              · exact hfun_nonneg hn hd.1 (by omega)
              · exact le_rfl
          refine (Finset.sum_le_sum step).trans (le_of_eq ?_)
          rw [← Finset.sum_filter]
          have hset : (Finset.range (n-1)).filter (fun j => 1 ≤ j ∧ j ≤ (n-1)/2) =
              Finset.Ico 1 ((n-1)/2 + 1) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
            omega
          rw [hset, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
          exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_comm]
        have hkey := h.key
        rw [Finset.sum_add_distrib] at hkey
        have e9 : (1 - 9/(n:ℝ)) * harmonicSum (n/4) - 1 =
            harmonicSum (n/4) - 1 - 9/(n:ℝ) * harmonicSum (n/4) := by ring
        linarith
  · intro _ m hm hmN
    have hb := betaA_le hn hm hmN
    have hH : 0 ≤ harmonicSum ((n-1)/2) := Finset.sum_nonneg fun i _ => by positivity
    have hX : (0:ℝ) ≤ (2 + 0.77 * harmonicSum ((n-1)/2)) := by positivity
    have hN : (0:ℝ) < (n:ℝ) - 1 := by linarith
    refine le_trans ?_ h.c2
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb hN.le) hX

end Whitney.Second
