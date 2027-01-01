import SendovSecond.Large8

/-! # The orders `n ≥ 300`, part 9: the three scalar inequalities, the certificate, Theorem 1 for
`n ≥ 300`.  -/

open Finset Set Polynomial
open scoped ENNReal
namespace Whitney.Second
open Kryakin

variable {n : ℕ}

theorem sum_shift_harm (l : ℕ) :
    ∑ i ∈ Finset.range l, 1/((((i+1 : ℕ)):ℝ)+1) = harmonicSum (l+1) - 1 := by
  have h := Finset.sum_range_succ' (fun i : ℕ => 1/((i:ℝ)+1)) l
  have hh : harmonicSum (l+1) = ∑ i ∈ Finset.range (l+1), 1/((i:ℝ)+1) := rfl
  rw [hh, h]
  simp

/-- The left side of KEY after the exchange of summation. -/
theorem key_sum (hn : 300 ≤ n) :
    ∑ i ∈ Finset.range ((n-1)/2), (em n (i+1) + hfun n (i+1)) ≤
      ((n:ℝ)+1)^2/(n*((n:ℝ)-1))/n * (∑ j ∈ Finset.range n, Wj n j * Rj n ((n-1)/2) j) +
      (harmonicSum (n/4+1) - 1 + ((n/4 : ℕ):ℝ)*(9/n)) / ((n:ℝ)-1-((n/4 : ℕ):ℝ)) := by
  have e : ∀ i ∈ Finset.range ((n-1)/2), em n (i+1) + hfun n (i+1) =
      (1 + ((i+1 : ℕ):ℝ)/((n:ℝ)-1-((i+1 : ℕ):ℝ))) * em n (i+1) +
      (if i + 1 ≤ n/4 then (1/((((i+1 : ℕ)):ℝ)+1) + 9/n)/((n:ℝ)-1-((n/4 : ℕ):ℝ)) else 0) := by
    intro i _
    unfold hfun
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib]
  refine add_le_add ?_ (le_of_eq ?_)
  · have h1 : ∀ i ∈ Finset.range ((n-1)/2),
        (1 + ((i+1 : ℕ):ℝ)/((n:ℝ)-1-((i+1 : ℕ):ℝ))) * em n (i+1) ≤
        ((n:ℝ)+1)^2/(n*((n:ℝ)-1))/n * ∑ j ∈ Finset.range n, Wj n j * Kq n (i+1) j := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact em_weighted hn (by omega) (by omega)
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold Rj
    rw [Finset.mul_sum]
  · rw [← Finset.sum_filter]
    have hset : (Finset.range ((n-1)/2)).filter (fun i => i + 1 ≤ n/4) = Finset.range (n/4) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hset, ← Finset.sum_div, Finset.sum_add_distrib, sum_shift_harm, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]

set_option maxHeartbeats 1600000 in
/-- The three scalar inequalities hold for every `n ≥ 300`. -/
theorem largeScalars (hn : 300 ≤ n) : LargeScalars n := by
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := harm_consts hn
  have hq := harm_quad n hn
  have hx1 : (6.27:ℝ) ≤ harmonicSum (n-1) :=
    H299_bounds.1.trans (harmonic_mono (by omega))
  have hHn : harmonicSum n = harmonicSum (n-1) + 1/(n:ℝ) := by
    have := harmonic_succ (n-1)
    rw [show n - 1 + 1 = n by omega] at this
    rw [this]
    congr 2
    rw [Nat.cast_sub (by omega)]
    simp
  have hinv : (1:ℝ)/n ≤ 1/300 := one_div_le_one_div_of_le (by norm_num) hn'
  have hinv0 : (0:ℝ) < 1/n := by positivity
  have hl1 : (((n/4 : ℕ)):ℝ) ≤ (n:ℝ)/4 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self n 4
  have hl0 : (0:ℝ) ≤ ((n/4 : ℕ):ℝ) := Nat.cast_nonneg _
  have hk1 : ((((n-1)/2 : ℕ)):ℝ) ≤ ((n:ℝ)-1)/2 := by
    rw [le_div_iff₀ (by norm_num)]
    have := Nat.div_mul_le_self (n-1) 2
    have h2 : ((((n-1)/2 * 2 : ℕ)):ℝ) ≤ ((n-1 : ℕ):ℝ) := by exact_mod_cast this
    rw [Nat.cast_sub (by omega)] at h2
    push_cast at h2
    linarith
  have hk0 : (0:ℝ) ≤ (((n-1)/2 : ℕ):ℝ) := Nat.cast_nonneg _
  have hs : ((((n-1)/2 - n/4 : ℕ)):ℝ) ≤ ((n:ℝ)+1)/4 := by
    have : 4 * ((n-1)/2 - n/4) ≤ n + 1 := by omega
    have h2 : ((4 * ((n-1)/2 - n/4) : ℕ):ℝ) ≤ ((n + 1 : ℕ):ℝ) := by exact_mod_cast this
    push_cast at h2
    linarith
  have hs0 : (0:ℝ) ≤ (((n-1)/2 - n/4 : ℕ):ℝ) := Nat.cast_nonneg _
  have hHl : harmonicSum (n/4) ≤ harmonicSum (n/4+1) := harmonic_mono (by omega)
  have hHl0 := harm_nonneg (n/4)
  -- ε n
  have hεn : epsA n * n ≤ 1.02 + 1.52 * harmonicSum (n-1) := by
    unfold epsA
    rw [div_mul_cancel₀ _ (by linarith : (n:ℝ) ≠ 0), hHn]
    have a1 : 2/((n:ℝ)-1) ≤ 0.0067 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have a0 : (0:ℝ) ≤ 2/((n:ℝ)-1) := div_nonneg (by norm_num) (by linarith)
    nlinarith
  have hε0 : 0 ≤ epsA n := (em_le hn (m := 1) le_rfl (by omega)).1.trans
    (em_le hn (m := 1) le_rfl (by omega)).2
  set x := harmonicSum (n-1) with hx
  refine ⟨?_, ?_, ?_⟩
  · -- s3
    have e : ∑ i ∈ Finset.range (n/4), (1/((i:ℝ)+2) - 9/(n*((i:ℝ)+1)) - epsA n) =
        (harmonicSum (n/4+1) - 1) - 9/(n:ℝ) * harmonicSum (n/4) - ((n/4 : ℕ):ℝ) * epsA n := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← sum_shift_harm]
      have hH : harmonicSum (n/4) = ∑ i ∈ Finset.range (n/4), 1/((i:ℝ)+1) := rfl
      rw [hH, Finset.mul_sum]
      congr 1
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        ring_nf
      · refine Finset.sum_congr rfl fun i _ => ?_
        have : (i:ℝ) + 1 ≠ 0 := by positivity
        have : (n:ℝ) ≠ 0 := by linarith
        field_simp
    rw [e]
    have b1 : 9/(n:ℝ) * harmonicSum (n/4) ≤ 0.03 * x := by
      have : 9/(n:ℝ) ≤ 0.03 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have h2 : harmonicSum (n/4) ≤ x := by linarith
      exact mul_le_mul this h2 hHl0 (by norm_num)
    have b2 : ((n/4 : ℕ):ℝ) * epsA n ≤ 0.255 + 0.38 * x := by
      have : ((n/4 : ℕ):ℝ) * epsA n ≤ (n:ℝ)/4 * epsA n := mul_le_mul_of_nonneg_right hl1 hε0
      linarith
    linarith
  · -- key
    refine (key_sum hn).trans ?_
    have hWR := WR_sum hn
    have hc : ((n:ℝ)+1)^2/(n*((n:ℝ)-1)) ≤ 1.0101 := by
      rw [div_le_iff₀ (by nlinarith)]
      nlinarith
    have hc0 : (0:ℝ) ≤ ((n:ℝ)+1)^2/(n*((n:ℝ)-1)) := by
      have : (0:ℝ) < n*((n:ℝ)-1) := by nlinarith
      positivity
    have hCn : ((n:ℝ)+1)^2/(n*((n:ℝ)-1))/n * n ≤ 1.0101 := by
      rw [div_mul_cancel₀ _ (by linarith : (n:ℝ) ≠ 0)]
      exact hc
    have hC0 : (0:ℝ) ≤ ((n:ℝ)+1)^2/(n*((n:ℝ)-1))/n := div_nonneg hc0 (by linarith)
    set C := ((n:ℝ)+1)^2/(n*((n:ℝ)-1))/n with hCdef
    -- bound of WR
    have w1 : x * (2 * harmonicSum (n/4+1) + 3.5) ≤ x * (2*x + 0.9) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have w2 : (((n-1)/2 - n/4 : ℕ):ℝ) * (3 * harmonicSum (n - n/4 - 1) - x -
        harmonicSum (n-1-(n-1)/2) + harmonicSum ((n-1)/2 - n/4) - 1) ≤
        ((n:ℝ)+1)/4 * (2*x - 2.4468) := by
      refine (mul_le_mul_of_nonneg_left (show _ ≤ 2*x - 2.4468 by linarith) hs0).trans ?_
      exact mul_le_mul_of_nonneg_right hs (by linarith)
    have w3 : 2 * (((n-1)/2 : ℕ):ℝ) * (x - harmonicSum ((n-1)/2)) ≤ ((n:ℝ)-1) * 0.697 := by
      have h0 : 0 ≤ x - harmonicSum ((n-1)/2) := sub_nonneg.mpr (harmonic_mono (by omega))
      exact mul_le_mul (by linarith) d4 h0 (by linarith)
    have hWR' : ∑ j ∈ Finset.range n, Wj n j * Rj n ((n-1)/2) j ≤
        x * (2*x + 0.9) + ((n:ℝ)+1)/4 * (2*x - 2.4468) + ((n:ℝ)-1) * 0.697 := by linarith
    have hmain := mul_le_mul_of_nonneg_left hWR' hC0
    -- C * n ≤ 1.0101, so C * (stuff) ≤ ...
    have t1 : C * (x * (2*x + 0.9)) ≤ 1.0101 * (x * (2*x + 0.9)) / n := by
      have hy : (0:ℝ) ≤ x * (2*x + 0.9) := mul_nonneg (by linarith) (by linarith)
      have e1 : C * (x * (2*x + 0.9)) = (C * n) * (x * (2*x + 0.9)) / n := by
        have : (n:ℝ) ≠ 0 := by linarith
        field_simp
      rw [e1]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCn hy) (by linarith)
    have t2 : C * (((n:ℝ)+1)/4 * (2*x - 2.4468)) ≤ 0.2534 * (2*x - 2.4468) := by
      have h1 : C * (((n:ℝ)+1)/4) ≤ 0.2534 := by
        have : C * (((n:ℝ)+1)/4) = (C * n) * (((n:ℝ)+1)/(4*n)) := by
          field_simp
        rw [this]
        have h2 : ((n:ℝ)+1)/(4*n) ≤ 0.25084 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        have h3 : (0:ℝ) ≤ ((n:ℝ)+1)/(4*n) := by positivity
        calc (C * n) * (((n:ℝ)+1)/(4*n)) ≤ 1.0101 * 0.25084 :=
              mul_le_mul hCn h2 h3 (by norm_num)
          _ ≤ 0.2534 := by norm_num
      calc C * (((n:ℝ)+1)/4 * (2*x - 2.4468)) = C * (((n:ℝ)+1)/4) * (2*x - 2.4468) := by ring
        _ ≤ 0.2534 * (2*x - 2.4468) := mul_le_mul_of_nonneg_right h1 (by linarith)
    have t3 : C * (((n:ℝ)-1) * 0.697) ≤ 0.70404 := by
      have h1 : C * (((n:ℝ)-1) * 0.697) ≤ C * (n * 0.697) :=
        mul_le_mul_of_nonneg_left (by linarith) hC0
      have h2 : C * ((n:ℝ) * 0.697) = (C * n) * 0.697 := by ring
      have h3 : (C * n) * 0.697 ≤ 1.0101 * 0.697 := mul_le_mul_of_nonneg_right hCn (by norm_num)
      have h4 : (1.0101:ℝ) * 0.697 ≤ 0.70404 := by norm_num
      linarith
    have t4 : (harmonicSum (n/4+1) - 1 + ((n/4 : ℕ):ℝ)*(9/n)) / ((n:ℝ)-1-((n/4 : ℕ):ℝ)) ≤
        x / 0.74 / n := by
      have hnum : harmonicSum (n/4+1) - 1 + ((n/4 : ℕ):ℝ)*(9/n) ≤ x := by
        have : ((n/4 : ℕ):ℝ)*(9/n) ≤ 9/4 := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          linarith
        linarith
      have hden : 0.74 * (n:ℝ) ≤ (n:ℝ)-1-((n/4 : ℕ):ℝ) := by linarith
      rw [div_div, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have t5 : 1.0101 * (x * (2*x + 0.9)) / n + x / 0.74 / n ≤ 0.33334 := by
      rw [← add_div, div_le_iff₀ (by linarith)]
      have : x / 0.74 ≤ 1.3514 * x := by
        rw [div_le_iff₀ (by norm_num)]
        nlinarith
      nlinarith
    have hrhs : 0.97 * (x - 1.394) - 1 ≤ (1 - 9/(n:ℝ)) * harmonicSum (n/4) - 1 := by
      have a1 : (0.97:ℝ) ≤ 1 - 9/(n:ℝ) := by
        have : 9/(n:ℝ) ≤ 0.03 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        linarith
      have a2 : x - 1.394 ≤ harmonicSum (n/4) := by linarith
      have := mul_le_mul a1 a2 (by linarith) (by linarith)
      linarith
    have hexp : C * (x * (2*x + 0.9) + ((n:ℝ)+1)/4 * (2*x - 2.4468) + ((n:ℝ)-1) * 0.697) =
        C * (x * (2*x + 0.9)) + C * (((n:ℝ)+1)/4 * (2*x - 2.4468)) + C * (((n:ℝ)-1) * 0.697) := by
      ring
    rw [hexp] at hmain
    linarith
  · -- c2
    have hHk : harmonicSum ((n-1)/2) ≤ x := harmonic_mono (by omega)
    have hHk0 := harm_nonneg ((n-1)/2)
    have b1 : (n:ℝ)/2 * epsA n ≤ 0.51 + 0.76 * x := by linarith
    rw [div_mul_eq_mul_div, div_le_one (by linarith)]
    have h1 : (1 + (n:ℝ)/2 * epsA n) * (2 + 0.77 * harmonicSum ((n-1)/2)) ≤
        (1.51 + 0.76 * x) * (2 + 0.77 * x) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    nlinarith

/-- Section 4: a certificate of Lemma 4 for every order `n ≥ 300`. -/
theorem cert_ge_300 (n : ℕ) (hn : 300 ≤ n) : ∃ β : ℕ → ℝ, BetaCert n β :=
  ⟨betaA n, cert_of_scalars hn (largeScalars hn)⟩

end Whitney.Second
