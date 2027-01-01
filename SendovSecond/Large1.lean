import SendovSecond.Finite5

/-! # The orders `n ≥ 300`, part 1: the pointwise bounds and the numbers `β_m`.
Paper: Section 4, "The bounds".
Differences: no decay near the right end, the chord bound `1+(2j-n)/(n+1)` instead of `4/3`,
the constant `9/n` in both places. -/

open Finset Set Polynomial
open scoped ENNReal
namespace Whitney.Second
open Kryakin

variable {n : ℕ} {g : ℝ → ℝ}

/-- From Lemma 3: `P_0 ≤ 8.5/n` for `t ≤ n/4+1`, `n ≥ 300`. -/
theorem P0_small (hn : 300 ≤ n) (H : Normalized n g) {t τ θ : ℝ} (h : Lemma2Hyp n t τ θ)
    (h1 : t - 1 < τ) (h2 : τ ≤ t) (ht : t ≤ (n:ℝ)/4 + 1) : Pstep n g t τ 0 ≤ 8.5/n := by
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  have hd : (n:ℝ)/2 - 2 ≤ (n:ℝ) - 2*t := by linarith
  have hd0 : (0:ℝ) < (n:ℝ) - 2*t := by linarith
  have h3 := lemma3 H h h1 h2 hd0
  set d := (n:ℝ) - 2*t
  have e1 : 4/d ≤ 8/((n:ℝ)-4) := by
    rw [div_le_div_iff₀ hd0 (by linarith)]
    linarith
  have e2 : Real.exp (-(d*(d-4))/(6*n)) ≤ Real.exp (-((n:ℝ)/24 - 2/3)) := by
    rw [Real.exp_le_exp, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show (n:ℝ)/2 - 6 ≤ d - 4 by linarith)
      (show (0:ℝ) ≤ (n:ℝ)/2 - 2 by linarith),
      mul_le_mul_of_nonneg_right hd (show (0:ℝ) ≤ d - 4 by linarith)]
  have e3 : Real.exp (-((n:ℝ)/24 - 2/3)) ≤ 0.16/n := by
    set y := (n:ℝ)/24 - 2/3 with hy
    have hz : (1.98:ℝ) ≤ y/12 + 1 := by rw [hy]; linarith
    have hexp : (y/12 + 1)^12 ≤ Real.exp y := by
      have := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp (y/12)) 12
      rwa [← Real.exp_natCast_mul, show ((12:ℕ):ℝ) * (y/12) = y by push_cast; ring] at this
    have hpow : (1.98:ℝ)^11 * (y/12 + 1) ≤ (y/12 + 1)^12 := by
      rw [pow_succ (y/12+1) 11]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hz 11) (by linarith)
    have hbig : 6.3 * (n:ℝ) ≤ Real.exp y := by
      refine le_trans ?_ (hpow.trans hexp)
      have : (1830:ℝ) ≤ 1.98^11 := by norm_num
      have h4 : (n:ℝ)/288 ≤ y/12 + 1 := by rw [hy]; linarith
      nlinarith
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos y) (by linarith)]
    nlinarith
  have e4 : 8/((n:ℝ)-4) + 0.16/n ≤ 8.5/n := by
    rw [div_add_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by nlinarith) (by linarith)]
    nlinarith
  linarith

/-- `α ≤ 1/(n+1)` for `m ≤ N/2`. -/
theorem alpha_le {m : ℕ} (hm : 1 ≤ m) (hm2 : 2*m + 1 ≤ n) :
    0 ≤ alphaM n m ∧ alphaM n m ≤ 1/((n:ℝ)+1) := by
  have hn : (2:ℝ)*m + 1 ≤ n := by exact_mod_cast hm2
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hN : (0:ℝ) < (n:ℝ) - 1 := by linarith
  have hd : (0:ℝ) < (n:ℝ) - m := by linarith
  unfold alphaM
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (mul_pos hN hd) (by linarith)]
  nlinarith

/-- The weights `κ_j ρ_j`. -/
noncomputable def Wj (n j : ℕ) : ℝ :=
  if j = 0 then 1 else if j ≤ n/4 then 1/((j:ℝ)+1) + 9/n
  else if 2*j ≤ n then 1 else 1 + (2*(j:ℝ) - n)/((n:ℝ)+1)

/-- The bound of `|A_m|`. -/
noncomputable def Abm (n m : ℕ) : ℝ := if m ≤ n/4 then 1/((m:ℝ)+1) + 9/n else 1

theorem avg_le_Abm (hn : 300 ≤ n) (H : Normalized n g) {m : ℕ} (hm : 1 ≤ m) (hm2 : 2*m + 1 ≤ n) :
    |avg n g (tnode n m) m (thetaM n m)| ≤ thetaM n m * Abm n m := by
  have hm' : m + 2 ≤ n := by omega
  have hθ := (tnode_fits hm hm').pos
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold Abm
  split_ifs with hl
  · have hl' : (m:ℝ)*4 ≤ n := by exact_mod_cast (Nat.le_div_iff_mul_le (by norm_num)).mp hl
    have hyp := lemma2Hyp_tnode hm hm2 hm'
    have hα := alpha_le (n := n) hm hm2
    have hθ1 : (17:ℝ)/18 ≤ thetaM n m := by
      unfold thetaM
      have : 1/((n:ℝ)+1) ≤ 1/18 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      linarith [hα.2]
    have ht : tnode n m = m + (m:ℝ)/((n:ℝ)-1) := by
      unfold tnode
      have : (n:ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    have hfrac : (0:ℝ) ≤ (m:ℝ)/((n:ℝ)-1) ∧ (m:ℝ)/((n:ℝ)-1) < 1 := by
      constructor
      · exact div_nonneg (by linarith) (by linarith)
      · rw [div_lt_one (by linarith)]
        linarith
    have hP := P0_small hn H hyp (by rw [ht]; linarith [hfrac.2]) (by rw [ht]; linarith [hfrac.1])
      (by rw [ht]; linarith [hfrac.2])
    have hfirst := lemma2_first H hyp
    have hr : rstep (tnode n m) m 1 = tnode n m / ((m:ℝ)+1) := by simp [rstep]
    have hP' : Pstep n g (tnode n m) m 0 = |avg n g (tnode n m) m (tnode n m / ((m:ℝ)+1))| := by
      simp [Pstep, rstep]
    have hleft := hyp.left
    have hmpos : (0:ℝ) < (m:ℝ) + 1 := by linarith
    have a1 : (8.5:ℝ)/n ≤ thetaM n m * (9/n) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right (by linarith)]
      linarith
    have a2 : thetaM n m - tnode n m / ((m:ℝ)+1) ≤ thetaM n m * (1/((m:ℝ)+1)) := by
      rw [mul_one_div, sub_le_iff_le_add, ← add_div, le_div_iff₀ hmpos]
      linarith
    rw [hr] at hfirst
    rw [mul_add]
    linarith
  · have hA := (lemma1c H hm hm').1
    have e : |avg n g (tnode n m) m (thetaM n m)| = thetaM n m * |AM n m g| := by
      unfold AM
      rw [abs_mul, abs_inv, abs_of_pos hθ, mul_inv_cancel_left₀ hθ.ne']
    rw [e]
    exact mul_le_mul_of_nonneg_left hA hθ.le

/-- `u block block ≤ u` when the lower index is at most half. -/
theorem prod_le_u {j : ℕ} (hj : 2*j ≤ n) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    u * block 0 j u * block 0 (n-j) (-u) ≤ u := by
  obtain ⟨k, hk⟩ : ∃ k, n - j = j + k := ⟨n - 2*j, by omega⟩
  have hn1 := block_nonneg 0 j (w := u) (by linarith)
  have hn2 := block_nonneg 0 j (w := -u) (by linarith)
  have hn3 := block_nonneg j k (w := -u) (by linarith)
  have hd := block_diagonal j (w := u) (by rw [abs_of_nonneg hu]; exact hu')
  have hb := block_drop j k hu hu'
  rw [hk, block_split]
  have h1 : block 0 j u * block 0 j (-u) * block j k (-u) ≤ 1 * 1 :=
    mul_le_mul hd hb hn3 (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left h1 hu]

/-- (pj): `|p_j| ≤ κ_j ρ_j u_j`, `u_j = (n-j) α`, for `m ≤ N/2`, `n ≥ 300`. -/
theorem pM_le (hn : 300 ≤ n) (H : Normalized n g) {m j : ℕ} (hm : 1 ≤ m) (hm2 : 2*m + 1 ≤ n)
    (hj : j < n) : |pM n m g j| ≤ Wj n j * (((n:ℝ) - j) * alphaM n m) := by
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  have hjr : (j:ℝ) + 1 ≤ n := by exact_mod_cast (show j + 1 ≤ n by omega)
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  obtain ⟨hα0, hα1⟩ := alpha_le (n := n) hm hm2
  set u := ((n:ℝ) - j) * alphaM n m with hu
  have hu0 : 0 ≤ u := mul_nonneg (by linarith) hα0
  have hu1 : u ≤ 1 := by
    have h1 : u ≤ (n:ℝ) * (1/((n:ℝ)+1)) :=
      mul_le_mul (by linarith) hα1 hα0 (by linarith)
    have h2 : (n:ℝ) * (1/((n:ℝ)+1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith)]
      linarith
    linarith
  have hp : |pM n m g j| = (n.choose j : ℝ) * |prim g ((j:ℝ) + u)| := by
    unfold pM zM
    rw [abs_mul, coeff_abs]
  have hw := H.weighted_prim (j := j) (m := n - j) (by omega) (by omega) hu0 hu1 (by linarith)
  unfold Wj
  split_ifs with h0 hl h2
  · -- j = 0
    subst h0
    have := prod_le_u (n := n) (j := 0) (by omega) hu0 hu1
    rw [hp, one_mul]
    exact hw.trans this
  · -- 1 ≤ j ≤ n/4
    have hl' : (j:ℝ)*4 ≤ n := by exact_mod_cast (Nat.le_div_iff_mul_le (by norm_num)).mp hl
    have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    have hzmem : (j:ℝ) + u ∈ Set.Icc (0:ℝ) n := ⟨by linarith, by linarith⟩
    have hex := prim_exact H (show j ≤ n by omega) hzmem
    have hyp : Lemma2Hyp n ((j:ℝ) + u) ((j:ℝ) + u) 1 := lemma2Hyp_self (by linarith) (by linarith)
    have hP := P0_small hn H hyp (by linarith) le_rfl (by linarith)
    have hfirst := lemma2_first H hyp
    have hr : rstep ((j:ℝ) + u) ((j:ℝ) + u) 1 = ((j:ℝ) + u) / ((j:ℝ) + u + 1) := by simp [rstep]
    rw [hr] at hfirst
    have hdec : |avg n g ((j:ℝ) + u) ((j:ℝ) + u) 1| ≤ 1/((j:ℝ)+1) + 9/n := by
      have a1 : 1 - ((j:ℝ) + u) / ((j:ℝ) + u + 1) = 1/((j:ℝ) + u + 1) := by
        have : (j:ℝ) + u + 1 ≠ 0 := by linarith
        field_simp
        ring
      have a2 : 1/((j:ℝ) + u + 1) ≤ 1/((j:ℝ)+1) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      have a3 : (8.5:ℝ)/n ≤ 9/n := by
        rw [div_le_div_iff_of_pos_right (by linarith)]
        norm_num
      linarith
    have hprod : |u| * |block 0 j u| * |block 0 (n-j) (-u)| ≤ u := by
      rw [abs_of_nonneg hu0, abs_of_nonneg (block_nonneg 0 j (by linarith)),
        abs_of_nonneg (block_nonneg 0 (n-j) (by linarith))]
      exact prod_le_u (by omega) hu0 hu1
    rw [hp, hex, mul_comm (1/((j:ℝ)+1) + 9/n)]
    exact mul_le_mul hprod hdec (abs_nonneg _) hu0
  · -- n/4 < j ≤ n/2
    rw [hp, one_mul]
    exact hw.trans (prod_le_u h2 hu0 hu1)
  · -- 2j > n
    have h := pr_high H hj (by omega) hu0 hu1
    rw [hp]
    refine h.trans ?_
    have hc1 : ((2*j - n : ℕ):ℝ) = 2*(j:ℝ) - n := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hc2 : ((n - j : ℕ):ℝ) = (n:ℝ) - j := Nat.cast_sub (by omega)
    rw [hc1, hc2]
    have hpos : (0:ℝ) ≤ 2*(j:ℝ) - n := by
      have : (n:ℝ) ≤ 2*j := by exact_mod_cast (show n ≤ 2*j by omega)
      linarith
    have hq : (0:ℝ) < (n:ℝ) - j + 1 := by linarith
    have a1 : u / ((n:ℝ) - j + 1) ≤ 1/((n:ℝ)+1) := by
      rw [div_le_iff₀ hq]
      have : alphaM n m * ((n:ℝ) - j) ≤ 1/((n:ℝ)+1) * ((n:ℝ) - j + 1) :=
        mul_le_mul hα1 (by linarith) (by linarith) (by positivity)
      rw [hu]
      linarith
    have a2 : (2*(j:ℝ) - n) * u / ((n:ℝ) - j + 1) ≤ (2*(j:ℝ) - n)/((n:ℝ)+1) := by
      rw [mul_div_assoc, div_eq_mul_one_div (2*(j:ℝ) - n) ((n:ℝ)+1)]
      exact mul_le_mul_of_nonneg_left a1 hpos
    have a3 : u * (1 - u^2) ≤ u := by nlinarith [sq_nonneg u]
    have a4 : (0:ℝ) ≤ 1 + (2*(j:ℝ) - n) * u / ((n:ℝ) - j + 1) := by
      have : 0 ≤ (2*(j:ℝ) - n) * u / ((n:ℝ) - j + 1) := div_nonneg (mul_nonneg hpos hu0) hq.le
      linarith
    calc u * (1 - u^2) * (1 + (2*(j:ℝ) - n) * u / ((n:ℝ) - j + 1))
        ≤ u * (1 + (2*(j:ℝ) - n) * u / ((n:ℝ) - j + 1)) := mul_le_mul_of_nonneg_right a3 a4
      _ ≤ u * (1 + (2*(j:ℝ) - n)/((n:ℝ)+1)) := mul_le_mul_of_nonneg_left (by linarith) hu0
      _ = _ := mul_comm _ _

end Whitney.Second
