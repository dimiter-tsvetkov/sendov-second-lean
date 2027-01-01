import SendovSecond.FirstCellDefs

/-! # Lemma B: the averages with a fixed node are at most `α_j`.
Note, Section 3.  The average `A_j` of a grid with step `h` whose node number `j` is `p`
is `fixed n g j p h`. -/

open Finset
namespace Sendov

/-! ## The numbers `α_j` -/

theorem alphaStep_le_one (n j : ℕ) (a : ℚ) : alphaStep n j a ≤ 1 := min_le_left _ _

theorem alphaAux_le_one (n k : ℕ) : alphaAux n k ≤ 1 := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact alphaStep_le_one _ _ _

theorem alphaN_le_one (n j : ℕ) : alphaN n j ≤ 1 := alphaAux_le_one _ _

theorem alphaStep_nonneg {n j : ℕ} (hj : j ≤ n) {a : ℚ} (ha : 0 ≤ a) : 0 ≤ alphaStep n j a := by
  have h : (j:ℚ) ≤ n := by exact_mod_cast hj
  exact le_min zero_le_one (div_nonneg (add_nonneg (div_nonneg (Nat.cast_nonneg n) (by positivity))
    (mul_nonneg (Nat.cast_nonneg j) ha)) (sub_nonneg.mpr h))

theorem alphaAux_nonneg (n k : ℕ) : 0 ≤ alphaAux n k := by
  induction k with
  | zero => exact zero_le_one
  | succ k ih => exact alphaStep_nonneg ((Nat.sub_le _ _).trans (Nat.div_le_self n 2)) ih

theorem alphaN_nonneg (n j : ℕ) : 0 ≤ alphaN n j := alphaAux_nonneg _ _

/-- `α_{n-j} = α_j`. -/
theorem alphaN_symm {n j : ℕ} (hj : j ≤ n) : alphaN n (n - j) = alphaN n j := by
  unfold alphaN
  rw [Nat.sub_sub_self hj, min_comm]

/-- `α_j = 1` for `⌊n/2⌋ ≤ j ≤ ⌈n/2⌉`. -/
theorem alphaN_mid {n j : ℕ} (h1 : n / 2 ≤ j) (h2 : n / 2 ≤ n - j) : alphaN n j = 1 := by
  unfold alphaN
  rw [Nat.sub_eq_zero_of_le (le_min h1 h2)]
  rfl

/-- The recursion (3.3). -/
theorem alphaN_rec {n j : ℕ} (hj : j < n / 2) : alphaN n j = alphaStep n j (alphaN n (j + 1)) := by
  have h1 : min j (n - j) = j := min_eq_left (by omega)
  have h2 : min (j + 1) (n - (j + 1)) = j + 1 := min_eq_left (by omega)
  unfold alphaN
  rw [h1, h2]
  obtain ⟨k, hk⟩ : ∃ k, n / 2 - j = k + 1 := ⟨n / 2 - j - 1, by omega⟩
  have hk' : n / 2 - (j + 1) = k := by omega
  have hj' : n / 2 - (k + 1) = j := by omega
  rw [hk, hk', alphaAux_succ, hj']

theorem alphaStep_cast (n j : ℕ) (a : ℚ) : ((alphaStep n j a : ℚ) : ℝ) =
    min 1 (((n:ℝ) / ((j:ℝ) + 1) + (j:ℝ) * (a:ℝ)) / ((n:ℝ) - (j:ℝ))) := by
  simp [alphaStep, Rat.cast_min]

theorem alphaN_cast_le_one (n j : ℕ) : ((alphaN n j : ℚ) : ℝ) ≤ 1 := by
  exact_mod_cast alphaN_le_one n j

theorem alphaN_cast_nonneg (n j : ℕ) : (0:ℝ) ≤ ((alphaN n j : ℚ) : ℝ) := by
  exact_mod_cast alphaN_nonneg n j

/-! ## Reflection -/

theorem lineMean_reflect (n : ℕ) (g : ℝ → ℝ) (a b : ℝ) :
    lineMean (fun t => g ((n:ℝ) - t)) a b = lineMean g ((n:ℝ) - a) ((n:ℝ) - b) := by
  unfold lineMean
  refine intervalIntegral.integral_congr fun r _ => ?_
  show g ((n:ℝ) - ray a b r) = g (ray ((n:ℝ) - a) ((n:ℝ) - b) r)
  congr 1
  unfold ray
  ring

/-- The average with the node `j` fixed for `g(n - t)` is the average with the node `n - j` fixed
for `g`, up to the sign `(-1)^n`. -/
theorem fixed_reflect {n j : ℕ} (hj : j ≤ n) (g : ℝ → ℝ) (p h : ℝ) :
    fixed n (fun t => g ((n:ℝ) - t)) (n - j) ((n:ℝ) - p) h = (-1) ^ n * fixed n g j p h := by
  unfold fixed
  rw [meanDifference_left, meanDifference_left, ← sum_range_reflect, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have e : n + 1 - 1 - i = n - i := by omega
  have s : (-1 : ℝ) ^ (n - i) = (-1) ^ n * (-1) ^ i := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi'
    rw [Nat.add_sub_cancel_left, pow_add]
    have : ((-1 : ℝ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(-1 : ℝ) ^ k) * this
  rw [e, lineMean_reflect, s, Nat.choose_symm hi', Nat.cast_sub hi', Nat.cast_sub hj]
  rw [show (n:ℝ) - ((n:ℝ) - p) = p by ring,
    show (n:ℝ) - ((n:ℝ) - p - ((n:ℝ) - j) * h + ((n:ℝ) - i) * h) = p - j * h + i * h by ring]
  ring

/-! ## The step from `j + 1` to `j` -/

/-- The step of Lemma B: a bound `a` for all averages with the node `j + 1` fixed gives the bound
`(n/(j+1) + j a)/(n-j)` for the averages with the node `j` fixed. -/
theorem fixed_step {n j : ℕ} {g : ℝ → ℝ} (H : Normalized n g) (hj : 1 ≤ j) (hjn : j + 1 ≤ n)
    {a : ℝ} (ha : ∀ q k : ℝ, Fits n (j + 1) q k → |fixed n g (j + 1) q k| ≤ a) {p h : ℝ}
    (F : Fits n j p h) :
    |fixed n g j p h| ≤ ((n:ℝ) / ((j:ℝ) + 1) + (j:ℝ) * a) / ((n:ℝ) - (j:ℝ)) := by
  have hjpos : (0:ℝ) < j := by exact_mod_cast hj
  have hj1 : (0:ℝ) < (j:ℝ) + 1 := by positivity
  have hnj : (1:ℝ) ≤ (n:ℝ) - j := by
    have : ((j + 1 : ℕ):ℝ) ≤ n := by exact_mod_cast hjn
    push_cast at this
    linarith
  have hnj0 : (0:ℝ) < (n:ℝ) - j := by linarith
  have hh := F.pos
  have hp : (j:ℝ) * h ≤ p := by linarith [F.left]
  set η := min h (p / ((j:ℝ) + 1)) with hη
  have hηh : η ≤ h := min_le_left _ _
  have hηp : ((j:ℝ) + 1) * η ≤ p := by
    have h1 := min_le_right h (p / ((j:ℝ) + 1))
    rw [le_div_iff₀ hj1] at h1
    linarith
  have hηlow : (j:ℝ) * h ≤ ((j:ℝ) + 1) * η := by
    rcases min_choice h (p / ((j:ℝ) + 1)) with e | e
    · rw [hη, e]
      nlinarith
    · rw [hη, e, mul_div_cancel₀ _ hj1.ne']
      exact hp
  have hηpos : 0 < η := by
    have h1 := mul_pos hjpos hh
    by_contra hcon
    push Not at hcon
    nlinarith
  have hright := F.right
  have hmul := mul_le_mul_of_nonneg_left hηh hnj0.le
  have hadj := avg_adjacent (τ := (j:ℝ)) H hηpos F.mem (by linarith) (by nlinarith)
  have F1 : Fits n (j + 1) p η :=
    ⟨hjn, hηpos, by push_cast; linarith, by push_cast; nlinarith⟩
  have e1 : avg n g p ((j:ℝ) + 1) η = η * fixed n g (j + 1) p η := by
    have h1 := avg_eq_fixed H.toZeroMeans F1
    push_cast at h1
    exact h1
  have hb1 := ha p η F1
  have hstep := avg_step H (⟨hh.le, F.mem, F.left, F.right⟩ : FitsR n p j h) hηpos.le hηh le_rfl
  have e0 : avg n g p j h = h * fixed n g j p h := avg_eq_fixed H.toZeroMeans F
  have hone := H.fixed_bound F
  rw [e1] at hadj
  rw [e0] at hstep
  set x := avg n g p j η
  set ψ := fixed n g (j + 1) p η
  set φ := fixed n g j p h
  set L := (1 + ((j:ℝ) + 1) * a) / ((n:ℝ) - j) with hL
  have hX : ((n:ℝ) / ((j:ℝ) + 1) + (j:ℝ) * a) / ((n:ℝ) - (j:ℝ)) = (1 + j * L) / ((j:ℝ) + 1) := by
    rw [hL]
    field_simp
    ring
  rw [hX, le_div_iff₀ hj1]
  -- `|x| ≤ η L`
  have hx : |x| ≤ η * L := by
    have h1 : ((n:ℝ) - j) * |x| = |((n:ℝ) - j) * x| := by rw [abs_mul, abs_of_pos hnj0]
    have h2 := abs_sub (((n:ℝ) - j) * x + ((j:ℝ) + 1) * (η * ψ)) (((j:ℝ) + 1) * (η * ψ))
    rw [add_sub_cancel_right] at h2
    have h3 : |((j:ℝ) + 1) * (η * ψ)| = ((j:ℝ) + 1) * η * |ψ| := by
      rw [abs_mul, abs_mul, abs_of_pos hj1, abs_of_pos hηpos, mul_assoc]
    have h4 : ((j:ℝ) + 1) * η * |ψ| ≤ ((j:ℝ) + 1) * η * a :=
      mul_le_mul_of_nonneg_left hb1 (by positivity)
    have h5 : ((n:ℝ) - j) * |x| ≤ η * (1 + ((j:ℝ) + 1) * a) := by
      rw [h1]
      linarith
    rw [hL, mul_div_assoc', le_div_iff₀ hnj0]
    linarith
  rcases le_or_gt 1 L with hL1 | hL1
  · nlinarith [abs_nonneg φ]
  · have h1 : |h * φ| = h * |φ| := by rw [abs_mul, abs_of_pos hh]
    have h2 := abs_sub_abs_le_abs_sub (h * φ) x
    have h3 : h * |φ| ≤ η * L + h - η := by linarith
    have h4 : (1 - L) * ((j:ℝ) * h) ≤ (1 - L) * (((j:ℝ) + 1) * η) :=
      mul_le_mul_of_nonneg_left hηlow (by linarith)
    have h5 : h * (|φ| * ((j:ℝ) + 1)) ≤ h * (1 + j * L) := by nlinarith
    exact le_of_mul_le_mul_left h5 hh

/-! ## Lemma B -/

theorem fixed_le_alpha_low {n : ℕ} (k : ℕ) : ∀ j : ℕ, j ≤ n / 2 → n / 2 - j = k →
    ∀ g : ℝ → ℝ, Normalized n g → ∀ p h : ℝ, Fits n j p h →
      |fixed n g j p h| ≤ ((alphaN n j : ℚ) : ℝ) := by
  induction k with
  | zero =>
    intro j hj hk g H p h F
    rw [alphaN_mid (by omega) (by omega)]
    simpa using H.fixed_bound F
  | succ k ih =>
    intro j hj hk g H p h F
    have hlt : j < n / 2 := by omega
    rw [alphaN_rec hlt, alphaStep_cast]
    refine le_min (H.fixed_bound F) ?_
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      have hn : (n:ℝ) ≠ 0 := by
        have : 0 < n := by omega
        positivity
      have e : ((n:ℝ) / (((0:ℕ):ℝ) + 1) + ((0:ℕ):ℝ) * ((alphaN n (0 + 1) : ℚ) : ℝ)) /
          ((n:ℝ) - ((0:ℕ):ℝ)) = 1 := by
        simp [hn]
      rw [e]
      exact H.fixed_bound F
    · exact fixed_step H h0 (by omega)
        (fun q k' F' => ih (j + 1) (by omega) (by omega) g H q k' F') F

/-- Lemma B: for every grid in `[0,n]` and every `j` the average of the differences with the
node number `j` fixed is at most `α_j`. -/
theorem fixed_le_alpha {n : ℕ} {g : ℝ → ℝ} (H : Normalized n g) {j : ℕ} {p h : ℝ}
    (F : Fits n j p h) : |fixed n g j p h| ≤ ((alphaN n j : ℚ) : ℝ) := by
  rcases Nat.lt_or_ge (n / 2) j with hj | hj
  · have hjn := F.index
    have F' : Fits n (n - j) ((n:ℝ) - p) h :=
      ⟨Nat.sub_le _ _, F.pos, by rw [Nat.cast_sub hjn]; linarith [F.right],
        by rw [Nat.cast_sub hjn]; linarith [F.left]⟩
    have h1 := fixed_le_alpha_low _ (n - j) (by omega) rfl _ H.reflect _ _ F'
    rw [alphaN_symm hjn, fixed_reflect hjn, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul] at h1
    exact h1
  · exact fixed_le_alpha_low _ j hj rfl g H p h F

end Sendov
