import SendovSecond.Sharp

/-! # Lemma 3.
Paper: Lemma 3. -/

open Finset Set Polynomial
open scoped ENNReal
namespace Whitney.Second
open Kryakin

variable {n : ℕ} {g : ℝ → ℝ}

/-- One step in the proof of Lemma 3: (rec) divided by `n-τ-i`, in the form
`(2n+d) P_i ≤ (2n-d) P_{i+1} + 8` for `i+1 ≤ d/4`, where `d = n-2t`. -/
theorem lemma3_step (H : Normalized n g) {t τ θ : ℝ} (h : Lemma2Hyp n t τ θ)
    (h1 : t - 1 < τ) (h2 : τ ≤ t) (i : ℕ) (hi : (i:ℝ) + 1 ≤ ((n:ℝ) - 2*t)/4) :
    (2*(n:ℝ) + ((n:ℝ) - 2*t)) * Pstep n g t τ i ≤
      (2*(n:ℝ) - ((n:ℝ) - 2*t)) * Pstep n g t τ (i+1) + 8 := by
  have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have ht := h.t_pos
  have htn := h.t_lt
  have hτ := h.tau_nonneg
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = τ + i + 1 := ⟨_, rfl⟩
  have hApos : 0 < A := by linarith
  have hA0 := hApos.ne'
  have hA1 : A + 1 ≠ 0 := by linarith
  have e1 : rstep t τ (i+1) = t / A := by
    rw [hA]
    unfold rstep
    rw [Nat.cast_succ, ← add_assoc]
  have e2 : rstep t τ (i+2) = t / (A + 1) := by
    rw [hA]
    unfold rstep
    congr 1
    push_cast
    ring
  have hrec := (lemma2_rec H h i).2 (by linarith)
  rw [e1, e2, ← hA] at hrec
  have hP0 : 0 ≤ Pstep n g t τ i := abs_nonneg _
  have hP1 : 0 ≤ Pstep n g t τ (i+1) := abs_nonneg _
  have hr1 : t / A ≤ 1 := by
    rw [div_le_one hApos]
    linarith
  have hr2 : A * (t / A - t / (A+1)) ≤ 1 := by
    have e : A * (t / A - t / (A+1)) = t / (A + 1) := by
      field_simp
      ring
    rw [e, div_le_one (by linarith)]
    linarith
  have hD : (2*(n:ℝ) + ((n:ℝ) - 2*t))/4 ≤ (n:ℝ) - τ - i := by linarith
  have hA' : A ≤ (2*(n:ℝ) - ((n:ℝ) - 2*t))/4 := by linarith
  have h3 := mul_le_mul_of_nonneg_right hD hP0
  have h4 := mul_le_mul_of_nonneg_right hA' hP1
  nlinarith

/-- Lemma 3. -/
theorem lemma3 (H : Normalized n g) {t τ θ : ℝ} (h : Lemma2Hyp n t τ θ)
    (h1 : t - 1 < τ) (h2 : τ ≤ t) (hd : 0 < (n:ℝ) - 2*t) :
    Pstep n g t τ 0 ≤ 4/((n:ℝ) - 2*t) +
      Real.exp (-(((n:ℝ) - 2*t) * (((n:ℝ) - 2*t) - 4)) / (6 * n)) := by
  obtain ⟨d, hdd⟩ : ∃ d : ℝ, d = (n:ℝ) - 2*t := ⟨_, rfl⟩
  rw [← hdd] at hd ⊢
  have ht := h.t_pos
  have hn : (0:ℝ) < n := by linarith [h.t_lt]
  have hdn : d < n := by linarith
  have hP1 : ∀ i : ℕ, Pstep n g t τ i ≤ 1 := by
    intro i
    have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
    refine (lemma2_rec H h i).1.trans ?_
    unfold rstep
    push_cast
    rw [div_le_one (by linarith [h.tau_nonneg])]
    linarith
  rcases lt_or_ge d 4 with h4 | h4
  · have h5 : 1 < 4 / d := by
      rw [lt_div_iff₀ hd]
      linarith
    linarith [hP1 0, Real.exp_pos (-(d * (d - 4)) / (6 * n))]
  · obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌊d/4⌋₊ := ⟨_, rfl⟩
    have hJle : (J:ℝ) ≤ d/4 := by rw [hJ]; exact Nat.floor_le (by positivity)
    have hJgt : d/4 < (J:ℝ) + 1 := by rw [hJ]; exact Nat.lt_floor_add_one _
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (2*(n:ℝ) - d)/(2*n + d) := ⟨_, rfl⟩
    have h2nd : (0:ℝ) < 2*n + d := by linarith
    have hq0 : 0 ≤ q := by rw [hq]; exact div_nonneg (by linarith) h2nd.le
    have hstep : ∀ i : ℕ, i < J →
        Pstep n g t τ i - 4/d ≤ q * (Pstep n g t τ (i+1) - 4/d) := by
      intro i hi
      have hi' : (i:ℝ) + 1 ≤ J := by exact_mod_cast hi
      have hs := lemma3_step H h h1 h2 i (by rw [← hdd]; linarith)
      rw [← hdd] at hs
      rw [hq, div_mul_eq_mul_div, le_div_iff₀ h2nd]
      have e : (4:ℝ)/d * d = 4 := by field_simp
      nlinarith
    have hind : ∀ k i : ℕ, i + k = J → Pstep n g t τ i - 4/d ≤ q^k := by
      intro k
      induction k with
      | zero =>
        intro i _
        have h5 : 0 < 4/d := by positivity
        rw [pow_zero]
        linarith [hP1 i]
      | succ k ih =>
        intro i hi
        have h3 := hstep i (by omega)
        have h4' := ih (i+1) (by omega)
        calc Pstep n g t τ i - 4/d ≤ q * (Pstep n g t τ (i+1) - 4/d) := h3
          _ ≤ q * q^k := mul_le_mul_of_nonneg_left h4' hq0
          _ = q^(k+1) := by ring
    have h0 := hind J 0 (by omega)
    have hqe : q ≤ Real.exp (-(2*d)/(2*n+d)) := by
      have h5 := Real.add_one_le_exp (-(2*d)/(2*n+d))
      have e : q = -(2*d)/(2*n+d) + 1 := by
        rw [hq]
        field_simp
        ring
      rw [e]
      exact h5
    have hpow : q^J ≤ Real.exp (-(d*(d-4))/(6*n)) := by
      calc q^J ≤ (Real.exp (-(2*d)/(2*n+d)))^J := pow_le_pow_left₀ hq0 hqe J
        _ = Real.exp (J * (-(2*d)/(2*n+d))) := (Real.exp_natCast_mul _ _).symm
        _ ≤ Real.exp (-(d*(d-4))/(6*n)) := by
          rw [Real.exp_le_exp, show (J:ℝ) * (-(2*d)/(2*n+d)) = -(2*d*J)/(2*n+d) by ring,
            div_le_div_iff₀ h2nd (by positivity)]
          have hJ0 : (0:ℝ) ≤ J := Nat.cast_nonneg J
          have hA : 3*d*n*(d-4) ≤ 3*d*n*(4*J) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have hB : d*(d-4)*(2*n+d) ≤ d*(d-4)*(3*n) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hd.le (by linarith))
          nlinarith
    linarith

end Whitney.Second
