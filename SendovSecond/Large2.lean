import SendovSecond.Large1

/-! # The orders `n ≥ 300`, part 2: the numbers `β_m` and the bound `C(N,m)|g(t_m)| ≤ β_m`.
-/

open Finset Set Polynomial
open scoped ENNReal
namespace Whitney.Second
open Kryakin

variable {n : ℕ} {g : ℝ → ℝ}

/-- The term with index `j` of `T_m`. -/
noncomputable def Tterm (n m j : ℕ) : ℝ :=
  if j = m then (1 - (m:ℝ)/n) * (harmonicSum (n-m) - harmonicSum m) * Wj n m
  else (1 - (j:ℝ)/n) * Wj n j / |(j:ℝ) - m|

/-- `T_m` of (em). -/
noncomputable def Tm (n m : ℕ) : ℝ := ∑ j ∈ Finset.range n, Tterm n m j

/-- `e_m = (n-m)/(n(N-m)) T_m`. -/
noncomputable def em (n m : ℕ) : ℝ := ((n:ℝ) - m) / (n * ((n:ℝ) - 1 - m)) * Tm n m

/-- `a_m = (1/m - 1/n) Ab_m`. -/
noncomputable def am (n m : ℕ) : ℝ := (1/(m:ℝ) - 1/n) * Abm n m

/-- `β_m = m (a_m + e_m)` for `m ≤ N/2`. -/
noncomputable def betaA0 (n m : ℕ) : ℝ := m * (am n m + em n m)

/-- `β_m = β_{N-m}`, `β_N = 1`. -/
noncomputable def betaA (n m : ℕ) : ℝ := if m = n-1 then 1 else betaA0 n (min m (n-1-m))

theorem betaA0_bound (hn : 300 ≤ n) (H : Normalized n g) {m : ℕ} (hm : 1 ≤ m) (hm2 : 2*m + 1 ≤ n) :
    ((n-1).choose m : ℝ) * |g (tnode n m)| ≤ betaA0 n m := by
  have hm' : m + 2 ≤ n := by omega
  have hθ := (tnode_fits hm hm').pos
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmn : (2:ℝ)*m + 1 ≤ n := by exact_mod_cast hm2
  have hgm := gm_sum H hm hm'
  have hA := avg_le_Abm hn H hm hm2
  have hcoef : (0:ℝ) ≤ (1 - (m:ℝ)/n) * (thetaM n m)⁻¹ := by
    refine mul_nonneg ?_ (inv_pos.mpr hθ).le
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hK : (1 - (m:ℝ)/n) * (thetaM n m)⁻¹ * alphaM n m =
      m * (((n:ℝ) - m) / (n * ((n:ℝ) - 1 - m))) / n := by
    have a1 : (n:ℝ) - 1 ≠ 0 := by linarith
    have a2 : (n:ℝ) - m ≠ 0 := by linarith
    have a3 : (n:ℝ) - 1 - m ≠ 0 := by linarith
    have hθeq : thetaM n m = n * ((n:ℝ) - 1 - m) / (((n:ℝ) - 1) * ((n:ℝ) - m)) := by
      unfold thetaM alphaM
      field_simp
      ring
    have hn0 : (n:ℝ) ≠ 0 := by linarith
    rw [hθeq]
    unfold alphaM
    field_simp
  have hdH : |harmonicSum (n-m) - harmonicSum m| = harmonicSum (n-m) - harmonicSum m :=
    abs_of_nonneg (sub_nonneg.mpr (harmonic_mono (by omega)))
  have hterm : ∀ j ∈ Finset.range n, (1 - (m:ℝ)/n) * (thetaM n m)⁻¹ * tauJ n m g j ≤
      m * (((n:ℝ) - m) / (n * ((n:ℝ) - 1 - m)) * Tterm n m j) := by
    intro j hj
    have hjn := Finset.mem_range.mp hj
    have hp := pM_le hn H hm hm2 hjn
    have hjr : (j:ℝ) + 1 ≤ n := by exact_mod_cast (show j + 1 ≤ n by omega)
    have hn0 : (n:ℝ) ≠ 0 := by linarith
    have key : ∀ X : ℝ, (1 - (m:ℝ)/n) * (thetaM n m)⁻¹ * (Wj n j * (((n:ℝ) - j) * alphaM n m) * X) =
        m * (((n:ℝ) - m) / (n * ((n:ℝ) - 1 - m)) * ((1 - (j:ℝ)/n) * Wj n j * X)) := by
      intro X
      calc (1 - (m:ℝ)/n) * (thetaM n m)⁻¹ * (Wj n j * (((n:ℝ) - j) * alphaM n m) * X)
          = ((1 - (m:ℝ)/n) * (thetaM n m)⁻¹ * alphaM n m) * (Wj n j * ((n:ℝ) - j) * X) := by ring
        _ = _ := by
          rw [hK]
          field_simp
    unfold tauJ Tterm
    by_cases hjm : j = m
    · subst hjm
      simp only [↓reduceIte]
      rw [hdH]
      have e := key (harmonicSum (n-j) - harmonicSum j)
      have hle : (harmonicSum (n-j) - harmonicSum j) * |pM n j g j| ≤
          Wj n j * (((n:ℝ) - j) * alphaM n j) * (harmonicSum (n-j) - harmonicSum j) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr (harmonic_mono (by omega)))
      refine (mul_le_mul_of_nonneg_left hle hcoef).trans (le_of_eq ?_)
      rw [e]
      ring
    · simp only [hjm, ↓reduceIte]
      have e := key (1 / |(j:ℝ) - m|)
      have hle : |pM n m g j| / |(j:ℝ) - m| ≤
          Wj n j * (((n:ℝ) - j) * alphaM n m) * (1 / |(j:ℝ) - m|) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right hp (abs_nonneg _)
      refine (mul_le_mul_of_nonneg_left hle hcoef).trans (le_of_eq ?_)
      rw [e]
      ring
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hfirst : (1 - (m:ℝ)/n) * (thetaM n m)⁻¹ * |avg n g (tnode n m) m (thetaM n m)| ≤
      m * am n m := by
    refine (mul_le_mul_of_nonneg_left hA hcoef).trans (le_of_eq ?_)
    unfold am
    have : (m:ℝ) ≠ 0 := by linarith
    have : (n:ℝ) ≠ 0 := by linarith
    field_simp
  refine hgm.trans ?_
  rw [mul_add]
  unfold betaA0 em Tm
  rw [mul_add]
  exact add_le_add hfirst hsum

/-- The requirement of Lemma 4 for the numbers `β_m`. -/
theorem betaA_bound (hn : 300 ≤ n) (H : Normalized n g) {m : ℕ} (hm : 1 ≤ m) (hm' : m + 2 ≤ n) :
    ((n-1).choose m : ℝ) * |g (tnode n m)| ≤ betaA n m := by
  have hne : m ≠ n - 1 := by omega
  unfold betaA
  simp only [hne, ↓reduceIte]
  rcases le_total m (n-1-m) with h | h
  · rw [Nat.min_eq_left h]
    exact betaA0_bound hn H hm (by omega)
  · rw [Nat.min_eq_right h]
    have h1 := betaA0_bound hn H.reflect (m := n-1-m) (by omega) (by omega)
    rw [tnode_reflect (by omega) (by omega)] at h1
    rw [Nat.choose_symm (by omega)] at h1
    simpa using h1

end Whitney.Second
