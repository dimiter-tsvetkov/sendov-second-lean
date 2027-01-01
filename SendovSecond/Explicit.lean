import SendovSecond.Theorem1

/-! # The passage from `theorem1` to the statements written with the notions of Mathlib only. -/

open Finset Set Polynomial
open scoped ENNReal
namespace Sendov

/-- `ω` bounds all `n`th differences of `f` in `[0,1]`. -/
def BoundsDiffs (n : ℕ) (f : ℝ → ℝ) (ω : ℝ) : Prop :=
  ∀ x h : ℝ, 0 < h → 0 ≤ x → x + n * h ≤ 1 →
    |∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * f (x + j * h)| ≤ ω

theorem modulus_le_of_bounds {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ} {ω : ℝ} (h : BoundsDiffs n f ω) :
    modulus n f (Icc 0 1) ≤ ENNReal.ofReal ω := by
  rw [modulus_eq_paper hn]
  refine iSup_le fun t => iSup_le fun ht => iSup_le fun x => iSup_le fun hx => iSup_le fun hx' => ?_
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (h x t ht hx hx')

theorem bounds_nonneg {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ} {ω : ℝ} (h : BoundsDiffs n f ω) : 0 ≤ ω := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (abs_nonneg _).trans (h 0 (1 / n) (by positivity) le_rfl ?_)
  rw [zero_add, mul_one_div, div_self h0.ne']

theorem modulus_finite {n : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    modulus n f (Icc 0 1) ≠ ∞ := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have h : modulus n f (Icc 0 1) ≤ ENNReal.ofReal (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * B) := by
    refine modulus_le fun x h hx => ?_
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j hj => ?_))
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left
      (hB _ (hx j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))) (Nat.cast_nonneg _)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

theorem bounds_modulus {n : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    BoundsDiffs n f (modulus n f (Icc 0 1)).toReal := by
  intro x h hh hx hx'
  have h1 : ‖diff n h f x‖ₑ ≤ modulus n f (Icc 0 1) := by
    refine le_modulus fun j hj => ⟨by positivity, ?_⟩
    have : (j : ℝ) ≤ n := by exact_mod_cast hj
    nlinarith
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_iff_le_toReal (modulus_finite hf)] at h1
  exact h1

/-- `L_n[f]` is the only polynomial of degree less than `n` with the values of `f` at `m/(n-1)`. -/
theorem interp_unique {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ} {L : ℝ[X]} (hd : L.degree < n)
    (hL : ∀ m : ℕ, m < n → L.eval ((m : ℝ) / ((n : ℝ) - 1)) = f ((m : ℝ) / ((n : ℝ) - 1))) :
    L = interp n f :=
  Lagrange.eq_interpolate_of_eval_eq _ (node_injOn hn) (by simpa using hd)
    fun m hm => hL m (Finset.mem_range.mp hm)

/-- The inequality of Theorem 1 at a point. -/
theorem theorem1_point {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {ω : ℝ}
    (hω : BoundsDiffs n f ω) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |(interp n f).eval x - (meanPoly n f).eval x| ≤ ω := by
  have h1 := (le_supDist (f := fun x => (interp n f).eval x)
    (g := fun x => (meanPoly n f).eval x) hx).trans ((theorem1 n hn).1 f hf)
  rw [one_mul] at h1
  have h2 := h1.trans (modulus_le_of_bounds (by omega) hω)
  rw [Real.eNorm_eq_ofReal_abs] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (bounds_nonneg (by omega) hω)).mp h2

/-- The sharpness of Theorem 1 at a point. -/
theorem theorem1_sharp_point {n : ℕ} (hn : 2 ≤ n) {K : ℝ} (hK : K < 1) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ ∃ x ∈ Icc (0 : ℝ) 1,
      K * (modulus n f (Icc 0 1)).toReal < |(interp n f).eval x - (meanPoly n f).eval x| := by
  by_contra hcon
  push Not at hcon
  have h1 : IsDiffBound n (ENNReal.ofReal (max K 0)) := by
    intro f hf
    refine iSup₂_le fun x hx => ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal (modulus_finite (n := n) hf),
      ← ENNReal.ofReal_mul (le_max_right K 0)]
    exact ENNReal.ofReal_le_ofReal ((hcon f hf x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left K 0) ENNReal.toReal_nonneg))
  have h2 := (theorem1 n hn).2 h1
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (le_max_right K 0)] at h2
  exact absurd h2 (not_le.mpr (max_lt hK zero_lt_one))

end Sendov
