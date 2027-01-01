import WhitneyLean.Alternation
import WhitneyLean.ThirdCore

/-!
# The third Whitney constant is at most `2 / 3`

A. Solyanik, *On the third Whitney constant*, Zenodo (2026), doi:10.5281/zenodo.25446132:
`E_2(f) ≤ (2 / 3) ω_3(f)` for every continuous function `f` on `[0, 1]`.
-/

open scoped ENNReal
open Polynomial

namespace Whitney

/-- Reduction to `ThirdBound`: a function on `[0, 1]` with `|g| ≤ a` and third differences
at most `w < 3a / 2` cannot take the values `σ a, -σ a, σ a, -σ a` in this order. -/
theorem false_of_four_points {g : ℝ → ℝ} {a w σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a)
    (hw : 2 / 3 * w < a) (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ a)
    (hd : ∀ x h : ℝ, (∀ j : ℕ, j ≤ 3 → x + j * h ∈ Set.Icc (0 : ℝ) 1) → |diff 3 h g x| ≤ w)
    {x₀ x₁ x₂ x₃ : ℝ} (h0 : 0 ≤ x₀) (h01 : x₀ ≤ x₁) (h12 : x₁ ≤ x₂) (h23 : x₂ ≤ x₃)
    (h3 : x₃ ≤ 1) (e0 : g x₀ = σ * a) (e1 : g x₁ = -(σ * a)) (e2 : g x₂ = σ * a)
    (e3 : g x₃ = -(σ * a)) : False := by
  have hσa : σ * a ≠ -(σ * a) := by
    rcases hσ with rfl | rfl
    · intro h; linarith
    · intro h; linarith
  have h01' : x₀ < x₁ := lt_of_le_of_ne h01 fun h => hσa (e0.symm.trans (h ▸ e1))
  have h12' : x₁ < x₂ := lt_of_le_of_ne h12 fun h => hσa (e2.symm.trans (h ▸ e1))
  have h23' : x₂ < x₃ := lt_of_le_of_ne h23 fun h => hσa (e2.symm.trans (h ▸ e3))
  set c := (x₃ - x₀) / 3 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hx3 : x₃ = x₀ + c * 3 := by rw [hc]; ring
  set u : ℝ → ℝ := fun t => 2 + 2 * σ * g (x₀ + c * t) / a with hu
  have hmem : ∀ t, 0 ≤ t → t ≤ 3 → x₀ + c * t ∈ Set.Icc (0 : ℝ) 1 := fun t h h' =>
    ⟨by nlinarith, by nlinarith⟩
  have hval : ∀ t, u t = 2 + 2 * (σ * g (x₀ + c * t) / a) := fun t => by
    simp only [hu]; ring
  have hs : ∀ t, 0 ≤ t → t ≤ 3 → |σ * g (x₀ + c * t) / a| ≤ 1 := fun t h h' => by
    rw [abs_div, abs_of_pos ha, div_le_one ha]
    have := hg _ (hmem t h h')
    rcases hσ with rfl | rfl <;> simpa using this
  have H : ThirdBound u := by
    refine ⟨fun t h h' => ?_, fun t h h' => ?_, ?_⟩
    · rw [hval]; linarith [(abs_le.mp (hs t h h')).1]
    · rw [hval]; linarith [(abs_le.mp (hs t h h')).2]
    · intro t₀ t₁ t₂ t₃ ht0 ht0' ht3 ht3' hs1 hs2
      have r1 : t₁ = t₀ + (t₃ - t₀) / 3 := by linarith
      have r2 : t₂ = t₀ + 2 * ((t₃ - t₀) / 3) := by linarith
      have key : |diff 3 (c * ((t₃ - t₀) / 3)) g (x₀ + c * t₀)| ≤ w := by
        refine hd _ _ fun j hj => ?_
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        have hj3 : (j : ℝ) ≤ 3 := by exact_mod_cast hj
        have := hmem (t₀ + j * ((t₃ - t₀) / 3)) (by nlinarith) (by nlinarith)
        convert this using 1
        ring
      have hexp : diff 3 (c * ((t₃ - t₀) / 3)) g (x₀ + c * t₀) =
          g (x₀ + c * t₀) - 3 * g (x₀ + c * t₁) + 3 * g (x₀ + c * t₂) - g (x₀ + c * t₃) := by
        rw [r1, r2]
        simp only [diff, Finset.sum_range_succ, Finset.sum_range_zero]
        have c1 : (Nat.choose 3 1 : ℝ) = 3 := by norm_num [Nat.choose]
        have c2 : (Nat.choose 3 2 : ℝ) = 3 := by norm_num [Nat.choose]
        rw [c1, c2]
        push_cast
        have q0 : x₀ + c * t₀ + 0 * (c * ((t₃ - t₀) / 3)) = x₀ + c * t₀ := by ring
        have q1 : x₀ + c * t₀ + 1 * (c * ((t₃ - t₀) / 3)) =
          x₀ + c * (t₀ + (t₃ - t₀) / 3) := by ring
        have q2 : x₀ + c * t₀ + 2 * (c * ((t₃ - t₀) / 3)) =
          x₀ + c * (t₀ + 2 * ((t₃ - t₀) / 3)) := by ring
        have q3 : x₀ + c * t₀ + 3 * (c * ((t₃ - t₀) / 3)) = x₀ + c * t₃ := by ring
        rw [q0, q1, q2, q3]
        simp
        ring
      rw [hexp] at key
      set y₀ := g (x₀ + c * t₀)
      set y₁ := g (x₀ + c * t₁)
      set y₂ := g (x₀ + c * t₂)
      set y₃ := g (x₀ + c * t₃)
      have key2 : σ * (y₀ - 3 * y₁ + 3 * y₂ - y₃) ≤ 3 / 2 * a := by
        have := abs_le.mp key
        rcases hσ with rfl | rfl <;> linarith [this.1, this.2]
      rw [hval, hval, hval, hval]
      have key3 : σ * y₀ / a - 3 * (σ * y₁ / a) + 3 * (σ * y₂ / a) - σ * y₃ / a ≤ 3 / 2 := by
        have : σ * y₀ / a - 3 * (σ * y₁ / a) + 3 * (σ * y₂ / a) - σ * y₃ / a =
            σ * (y₀ - 3 * y₁ + 3 * y₂ - y₃) / a := by ring
        rw [this, div_le_iff₀ ha]
        exact key2
      linarith
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hplus : σ * (σ * a) / a = 1 := by
    rw [← mul_assoc, hσσ, one_mul, div_self ha.ne']
  have hminus : σ * (-(σ * a)) / a = -1 := by
    rw [mul_neg, ← mul_assoc, hσσ, one_mul, neg_div, div_self ha.ne']
  have hback : ∀ x, x₀ + c * ((x - x₀) / c) = x := fun x => by
    field_simp
    ring
  refine H.false_of_alternation (p := (x₁ - x₀) / c) (q := (x₂ - x₀) / c)
    (div_pos (by linarith) hc0) (div_lt_div_of_pos_right (by linarith) hc0)
    ((div_lt_iff₀ hc0).mpr (by linarith)) ?_ ?_ ?_ ?_
  · rw [hval, mul_zero, add_zero, e0, hplus]; norm_num
  · rw [hval, hback, e1, hminus]; norm_num
  · rw [hval, hback, e2, hplus]; norm_num
  · rw [hval, ← hx3, e3, hminus]; norm_num

/-- `E_2(f) ≤ (2 / 3) ω_3(f)` for every continuous `f` on `[0, 1]`. -/
theorem isWhitneyBound_three : IsWhitneyBound 3 (Set.Icc 0 1) (2 / 3) := by
  intro f hf hω
  obtain ⟨P, hP, htop, hPa, hbest⟩ := exists_best_polynomial 3 hf
  set a := (bestApprox 3 f (Set.Icc 0 1)).toReal with ha
  set w := (modulus 3 f (Set.Icc 0 1)).toReal with hw
  have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
  by_contra hcon
  have hlt : 2 / 3 * w < a := by
    have h1 := (ENNReal.toReal_lt_toReal
      (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) hω) htop).mpr
      (not_le.mp hcon)
    rw [ENNReal.toReal_mul, ENNReal.toReal_div] at h1
    simpa using h1
  have ha0 : 0 < a := by linarith
  have hd : ∀ x h : ℝ, (∀ j : ℕ, j ≤ 3 → x + j * h ∈ Set.Icc (0 : ℝ) 1) →
      |diff 3 h (fun t => f t - P.eval t) x| ≤ w := by
    intro x h hx
    rw [diff_sub_polynomial 3 h x f hP]
    have := le_modulus (f := f) hx
    rw [Real.eNorm_eq_ofReal_abs] at this
    exact (ENNReal.ofReal_le_iff_le_toReal hω).mp this
  rcases alternation isCompact_Icc (by norm_num) hf hP ha0 (l := -1)
    (fun x hx => by linarith [hx.1]) hPa hbest with h | h
  · obtain ⟨x₀, h0, -, x₁, h1, h01, x₂, h2, h12, x₃, h3, h23, -⟩ := h
    exact false_of_four_points (σ := 1) (Or.inl rfl) ha0 hlt hPa hd h0.1.1 h01 h12 h23 h3.1.2
      (by simpa using h0.2) (by simpa using h1.2) (by simpa using h2.2) (by simpa using h3.2)
  · obtain ⟨x₀, h0, -, x₁, h1, h01, x₂, h2, h12, x₃, h3, h23, -⟩ := h
    exact false_of_four_points (σ := -1) (Or.inr rfl) ha0 hlt hPa hd h0.1.1 h01 h12 h23 h3.1.2
      (by simpa using h0.2) (by simpa using h1.2) (by simpa using h2.2) (by simpa using h3.2)

/-- **The third Whitney constant is at most `2 / 3`.** -/
theorem W_three_le : W 3 ≤ 2 / 3 := whitneyConst_le isWhitneyBound_three

/-- The same bound for Beurling's constant of the third order. -/
theorem WStar_three_le : WStar 3 ≤ 2 / 3 := (WStar_le_W 3).trans W_three_le

end Whitney
