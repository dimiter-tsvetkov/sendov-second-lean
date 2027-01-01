import WhitneyLean.Difference
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Normed.Field.Basic

/-!
# The `n`th modulus of continuity

`modulus n f I` is the supremum of `|diff n h f x|` over all arithmetic
progressions `x, x + h, …, x + n * h` contained in `I`. The values lie in
`[0, ∞]`, so the definition needs no assumption on `f`.
-/

open scoped ENNReal
open Polynomial

namespace Whitney

/-- The `n`th modulus of continuity of `f` on the whole set `I`. -/
noncomputable def modulus (n : ℕ) (f : ℝ → ℝ) (I : Set ℝ) : ℝ≥0∞ :=
  ⨆ (x : ℝ) (h : ℝ) (_ : ∀ j : ℕ, j ≤ n → x + j * h ∈ I), ‖diff n h f x‖ₑ

variable {n : ℕ} {f g : ℝ → ℝ} {I J : Set ℝ}

theorem le_modulus {x h : ℝ} (hx : ∀ j : ℕ, j ≤ n → x + j * h ∈ I) :
    ‖diff n h f x‖ₑ ≤ modulus n f I :=
  le_iSup_of_le x (le_iSup_of_le h (le_iSup_of_le hx le_rfl))

theorem modulus_le_iff {K : ℝ≥0∞} :
    modulus n f I ≤ K ↔
      ∀ x h : ℝ, (∀ j : ℕ, j ≤ n → x + j * h ∈ I) → ‖diff n h f x‖ₑ ≤ K := by
  simp only [modulus, iSup_le_iff]

theorem modulus_mono (hIJ : I ⊆ J) : modulus n f I ≤ modulus n f J :=
  modulus_le_iff.mpr fun _ _ hx => le_modulus fun j hj => hIJ (hx j hj)

/-- The modulus depends only on the values of the function on `I`. -/
theorem modulus_congr (hfg : Set.EqOn f g I) : modulus n f I = modulus n g I := by
  have key : ∀ {f g : ℝ → ℝ}, Set.EqOn f g I → modulus n f I ≤ modulus n g I := by
    intro f g hfg
    refine modulus_le_iff.mpr fun x h hx => ?_
    have : diff n h f x = diff n h g x :=
      Finset.sum_congr rfl fun j hj => by
        rw [hfg (hx j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))]
    rw [this]
    exact le_modulus hx
  exact le_antisymm (key hfg) (key hfg.symm)

theorem modulus_add_le :
    modulus n (fun t => f t + g t) I ≤ modulus n f I + modulus n g I := by
  refine modulus_le_iff.mpr fun x h hx => ?_
  rw [diff_add]
  have hf : ‖diff n h f x‖ₑ ≤ modulus n f I := le_modulus hx
  have hg : ‖diff n h g x‖ₑ ≤ modulus n g I := le_modulus hx
  refine le_trans ?_ (add_le_add hf hg)
  simp only [Real.eNorm_eq_ofReal_abs]
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)

theorem modulus_const_mul (c : ℝ) :
    modulus n (fun t => c * f t) I = ‖c‖ₑ * modulus n f I := by
  simp only [modulus, diff_const_mul, eNorm_mul, ENNReal.mul_iSup]

/-- Subtracting a polynomial of degree less than `n` does not change the modulus. -/
theorem modulus_sub_polynomial {P : ℝ[X]} (hP : P.degree < n) :
    modulus n (fun t => f t - P.eval t) I = modulus n f I := by
  simp only [modulus, diff_sub_polynomial n _ _ f hP]

/-- `ω_n(f) ≤ 2 ^ n * sup |f|`. -/
theorem modulus_le_of_abs_le {M : ℝ} (hM : ∀ x ∈ I, |f x| ≤ M) :
    modulus n f I ≤ ENNReal.ofReal (2 ^ n * M) := by
  refine modulus_le_iff.mpr fun x h hx => ?_
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (abs_diff_le n h x f fun j hj => hM _ (hx j hj))

/-- The modulus is invariant under affine changes of variable. -/
theorem modulus_comp_affine {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    modulus n (fun t => f (a * t + b)) ((fun t => a * t + b) ⁻¹' J) = modulus n f J := by
  apply le_antisymm
  · refine modulus_le_iff.mpr fun x h hx => ?_
    rw [diff_comp_affine]
    refine le_modulus fun j hj => ?_
    have := hx j hj
    rw [Set.mem_preimage] at this
    convert this using 1
    ring
  · refine modulus_le_iff.mpr fun x h hx => ?_
    have e : diff n h f x = diff n (h / a) (fun t => f (a * t + b)) ((x - b) / a) := by
      rw [diff_comp_affine]
      congr 1 <;> field_simp
      ring
    rw [e]
    refine le_modulus fun j hj => ?_
    rw [Set.mem_preimage]
    convert hx j hj using 1
    field_simp
    ring

end Whitney
