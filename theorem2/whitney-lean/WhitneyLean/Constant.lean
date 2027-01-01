import WhitneyLean.BestApprox
import Mathlib.Topology.Algebra.Order.Field

/-!
# Whitney constants

`whitneyConst n I` is the smallest `K` in `[0, ∞]` such that

  `E_{n-1}(f; I) ≤ K * ω_n(f; I)`

for all continuous `f` on `I` with `ω_n(f; I) < ∞`. Whitney's three cases are

* `W n`      the interval `[0, 1]`, Whitney's `K_n`;
* `WStar n`  the half-line `[0, ∞)`, Whitney's `K_n^*` (Beurling's constant);
* `WLine n`  the whole line, Whitney's `K_n^{**}`.

Finiteness of these constants is Whitney's theorem. It is not proved in this
library. The library `Kryakin` proves `W n ≤ 1` for every positive `n`
(`Whitney.Kryakin.sendov_first`).
-/

open scoped ENNReal
open Polynomial

namespace Whitney

/-- `K` is admissible in Whitney's inequality of order `n` on `I`. -/
def IsWhitneyBound (n : ℕ) (I : Set ℝ) (K : ℝ≥0∞) : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f I → modulus n f I ≠ ∞ →
    bestApprox n f I ≤ K * modulus n f I

/-- The smallest constant in Whitney's inequality of order `n` on `I`. -/
noncomputable def whitneyConst (n : ℕ) (I : Set ℝ) : ℝ≥0∞ :=
  sInf {K | IsWhitneyBound n I K}

/-- The Whitney constant of the interval `[0, 1]`. -/
noncomputable def W (n : ℕ) : ℝ≥0∞ := whitneyConst n (Set.Icc 0 1)

/-- Beurling's constant, the Whitney constant of the half-line `[0, ∞)`. -/
noncomputable def WStar (n : ℕ) : ℝ≥0∞ := whitneyConst n (Set.Ici 0)

/-- The Whitney constant of the whole line. -/
noncomputable def WLine (n : ℕ) : ℝ≥0∞ := whitneyConst n Set.univ

variable {n : ℕ} {I J : Set ℝ} {K : ℝ≥0∞}

theorem whitneyConst_le (hK : IsWhitneyBound n I K) : whitneyConst n I ≤ K :=
  sInf_le hK

theorem le_whitneyConst (h : ∀ L, IsWhitneyBound n I L → K ≤ L) : K ≤ whitneyConst n I :=
  le_sInf h

/-- If the constant is finite, it is itself admissible: the infimum is attained. -/
theorem isWhitneyBound_whitneyConst (h : whitneyConst n I ≠ ∞) :
    IsWhitneyBound n I (whitneyConst n I) := by
  intro f hf hω
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ * modulus n f I ≤ ε := by
    refine ⟨ε / (modulus n f I + 1), ?_, ?_⟩
    · exact ENNReal.div_ne_zero.mpr
        ⟨by exact_mod_cast hε.ne', ENNReal.add_ne_top.mpr ⟨hω, ENNReal.one_ne_top⟩⟩
    · calc (ε : ℝ≥0∞) / (modulus n f I + 1) * modulus n f I
          ≤ ε / (modulus n f I + 1) * (modulus n f I + 1) := by gcongr; exact le_self_add
        _ ≤ ε := (ENNReal.div_mul_cancel (by simp) (ENNReal.add_ne_top.mpr ⟨hω, ENNReal.one_ne_top⟩)).le
  obtain ⟨L, hL, hLlt⟩ := sInf_lt_iff.mp (ENNReal.lt_add_right h hδ)
  calc bestApprox n f I ≤ L * modulus n f I := hL f hf hω
    _ ≤ (whitneyConst n I + δ) * modulus n f I := by gcongr; exact hLlt.le
    _ = whitneyConst n I * modulus n f I + δ * modulus n f I := add_mul _ _ _
    _ ≤ whitneyConst n I * modulus n f I + ε := by gcongr

/-- An admissible constant on an affine preimage of `J` is admissible on `J`. -/
theorem IsWhitneyBound.of_preimage {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (hK : IsWhitneyBound n ((fun t => a * t + b) ⁻¹' J) K) : IsWhitneyBound n J K := by
  intro f hf hω
  have hc : ContinuousOn (fun t => f (a * t + b)) ((fun t => a * t + b) ⁻¹' J) :=
    hf.comp (by fun_prop) (Set.mapsTo_preimage _ _)
  have := hK _ hc (by rwa [modulus_comp_affine ha b])
  rwa [modulus_comp_affine ha b, bestApprox_comp_affine ha b] at this

/-- Whitney constants are invariant under affine changes of variable. -/
theorem whitneyConst_preimage {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    whitneyConst n ((fun t => a * t + b) ⁻¹' J) = whitneyConst n J := by
  apply le_antisymm
  · refine le_whitneyConst fun L hL => whitneyConst_le ?_
    refine IsWhitneyBound.of_preimage (inv_ne_zero ha) (-(a⁻¹ * b)) ?_
    have hinv : ∀ t : ℝ, a * (a⁻¹ * t + -(a⁻¹ * b)) + b = t := fun t => by
      field_simp
      ring
    simpa only [Set.preimage_preimage, hinv, Set.preimage_id'] using hL
  · exact le_whitneyConst fun L hL => whitneyConst_le (hL.of_preimage ha b)

/-- The constant of a bounded interval does not depend on the interval. -/
theorem whitneyConst_Icc {a b : ℝ} (hab : a < b) : whitneyConst n (Set.Icc a b) = W n := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  rw [W, ← whitneyConst_preimage (J := Set.Icc a b) hpos.ne' a]
  congr 1
  ext t
  simp only [Set.mem_preimage, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith

/-- The constant of a half-line `[a, ∞)` does not depend on the endpoint. -/
theorem whitneyConst_Ici (a : ℝ) : whitneyConst n (Set.Ici a) = WStar n := by
  rw [WStar, ← whitneyConst_preimage (J := Set.Ici a) one_ne_zero a]
  congr 1
  ext t
  simp

/-- The left half-lines have the same constant, by reflection. -/
theorem whitneyConst_Iic (a : ℝ) : whitneyConst n (Set.Iic a) = WStar n := by
  rw [WStar, ← whitneyConst_preimage (J := Set.Iic a) (neg_ne_zero.mpr one_ne_zero) a]
  congr 1
  ext t
  simp

end Whitney
