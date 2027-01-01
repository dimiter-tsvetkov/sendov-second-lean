import WhitneyLean.Modulus

/-!
# Best uniform approximation by polynomials

`bestApprox n f I` is the error of the best uniform approximation of `f` on
`I` by real polynomials of degree less than `n`, that is, at most `n - 1`.
In the usual notation this is `E_{n-1}(f; I)`. The values lie in `[0, ∞]`.
-/

open scoped ENNReal
open Polynomial

namespace Whitney

/-- The uniform distance between `f` and `g` on `I`. -/
noncomputable def supDist (f g : ℝ → ℝ) (I : Set ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ I, ‖f x - g x‖ₑ

/-- `E_{n-1}(f; I)`: best uniform approximation by polynomials of degree less than `n`. -/
noncomputable def bestApprox (n : ℕ) (f : ℝ → ℝ) (I : Set ℝ) : ℝ≥0∞ :=
  ⨅ (P : ℝ[X]) (_ : P.degree < n), supDist f (fun x => P.eval x) I

variable {n : ℕ} {f g : ℝ → ℝ} {I J : Set ℝ}

theorem supDist_le_iff {K : ℝ≥0∞} :
    supDist f g I ≤ K ↔ ∀ x ∈ I, ‖f x - g x‖ₑ ≤ K := by
  simp only [supDist, iSup_le_iff]

theorem le_supDist {x : ℝ} (hx : x ∈ I) : ‖f x - g x‖ₑ ≤ supDist f g I :=
  supDist_le_iff.mp le_rfl x hx

theorem supDist_mono (hIJ : I ⊆ J) : supDist f g I ≤ supDist f g J :=
  supDist_le_iff.mpr fun _ hx => le_supDist (hIJ hx)

theorem bestApprox_le {P : ℝ[X]} (hP : P.degree < n) :
    bestApprox n f I ≤ supDist f (fun x => P.eval x) I :=
  iInf₂_le P hP

theorem le_bestApprox_iff {K : ℝ≥0∞} :
    K ≤ bestApprox n f I ↔
      ∀ P : ℝ[X], P.degree < n → K ≤ supDist f (fun x => P.eval x) I := by
  simp only [bestApprox, le_iInf_iff]

theorem bestApprox_mono (hIJ : I ⊆ J) : bestApprox n f I ≤ bestApprox n f J :=
  le_bestApprox_iff.mpr fun _ hP => (bestApprox_le hP).trans (supDist_mono hIJ)

/-- More polynomials give a smaller error. -/
theorem bestApprox_antitone {m : ℕ} (hmn : m ≤ n) :
    bestApprox n f I ≤ bestApprox m f I :=
  le_bestApprox_iff.mpr fun _ hP =>
    bestApprox_le (hP.trans_le (by exact_mod_cast hmn))

theorem bestApprox_congr (hfg : Set.EqOn f g I) :
    bestApprox n f I = bestApprox n g I := by
  have key : ∀ {f g : ℝ → ℝ}, Set.EqOn f g I → bestApprox n f I ≤ bestApprox n g I := by
    intro f g hfg
    refine le_bestApprox_iff.mpr fun P hP => (bestApprox_le hP).trans ?_
    refine supDist_le_iff.mpr fun x hx => ?_
    rw [hfg hx]
    exact le_supDist (f := g) (g := fun x => P.eval x) hx
  exact le_antisymm (key hfg) (key hfg.symm)

/-- Subtracting a polynomial of degree less than `n` does not change the error. -/
theorem bestApprox_sub_polynomial {Q : ℝ[X]} (hQ : Q.degree < n) :
    bestApprox n (fun x => f x - Q.eval x) I = bestApprox n f I := by
  apply le_antisymm
  · refine le_bestApprox_iff.mpr fun P hP => ?_
    refine (bestApprox_le (P := P - Q) ((degree_sub_le P Q).trans_lt (max_lt hP hQ))).trans ?_
    refine supDist_le_iff.mpr fun x hx => ?_
    have := le_supDist (f := f) (g := fun x => P.eval x) hx
    simpa using this
  · refine le_bestApprox_iff.mpr fun P hP => ?_
    refine (bestApprox_le (P := P + Q) ((degree_add_le P Q).trans_lt (max_lt hP hQ))).trans ?_
    refine supDist_le_iff.mpr fun x hx => ?_
    have := le_supDist (f := fun x => f x - Q.eval x) (g := fun x => P.eval x) hx
    convert this using 2
    simp only [eval_add]
    ring

/-- One half of the affine invariance; the other half follows by inverting the map. -/
theorem bestApprox_comp_affine_le (a b : ℝ) :
    bestApprox n (fun t => f (a * t + b)) ((fun t => a * t + b) ⁻¹' J) ≤
      bestApprox n f J := by
  refine le_bestApprox_iff.mpr fun P hP => ?_
  have hdeg : (P.comp (C a * X + C b)).degree < n := by
    rcases eq_or_ne P 0 with rfl | h0
    · simp
    refine lt_of_le_of_lt degree_le_natDegree ?_
    have h1 : P.natDegree < n := (natDegree_lt_iff_degree_lt h0).mpr hP
    have h2 : (P.comp (C a * X + C b)).natDegree ≤ P.natDegree := by
      refine natDegree_comp_le.trans ?_
      simpa using Nat.mul_le_mul_left P.natDegree (natDegree_linear_le (a := a) (b := b))
    exact_mod_cast h2.trans_lt h1
  refine (bestApprox_le hdeg).trans (supDist_le_iff.mpr fun x hx => ?_)
  have := le_supDist (f := f) (g := fun x => P.eval x) (Set.mem_preimage.mp hx)
  simpa using this

/-- Best approximation is invariant under affine changes of variable. -/
theorem bestApprox_comp_affine {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    bestApprox n (fun t => f (a * t + b)) ((fun t => a * t + b) ⁻¹' J) =
      bestApprox n f J := by
  refine le_antisymm (bestApprox_comp_affine_le a b) ?_
  have hinv : ∀ t : ℝ, a * (a⁻¹ * t + -(a⁻¹ * b)) + b = t := fun t => by
    field_simp
    ring
  have := bestApprox_comp_affine_le (n := n) (f := fun t => f (a * t + b))
    (J := (fun t => a * t + b) ⁻¹' J) a⁻¹ (-(a⁻¹ * b))
  simpa only [Set.preimage_preimage, hinv, Set.preimage_id'] using this

end Whitney
