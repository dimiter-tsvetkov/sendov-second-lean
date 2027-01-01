import WhitneyLean.Constant
import Mathlib.Tactic.IntervalCases

/-!
# The first order

A test of the definitions: for `n = 1` the constant is `1 / 2` on every set
with at least two points, in particular in all three of Whitney's cases.
-/

open scoped ENNReal
open Polynomial

namespace Whitney

variable {I : Set ℝ} {f : ℝ → ℝ}

/-- `ω_1(f)` controls the difference of any two values. -/
theorem abs_sub_le_modulus_one (hω : modulus 1 f I ≠ ∞) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |f x - f y| ≤ (modulus 1 f I).toReal := by
  have h : ‖diff 1 (y - x) f x‖ₑ ≤ modulus 1 f I := by
    refine le_modulus fun j hj => ?_
    interval_cases j
    · simpa using hx
    · simpa using hy
  rw [diff_one, add_sub_cancel, Real.eNorm_eq_ofReal_abs] at h
  exact (ENNReal.ofReal_le_iff_le_toReal hω).mp h

/-- The upper bound: approximate by the mean of the supremum and the infimum. -/
theorem isWhitneyBound_one_half : IsWhitneyBound 1 I (1 / 2) := by
  intro f _ hω
  set w := (modulus 1 f I).toReal with hw
  rcases I.eq_empty_or_nonempty with rfl | hne
  · refine (bestApprox_le (P := 0) (by simp)).trans ?_
    simp [supDist]
  have hosc : ∀ x ∈ I, ∀ y ∈ I, f x - f y ≤ w := fun x hx y hy =>
    (le_abs_self _).trans (abs_sub_le_modulus_one hω hx hy)
  obtain ⟨x₀, hx₀⟩ := hne
  have hA : BddAbove (f '' I) := by
    refine ⟨f x₀ + w, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    linarith [hosc x hx x₀ hx₀]
  have hB : BddBelow (f '' I) := by
    refine ⟨f x₀ - w, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    linarith [hosc x₀ hx₀ x hx]
  have hne' : (f '' I).Nonempty := ⟨_, x₀, hx₀, rfl⟩
  set M := sSup (f '' I)
  set m := sInf (f '' I)
  have hMm : M - m ≤ w := by
    have h1 : M ≤ m + w := by
      refine csSup_le hne' ?_
      rintro _ ⟨x, hx, rfl⟩
      have : f x - w ≤ m := by
        refine le_csInf hne' ?_
        rintro _ ⟨y, hy, rfl⟩
        linarith [hosc x hx y hy]
      linarith
    linarith
  refine (bestApprox_le (P := C ((M + m) / 2)) (degree_C_le.trans_lt (by norm_num))).trans ?_
  refine supDist_le_iff.mpr fun x hx => ?_
  have h1 : f x ≤ M := le_csSup hA ⟨x, hx, rfl⟩
  have h2 : m ≤ f x := csInf_le hB ⟨x, hx, rfl⟩
  have h3 : |f x - (M + m) / 2| ≤ 1 / 2 * w := abs_le.mpr ⟨by linarith, by linarith⟩
  have h4 : (1 / 2 : ℝ≥0∞) * modulus 1 f I = ENNReal.ofReal (1 / 2 * w) := by
    rw [ENNReal.ofReal_mul (by norm_num), hw, ENNReal.ofReal_toReal hω]
    congr 1
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  rw [eval_C, Real.eNorm_eq_ofReal_abs, h4]
  exact ENNReal.ofReal_le_ofReal h3

/-- The lower bound: test on the function which is `x` cut off at two points of `I`. -/
theorem one_half_le_of_isWhitneyBound {K : ℝ≥0∞} (hI : I.Nontrivial)
    (hK : IsWhitneyBound 1 I K) : 1 / 2 ≤ K := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hI.exists_lt
  set f : ℝ → ℝ := fun x => max p (min x q) with hf
  have hfp : f p = p := by simp [hf, hpq.le]
  have hfq : f q = q := by simp [hf, hpq.le]
  have hd : 0 < q - p := sub_pos.mpr hpq
  have hrange : ∀ x, p ≤ f x ∧ f x ≤ q := fun x =>
    ⟨le_max_left _ _, max_le hpq.le (min_le_right _ _)⟩
  have hω : modulus 1 f I ≤ ENNReal.ofReal (q - p) := by
    refine modulus_le_iff.mpr fun x h _ => ?_
    rw [diff_one, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨?_, ?_⟩) <;>
      linarith [(hrange x).1, (hrange x).2, (hrange (x + h)).1, (hrange (x + h)).2]
  have hE : ENNReal.ofReal ((q - p) / 2) ≤ bestApprox 1 f I := by
    refine le_bestApprox_iff.mpr fun P hP => ?_
    obtain ⟨c, rfl⟩ : ∃ c, P = C c := by
      rcases eq_or_ne P 0 with rfl | h0
      · exact ⟨0, by simp⟩
      · exact ⟨_, eq_C_of_natDegree_le_zero
          (Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt h0).mpr hP))⟩
    have h1 := le_supDist (f := f) (g := fun x => (C c).eval x) hp
    have h2 := le_supDist (f := f) (g := fun x => (C c).eval x) hq
    simp only [eval_C, hfp, hfq, Real.eNorm_eq_ofReal_abs] at h1 h2 ⊢
    rcases le_total c ((p + q) / 2) with hc | hc
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) h2
      exact le_trans (by linarith) (le_abs_self _)
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
      exact le_trans (by linarith) (neg_le_abs _)
  have hcont : ContinuousOn f I := by
    apply Continuous.continuousOn
    fun_prop
  have hmain := hK f hcont (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hω)
  have h5 : (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (q - p) ≤ K * ENNReal.ofReal (q - p) := by
    calc (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (q - p) = ENNReal.ofReal ((q - p) / 2) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), one_div,
            ENNReal.ofReal_ofNat, mul_comm, ← div_eq_mul_inv]
      _ ≤ bestApprox 1 f I := hE
      _ ≤ K * modulus 1 f I := hmain
      _ ≤ K * ENNReal.ofReal (q - p) := by gcongr
  exact (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top).mp h5

/-- The first Whitney constant is `1 / 2` on every set with at least two points. -/
theorem whitneyConst_one (hI : I.Nontrivial) : whitneyConst 1 I = 1 / 2 :=
  le_antisymm (whitneyConst_le isWhitneyBound_one_half)
    (le_whitneyConst fun _ hL => one_half_le_of_isWhitneyBound hI hL)

theorem W_one : W 1 = 1 / 2 :=
  whitneyConst_one ⟨0, by simp, 1, by simp, by norm_num⟩

theorem WStar_one : WStar 1 = 1 / 2 :=
  whitneyConst_one ⟨0, by simp, 1, by simp, by norm_num⟩

theorem WLine_one : WLine 1 = 1 / 2 :=
  whitneyConst_one ⟨0, by simp, 1, by simp, by norm_num⟩

end Whitney
