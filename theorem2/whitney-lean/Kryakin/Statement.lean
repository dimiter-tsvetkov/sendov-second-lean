import WhitneyLean
import Kryakin.AllOrders

/-!
# Theorem 1 in the form of the paper

`theorem_one_v5` speaks of `meanPoly n f`, which is defined as the derivative of
a Lagrange interpolant. In the paper the polynomial is given by its degree and
its means. Here the theorem is stated for an arbitrary polynomial `P` with these
two properties. The definitions `meanPoly` and `IsMeanBound` do not occur in the
statements.
-/

open scoped ENNReal
open Polynomial Set MeasureTheory

namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ} {P : ℝ[X]}

/-- `P` has the same mean as `f` over each of the `n` equal parts of `[0, 1]`. -/
def SameMeans (n : ℕ) (f : ℝ → ℝ) (P : ℝ[X]) : Prop :=
  ∀ j < n, (∫ x in (j : ℝ) / n..((j + 1 : ℕ) : ℝ) / n, f x) =
    ∫ x in (j : ℝ) / n..((j + 1 : ℕ) : ℝ) / n, P.eval x

theorem sameMeans_meanPoly (hn : 0 < n) (hf : ContinuousOn f (Icc 0 1)) :
    SameMeans n f (meanPoly n f) := by
  intro j hj
  have h := residual_cell_zero hn hf hj
  unfold residual at h
  rw [intervalIntegral.integral_sub
    (integrable_on_segment hf (node_mem hj.le) (node_mem hj))
    ((meanPoly n f).continuous.intervalIntegrable _ _)] at h
  exact sub_eq_zero.mp h

theorem eq_meanPoly (hn : 0 < n) (hf : ContinuousOn f (Icc 0 1))
    (hd : P.degree < n) (hm : SameMeans n f P) : P = meanPoly n f := by
  refine meanPoly_unique hn hf hd fun j hj => ?_
  rw [intervalIntegral.integral_sub
    (integrable_on_segment hf (node_mem hj.le) (node_mem hj))
    (P.continuous.intervalIntegrable _ _)]
  exact sub_eq_zero.mpr (hm j hj)

/-- Theorem 1 of the paper for a polynomial given by its degree and its means.

* For every continuous `f` on `[0, 1]` there is exactly one polynomial of degree
  less than `n` with the means of `f`.
* Its distance from `f` is at most `ω_n(f)`, and less than `ω_n(f)` unless `f` is
  this polynomial on `[0, 1]`.
* For every `K < 1` the inequality with the factor `K` fails for some `f`. -/
theorem theorem_one_same_means (hn : 0 < n) :
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
      ∃! P : ℝ[X], P.degree < n ∧ SameMeans n f P) ∧
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
      ∀ P : ℝ[X], P.degree < n → SameMeans n f P →
        supDist f (fun x => P.eval x) (Icc 0 1) ≤ modulus n f (Icc 0 1) ∧
        (¬ EqOn f (fun x => P.eval x) (Icc 0 1) →
          supDist f (fun x => P.eval x) (Icc 0 1) < modulus n f (Icc 0 1))) ∧
    (∀ K : ℝ≥0∞, K < 1 →
      ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧
        ∃ P : ℝ[X], P.degree < n ∧ SameMeans n f P ∧
          K * modulus n f (Icc 0 1) < supDist f (fun x => P.eval x) (Icc 0 1)) := by
  obtain ⟨⟨hone, hleast⟩, hstrict, -⟩ := theorem_one_v5 hn
  refine ⟨fun f hf => ⟨meanPoly n f, ⟨meanPoly_degree hn f, sameMeans_meanPoly hn hf⟩,
      fun P hP => eq_meanPoly hn hf hP.1 hP.2⟩, ?_, ?_⟩
  · intro f hf P hd hm
    obtain rfl := eq_meanPoly hn hf hd hm
    exact ⟨by simpa only [one_mul] using hone f hf, hstrict f hf⟩
  · intro K hK
    have hnot : ¬ IsMeanBound n K := fun h => (not_le.mpr hK) (hleast h)
    unfold IsMeanBound at hnot
    push Not at hnot
    obtain ⟨f, hf, hlt⟩ := hnot
    exact ⟨f, hf, meanPoly n f, meanPoly_degree hn f, sameMeans_meanPoly hn hf, hlt⟩

/-- The upper bound in elementary terms. If all `n`th differences of `f` inside
`[0, 1]` are at most `M` in absolute value, then so is `f - P` on `[0, 1]`. -/
theorem abs_sub_le_of_abs_diff_le (hn : 0 < n) (hf : ContinuousOn f (Icc 0 1))
    (hd : P.degree < n) (hm : SameMeans n f P) {M : ℝ}
    (hM : ∀ x h : ℝ, (∀ j : ℕ, j ≤ n → x + j * h ∈ Icc (0 : ℝ) 1) →
      |∑ j ∈ Finset.range (n + 1), (-1) ^ j * (n.choose j : ℝ) * f (x + j * h)| ≤ M)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |f x - P.eval x| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans
    (hM 0 0 fun j _ => by simp)
  have hω : modulus n f (Icc 0 1) ≤ ENNReal.ofReal M := by
    refine modulus_le_iff.mpr fun y h hy => ?_
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hM y h hy)
  have h := ((le_supDist (f := f) (g := fun x => P.eval x) hx).trans
    (((theorem_one_same_means hn).2.1 f hf P hd hm).1)).trans hω
  rw [Real.eNorm_eq_ofReal_abs] at h
  exact (ENNReal.ofReal_le_ofReal_iff hM0).mp h

end Whitney.Kryakin
