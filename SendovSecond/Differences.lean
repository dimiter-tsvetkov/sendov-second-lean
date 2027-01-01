import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Finite differences, the modulus `ω_n` and the uniform distance.

The modulus is defined for any set `I` of reals. For `I = [0,1]` it is the modulus of the paper, see
`modulus_eq_paper`. -/

open Finset Polynomial
open scoped ENNReal
namespace Sendov

/-- The `n`th difference `∑_j (-1)^j C(n,j) f(x+jh)`. -/
def diff (n : ℕ) (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), (-1) ^ j * (n.choose j : ℝ) * f (x + j * h)

/-- `ω_n(f)` on `I`: the supremum of `|∑_j (-1)^j C(n,j) f(x+jh)|` over all progressions
`x, x+h, …, x+nh` in `I`. -/
noncomputable def modulus (n : ℕ) (f : ℝ → ℝ) (I : Set ℝ) : ℝ≥0∞ :=
  ⨆ (x : ℝ) (h : ℝ) (_ : ∀ j : ℕ, j ≤ n → x + j * h ∈ I), ‖diff n h f x‖ₑ

/-- The uniform distance `sup_{x ∈ I} |f(x) - g(x)|`. -/
noncomputable def supDist (f g : ℝ → ℝ) (I : Set ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ I, ‖f x - g x‖ₑ

theorem le_supDist {f g : ℝ → ℝ} {I : Set ℝ} {x : ℝ} (hx : x ∈ I) :
    ‖f x - g x‖ₑ ≤ supDist f g I :=
  le_iSup₂ (f := fun y (_ : y ∈ I) => ‖f y - g y‖ₑ) x hx

theorem le_modulus {n : ℕ} {f : ℝ → ℝ} {I : Set ℝ} {x h : ℝ}
    (hx : ∀ j : ℕ, j ≤ n → x + j * h ∈ I) : ‖diff n h f x‖ₑ ≤ modulus n f I := by
  unfold modulus
  exact le_iSup_of_le x (le_iSup_of_le h (le_iSup_of_le hx le_rfl))

theorem modulus_le {n : ℕ} {f : ℝ → ℝ} {I : Set ℝ} {K : ℝ≥0∞}
    (H : ∀ x h : ℝ, (∀ j : ℕ, j ≤ n → x + j * h ∈ I) → ‖diff n h f x‖ₑ ≤ K) :
    modulus n f I ≤ K :=
  iSup_le fun x => iSup_le fun h => iSup_le fun hx => H x h hx

/-- The same difference read from the other end. -/
theorem diff_reverse (n : ℕ) (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    diff n h f x = (-1) ^ n * diff n (-h) f (x + n * h) := by
  unfold diff
  rw [← sum_range_reflect, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have e : n + 1 - 1 - j = n - j := by omega
  have s : (-1 : ℝ) ^ (n - j) = (-1) ^ n * (-1) ^ j := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj'
    rw [Nat.add_sub_cancel_left, pow_add]
    have : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(-1 : ℝ) ^ k) * this
  rw [e, s, Nat.choose_symm hj', Nat.cast_sub hj']
  rw [show x + ((n : ℝ) - j) * h = x + n * h + j * -h by ring]
  ring

/-- On `[0,1]` the modulus is the supremum over `h > 0` and `0 ≤ x < x + nh ≤ 1`, as in the paper. -/
theorem modulus_eq_paper {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ) :
    modulus n f (Set.Icc 0 1) =
      ⨆ (h : ℝ) (_ : 0 < h) (x : ℝ) (_ : 0 ≤ x) (_ : x + n * h ≤ 1),
        ‖∑ j ∈ range (n + 1), (-1) ^ j * (n.choose j : ℝ) * f (x + j * h)‖ₑ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ h : ℝ, 0 < h → ∀ x : ℝ, 0 ≤ x → x + n * h ≤ 1 → ‖diff n h f x‖ₑ ≤
      ⨆ (h : ℝ) (_ : 0 < h) (x : ℝ) (_ : 0 ≤ x) (_ : x + n * h ≤ 1),
        ‖∑ j ∈ range (n + 1), (-1) ^ j * (n.choose j : ℝ) * f (x + j * h)‖ₑ :=
    fun h hh x hx hx' => le_iSup_of_le h (le_iSup_of_le hh (le_iSup_of_le x
      (le_iSup_of_le hx (le_iSup_of_le hx' le_rfl))))
  apply le_antisymm
  · refine modulus_le fun x h hx => ?_
    have h0 : 0 ≤ x := by simpa using (hx 0 (Nat.zero_le n)).1
    have h0' : x ≤ 1 := by simpa using (hx 0 (Nat.zero_le n)).2
    have h1 := hx n le_rfl
    rcases lt_trichotomy h 0 with hh | hh | hh
    · rw [diff_reverse, eNorm_mul, eNorm_pow, eNorm_neg, eNorm_one, one_pow, one_mul]
      refine key (-h) (by linarith) _ h1.1 ?_
      linarith
    · subst hh
      have : diff n 0 f x = 0 := by
        have hs := add_pow (-1 : ℝ) 1 n
        simp only [one_pow, mul_one, neg_add_cancel, zero_pow hn.ne'] at hs
        simp only [diff, mul_zero, add_zero, ← sum_mul, ← hs, zero_mul]
      simp [this]
    · exact key h hh x h0 h1.2
  · refine iSup_le fun h => iSup_le fun hh => iSup_le fun x => iSup_le fun hx =>
      iSup_le fun hx' => ?_
    refine le_modulus (n := n) (f := f) (x := x) (h := h) fun j hj => ⟨by positivity, ?_⟩
    have : (j : ℝ) ≤ n := by exact_mod_cast hj
    nlinarith

theorem diff_sub (n : ℕ) (h : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    diff n h (fun t => f t - g t) x = diff n h f x - diff n h g x := by
  simp only [diff, mul_sub, sum_sub_distrib]

/-- The `n`th differences of a polynomial of degree less than `n` are zero. -/
theorem diff_poly {n : ℕ} {P : ℝ[X]} (hP : P.degree < n) (h x : ℝ) :
    diff n h (fun t => P.eval t) x = 0 := by
  rcases eq_or_ne P 0 with rfl | h0
  · simp [diff]
  have hQ : (P.comp (C h * X + C x)).natDegree < n := by
    have h1 := natDegree_comp_le (p := P) (q := C h * X + C x)
    have h2 := natDegree_linear_le (a := h) (b := x)
    have h3 := (natDegree_lt_iff_degree_lt h0).mpr hP
    nlinarith [Nat.mul_le_mul_left P.natDegree h2]
  have h4 := congrFun (fwdDiff_iter_eq_zero_of_degree_lt hQ) 0
  rw [fwdDiff_iter_eq_sum_shift] at h4
  have h5 : diff n h (fun t => P.eval t) x = (-1) ^ n * ∑ k ∈ range (n + 1),
      ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) •
        (P.comp (C h * X + C x)).eval ((0 : ℝ) + k • (1 : ℝ)) := by
    rw [diff, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (mem_range.mp hj))
    have s : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [Nat.add_sub_cancel_left, zsmul_eq_mul, eval_comp]
    simp only [eval_add, eval_mul, eval_C, eval_X, nsmul_eq_mul, mul_one, zero_add]
    rw [show h * (j : ℝ) + x = x + j * h by ring, pow_add]
    push_cast
    linear_combination (-(-1 : ℝ) ^ j * ((j + k).choose j : ℝ) * eval (x + j * h) P) * s
  rw [h5]
  simpa using h4

theorem modulus_sub_poly {n : ℕ} {P : ℝ[X]} (hP : P.degree < n) (f : ℝ → ℝ) (I : Set ℝ) :
    modulus n (fun t => f t - P.eval t) I = modulus n f I := by
  simp only [modulus, diff_sub, diff_poly hP, sub_zero]

end Sendov
