import SendovSecond.Statement

/-! # The order two: Theorem 1 for `n = 2`. -/

open Finset Set Polynomial
open scoped ENNReal
namespace Whitney.Second
open Kryakin

/-- Interpolation does not change polynomials of degree less than `n`. -/
theorem interp_poly {n : ℕ} (hn : 2 ≤ n) {P : ℝ[X]} (hP : P.degree < n) :
    interp n (fun x => P.eval x) = P := by
  refine (Lagrange.eq_interpolate (s := Finset.range n) (node_injOn hn) ?_).symm
  simpa using hP

/-- `L_n[f] - M_n[f] = L_n[g]` for the residual `g = f - M_n[f]`. -/
theorem interp_residual {n : ℕ} (hn : 2 ≤ n) (f : ℝ → ℝ) (x : ℝ) :
    (interp n f).eval x - (meanPoly n f).eval x = (interp n (residual n f)).eval x := by
  have hs : interp n (residual n f) = interp n f - interp n (fun x => (meanPoly n f).eval x) := by
    unfold interp Kryakin.residual
    rw [← map_sub]
    rfl
  rw [hs, interp_poly hn (meanPoly_degree (by omega) f), eval_sub]

/-- The residual is at most `ω_n(f)` at the two ends. -/
theorem residual_ends {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {i : ℕ} (hi : i = 0 ∨ i = n) {M : ℝ} (h0 : 0 < M)
    (hM : modulus n f (Icc 0 1) ≤ ENNReal.ofReal M) : |residual n f (node n i)| < M := by
  have h := node_strict hn (residual_continuous n hf)
    (fun _ hj => residual_primitive_zero hn hf hj) h0
    (by rw [residual_modulus hn]; exact hM) (i := i) (by omega)
  rcases hi with rfl | rfl <;> simpa using h

/-- The inequality of Theorem 1 for `n = 2`. -/
theorem order_two : IsDiffBound 2 1 := by
  intro f hf
  rw [one_mul]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  set M : ℝ := (modulus 2 f (Icc 0 1)).toReal + ε with hMdef
  have hε' : (0:ℝ) < ε := hε
  have h0 : 0 < M := by positivity
  have hM : modulus 2 f (Icc 0 1) + ε = ENNReal.ofReal M := by
    rw [hMdef, ENNReal.ofReal_add ENNReal.toReal_nonneg hε'.le, ENNReal.ofReal_toReal hfin.ne]
    simp
  have hle : modulus 2 f (Icc 0 1) ≤ ENNReal.ofReal M := hM ▸ le_self_add
  have a := residual_ends (by norm_num) hf (Or.inl rfl) h0 hle
  have b := residual_ends (by norm_num) hf (Or.inr rfl) h0 hle
  rw [node_zero] at a
  rw [node_last (by norm_num)] at b
  rw [hM]
  refine iSup₂_le fun x hx => ?_
  rw [interp_residual le_rfl, Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  have he : (interp 2 (residual 2 f)).eval x = (1-x)*residual 2 f 0 + x*residual 2 f 1 := by
    have h2 : (Finset.range 2) = {0, 1} := by decide
    have e0 : (({0, 1} : Finset ℕ).erase 0) = {1} := by decide
    have e1 : (({0, 1} : Finset ℕ).erase 1) = {0} := by decide
    rw [interp, Lagrange.interpolate_apply, h2, Finset.sum_pair (by norm_num)]
    simp only [Lagrange.basis, e0, e1, Finset.prod_singleton, Lagrange.basisDivisor]
    norm_num
    ring
  rw [he]
  obtain ⟨a1, a2⟩ := abs_lt.mp a
  obtain ⟨b1, b2⟩ := abs_lt.mp b
  have := hx.1; have := hx.2
  rw [abs_le]
  constructor <;> nlinarith

end Whitney.Second
