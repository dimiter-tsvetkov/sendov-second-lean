import WhitneyLean.Constant
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Comparison of the three constants

Whitney's Theorem 2: `K_n^{**} ≤ K_n^* ≤ K_n`, in our notation

  `WLine n ≤ WStar n ≤ W n`.

The proof exhausts the larger set by an increasing sequence of smaller ones.
On each of them there is a polynomial of degree less than `n` close to `f`.
Such a polynomial is determined by its values at `n` fixed nodes, and these
values stay in a compact set. Hence one polynomial serves for all the sets.
Whitney's theorem (finiteness of the constants) is not used.
-/

open scoped ENNReal
open Polynomial

namespace Whitney

variable {n : ℕ} {f : ℝ → ℝ} {K : ℝ≥0∞}

/-- Compactness: if on every set `I N` of an increasing sequence `f` is within `r N` of a
polynomial of degree less than `n`, and `r` decreases, then one polynomial serves for all `N`. -/
theorem exists_polynomial_of_antitone {I : ℕ → Set ℝ} {r : ℕ → ℝ} (hI : Monotone I)
    (hr : Antitone r) {v : Fin n → ℝ} (hv : Function.Injective v) (hv0 : ∀ i, v i ∈ I 0)
    (h : ∀ N, ∃ P : ℝ[X], P.degree < n ∧ ∀ x ∈ I N, |f x - P.eval x| ≤ r N) :
    ∃ P : ℝ[X], P.degree < n ∧ ∀ N, ∀ x ∈ I N, |f x - P.eval x| ≤ r N := by
  -- the polynomial with the values `c i` at the nodes `v i`
  let L : (Fin n → ℝ) → ℝ[X] := fun c => Lagrange.interpolate Finset.univ v c
  have hLdeg : ∀ c, (L c).degree < n := fun c =>
    (Lagrange.degree_interpolate_lt (s := Finset.univ) c hv.injOn).trans_eq (by simp)
  have hLcont : ∀ x : ℝ, Continuous fun c => (L c).eval x := fun x => by
    simp only [L, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]
    fun_prop
  -- the admissible values at the nodes for the set `I N`
  let S : ℕ → Set (Fin n → ℝ) := fun N => 
    {c | ∀ x ∈ I N, |f x - (L c).eval x| ≤ r N}
  have hSclosed : ∀ N, IsClosed (S N) := fun N => by
    simp only [S, Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun _ => ?_
    exact isClosed_le (continuous_const.sub (hLcont x)).abs continuous_const
  have hSne : ∀ N, (S N).Nonempty := fun N => by
    obtain ⟨P, hP, hPx⟩ := h N
    refine ⟨fun i => P.eval (v i), fun x hx => ?_⟩
    have hPL : P = L fun i => P.eval (v i) :=
      Lagrange.eq_interpolate hv.injOn (by simpa using hP)
    rw [← hPL]
    exact hPx x hx
  have hS0 : IsCompact (S 0) := by
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun i => isCompact_Icc (a := f (v i) - r 0) (b := f (v i) + r 0))
      (hSclosed 0) fun c hc i _ => ?_
    have h1 := hc (v i) (hv0 i)
    have h2 : (L c).eval (v i) = c i :=
      Lagrange.eval_interpolate_at_node c hv.injOn (Finset.mem_univ i)
    rw [h2, abs_le] at h1
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun N _ hc x hx => (hc x (hI N.le_succ hx)).trans (hr N.le_succ)) hSne hS0 hSclosed
  exact ⟨L c, hLdeg c, fun N => Set.mem_iInter.mp hc N⟩

/-- The same with one bound `r`: one polynomial works on the union. -/
theorem exists_polynomial_iUnion {I : ℕ → Set ℝ} (hI : Monotone I) {v : Fin n → ℝ}
    (hv : Function.Injective v) (hv0 : ∀ i, v i ∈ I 0) {r : ℝ}
    (h : ∀ N, ∃ P : ℝ[X], P.degree < n ∧ ∀ x ∈ I N, |f x - P.eval x| ≤ r) :
    ∃ P : ℝ[X], P.degree < n ∧ ∀ x ∈ ⋃ N, I N, |f x - P.eval x| ≤ r := by
  obtain ⟨P, hP, hPx⟩ := exists_polynomial_of_antitone hI (antitone_const (c := r)) hv hv0 h
  refine ⟨P, hP, fun x hx => ?_⟩
  obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hx
  exact hPx N x hN

/-- A constant admissible on every set of an increasing sequence is admissible on the union. -/
theorem IsWhitneyBound.iUnion {I : ℕ → Set ℝ} (hI : Monotone I) {v : Fin n → ℝ}
    (hv : Function.Injective v) (hv0 : ∀ i, v i ∈ I 0) (hKtop : K ≠ ∞)
    (hK : ∀ N, IsWhitneyBound n (I N) K) : IsWhitneyBound n (⋃ N, I N) K := by
  intro f hf hω
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set R : ℝ≥0∞ := K * modulus n f (⋃ N, I N) + ε with hR
  have hRtop : R ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hKtop hω, ENNReal.coe_ne_top⟩
  have key : ∀ N, ∃ P : ℝ[X], P.degree < n ∧ ∀ x ∈ I N, |f x - P.eval x| ≤ R.toReal := by
    intro N
    have hsub : I N ⊆ ⋃ N, I N := Set.subset_iUnion I N
    have hm : modulus n f (I N) ≤ modulus n f (⋃ N, I N) := modulus_mono hsub
    have h1 : bestApprox n f (I N) ≤ K * modulus n f (⋃ N, I N) :=
      (hK N f (hf.mono hsub) (ne_top_of_le_ne_top hω hm)).trans (by gcongr)
    have h2 : bestApprox n f (I N) < R := h1.trans_lt
      (ENNReal.lt_add_right (ENNReal.mul_ne_top hKtop hω) (by exact_mod_cast hε.ne'))
    simp only [bestApprox, iInf_lt_iff] at h2
    obtain ⟨P, hP, hPR⟩ := h2
    refine ⟨P, hP, fun x hx => ?_⟩
    have h3 := (le_supDist (f := f) (g := fun x => P.eval x) hx).trans hPR.le
    rw [Real.eNorm_eq_ofReal_abs] at h3
    exact (ENNReal.ofReal_le_iff_le_toReal hRtop).mp h3
  obtain ⟨P, hP, hPx⟩ := exists_polynomial_iUnion hI hv hv0 key
  refine (bestApprox_le hP).trans (supDist_le_iff.mpr fun x hx => ?_)
  rw [Real.eNorm_eq_ofReal_abs]
  exact (ENNReal.ofReal_le_iff_le_toReal hRtop).mpr (hPx x hx)

/-- The nodes `i / n`, `0 ≤ i < n`, are distinct points of `[0, 1]`. -/
theorem nodes_injective : Function.Injective fun i : Fin n => (i : ℝ) / n := by
  intro i j hij
  have hn : (n : ℝ) ≠ 0 := by
    have := i.pos
    positivity
  have : (i : ℝ) = j := by
    simpa [div_left_inj₀ hn] using hij
  exact Fin.ext (by exact_mod_cast this)

theorem nodes_mem (i : Fin n) : (i : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast i.is_lt.le) (by positivity)⟩

/-- **Whitney.** Beurling's constant does not exceed the constant of the interval:
`W_n^* ≤ W_n`. -/
theorem WStar_le_W (n : ℕ) : WStar n ≤ W n := by
  refine le_whitneyConst fun L hL => ?_
  rcases eq_or_ne L ∞ with rfl | hLtop
  · exact le_top
  have hU : (⋃ N : ℕ, Set.Icc (0 : ℝ) (N + 1)) = Set.Ici 0 := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_Ici]
    refine ⟨fun ⟨_, h⟩ => h.1, fun h => ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_ge x
    exact ⟨N, h, by linarith⟩
  refine whitneyConst_le ?_
  rw [← hU]
  refine IsWhitneyBound.iUnion ?_ nodes_injective (fun i => ?_) hLtop fun N => ?_
  · intro M N hMN
    have : (M : ℝ) ≤ N := by exact_mod_cast hMN
    exact Set.Icc_subset_Icc_right (by linarith)
  · simpa using nodes_mem i
  · have hpos : (0 : ℝ) < N + 1 := by positivity
    refine IsWhitneyBound.of_preimage hpos.ne' 0 ?_
    convert hL using 1
    ext t
    simp only [Set.mem_preimage, Set.mem_Icc, add_zero]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      constructor <;> nlinarith

/-- **Whitney.** The constant of the line does not exceed that of the half-line. -/
theorem WLine_le_WStar (n : ℕ) : WLine n ≤ WStar n := by
  refine le_whitneyConst fun L hL => ?_
  rcases eq_or_ne L ∞ with rfl | hLtop
  · exact le_top
  have hU : (⋃ N : ℕ, Set.Ici (-(N : ℝ))) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ici, Set.mem_univ, iff_true]
    obtain ⟨N, hN⟩ := exists_nat_ge (-x)
    exact ⟨N, by linarith⟩
  refine whitneyConst_le ?_
  rw [← hU]
  refine IsWhitneyBound.iUnion ?_ nodes_injective (fun i => ?_) hLtop fun N => ?_
  · intro M N hMN
    have : (M : ℝ) ≤ N := by exact_mod_cast hMN
    exact Set.Ici_subset_Ici.mpr (by linarith)
  · simpa using (nodes_mem i).1
  · refine IsWhitneyBound.of_preimage one_ne_zero (-(N : ℝ)) ?_
    convert hL using 1
    ext t
    simp

end Whitney
