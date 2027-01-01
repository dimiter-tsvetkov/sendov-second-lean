import WhitneyLean.Third

/-!
# Reduction of the third constant to functions with four alternating contacts

`transfer`: a common bound for all normalized functions with the values `A, -A, A, -A`
at four points `0 < p < 1 - r < 1` is a bound for `W 3`. `bound_iff`: the converse.
-/

open scoped ENNReal
open Polynomial
namespace Whitney.Contacts

/-- All four values are prescribed after restriction to their span. -/
structure Profile (u : ℝ → ℝ) (A p r : ℝ) : Prop where
  cont : ContinuousOn u (Set.Icc 0 1)
  pos : 0 < A
  left : 0 < p
  right : 0 < r
  middle : p < 1-r
  zero : u 0 = A
  first : u p = -A
  second : u (1-r) = A
  last : u 1 = -A
  bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |u t| ≤ A
  steps : ∀ x h : ℝ, (∀ j : ℕ, j ≤ 3 → x + j*h ∈ Set.Icc (0 : ℝ) 1) →
    |diff 3 h u x| ≤ 1

variable {u : ℝ → ℝ} {A p r K : ℝ}

theorem Profile.reflect (H : Profile u A p r) :
    Profile (fun t => -u (1-t)) A r p := by
  have maps : Set.MapsTo (fun t : ℝ => 1-t) (Set.Icc 0 1) (Set.Icc 0 1) :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨(H.cont.comp (continuous_const.sub continuous_id).continuousOn maps).neg,
    H.pos, H.right, H.left, by linarith [H.middle], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [H.last]
  · simp [H.second]
  · simp [H.first]
  · simp [H.zero]
  · exact fun t ht => by simpa using H.bound _ (maps ht)
  · intro x h hx
    have hh := H.steps (-1*x+1) (-1*h) (fun j hj => by
      convert maps (hx j hj) using 1
      ring)
    have eq : (fun t => -u (1-t)) = (fun t : ℝ => (-1:ℝ)*u (-1*t+1)) := by
      funext t
      rw [neg_one_mul, neg_one_mul, add_comm, sub_eq_add_neg]
    rw [eq, diff_const_mul, diff_comp_affine, neg_one_mul, abs_neg]
    exact hh

theorem normalize {g : ℝ → ℝ} {a w σ x₀ x₁ x₂ x₃ : ℝ}
    (hc : ContinuousOn g (Set.Icc 0 1))
    (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a) (hw : 0 < w)
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ a)
    (hd : ∀ x h : ℝ, (∀ j : ℕ, j ≤ 3 → x + j*h ∈ Set.Icc (0 : ℝ) 1) →
       |diff 3 h g x| ≤ w)
    (h0 : 0 ≤ x₀) (h01 : x₀ ≤ x₁) (h12 : x₁ ≤ x₂) (h23 : x₂ ≤ x₃)
    (h3 : x₃ ≤ 1) (e0 : g x₀ = σ * a) (e1 : g x₁ = -(σ * a))
    (e2 : g x₂ = σ * a) (e3 : g x₃ = -(σ * a)) :
    ∃ (v : ℝ → ℝ) (l s : ℝ), l ≤ s ∧ Profile v (a / w) l s := by
  have hσa : σ*a ≠ -(σ*a) := by
    rcases hσ with rfl | rfl <;> intro H <;> linarith
  have h1' : x₀ < x₁ := lt_of_le_of_ne h01 fun h => hσa (e0.symm.trans (h ▸ e1))
  have h2' : x₁ < x₂ := lt_of_le_of_ne h12 fun h => hσa (e2.symm.trans (h ▸ e1))
  have h3' : x₂ < x₃ := lt_of_le_of_ne h23 fun h => hσa (e2.symm.trans (h ▸ e3))
  let c := x₃ - x₀
  have hpos : 0 < c := by unfold c; linarith
  let p := (x₁-x₀)/c
  let q := (x₂-x₀)/c
  have hp : 0 < p := div_pos (by linarith) hpos
  have hpq : p < q := div_lt_div_of_pos_right (by linarith) hpos
  have hq : q < 1 := (div_lt_iff₀ hpos).mpr (by unfold c; linarith)
  have hc1 : c*1+x₀=x₃ := by unfold c; ring
  have maps : Set.MapsTo (fun t => c*t+x₀) (Set.Icc 0 1) (Set.Icc 0 1) := by
    intro t ht
    exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have back (x : ℝ) : c*((x-x₀)/c)+x₀=x := by field_simp; ring
  have plus : σ / w * (σ * a) = a / w := by
    rcases hσ with rfl | rfl <;> ring
  have minus : σ / w * (-(σ * a)) = -(a / w) := by rw [mul_neg, plus]
  have sg : |σ/w| = 1/w := by
    rw [abs_div, abs_of_pos hw]
    rcases hσ with rfl | rfl <;> norm_num
  let v : ℝ → ℝ := fun t => (σ / w) * g (c*t+x₀)
  have H : Profile v (a / w) p (1-q) := by
    refine ⟨continuousOn_const.mul (hc.comp
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn maps),
      div_pos ha hw, hp, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [v, e0, plus]
    · unfold v p
      rw [back, e1, minus]
    · rw [sub_sub_cancel]
      unfold v q
      rw [back, e2, plus]
    · unfold v
      rw [hc1, e3, minus]
    · intro t ht
      unfold v
      rw [abs_mul, sg, one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hg _ (maps ht)) hw.le
    · intro x h hx
      unfold v
      rw [diff_const_mul, diff_comp_affine, abs_mul, sg, one_div, inv_mul_eq_div,
          div_le_one hw]
      refine hd _ _ fun j hj => ?_
      convert maps (hx j hj) using 1
      ring
  rcases le_total p (1-q) with h | h
  · exact ⟨v,p,1-q,h,H⟩
  · exact ⟨_,1-q,p,h,H.reflect⟩

/-- The remaining input is precisely a bound on normalized profiles.
The constant is the infimum in WhitneyLean, with no hypothesis about alternation. -/
theorem transfer (hK : 0 ≤ K)
    (test : ∀ (v : ℝ → ℝ) (a l s : ℝ), l ≤ s → Profile v a l s → a ≤ K) :
    W 3 ≤ ENNReal.ofReal K := by
  apply whitneyConst_le
  intro f hf hω
  obtain ⟨P, hdP, htop, hPa, hbest⟩ := exists_best_polynomial 3 hf
  let a := (bestApprox 3 f (Set.Icc 0 1)).toReal
  let w := (modulus 3 f (Set.Icc 0 1)).toReal
  suffices hh : a ≤ K * w by
    have hn := ENNReal.ofReal_le_ofReal hh
    unfold a w at hn
    rwa [ENNReal.ofReal_mul hK, ENNReal.ofReal_toReal htop, ENNReal.ofReal_toReal hω] at hn
  have hw : 0 ≤ w := ENNReal.toReal_nonneg
  by_cases ha : 0 < a
  case neg => exact le_trans (le_of_not_gt ha) (mul_nonneg hK hw)
  have hw' : 0 < w := by
    have h := isWhitneyBound_three f hf hω
    have hn := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) hω) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_div] at hn
    have hg : a ≤ 2/3*w := by simpa [a,w] using hn
    linarith
  let g : ℝ → ℝ := fun t => f t - P.eval t
  have hc : ContinuousOn g (Set.Icc 0 1) := hf.sub P.continuous.continuousOn
  have hd : ∀ x h : ℝ, (∀ j : ℕ, j ≤ 3 → x + j*h ∈ Set.Icc (0 : ℝ) 1) →
      |diff 3 h g x| ≤ w := by
    intro x h hx
    unfold g
    rw [diff_sub_polynomial 3 h x f hdP]
    have := le_modulus (f := f) hx
    rw [Real.eNorm_eq_ofReal_abs] at this
    exact (ENNReal.ofReal_le_iff_le_toReal hω).mp this
  have obtainProfile : ∃ v l s, l ≤ s ∧ Profile v (a/w) l s := by
    rcases alternation isCompact_Icc (by norm_num) hf hdP ha (l := -1)
      (fun x hx => by linarith [hx.1]) hPa hbest with h | h
    · obtain ⟨x₀, h0, -, x₁, h1, h01, x₂, h2, h12, x₃, h3, h23, -⟩ := h
      exact normalize hc (σ := 1) (Or.inl rfl) ha hw' hPa hd h0.1.1 h01 h12 h23 h3.1.2
        (by simpa [g,a] using h0.2) (by simpa [g,a] using h1.2)
        (by simpa [g,a] using h2.2) (by simpa [g,a] using h3.2)
    · obtain ⟨x₀, h0, -, x₁, h1, h01, x₂, h2, h12, x₃, h3, h23, -⟩ := h
      exact normalize hc (σ := -1) (Or.inr rfl) ha hw' hPa hd h0.1.1 h01 h12 h23 h3.1.2
        (by simpa [g,a] using h0.2) (by simpa [g,a] using h1.2)
        (by simpa [g,a] using h2.2) (by simpa [g,a] using h3.2)
  obtain ⟨v,l,s,hls,H⟩ := obtainProfile
  exact (div_le_iff₀ hw').mp (test v (a/w) l s hls H)

/-- Four alternating contacts give the lower estimate for best approximation.
A better quadratic would change sign on three disjoint open intervals. -/
theorem Profile.lower (H : Profile u A p r) :
    ENNReal.ofReal A ≤ bestApprox 3 u (Set.Icc 0 1) := by
  refine le_bestApprox_iff.mpr fun P hP => ?_
  by_contra! h
  have small : ∀ t ∈ Set.Icc (0:ℝ) 1, |u t - P.eval t| < A := by
    intro t ht
    have hh := lt_of_le_of_lt (le_supDist (f := u) (g := fun x => P.eval x) ht) h
    rw [Real.eNorm_eq_ofReal_abs] at hh
    exact (ENNReal.ofReal_lt_ofReal_iff H.pos).mp hh
  have s0 := small 0 ⟨le_rfl, by norm_num⟩
  have s1 := small p ⟨H.left.le, by linarith [H.middle,H.right]⟩
  have s2 := small (1-r) ⟨by linarith [H.left,H.middle], by linarith [H.right]⟩
  have s3 := small 1 ⟨by norm_num, le_rfl⟩
  rw [H.zero] at s0
  rw [H.first] at s1
  rw [H.second] at s2
  rw [H.last] at s3
  have f0 : 0 < P.eval 0 := by linarith [(abs_lt.mp s0).2]
  have f1 : P.eval p < 0 := by linarith [(abs_lt.mp s1).1]
  have f2 : 0 < P.eval (1-r) := by linarith [(abs_lt.mp s2).2]
  have f3 : P.eval 1 < 0 := by linarith [(abs_lt.mp s3).1]
  have pn : P ≠ 0 := by
    intro zero
    simp [zero] at f0
  obtain ⟨x,hx,ex⟩ := intermediate_value_Ioo' H.left.le P.continuous.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (P.eval p) (P.eval 0) from ⟨f1,f0⟩)
  obtain ⟨y,hy,ey⟩ := intermediate_value_Ioo H.middle.le P.continuous.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (P.eval p) (P.eval (1-r)) from ⟨f1,f2⟩)
  obtain ⟨z,hz,ez⟩ := intermediate_value_Ioo' (show 1-r ≤ 1 by linarith [H.right])
    P.continuous.continuousOn (show (0:ℝ) ∈ Set.Ioo (P.eval 1) (P.eval (1-r)) from ⟨f3,f2⟩)
  have hxy := hx.2.trans hy.1
  have hyz := hy.2.trans hz.1
  have sz : ({x,y,z} : Finset ℝ).card = 3 := by
    simp [hxy.ne, hyz.ne, (hxy.trans hyz).ne]
  have hcard : ({x,y,z} : Finset ℝ).card ≤ P.natDegree := by
    apply card_le_degree_of_subset_roots
    intro t ht
    change t ∈ ({x,y,z} : Finset ℝ) at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rw [mem_roots pn]
    rcases ht with rfl | rfl | rfl
    · exact ex
    · exact ey
    · exact ez
  rw [sz] at hcard
  exact (not_lt_of_ge hcard) ((natDegree_lt_iff_degree_lt pn).mpr hP)

/-- The reduction is an equivalence for every fixed nonnegative bound. -/
theorem bound_iff (hK : 0 ≤ K) :
    W 3 ≤ ENNReal.ofReal K ↔
      ∀ (v : ℝ → ℝ) (a l s : ℝ), l ≤ s → Profile v a l s → a ≤ K := by
  refine ⟨?_, transfer hK⟩
  intro hw v a l s _ H
  have hm : modulus 3 v (Set.Icc 0 1) ≤ 1 := by
    refine modulus_le_iff.mpr fun x h hx => ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (H.steps x h hx)
  have ht := isWhitneyBound_whitneyConst
    (show whitneyConst 3 (Set.Icc 0 1) ≠ ∞ from
      ne_of_lt (lt_of_le_of_lt hw ENNReal.ofReal_lt_top))
  have hle : ENNReal.ofReal a ≤ ENNReal.ofReal K := calc
    _ ≤ bestApprox 3 v (Set.Icc 0 1) := H.lower
    _ ≤ W 3 * modulus 3 v (Set.Icc 0 1) :=
      ht v H.cont (ne_of_lt (lt_of_le_of_lt hm (by norm_num)))
    _ ≤ ENNReal.ofReal K * 1 := mul_le_mul' hw hm
    _ = _ := mul_one _
  exact (ENNReal.ofReal_le_ofReal_iff hK).mp hle

/-- A common margin is required. Strict inequalities for individual functions
alone would not imply the strict bound on the constant. -/
theorem target_iff :
    W 3 < 9/14 ↔ ∃ k : ℝ, 0 ≤ k ∧ k < 9/14 ∧
      ∀ (v : ℝ → ℝ) (a l s : ℝ), l ≤ s → Profile v a l s → a ≤ k := by
  have eq : ENNReal.ofReal ((9:ℝ)/14) = 9/14 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [← eq]
  constructor
  · intro h
    have top := ne_of_lt (lt_trans h ENNReal.ofReal_lt_top)
    refine ⟨(W 3).toReal, ENNReal.toReal_nonneg, ?_, ?_⟩
    · apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 9/14)).mp
      rwa [ENNReal.ofReal_toReal top]
    · apply (bound_iff ENNReal.toReal_nonneg).mp
      rw [ENNReal.ofReal_toReal top]
  · rintro ⟨k,hk,hk',test⟩
    exact lt_of_le_of_lt ((bound_iff hk).mpr test)
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 9/14)).mpr hk')

end Whitney.Contacts
