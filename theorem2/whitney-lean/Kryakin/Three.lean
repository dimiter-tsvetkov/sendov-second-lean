import WhitneyLean
import Kryakin.Means
import Kryakin.Orders

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/-! Order three. The primitive is bounded by 1/6 on the entire interval.
Averaging a difference with its second node fixed excludes x > 5/12. -/

variable {x : ℝ}

theorem ZeroMeans.mean_three_mul (H : ZeroMeans 3 f) {a b : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 3) (hb : 0 ≤ b) (hb' : b ≤ 3) :
    (b-a)*lineMean f a b = prim f b - prim f a :=
  H.lineMean_mul ⟨ha, by simpa⟩ ⟨hb, by simpa⟩

theorem nodal_three (v : ℝ) :
    nodal 3 v = (v*(3-v))*(2-v*(3-v))/6 := by
  norm_num [nodal, Finset.prod_range_succ]
  ring

theorem Normalized.prim_three (H : Normalized 3 f) {v : ℝ}
    (hv : 0 ≤ v) (hv' : v ≤ 3) : |prim f v| ≤ 1/6 := by
  have he := H.primitive_bound (by decide) (v := v) ⟨hv, by simpa⟩
  rw [nodal_three] at he
  refine he.trans (abs_le.mpr ⟨?_, ?_⟩)
  · have hlo := mul_nonneg hv (sub_nonneg.mpr hv')
    have hup : v*(3-v) ≤ 9/4 := by nlinarith [sq_nonneg (2*v-3)]
    nlinarith [mul_nonneg hlo (sub_nonneg.mpr hup)]
  · nlinarith [sq_nonneg (v*(3-v)-1)]

theorem Peak.center_three (H : Peak 3 f x) {s : ℝ}
    (hs : 0 ≤ s) (h0 : s ≤ x) (h3 : x+2*s ≤ 3) :
    2*s ≤ 3*prim f (x+s) - 3/2*prim f x - prim f (x-s) - prim f (x+2*s)/2 := by
  have hx : 0 ≤ x := hs.trans h0
  have he : |lineMean f x (x-s) - 3*f x +
      3*lineMean f x (x+s) - lineMean f x (x+2*s)| ≤ 1 := by
    have hh := H.toNormalized.means_three x 0 (x-s) s hx le_rfl (by linarith)
      (by linarith) hs (by linarith)
    rw [sub_add_cancel, show x-s+2*s=x+s by ring, show x-s+3*s=x+2*s by ring] at hh
    simpa [lineMean_self] using hh
  rw [H.value] at he
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp he).1 hs
  have hm {b : ℝ} := H.toZeroMeans.mean_three_mul (a := x) (b := b) hx (by linarith)
  linarith only [hh, hm (b := x-s) (by linarith) (by linarith),
    hm (b := x+s) (by linarith) (by linarith), hm (b := x+2*s) (by linarith) h3]

theorem Peak.small_three (H : Peak 3 f x) : x ≤ 5/12 := by
  have hp := H.pos (by decide)
  have hu : x ≤ 3/2 := by simpa using H.loc.2
  have hm := @Normalized.prim_three f H.toNormalized
  have h1 := abs_le.mp (hm (v := x) hp.le (by linarith))
  by_cases hx : x ≤ 1
  · have hc := H.center_three hp.le le_rfl (by linarith)
    rw [sub_self, show prim f 0 = 0 by simp [prim] ] at hc
    have h2 := abs_le.mp (hm (v := x+x) (by positivity) (by linarith))
    have h3 := abs_le.mp (hm (v := x+2*x) (by positivity) (by linarith))
    linarith
  · let s := (3-x)/2
    have hs : 0 ≤ s := by unfold s; linarith
    have h0 : s ≤ x := by unfold s; linarith
    have h3 : x+2*s = 3 := by unfold s; ring
    have hc := H.center_three hs h0 h3.le
    rw [h3, show prim f 3 = 0 by simpa [prim] using H.vanish 3 le_rfl] at hc
    have h2 := abs_le.mp (hm (v := x+s) (by positivity) (by linarith))
    have h4 := abs_le.mp (hm (v := x-s) (by linarith) (by linarith))
    linarith

/-- The expression A of Section 6, for n = 3. -/
def A3 (f : ℝ → ℝ) (x s : ℝ) : ℝ :=
  3*prim f (x+s) - 3/2*prim f (x+2*s) + prim f (x+3*s)/3

theorem A3_eq (f : ℝ → ℝ) (x s : ℝ) : A3 f x s = stepPrimitive 3 f x s := by
  norm_num [stepPrimitive, A3, Finset.sum_range_succ, Nat.choose]
  ring

theorem Peak.A3_mono (H : Peak 3 f x) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : x+3*t ≤ 3) : A3 f x s ≤ A3 f x t := by
  rw [A3_eq, A3_eq]
  exact sub_nonneg.mp (H.stepPrimitive_bounds hs hst (by simpa using ht)).1

theorem Peak.A3_bound (H : Peak 3 f x) {s : ℝ}
    (hs : 0 ≤ s) (he : x+3*s ≤ 3) : A3 f x s ≤ 5*x/6 := by
  have hx := H.pos (by decide)
  have hu := H.small_three
  refine (H.A3_mono (t := 1-x/3) hs (by linarith) (by linarith)).trans ?_
  unfold A3
  rw [show x+(1-x/3) = 1+2*x/3 by ring, show x+2*(1-x/3) = 2+x/3 by ring,
      show x+3*(1-x/3) = 3 by ring, show prim f 3 = 0 by simpa [prim] using H.vanish 3 le_rfl]
  have h1 : |prim f (1+2*x/3)| ≤ |nodal 3 (1+2*x/3)| :=
    H.toNormalized.primitive_bound (by decide) ⟨by positivity, by norm_num; linarith⟩
  have h2 : |prim f (2+x/3)| ≤ |nodal 3 (2+x/3)| :=
    H.toNormalized.primitive_bound (by decide) ⟨by positivity, by norm_num; linarith⟩
  have hp : nodal 3 (1+2*x/3) ≤ 0 := by
    rw [nodal_three, show (1+2*x/3)*(3-(1+2*x/3))*(2-(1+2*x/3)*(3-(1+2*x/3)))/6 =
        -(2*x*(3-x)*(3-2*x)*(2*x+3)/243) by ring]
    have h3 : 0 ≤ 3-x := by linarith
    have h4 : 0 ≤ 3-2*x := by linarith
    exact neg_nonpos.mpr (by positivity)
  have hq : 0 ≤ nodal 3 (2+x/3) := by
    rw [nodal_three, show (2+x/3)*(3-(2+x/3))*(2-(2+x/3)*(3-(2+x/3)))/6 =
        x*(3-x)*(x+3)*(x+6)/486 by ring]
    have h3 : 0 ≤ 3-x := by linarith
    positivity
  rw [abs_of_nonpos hp, nodal_three] at h1
  rw [abs_of_nonneg hq, nodal_three] at h2
  have hr : 0 ≤ 63+102*x-31*x^2 := by nlinarith
  linarith only [(abs_le.mp h1).2, (abs_le.mp h2).1, mul_nonneg (sq_nonneg x) hr]

theorem Normalized.translated_three (H : Normalized 3 f) {a d : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (he : a+4*d ≤ 3) :
    -d ≤ -prim f a + 4*prim f (a+d) - 6*prim f (a+2*d)
      + 4*prim f (a+3*d) - prim f (a+4*d) := by
  have hh := H.means_three a d (a+d) d ha hd (by linarith)
    (by linarith) hd (by linarith)
  rw [show a+d+d=a+2*d by ring, show a+d+2*d=a+3*d by ring,
      show a+d+3*d=a+4*d by ring] at hh
  have hb := mul_le_mul_of_nonneg_left (abs_le.mp hh).1 hd
  have hm {u v : ℝ} := @ZeroMeans.mean_three_mul f H.toZeroMeans u v
  linarith only [hb,
    hm (u := a) (v := a+d) ha (by linarith) (by linarith) (by linarith),
    hm (u := a+d) (v := a+2*d) (by linarith) (by linarith) (by linarith) (by linarith),
    hm (u := a+2*d) (v := a+3*d) (by linarith) (by linarith) (by linarith) (by linarith),
    hm (u := a+3*d) (v := a+4*d) (by linarith) (by linarith) (by linarith) he]

/-- The eight inequalities would imply 29*x ≤ 0. -/
theorem incompatible_three {d y₁ y₂ y₃ y₄ y₅ y₆ y₇ : ℝ} (hd : 0 < d)
    (h₁ : y₃-y₂ ≤ d) (h₂ : y₅-y₄ ≤ d) (h₃ : -d ≤ y₇-y₆)
    (h₄ : -d ≤ 4*y₁-6*y₂+4*y₃-y₄)
    (h₅ : 2*d ≤ 3*y₂-3/2*y₁-y₃/2)
    (h₆ : -d ≤ -y₃+4*y₄-6*y₅+4*y₆-y₇)
    (h₇ : 3*y₂-3/2*y₃+y₄/3 ≤ 5*d/6)
    (h₈ : 3*y₃-3/2*y₅+y₇/3 ≤ 5*d/6) : False := by
  have h : 29*d ≤ 0 := by
    linear_combination 78*h₁ + 75*h₂ + 40*h₃ + 87*h₄ + 232*h₅ + 10*h₆ + 84*h₇ + 90*h₈
  linarith

theorem excludesPeak_three : ExcludesPeak 3 := by
  intro f x H
  have hp := H.pos (by decide)
  have hu := H.small_three
  have h₁ := (abs_le.mp (H.increment (a := 2*x) (b := 3*x)
    (by positivity) (by linarith) (by norm_num; linarith))).2
  have h₂ := (abs_le.mp (H.increment (a := 4*x) (b := 5*x)
    (by positivity) (by linarith) (by norm_num; linarith))).2
  have h₃ := (abs_le.mp (H.increment (a := 6*x) (b := 7*x)
    (by positivity) (by linarith) (by norm_num; linarith))).1
  have h₄ := H.toNormalized.translated_three (a := 0) le_rfl hp.le (by linarith)
  have h₅ := H.center_three hp.le le_rfl (by linarith)
  have h₆ := H.toNormalized.translated_three (a := 3*x) (by positivity) hp.le (by linarith)
  have h₇ := H.A3_bound hp.le (by linarith)
  have h₈ := H.A3_bound (s := 2*x) (by positivity) (by linarith)
  unfold A3 at h₇ h₈
  have hz : prim f 0 = 0 := by simp [prim]
  simp only [zero_add, sub_self, hz, neg_zero, sub_zero] at h₄ h₅
  refine incompatible_three (y₁ := prim f x) (y₂ := prim f (2*x)) (y₃ := prim f (3*x))
    (y₄ := prim f (4*x)) (y₅ := prim f (5*x)) (y₆ := prim f (6*x)) (y₇ := prim f (7*x))
    hp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linarith only [h₁]
  · linarith only [h₂]
  · linarith only [h₃]
  · exact h₄
  · convert h₅ using 1
    ring_nf
  · convert h₆ using 1
    ring_nf
  · convert h₇ using 1
    ring_nf
  · convert h₈ using 1
    ring_nf

theorem order_three : IsLeast {K : ℝ≥0∞ | IsMeanBound 3 K} 1 :=
  exact_of_excludesPeak (by decide) excludesPeak_three

/-- Both conclusions of Theorem 1 for each positive order at most three. -/
theorem theorem_one_through_three (hn : 0 < n) (hn' : n ≤ 3) :
    IsLeast {K : ℝ≥0∞ | IsMeanBound n K} 1 ∧
    ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) →
      ¬ EqOn g (fun t => (meanPoly n g).eval t) (Icc 0 1) →
      supDist g (fun t => (meanPoly n g).eval t) (Icc 0 1) < modulus n g (Icc 0 1) := by
  by_cases he : n = 3
  · subst n
    exact ⟨order_three, fun _ hg hne => strict_of_excludesPeak hn excludesPeak_three hg hne⟩
  · exact theorem_one_low_orders (by omega)

end Whitney.Kryakin
