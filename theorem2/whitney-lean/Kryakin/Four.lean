import WhitneyLean
import Kryakin.Three

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/-! Order four. The centered difference first confines a possible maximum
to the first two thirds of the first unit interval. Two translated
differences then give x < 4/13, so that one grid suffices. -/

variable {x : ℝ}

theorem Normalized.prim_four (H : Normalized 4 f) {v : ℝ}
    (hv : 0 ≤ v) (hv' : v ≤ 4) : |prim f v| ≤ 4/25 := by
  have he := H.primitive_bound (by decide) (v := v) ⟨hv, by simpa⟩
  rw [nodal_four] at he
  refine he.trans ?_
  rcases le_total v 2 with h | h
  · convert quartic_factor (r := 2-v) (by linarith) (by linarith) using 2
    ring
  · rw [← abs_neg]
    convert quartic_factor (r := v-2) (by linarith) (by linarith) using 2
    ring

theorem ZeroMeans.mean_four_mul (H : ZeroMeans 4 f) {a b : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 4) (hb : 0 ≤ b) (hb' : b ≤ 4) :
    (b-a)*lineMean f a b = prim f b - prim f a :=
  H.lineMean_mul ⟨ha, by simpa⟩ ⟨hb, by simpa⟩

theorem Normalized.means_four (H : Normalized 4 f) (a h b k : ℝ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (he : a+4*h ≤ 4)
    (hb : 0 ≤ b) (hk : 0 ≤ k) (hf : b+4*k ≤ 4) :
    |lineMean f a b - 4*lineMean f (a+h) (b+k) +
      6*lineMean f (a+2*h) (b+2*k) - 4*lineMean f (a+3*h) (b+3*k) +
      lineMean f (a+4*h) (b+4*k)| ≤ 1 := by
  have ht := H.meanDifference_bound (a := a) (h := h) (b := b) (k := k)
    (progression_mem ha hh (by simpa)) (progression_mem hb hk (by simpa))
  norm_num [meanDifference, Finset.sum_range_succ, Nat.choose] at ht
  convert ht using 1

theorem Peak.center_four (H : Peak 4 f x) {s : ℝ}
    (hs : 0 ≤ s) (h0 : s ≤ x) (h4 : x+3*s ≤ 4) :
    3*s ≤ 6*prim f (x+s) - 2*prim f (x+2*s) + prim f (x+3*s)/3
      - 10/3*prim f x - prim f (x-s) := by
  have hx : 0 ≤ x := hs.trans h0
  have he : |lineMean f x (x-s) - 4*f x +
      6*lineMean f x (x+s) - 4*lineMean f x (x+2*s) + lineMean f x (x+3*s)| ≤ 1 := by
    have hh := H.toNormalized.means_four x 0 (x-s) s hx le_rfl (by linarith)
      (by linarith) hs (by linarith)
    rw [sub_add_cancel, show x-s+2*s=x+s by ring, show x-s+3*s=x+2*s by ring,
      show x-s+4*s=x+3*s by ring] at hh
    simpa [lineMean_self] using hh
  rw [H.value] at he
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp he).1 hs
  have hm {b : ℝ} := H.toZeroMeans.mean_four_mul (a := x) (b := b) hx (by linarith)
  linarith only [hh, hm (b := x-s) (by linarith) (by linarith),
    hm (b := x+s) (by linarith) (by linarith), hm (b := x+2*s) (by linarith) (by linarith),
    hm (b := x+3*s) (by linarith) h4]

theorem Peak.first_cell_four (H : Peak 4 f x) : x ≤ 1 := by
  have hp := H.pos (by decide)
  have hu := H.loc.2
  norm_num at hu
  by_contra! h
  let s := (4-x)/3
  have hs : 0 ≤ s := by unfold s; linarith
  have h0 : s ≤ x := by unfold s; linarith
  have h4 : x+3*s = 4 := by unfold s; ring
  have hc := H.center_four hs h0 h4.le
  rw [h4, show prim f 4 = 0 by simpa [prim] using H.vanish 4 le_rfl] at hc
  have hm := @Normalized.prim_four f H.toNormalized
  linarith only [hu, h4, hc,
    (abs_le.mp (hm (v := x) hp.le (by linarith))).1,
    (abs_le.mp (hm (v := x+s) (by positivity) (by linarith))).2,
    (abs_le.mp (hm (v := x+2*s) (by positivity) (by linarith))).1,
    (abs_le.mp (hm (v := x-s) (by linarith) (by linarith))).1]

theorem Peak.center_cell_four (H : Peak 4 f x) :
    3*x ≤ 6*prim f (2*x) - 2*prim f (3*x) + prim f (4*x)/3 - 10/3*prim f x := by
  have hc := H.center_four H.loc.1 le_rfl (by linarith [H.first_cell_four])
  rw [sub_self, show prim f 0 = 0 by simp [prim], sub_zero] at hc
  convert hc using 1
  ring_nf

theorem Peak.six_four (H : Peak 4 f x) : 6*x ≤ 4 := by
  have hx := H.pos (by decide)
  have hu := H.first_cell_four
  have hm := @Normalized.prim_four f H.toNormalized
  linarith only [H.center_cell_four,
    (abs_le.mp (hm (v := x) hx.le (by linarith))).1,
    (abs_le.mp (hm (v := 2*x) (by positivity) (by linarith))).2,
    (abs_le.mp (hm (v := 3*x) (by positivity) (by linarith))).1,
    (abs_le.mp (hm (v := 4*x) (by positivity) (by linarith))).2]

/-- M(a,l) multiplied by the cell length d. -/
def moved4 (f : ℝ → ℝ) (a l d : ℝ) : ℝ :=
  (prim f (a+d) - prim f a) - 4*(prim f (a+l+d) - prim f (a+l)) +
    6*(prim f (a+2*l+d) - prim f (a+2*l)) - 4*(prim f (a+3*l+d) - prim f (a+3*l)) +
    (prim f (a+4*l+d) - prim f (a+4*l))

theorem Normalized.translated_four (H : Normalized 4 f) {a l d : ℝ}
    (ha : 0 ≤ a) (hl : 0 ≤ l) (hd : 0 ≤ d) (he : a+4*l+d ≤ 4) :
    |moved4 f a l d| ≤ d := by
  have hh := H.means_four a l (a+d) l ha hl (by linarith)
    (by linarith) hl (by linarith)
  rw [show a+d+l=a+l+d by ring, show a+d+2*l=a+2*l+d by ring,
      show a+d+3*l=a+3*l+d by ring, show a+d+4*l=a+4*l+d by ring] at hh
  have hm {t : ℝ} (ht : 0 ≤ t) (ht' : t+d ≤ 4) :
      prim f (t+d) - prim f t = d*lineMean f t (t+d) := by
    rw [← H.toZeroMeans.mean_four_mul ht (by linarith) (by linarith) ht', add_sub_cancel_left]
  unfold moved4
  rw [hm ha (by linarith), hm (t := a+l) (by linarith) (by linarith),
    hm (t := a+2*l) (by linarith) (by linarith),
    hm (t := a+3*l) (by linarith) (by linarith), hm (t := a+4*l) (by linarith) he]
  have hb := mul_le_mul_of_nonneg_left hh hd
  rw [← abs_of_nonneg hd, ← abs_mul, mul_one, abs_of_nonneg hd] at hb
  convert hb using 2
  ring

theorem Peak.small_four (H : Peak 4 f x) : 13*x ≤ 4 := by
  have hx := H.pos (by decide)
  have he := H.six_four
  have hm := @Normalized.prim_four f H.toNormalized
  have h₂ := (abs_le.mp (hm (v := 2*x) (by positivity) (by linarith))).2
  have h₃ := (abs_le.mp (hm (v := 3*x) (by positivity) (by linarith))).2
  have h₅ := (abs_le.mp (hm (v := 5*x) (by positivity) (by linarith))).1
  have h₆ := (abs_le.mp (hm (v := 6*x) (by positivity) he)).2
  have hc := H.center_cell_four
  have h₀ := (abs_le.mp (H.toNormalized.translated_four (a := 0)
    le_rfl hx.le hx.le (by linarith))).1
  have h₁ := (abs_le.mp (H.toNormalized.translated_four hx.le hx.le hx.le
    (by linarith))).1
  unfold moved4 at h₀ h₁
  rw [show prim f 0 = 0 by simp [prim] ] at h₀
  ring_nf at h₀ h₁ h₂ h₃ h₅ h₆ hc
  linarith only [h₀, h₁, h₂, h₃, h₅, h₆, hc]

def A4 (f : ℝ → ℝ) (x s : ℝ) : ℝ :=
  4*prim f (x+s) - 3*prim f (x+2*s) + 4/3*prim f (x+3*s) - prim f (x+4*s)/4

theorem A4_eq (f : ℝ → ℝ) (x s : ℝ) : A4 f x s = stepPrimitive 4 f x s := by
  norm_num [stepPrimitive, A4, Finset.sum_range_succ, Nat.choose]
  ring

theorem Peak.A4_bound (H : Peak 4 f x) {s : ℝ}
    (hs : 0 ≤ s) (he : x+4*s ≤ 4) : A4 f x s ≤ 13*x/12 := by
  have hx := H.pos (by decide)
  have hu := H.first_cell_four
  have ha := sub_nonneg.mp (H.stepPrimitive_bounds (t := 1-x/4) hs
    (by linarith) (by norm_num; linarith)).1
  rw [← A4_eq, ← A4_eq] at ha
  refine ha.trans ?_
  unfold A4
  rw [show x+(1-x/4) = 1+3*x/4 by ring, show x+2*(1-x/4) = 2+x/2 by ring,
      show x+3*(1-x/4) = 3+x/4 by ring, show x+4*(1-x/4) = 4 by ring,
      show prim f 4 = 0 by simpa [prim] using H.vanish 4 le_rfl]
  have hb {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 4) : |prim f t| ≤ |nodal 4 t| :=
    H.toNormalized.primitive_bound (by decide) ⟨ht, by simpa⟩
  have h1 := hb (t := 1+3*x/4) (by positivity) (by linarith)
  have h2 := hb (t := 2+x/2) (by positivity) (by linarith)
  have h3 := hb (t := 3+x/4) (by positivity) (by linarith)
  have hs₁ : nodal 4 (1+3*x/4) ≤ 0 := by
    rw [nodal_four]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith))
          (by linarith)) (by linarith)) (by linarith)) (by norm_num)
  have hs₂ : 0 ≤ nodal 4 (2+x/2) := by
    rw [nodal_four]
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (by linarith)
        (by linarith)) (by linarith)) (by linarith)) (by linarith)) (by norm_num)
  have hs₃ : nodal 4 (3+x/4) ≤ 0 := by
    rw [nodal_four]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (by linarith)) (by linarith)) (by linarith)) (by norm_num)
  rw [abs_of_nonpos hs₁, nodal_four] at h1
  rw [abs_of_nonneg hs₂, nodal_four] at h2
  rw [abs_of_nonpos hs₃, nodal_four] at h3
  have hr : 0 ≤ 329*x^3-2420*x^2+4000*x+4160 := by
    nlinarith [pow_nonneg hx.le 3]
  linarith only [(abs_le.mp h1).2, (abs_le.mp h2).1, (abs_le.mp h3).2,
    mul_nonneg (sq_nonneg x) hr]

/-- The order-four certificate uses seven increments of the primitive,
four translated differences, one centered difference and two steps of A. -/
theorem excludesPeak_four : ExcludesPeak 4 := by
  intro f x H
  have hp := H.pos (by decide)
  have he := H.small_four
  have inc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 4) :=
    abs_le.mp (H.increment ha hab (by simpa using hb))
  have move {a l : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hend : a+4*l+x ≤ 4) :=
    abs_le.mp (H.toNormalized.translated_four ha hl hp.le hend)
  have u2 := (inc (a := x) (b := 2*x) hp.le (by linarith) (by linarith)).2
  have u3 := (inc (a := 2*x) (b := 3*x) (by positivity) (by linarith) (by linarith)).2
  have u9 := (inc (a := 8*x) (b := 9*x) (by positivity) (by linarith) (by linarith)).1
  have u10 := (inc (a := 9*x) (b := 10*x) (by positivity) (by linarith) (by linarith)).1
  have u11 := (inc (a := 10*x) (b := 11*x) (by positivity) (by linarith) (by linarith)).2
  have u12 := (inc (a := 11*x) (b := 12*x) (by positivity) (by linarith) (by linarith)).1
  have u13 := (inc (a := 12*x) (b := 13*x) (by positivity) (by linarith) he).2
  have m01 := (move (a := 0) le_rfl hp.le (by linarith)).1
  have m02 := (move (a := 0) (l := 2*x) le_rfl (by positivity) (by linarith)).2
  have m21 := (move (a := 2*x) (by positivity) hp.le (by linarith)).2
  have m32 := (move (a := 3*x) (l := 2*x) (by positivity) (by positivity) (by linarith)).2
  have hc := H.center_cell_four
  have a2 := H.A4_bound (s := 2*x) (by positivity) (by linarith)
  have a3 := H.A4_bound (s := 3*x) (by positivity) (by linarith)
  unfold moved4 at m01 m02 m21 m32
  unfold A4 at a2 a3
  rw [show prim f 0 = 0 by simp [prim] ] at m01 m02
  ring_nf at u2 u3 u9 u10 u11 u12 u13 m01 m02 m21 m32 hc a2 a3
  have h : 31778*x ≤ 0 := by
    linear_combination 1350438*u2 + 178714*u3 + 73590*u9 + 557*u10 +
      13419*u11 + 979*u12 + 13419*u13 + 447656*m01 + 159978*m02 +
      1028622*hc + 116464*m21 + 14398*m32 + 578148*a2 + 53676*a3
  linarith only [h, hp]

theorem order_four : IsLeast {K : ℝ≥0∞ | IsMeanBound 4 K} 1 :=
  exact_of_excludesPeak (by decide) excludesPeak_four

/-- Both conclusions of Theorem 1 for each positive order at most four. -/
theorem theorem_one_through_four (hn : 0 < n) (hn' : n ≤ 4) :
    IsLeast {K : ℝ≥0∞ | IsMeanBound n K} 1 ∧
    ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) →
      ¬ EqOn g (fun t => (meanPoly n g).eval t) (Icc 0 1) →
      supDist g (fun t => (meanPoly n g).eval t) (Icc 0 1) < modulus n g (Icc 0 1) := by
  by_cases he : n = 4
  · subst n
    exact ⟨order_four, fun _ hg hne => strict_of_excludesPeak hn excludesPeak_four hg hne⟩
  · exact theorem_one_through_three hn (by omega)

end Whitney.Kryakin
