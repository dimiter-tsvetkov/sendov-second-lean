import WhitneyLean
import Kryakin.Reduction

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/-! First order. -/

theorem excludesPeak_one : ExcludesPeak 1 := by
  intro f x H
  have hc := H.cont
  have hz := H.vanish 1 le_rfl
  have hb := H.bound
  have hx : x ∈ Icc (0:ℝ) 1 := by
    have hu := H.loc.2
    norm_num at hu
    exact ⟨H.loc.1, by linarith⟩
  norm_num only [Nat.cast_one] at hc hz hb
  have hnn : ∀ t ∈ Ioc (0:ℝ) 1, 0 ≤ f t := by
    intro t ht
    have he := abs_sub_le_modulus_one (show modulus 1 f (Icc 0 1) ≠ ∞ from
      ne_top_of_le_ne_top ENNReal.one_ne_top hb) hx (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1.le, ht.2⟩)
    have hω := ENNReal.toReal_mono ENNReal.one_ne_top hb
    rw [ENNReal.toReal_one] at hω
    linarith [(abs_le.mp he).2, H.value]
  have hpos := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => (0:ℝ)) zero_lt_one continuousOn_const hc hnn
    ⟨x, hx, by rw [H.value]; exact zero_lt_one⟩
  simp [hz] at hpos

theorem order_one : IsLeast {K : ℝ≥0∞ | IsMeanBound 1 K} 1 :=
  exact_of_excludesPeak (by decide) excludesPeak_one

/-! Order two without certificates.

A maximum at x forces the integral over [0,2x] to exceed x by
the centered difference. A second family of differences starts at x.
Its integral, together with the two vanishing cell means, gives
the opposite inequality.
-/

theorem diff_two_at (f : ℝ → ℝ) (z h : ℝ) :
    diff 2 h f z = f z - 2*f (z+h) + f (z+2*h) := by
  norm_num [diff, Finset.sum_range_succ, Nat.choose]
  ring

theorem Normalized.step_two (H : Normalized 2 f) {z h : ℝ}
    (hz : 0 ≤ z) (hh : 0 ≤ h) (he : z+2*h ≤ 2) :
    |f z - 2*f (z+h) + f (z+2*h)| ≤ 1 := by
  rw [← diff_two_at]
  refine H.step fun j hj => ?_
  interval_cases j <;> norm_num <;> constructor <;> linarith

theorem Peak.centered_two {x : ℝ} (H : Peak 2 f x) : x < prim f (2*x) := by
  have hp := H.pos (by decide)
  have hu : x ≤ 1 := by simpa using H.loc.2
  have hc : ContinuousOn (fun t => f (x-t)) (Icc 0 x) := by
    refine H.cont.comp (f := fun t => x-t) (by fun_prop) ?_
    intro t ht
    norm_num
    constructor <;> linarith [ht.1,ht.2]
  have hd : ContinuousOn (fun t => f (x+t)) (Icc 0 x) := by
    refine H.cont.comp (f := fun t => x+t) (by fun_prop) ?_
    intro t ht
    norm_num
    constructor <;> linarith [ht.1,ht.2]
  have he : (∫ t in (0:ℝ)..x, (1:ℝ)) < ∫ t in (0:ℝ)..x, f (x-t) + f (x+t) := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hp continuousOn_const (hc.add hd)
    · intro t ht
      have h := H.toNormalized.step_two (z := x-t) (h := t)
        (sub_nonneg.mpr ht.2) ht.1.le (by linarith [ht.2])
      rw [sub_add_cancel, H.value, show x-t+2*t = x+t by ring] at h
      change 1 ≤ f (x-t) + f (x+t)
      linarith [(abs_le.mp h).1]
    · refine ⟨0, ⟨le_rfl, hp.le⟩, ?_⟩
      norm_num [H.value]
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) (↑(2:ℕ)) := by norm_num
  have h1 : x ∈ Icc (0:ℝ) (↑(2:ℕ)) := ⟨hp.le, by norm_num; linarith⟩
  have h2 : 2*x ∈ Icc (0:ℝ) (↑(2:ℕ)) := ⟨by positivity, by norm_num; linarith⟩
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add
      (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hp.le]))
      (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hp.le])),
    intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_comp_add_left,
    sub_self, sub_zero, add_zero, ← two_mul,
    intervalIntegral.integral_add_adjacent_intervals (int_segment H.toZeroMeans h0 h1)
      (int_segment H.toZeroMeans h1 h2)] at he
  simpa [prim] using he

theorem Peak.forward_two {x : ℝ} (H : Peak 2 f x) (h3 : 3*x ≤ 2) :
    4 * (prim f (1+x/2) - prim f (2*x)) ≥ -prim f (3*x) := by
  have hp := H.pos (by decide)
  have hr : 2*x ≤ 1+x/2 := by linarith
  have hc : ContinuousOn (fun t => f (-x + 2*t)) (Icc (2*x) (1+x/2)) := by
    refine H.cont.comp (f := fun t => -x+2*t) (by fun_prop) ?_
    intro t ht
    norm_num
    constructor <;> linarith [ht.1, ht.2]
  have ha : 2*x ∈ Icc (0:ℝ) (↑(2:ℕ)) := ⟨by positivity, by norm_num; linarith⟩
  have hb : 1+x/2 ∈ Icc (0:ℝ) (↑(2:ℕ)) := ⟨by positivity, by norm_num; linarith⟩
  have hd : 3*x ∈ Icc (0:ℝ) (↑(2:ℕ)) := ⟨by positivity, by simpa using h3⟩
  have ht := int_segment H.toZeroMeans ha hb
  have he : (∫ t in 2*x..1+x/2, f (-x+2*t)) ≤ ∫ t in 2*x..1+x/2, 2*f t := by
    refine intervalIntegral.integral_mono_on hr (ContinuousOn.intervalIntegrable
      (by rwa [uIcc_of_le hr])) (ht.const_mul _) ?_
    intro t hh
    have h := H.toNormalized.step_two (z := x) (h := t-x)
      hp.le (by linarith [hh.1]) (by linarith [hh.2])
    rw [H.value, add_sub_cancel, show x+2*(t-x) = -x+2*t by ring] at h
    linarith [(abs_le.mp h).2]
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_mul f (by norm_num : (2:ℝ) ≠ 0),
      show -x+2*(2*x)=3*x by ring, show -x+2*(1+x/2)=2 by ring, smul_eq_mul,
      H.toZeroMeans.segment ha hb, H.toZeroMeans.segment hd (b := 2) (by norm_num)] at he
  have he2 : prim f 2 = 0 := by simpa [prim] using H.vanish 2 le_rfl
  rw [he2] at he
  linarith

theorem excludesPeak_two : ExcludesPeak 2 := by
  intro f x H
  have hp := H.pos (by decide)
  have hu : x ≤ 1 := by simpa using H.loc.2
  have he := H.centered_two
  have he1 : prim f 1 = 0 := by simpa [prim] using H.vanish 1 (by decide)
  have he2 : prim f 2 = 0 := by simpa [prim] using H.vanish 2 le_rfl
  rcases le_total (3*x) 2 with h | h
  · have right := H.forward_two h
    have ha := H.increment (a := 1) (b := 1+x/2) zero_le_one
      (by linarith) (by norm_num; linarith)
    have hb := H.increment (a := 2*x) (b := 3*x) (by positivity)
      (by linarith) (by simpa using h)
    linarith [(abs_le.mp ha).2, (abs_le.mp hb).2]
  · have ha := H.increment (a := 2*x) (b := 2) (by positivity) (by linarith) (by norm_num)
    linarith [(abs_le.mp ha).1]

theorem order_two : IsLeast {K : ℝ≥0∞ | IsMeanBound 2 K} 1 :=
  exact_of_excludesPeak (by decide) excludesPeak_two

/-- Both assertions of Theorem 1 for the first two orders. -/
theorem theorem_one_low_orders (hn : n = 1 ∨ n = 2) :
    IsLeast {K : ℝ≥0∞ | IsMeanBound n K} 1 ∧
    ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) →
      ¬ EqOn g (fun t => (meanPoly n g).eval t) (Icc 0 1) →
      supDist g (fun t => (meanPoly n g).eval t) (Icc 0 1) < modulus n g (Icc 0 1) := by
  have hp : 0 < n := by omega
  have hex : ExcludesPeak n := by
    rcases hn with rfl | rfl
    · exact excludesPeak_one
    · exact excludesPeak_two
  exact ⟨exact_of_excludesPeak hp hex, fun _ hf hne => strict_of_excludesPeak hp hex hf hne⟩

end Whitney.Kryakin
