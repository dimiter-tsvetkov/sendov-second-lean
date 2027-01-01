import WhitneyLean
import Kryakin.Primitive

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/-! Reduction of Theorem 1 to a normalized maximum on the left half. -/

theorem Normalized.reflect (H : Normalized n f) :
    Normalized n (fun t => f (n-t)) := by
  have hmem {x : ℝ} (hx : x ∈ Icc (0:ℝ) n) : (n:ℝ)-x ∈ Icc (0:ℝ) n :=
    ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  refine ⟨⟨H.cont.comp (f := fun t => (n:ℝ)-t) (by fun_prop)
      (fun _ hx => hmem hx), ?_⟩, ?_⟩
  · intro j hj
    have hnj : ((n-j:ℕ):ℝ) ∈ Icc (0:ℝ) n :=
      ⟨by positivity, by exact_mod_cast Nat.sub_le n j⟩
    have he := intervalIntegral.integral_add_adjacent_intervals
      (int_segment H.toZeroMeans ⟨le_rfl, by positivity⟩ hnj)
      (int_segment H.toZeroMeans hnj ⟨by positivity, le_rfl⟩)
    rw [H.vanish (n-j) (Nat.sub_le n j), zero_add, H.vanish n le_rfl] at he
    rw [intervalIntegral.integral_comp_sub_left, sub_zero, ← Nat.cast_sub hj]
    exact he
  · have hs : (fun t : ℝ => -1*t + n) ⁻¹' Icc (0:ℝ) n = Icc (0:ℝ) n := by
      ext t
      simp only [mem_preimage, mem_Icc]
      constructor <;> intro ht <;> constructor <;> linarith [ht.1,ht.2]
    have hm := modulus_comp_affine (n := n) (J := Icc 0 n) (f := f)
      (show (-1:ℝ) ≠ 0 by norm_num) n
    rw [hs] at hm
    simp only [neg_one_mul, neg_add_eq_sub] at hm
    exact hm.le.trans H.bound

def ExcludesPeak (n : ℕ) : Prop := ∀ f : ℝ → ℝ, ∀ x : ℝ, Peak n f x → False

theorem Peak.not_node {x : ℝ} (H : Peak n f x) (hn : 0 < n)
    {i : ℕ} (hi : i ≤ n) : x ≠ (i:ℝ) := by
  intro hx
  have he := H.node_bound hn hi
  rw [← hx, H.value, abs_one, mul_one] at he
  exact he.not_ge (by exact_mod_cast Nat.choose_pos hi)

theorem Peak.pos {x : ℝ} (H : Peak n f x) (hn : 0 < n) : 0 < x :=
  lt_of_le_of_ne H.loc.1 (Ne.symm (by simpa using H.not_node hn (Nat.zero_le n)))

theorem ExcludesPeak.no_max {x : ℝ} (hex : ExcludesPeak n) (H : Normalized n f)
    (hb : ∀ t ∈ Icc (0:ℝ) n, |f t| ≤ 1) (hx : x ∈ Icc (0:ℝ) n)
    (h1 : f x = 1) : False := by
  rcases le_total x ((n:ℝ)/2) with hl | hr
  · exact hex f x ⟨H, ⟨hx.1, hl⟩, hb, h1⟩
  · refine hex _ ((n:ℝ)-x) ⟨H.reflect, ⟨sub_nonneg.mpr hx.2, by linarith⟩, ?_, ?_⟩
    · exact fun t ht => hb _ ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    · simpa

theorem dilate_residual (hn : 0 < n) (hf : ContinuousOn f (Icc 0 1))
    (c : ℝ) : ZeroMeans n (fun t => c * residual n f (t/n)) := by
  refine ⟨continuousOn_const.mul ((residual_continuous n hf).comp
    (f := fun t => t/(n:ℝ)) (by fun_prop) (fun _ ht => dilate_mem hn ht)), ?_⟩
  intro j hj
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div _ (by positivity : (n:ℝ) ≠ 0), zero_div,
    show (j:ℝ)/n = node n j from rfl, residual_primitive_zero hn hf hj, smul_zero, mul_zero]

theorem dilate_modulus (hn : 0 < n) (f : ℝ → ℝ) (c : ℝ) :
    modulus n (fun t => c * residual n f (t/n)) (Icc 0 n) =
      ENNReal.ofReal |c| * modulus n f (Icc 0 1) := by
  have hp : (n:ℝ) ≠ 0 := by positivity
  rw [← scale_modulus hn]
  simp only [mul_div_cancel_left₀ _ hp, modulus_const_mul, residual_modulus hn,
    Real.eNorm_eq_ofReal_abs]

theorem strict_of_excludesPeak (hn : 0 < n) (hex : ExcludesPeak n)
    (hf : ContinuousOn f (Icc 0 1))
    (hne : ¬ EqOn f (fun t => (meanPoly n f).eval t) (Icc 0 1)) :
    supDist f (fun t => (meanPoly n f).eval t) (Icc 0 1) < modulus n f (Icc 0 1) := by
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (residual_continuous n hf).abs
  have hne' : residual n f u ≠ 0 := by
    intro haz
    apply hne
    intro t ht
    have he : |residual n f t| ≤ |residual n f u| := hmax ht
    rw [haz, abs_zero] at he
    exact sub_eq_zero.mp (abs_nonpos_iff.mp he)
  have he : supDist f (fun t => (meanPoly n f).eval t) (Icc 0 1) ≤
      ENNReal.ofReal |residual n f u| := by
    refine supDist_le_iff.mpr fun t ht => ?_
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hmax ht)
  refine he.trans_lt (lt_of_not_ge fun hω => ?_)
  let c := (residual n f u)⁻¹
  have hc : |c| * |residual n f u| = 1 := by
    rw [← abs_mul, inv_mul_cancel₀ hne', abs_one]
  have hnorm : Normalized n (fun t => c * residual n f (t/n)) := by
    refine ⟨dilate_residual hn hf c, ?_⟩
    rw [dilate_modulus hn]
    refine (mul_le_mul_right hω _).trans ?_
    rw [← ENNReal.ofReal_mul (abs_nonneg _), hc, ENNReal.ofReal_one]
  refine hex.no_max (x := (n:ℝ)*u) hnorm ?_ ⟨mul_nonneg (by positivity) hu.1,
    mul_le_of_le_one_right (by positivity) hu.2⟩ ?_
  · intro t ht
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hmax (dilate_mem hn ht)) (abs_nonneg c)).trans hc.le
  · rw [mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]
    exact inv_mul_cancel₀ hne'

theorem exact_of_excludesPeak (hn : 0 < n) (hex : ExcludesPeak n) :
    IsLeast {K : ℝ≥0∞ | IsMeanBound n K} 1 := by
  refine ⟨?_, fun _ hk => one_le_of_isMeanBound hk⟩
  intro f hf
  rw [one_mul]
  by_cases he : EqOn f (fun t => (meanPoly n f).eval t) (Icc 0 1)
  · refine supDist_le_iff.mpr fun t ht => ?_
    simp [he ht]
  · exact (strict_of_excludesPeak hn hex hf he).le

theorem Peak.increment {x a b : ℝ} (H : Peak n f x)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ n) :
    |prim f b - prim f a| ≤ b-a := by
  rw [← H.toZeroMeans.segment ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := f) (a := a) (b := b) (C := 1) (by
      intro t ht
      rw [uIoc_of_le hab] at ht
      rw [Real.norm_eq_abs]
      exact H.maxAbs _ ⟨ha.trans ht.1.le, ht.2.trans hb⟩)
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using h

end Whitney.Kryakin
