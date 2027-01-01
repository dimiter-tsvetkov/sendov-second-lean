import SendovSecond.Products
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp

/-! # Averages of differences on `[0,n]`.

The functions have zero integrals over `[j-1,j]`, `1 ≤ j ≤ n`. -/

open Finset MeasureTheory
open scoped ENNReal Interval
namespace Sendov

/-- `f` is continuous on `[0,n]` and its integrals over `[0,j]` are zero for `0 ≤ j ≤ n`. -/
structure ZeroMeans (n : ℕ) (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Set.Icc 0 n)
  vanish : ∀ j : ℕ, j ≤ n → (∫ t in (0 : ℝ)..j, f t) = 0

/-- In addition the modulus of `f` on `[0,n]` is at most one. -/
structure Normalized (n : ℕ) (f : ℝ → ℝ) : Prop extends ZeroMeans n f where
  bound : modulus n f (Set.Icc 0 n) ≤ 1

theorem Normalized.step {n : ℕ} {f : ℝ → ℝ} (H : Normalized n f) {x h : ℝ}
    (hx : ∀ j : ℕ, j ≤ n → x + j * h ∈ Set.Icc (0 : ℝ) n) : |diff n h f x| ≤ 1 := by
  have h1 := (le_modulus (f := f) hx).trans H.bound
  rw [Real.eNorm_eq_ofReal_abs] at h1
  exact ENNReal.ofReal_le_one.mp h1

/-- The primitive that is zero at zero. -/
noncomputable def prim (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, f t

/-- The point `x + (y-x) r` of the segment from `x` to `y`. -/
def ray (x y r : ℝ) : ℝ := x + (y - x) * r

/-- The mean value of `f` on the segment with ends `a` and `b`. -/
noncomputable def lineMean (f : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ r in (0 : ℝ)..1, f (ray a b r)

/-- The `n`th difference of the means over the segments `[a+jh, b+jk]`. -/
noncomputable def meanDifference (n : ℕ) (f : ℝ → ℝ) (a h b k : ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * lineMean f (a + j * h) (b + j * k)

variable {n : ℕ} {f : ℝ → ℝ}

theorem ray_mem {L a b r : ℝ} (ha : a ∈ Set.Icc 0 L) (hb : b ∈ Set.Icc 0 L)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : ray a b r ∈ Set.Icc 0 L := by
  have e : ray a b r = (1 - r) * a + r * b := by unfold ray; ring
  have h1 : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
  rw [e]
  constructor
  · exact add_nonneg (mul_nonneg h1 ha.1) (mul_nonneg hr.1 hb.1)
  · nlinarith [mul_le_mul_of_nonneg_left ha.2 h1, mul_le_mul_of_nonneg_left hb.2 hr.1]

theorem ray_progression (a h b k r t : ℝ) :
    ray a b r + t * ray h k r = ray (a + t * h) (b + t * k) r := by
  unfold ray
  ring

theorem ray_self (a r : ℝ) : ray a a r = a := by simp [ray]

theorem lineMean_self (f : ℝ → ℝ) (a : ℝ) : lineMean f a a = f a := by
  simp [lineMean, ray_self]

theorem ZeroMeans.integrable (H : ZeroMeans n f) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) n)
    (hb : b ∈ Set.Icc (0 : ℝ) n) : IntervalIntegrable f volume a b :=
  (H.cont.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

theorem zero_mem (n : ℕ) : (0 : ℝ) ∈ Set.Icc (0 : ℝ) n := ⟨le_rfl, Nat.cast_nonneg n⟩

theorem nat_mem {j n : ℕ} (hj : j ≤ n) : (j : ℝ) ∈ Set.Icc (0 : ℝ) n :=
  ⟨Nat.cast_nonneg j, by exact_mod_cast hj⟩

theorem ZeroMeans.lineMean_mul (H : ZeroMeans n f) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) n)
    (hb : b ∈ Set.Icc (0 : ℝ) n) : (b - a) * lineMean f a b = prim f b - prim f a := by
  unfold lineMean ray prim
  rw [intervalIntegral.mul_integral_comp_add_mul, intervalIntegral.integral_interval_sub_left
    (H.integrable (zero_mem n) hb) (H.integrable (zero_mem n) ha), mul_zero, add_zero, mul_one,
    add_sub_cancel]

theorem mean_chord (H : ZeroMeans n f) {p u v : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) n)
    (hu : u ∈ Set.Icc (0 : ℝ) n) (hv : v ∈ Set.Icc (0 : ℝ) n) :
    (v - p) * lineMean f p v - (u - p) * lineMean f p u = (v - u) * lineMean f u v := by
  rw [H.lineMean_mul hp hv, H.lineMean_mul hp hu, H.lineMean_mul hu hv]
  ring

theorem progression_mem {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (he : x + n * h ≤ n) (j : ℕ)
    (hj : j ≤ n) : x + j * h ∈ Set.Icc (0 : ℝ) n := by
  have h1 : (j : ℝ) * h ≤ n * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh
  exact ⟨by positivity, by linarith⟩

theorem term_continuous (H : ZeroMeans n f) (c : ℝ) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) n)
    (hb : b ∈ Set.Icc (0 : ℝ) n) : ContinuousOn (fun r => c * f (ray a b r)) (Set.Icc 0 1) := by
  refine continuousOn_const.mul (H.cont.comp (f := ray a b) ?_ fun r hr => ray_mem ha hb hr)
  unfold ray
  fun_prop

theorem diff_ray (n : ℕ) (f : ℝ → ℝ) (a h b k r : ℝ) :
    diff n (ray h k r) f (ray a b r) =
      ∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * f (ray (a + j * h) (b + j * k) r) := by
  simp only [diff, ray_progression]

theorem diff_ray_continuous (H : ZeroMeans n f) {a h b k : ℝ}
    (ha : ∀ j : ℕ, j ≤ n → a + j * h ∈ Set.Icc (0 : ℝ) n)
    (hb : ∀ j : ℕ, j ≤ n → b + j * k ∈ Set.Icc (0 : ℝ) n) :
    ContinuousOn (fun r => diff n (ray h k r) f (ray a b r)) (Set.Icc 0 1) := by
  simp only [diff_ray]
  refine continuousOn_finsetSum _ fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  exact term_continuous H _ (ha j hj') (hb j hj')

/-- The difference of the means is the mean of the differences. -/
theorem meanDifference_eq (H : ZeroMeans n f) {a h b k : ℝ}
    (ha : ∀ j : ℕ, j ≤ n → a + j * h ∈ Set.Icc (0 : ℝ) n)
    (hb : ∀ j : ℕ, j ≤ n → b + j * k ∈ Set.Icc (0 : ℝ) n) :
    meanDifference n f a h b k = ∫ r in (0 : ℝ)..1, diff n (ray h k r) f (ray a b r) := by
  simp only [diff_ray]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul]
    rfl
  · intro j hj
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact term_continuous H _ (ha j hj') (hb j hj')

theorem Normalized.diff_ray_le (H : Normalized n f) {a h b k : ℝ}
    (ha : ∀ j : ℕ, j ≤ n → a + j * h ∈ Set.Icc (0 : ℝ) n)
    (hb : ∀ j : ℕ, j ≤ n → b + j * k ∈ Set.Icc (0 : ℝ) n) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    |diff n (ray h k r) f (ray a b r)| ≤ 1 :=
  H.step fun j hj => by
    rw [ray_progression]
    exact ray_mem (ha j hj) (hb j hj) hr

theorem Normalized.meanDifference_bound (H : Normalized n f) {a h b k : ℝ}
    (ha : ∀ j : ℕ, j ≤ n → a + j * h ∈ Set.Icc (0 : ℝ) n)
    (hb : ∀ j : ℕ, j ≤ n → b + j * k ∈ Set.Icc (0 : ℝ) n) : |meanDifference n f a h b k| ≤ 1 := by
  rw [meanDifference_eq H.toZeroMeans ha hb]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
    (f := fun r => diff n (ray h k r) f (ray a b r)) fun r hr => by
      rw [Set.uIoc_of_le zero_le_one] at hr
      exact H.diff_ray_le ha hb ⟨hr.1.le, hr.2⟩
  simpa using h1

/-- The differences of `f` contracted to the point `x`, on the scale of `[0,1]`. -/
noncomputable def contracted (n : ℕ) (f : ℝ → ℝ) (x r : ℝ) : ℝ := diff n (r / n) f (x - x * r)

theorem contracted_eq (hn : 0 < n) (f : ℝ → ℝ) (v r : ℝ) :
    contracted n (fun t => f (n * t)) (v / n) r = diff n (ray 0 1 r) f (ray v 0 r) := by
  have h0 : (n : ℝ) ≠ 0 := by positivity
  unfold contracted diff ray
  refine sum_congr rfl fun j _ => ?_
  have e : (n : ℝ) * (v / n - v / n * r + j * (r / n)) =
      v + (0 - v) * r + j * (0 + (1 - 0) * r) := by
    field_simp
    ring
  rw [← e]

theorem const_progression {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) n) (j : ℕ) (_ : j ≤ n) :
    v + j * (0 : ℝ) ∈ Set.Icc (0 : ℝ) n := by simpa using hv

theorem node_progression (j : ℕ) (hj : j ≤ n) : (0 : ℝ) + j * 1 ∈ Set.Icc (0 : ℝ) n := by
  simpa using hj

theorem contracted_integral (hn : 0 < n) (H : ZeroMeans n f) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) n) :
    (∫ r in (0 : ℝ)..1, contracted n (fun t => f (n * t)) (v / n) r) =
      ∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * lineMean f v j := by
  simp only [contracted_eq hn]
  rw [← meanDifference_eq H (const_progression hv) node_progression]
  simp [meanDifference]

/-- The primitive of `f` is the product `v(1-v)⋯(1-v/n)` times an average of differences. -/
theorem primitive_identity (hn : 0 < n) (H : ZeroMeans n f) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) n) :
    (∫ t in (0 : ℝ)..v, f t) =
      nodal n v * ∫ r in (0 : ℝ)..1, contracted n (fun t => f (n * t)) (v / n) r := by
  by_cases h : ∃ j : ℕ, j ≤ n ∧ v = j
  · obtain ⟨j, hj, rfl⟩ := h
    rw [H.vanish j hj, nodal_node hj, zero_mul]
  · have hne : ∀ j : ℕ, j ≤ n → v ≠ (j : ℝ) := fun j hj he => h ⟨j, hj, he⟩
    have e : ∀ j ∈ range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * lineMean f v j =
        prim f v * ((-1 : ℝ) ^ j * (n.choose j : ℝ) / (v - j)) := by
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have h1 := H.lineMean_mul hv (nat_mem hj')
      have h2 : prim f j = 0 := H.vanish j hj'
      have h3 := sub_ne_zero.mpr (hne j hj')
      rw [h2] at h1
      have h4 : lineMean f v j = prim f v / (v - j) := by
        rw [eq_div_iff h3]
        linear_combination (-1 : ℝ) * h1
      rw [h4]
      ring
    have h5 := partial_fractions hne
    rw [contracted_integral hn H hv, sum_congr rfl e, ← mul_sum]
    change prim f v = nodal n v * (prim f v * fractions n v)
    linear_combination (-prim f v) * h5

theorem Normalized.contracted_le (H : Normalized n f) (hn : 0 < n) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) n) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    |contracted n (fun t => f (n * t)) (v / n) r| ≤ 1 := by
  rw [contracted_eq hn]
  exact H.diff_ray_le (const_progression hv) node_progression hr

theorem Normalized.primitive_bound (H : Normalized n f) (hn : 0 < n) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) n) : |∫ t in (0 : ℝ)..v, f t| ≤ |nodal n v| := by
  rw [primitive_identity hn H.toZeroMeans hv, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
    (f := fun r => contracted n (fun t => f (n * t)) (v / n) r) fun r hr => by
      rw [Set.uIoc_of_le zero_le_one] at hr
      exact H.contracted_le hn hv ⟨hr.1.le, hr.2⟩
  simpa using h1

/-- A continuous function bounded by one and zero at zero has a mean smaller than one. -/
theorem mean_lt_one {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc 0 1)) (h0 : u 0 = 0)
    (hb : ∀ r ∈ Set.Icc (0 : ℝ) 1, |u r| ≤ 1) : |∫ r in (0 : ℝ)..1, u r| < 1 := by
  have h1 : ∫ r in (0 : ℝ)..1, |u r| < ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one hu.abs
      continuousOn_const (fun r hr => hb r ⟨hr.1.le, hr.2⟩)
      ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simp [h0]⟩
  have h2 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := u)
    (zero_le_one (α := ℝ))
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1
  exact h2.trans_lt h1

/-- At the integers the values are smaller than `1/C(n,i)`. -/
theorem Normalized.node_bound (H : Normalized n f) (hn : 0 < n) {i : ℕ} (hi : i ≤ n) :
    (n.choose i : ℝ) * |f i| < 1 := by
  have hv := nat_mem hi
  have h1 : (∫ r in (0 : ℝ)..1, contracted n (fun t => f (n * t)) ((i : ℝ) / n) r) =
      coeff n i * f i := by
    rw [contracted_integral hn H.toZeroMeans hv, sum_eq_single_of_mem i
      (mem_range.mpr (Nat.lt_succ_of_le hi)), lineMean_self, coeff]
    intro j hj hji
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have h2 := H.toZeroMeans.lineMean_mul hv (nat_mem hj')
    have h3 : prim f i = 0 := H.vanish i hi
    have h4 : prim f j = 0 := H.vanish j hj'
    have h5 : (j : ℝ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hji)
    rw [h3, h4, sub_zero] at h2
    rw [(mul_eq_zero.mp h2).resolve_left h5, mul_zero]
  have h2 : |∫ r in (0 : ℝ)..1, contracted n (fun t => f (n * t)) ((i : ℝ) / n) r| < 1 := by
    refine mean_lt_one ?_ ?_ fun r hr => H.contracted_le hn hv hr
    · refine ContinuousOn.congr ?_ fun r _ => contracted_eq hn f (i : ℝ) r
      exact diff_ray_continuous H.toZeroMeans (const_progression hv) node_progression
    · have h3 := coeff_sum hn
      unfold coeff at h3
      simp only [contracted, diff, mul_zero, sub_zero, zero_div, add_zero, ← sum_mul, h3, zero_mul]
  rwa [h1, abs_mul, coeff_abs] at h2

/-- Lemma 1(a) at the points `j + u`. -/
theorem Normalized.weighted_prim (H : Normalized n f) {j m : ℕ} (hn : 0 < n) (hm : m + j = n)
    {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (hu : (j : ℝ) + u ≤ n) :
    (n.choose j : ℝ) * |prim f ((j : ℝ) + u)| ≤ u * block 0 j u * block 0 m (-u) := by
  have h2 := mul_le_mul_of_nonneg_left (H.primitive_bound hn (v := (j : ℝ) + u)
    ⟨by positivity, hu⟩) (Nat.cast_nonneg (n.choose j) : (0 : ℝ) ≤ n.choose j)
  refine h2.trans (le_of_eq ?_)
  subst hm
  have h3 := block_nonneg 0 j (w := u) (by linarith)
  have h4 := block_nonneg 0 m (w := -u) (by linarith)
  rw [← Nat.abs_cast ((m + j).choose j), ← abs_mul, nodal_product, abs_mul, abs_mul, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg h0, abs_of_nonneg h3,
    abs_of_nonneg h4]

/-! ## One fixed point -/

/-- The mean difference in which the node number `j` stays at `p`. -/
noncomputable def fixed (n : ℕ) (f : ℝ → ℝ) (j : ℕ) (p h : ℝ) : ℝ :=
  meanDifference n f p 0 (p - j * h) h

/-- The progression with step `h` whose node number `j` is `p` lies in `[0,n]`. -/
structure Fits (n j : ℕ) (p h : ℝ) : Prop where
  index : j ≤ n
  pos : 0 < h
  left : 0 ≤ p - j * h
  right : p - j * h + n * h ≤ n

theorem Fits.node {j : ℕ} {p h : ℝ} (F : Fits n j p h) (i : ℕ) (hi : i ≤ n) :
    p - j * h + i * h ∈ Set.Icc (0 : ℝ) n := progression_mem F.left F.pos.le F.right i hi

theorem Fits.mem {j : ℕ} {p h : ℝ} (F : Fits n j p h) : p ∈ Set.Icc (0 : ℝ) n := by
  simpa using F.node j F.index

theorem Normalized.fixed_bound {j : ℕ} {p h : ℝ} (H : Normalized n f) (F : Fits n j p h) :
    |fixed n f j p h| ≤ 1 :=
  H.meanDifference_bound (const_progression F.mem) F.node

theorem meanDifference_left (n : ℕ) (f : ℝ → ℝ) (p z a : ℝ) :
    meanDifference n f p 0 z a =
      ∑ i ∈ range (n + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) * lineMean f p (z + i * a) := by
  simp [meanDifference]

/-- The value at the fixed point and the values of the primitive at the other points. -/
theorem node_identity (H : ZeroMeans n f) {i : ℕ} {p h : ℝ} (F : Fits n i p h) :
    h * fixed n f i p h = h * coeff n i * f p +
      (∑ j ∈ range (n + 1), coeff n j * prim f (p - i * h + j * h) / ((j : ℝ) - i)) +
      (harmonicSum (n - i) - harmonicSum i) * (coeff n i * prim f p) := by
  have e : ∀ j ∈ range (n + 1),
      h * ((-1 : ℝ) ^ j * (n.choose j : ℝ) * lineMean f p (p - i * h + j * h)) =
        (if j = i then h * coeff n i * f p else 0) +
          coeff n j * prim f (p - i * h + j * h) / ((j : ℝ) - i) -
          prim f p * (coeff n j / ((j : ℝ) - i)) := by
    intro j hj
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    split_ifs with hji
    · subst hji
      rw [sub_add_cancel, lineMean_self, coeff]
      simp only [sub_self, div_zero]
      ring
    · have h1 := H.lineMean_mul F.mem (F.node j hj')
      have h2 : (j : ℝ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hji)
      have h3 : h * lineMean f p (p - i * h + j * h) =
          (prim f (p - i * h + j * h) - prim f p) / ((j : ℝ) - i) := by
        rw [eq_div_iff h2]
        linear_combination h1
      unfold coeff
      linear_combination ((-1 : ℝ) ^ j * (n.choose j : ℝ)) * h3
  rw [fixed, meanDifference_left, mul_sum, sum_congr rfl e, sum_sub_distrib, sum_add_distrib,
    sum_ite_eq' (range (n + 1)) i, ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le F.index)),
    ← mul_sum, coeff_fraction_sum F.index]
  ring

/-! ## Reflection -/

theorem Normalized.reflect (H : Normalized n f) : Normalized n fun t => f (n - t) := by
  have hm : ∀ x ∈ Set.Icc (0 : ℝ) n, (n : ℝ) - x ∈ Set.Icc (0 : ℝ) n :=
    fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  refine ⟨⟨H.cont.comp (by fun_prop) hm, fun j hj => ?_⟩, modulus_le fun x h hx => ?_⟩
  · rw [intervalIntegral.integral_comp_sub_left f (n : ℝ), sub_zero, ← Nat.cast_sub hj,
      ← intervalIntegral.integral_interval_sub_left
        (H.integrable (zero_mem n) (nat_mem le_rfl))
        (H.integrable (zero_mem n) (nat_mem (Nat.sub_le n j))),
      H.vanish n le_rfl, H.vanish (n - j) (Nat.sub_le n j), sub_zero]
  · have e : diff n h (fun t => f (n - t)) x = diff n (-h) f (n - x) := by
      unfold diff
      refine sum_congr rfl fun j _ => ?_
      change (-1 : ℝ) ^ j * (n.choose j : ℝ) * f (n - (x + j * h)) = _
      rw [show (n : ℝ) - (x + j * h) = n - x + j * -h by ring]
    rw [e]
    refine (le_modulus fun j hj => ?_).trans H.bound
    rw [show (n : ℝ) - x + j * -h = n - (x + j * h) by ring]
    exact hm _ (hx j hj)

end Sendov
