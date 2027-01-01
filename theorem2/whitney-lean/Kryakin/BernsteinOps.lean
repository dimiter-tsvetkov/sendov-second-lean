import WhitneyLean
import Kryakin.Bernstein

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

open scoped Topology

/-! Arithmetic on Bernstein coefficients. The coefficient of z^i(1-z)^(d-i)
is unnormalized, as in check_products.py. -/

def bernLinear (d : ℕ) (p : ℕ → ℝ) (a b : ℝ) (i : ℕ) :=
  (if i ≤ d then a*p i else 0) + (if 0 < i then b*p (i-1) else 0)

theorem bern_linear (d : ℕ) (p : ℕ → ℝ) (a b z : ℝ) :
    bernValue (d+1) (bernLinear d p a b) z = (a*(1-z)+b*z)*bernValue d p z := by
  let L (i : ℕ) := (if i ≤ d then a*p i else 0)*(z^i * (1-z)^(d+1-i))
  let R (i : ℕ) := (if 0 < i then b*p (i-1) else 0)*(z^i * (1-z)^(d+1-i))
  have hl : ∑ i ∈ Finset.range (d+1+1), L i = (a*(1-z))*bernValue d p z := by
    rw [Finset.sum_range_succ, show L (d+1) = 0 by simp [L], add_zero,bernValue,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    unfold L
    rw [ite_eq_left hi', show d+1-i=d-i+1 by omega, pow_succ]
    ring
  have hr : ∑ i ∈ Finset.range (d+1+1), R i = (b*z)*bernValue d p z := by
    rw [Finset.sum_range_succ', show R 0 = 0 by simp [R], add_zero,bernValue, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    unfold R
    rw [ite_eq_left (by omega : 0 < i+1), Nat.add_sub_cancel,
      show d+1-(i+1)=d-i by omega, pow_succ]
    ring
  rw [add_mul,← hl,← hr,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => add_mul _ _ _

def bernDiff (d : ℕ) (p : ℕ → ℝ) (i : ℕ) :=
  ((i:ℝ)+1)*p (i+1) - ((d:ℝ)+1-i)*p i

theorem bern_deriv (d : ℕ) (p : ℕ → ℝ) (z : ℝ) :
    HasDerivAt (bernValue (d+1) p) (bernValue d (bernDiff d p) z) z := by
  let L (i : ℕ) := p i * ((i:ℝ) * z^(i-1) * (1-z)^(d+1-i))
  let R (i : ℕ) := p i * (z^i * ((↑(d+1-i:ℕ):ℝ) * (1-z)^(d+1-i-1)))
  have he : bernValue d (bernDiff d p) z =
      ∑ i ∈ Finset.range (d+1+1), (L i - R i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_range_succ' L, Finset.sum_range_succ R,
      show L 0 = 0 by simp [L], show R (d+1) = 0 by simp [R], add_zero,add_zero,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    unfold L R bernDiff
    rw [Nat.cast_sub hi'.le,Nat.cast_succ,Nat.cast_succ,Nat.add_sub_cancel,
      show d+1-(i+1)=d-i by omega, show d+1-i-1=d-i by omega]
    ring
  rw [he]
  refine HasDerivAt.fun_sum (A := fun i r => p i * (r^i*(1-r)^(d+1-i))) ?_
  intro i _
  have hz := hasDerivAt_id' z
  convert ((hz.fun_pow i).fun_mul ((hz.const_sub 1).fun_pow (d+1-i))).const_mul (p i) using 1
  unfold L R
  ring

def bernGap (d : ℕ) (p q : ℕ → ℝ) (a h : ℝ) (i : ℕ) :=
  2 * (p i - q i) + bernLinear d (bernDiff d p) (a/h) ((a+h)/h) i

theorem bern_gap (d : ℕ) (p q : ℕ → ℝ) {a h : ℝ} (hh : 0 < h)
    {V W : ℝ → ℝ} (hv : Differentiable ℝ V)
    (hp : ∀ z, V (a+h*z) = bernValue (d+1) p z)
    (hq : ∀ z, W (a+h*z) = bernValue (d+1) q z) (z : ℝ) :
    2*V (a+h*z) + (a+h*z)*deriv V (a+h*z) - 2*W (a+h*z) =
      bernValue (d+1) (bernGap d p q a h) z := by
  have hc := (hasDerivAt_const z a).fun_add ((hasDerivAt_id' z).const_mul h)
  have he := ((hv (a+h*z)).hasDerivAt.comp z hc).unique
    ((bern_deriv d p z).congr_of_eventuallyEq (Filter.Eventually.of_forall hp))
  have hd : (a+h*z)*deriv V (a+h*z) =
      bernValue (d+1) (bernLinear d (bernDiff d p) (a/h) ((a+h)/h)) z := by
    rw [bern_linear, ← he]
    field_simp
    ring
  rw [hp,hq,hd]
  unfold bernValue bernGap
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Polynomial operations for one grid factor (1-r/j). The parameter
a is the left endpoint and h the length of the interval. -/
theorem bern_factor (d : ℕ) (p : ℕ → ℝ) (a h c z : ℝ) :
    (1-(a+h*z)*c)*bernValue d p z =
      bernValue (d+1) (bernLinear d p (1-a*c) (1-(a+h)*c)) z := by
  rw [bern_linear]
  ring

theorem bern_difference_integral (d : ℕ) (p q : ℕ → ℝ) {a h : ℝ} (hh : 0 < h)
    {V W : ℝ → ℝ} (hv : ContDiff ℝ 1 V) (hw : Continuous W)
    (hp : ∀ z, V (a+h*z) = bernValue (d+1) p z)
    (hq : ∀ z, W (a+h*z) = bernValue (d+1) q z) :
    (∫ r in a..a+h, max (2*V r + r*deriv V r - 2*W r) 0) ≤
      h * bernSum (d+1) (fun i => max (bernGap d p q a h i) 0) := by
  have hc : Continuous (fun r => 2*V r + r*deriv V r - 2*W r) :=
    ((continuous_const.mul hv.continuous).add (continuous_id.mul
      (hv.continuous_deriv le_rfl))).sub (continuous_const.mul hw)
  exact bern_cell hh hc (fun z _ => bern_gap d p q hh (hv.differentiable one_ne_zero) hp hq z)

def productCoeffs (a h : ℝ) : List ℕ → ℕ → ℝ
  | [] => fun _ => 1
  | j :: l => bernLinear l.length (productCoeffs a h l) (1-a/j) (1-(a+h)/j)

theorem product_coeffs (a h z : ℝ) (l : List ℕ) :
    (l.map (fun j : ℕ => 1-(a+h*z)/(j:ℝ))).prod =
      bernValue l.length (productCoeffs a h l) z := by
  induction l with
  | nil => simp [productCoeffs, bernValue]
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, productCoeffs, bern_linear, ih]
    congr 1
    ring

def productValue (s : Finset ℕ) (v : ℝ) := ∏ i ∈ s, (1-v/(i:ℝ))

theorem product_cell (s : Finset ℕ) (a h z : ℝ) :
    productValue s (a+h*z) = bernValue s.card (productCoeffs a h s.toList) z := by
  have he := product_coeffs a h z s.toList
  simpa only [productValue, Finset.prod_map_toList, Finset.length_toList] using he

theorem product_area (s : Finset ℕ) :
    (∫ r in (0:ℝ)..1, productValue s r) =
      bernSum s.card (productCoeffs 0 1 s.toList) := by
  have he := signed_cell (g := productValue s) (a := 0)
    zero_lt_one (fun z _ => product_cell s 0 1 z)
  simpa using he

theorem product_smooth (s : Finset ℕ) : ContDiff ℝ 1 (productValue s) := by
  unfold productValue
  fun_prop

theorem product_gap_left {s : Finset ℕ} {d : ℕ} (hs : s.card = d+1)
    (a : ℝ) {h : ℝ} (hh : 0 < h) :
    (∫ r in a..a+h, max (2*productValue s r + r*deriv (productValue s) r -
      2*productValue s (2*r)) 0) ≤ h*bernSum (d+1)
      (fun i => max (bernGap d (productCoeffs a h s.toList)
        (productCoeffs (2*a) (2*h) s.toList) a h i) 0) := by
  have hc : Continuous (fun r => productValue s (2*r)) :=
    (product_smooth s).continuous.comp (continuous_const.mul continuous_id)
  refine bern_difference_integral d _ _ hh (product_smooth s) hc ?_ ?_
  · intro z
    rw [product_cell, hs]
  · intro z
    rw [show 2*(a+h*z)=2*a+2*h*z by ring,product_cell,hs]

theorem product_gap_right {s : Finset ℕ} {d : ℕ} (hs : s.card = d+1)
    (a : ℝ) {h : ℝ} (hh : 0 < h) :
    (∫ r in a..a+h, max (2*productValue s r + r*deriv (productValue s) r) 0) ≤
      h*bernSum (d+1) (fun i => max (bernGap d (productCoeffs a h s.toList)
        (fun _ => 0) a h i) 0) := by
  have he := bern_difference_integral d (productCoeffs a h s.toList) (fun _ => 0)
    (a := a) hh (product_smooth s) (W := fun _ => 0) continuous_const
    (fun z => by rw [product_cell,hs]) (fun z => by simp [bernValue])
  simpa only [mul_zero,sub_zero] using he

end Whitney.Kryakin
