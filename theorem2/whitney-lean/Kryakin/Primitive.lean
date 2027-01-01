import WhitneyLean
import Kryakin.Basic

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/-!
The polynomial of Lemma 1 and its partial fractions.
After multiplication by the last factor the sum drops one order.
The discarded term is the alternating sum of a row of Pascal's triangle.
-/

def nodal (n : ℕ) (v : ℝ) : ℝ :=
  v * ∏ i ∈ Finset.range n, (1 - v / ((i : ℝ) + 1))

def fractions (n : ℕ) (v : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), (-1:ℝ)^j * (n.choose j : ℝ) / (v - (j:ℝ))

theorem fractions_step {v : ℝ} (hv : ∀ j ≤ n+1, v ≠ (j:ℝ)) :
    (1 - v / ((n:ℝ)+1)) * fractions (n+1) v = fractions n v := by
  have hpascal (j : ℕ) (hj : j ≤ n+1) :
      ((n+1).choose j : ℝ) * ((n:ℝ)+1-j) = (n.choose j : ℝ) * (n+1:ℝ) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq n j).symm
    rw [Nat.cast_mul, Nat.cast_sub hj, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
    exact h
  have hz : (∑ j ∈ Finset.range (n+1+1), (-1:ℝ)^j * ((n+1).choose j : ℝ)) = 0 := by
    simpa using (add_pow (-1:ℝ) 1 (n+1)).symm
  have he : fractions n v =
      ∑ j ∈ Finset.range (n+1+1), (-1:ℝ)^j * (n.choose j : ℝ) / (v - (j:ℝ)) := by
    rw [Finset.sum_range_succ]
    simp [fractions]
  rw [he, ← sub_zero (∑ j ∈ Finset.range (n+1+1),
      (-1:ℝ)^j * (n.choose j : ℝ) / (v - (j:ℝ)))]
  conv_rhs =>
    rhs
    rw [← zero_div ((n:ℝ)+1), ← hz, Finset.sum_div]
  rw [← Finset.sum_sub_distrib, fractions, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hnz : (n:ℝ)+1 ≠ 0 := by positivity
  have hne := sub_ne_zero.mpr (hv j hj')
  field_simp
  linear_combination hpascal j hj'

theorem partial_fractions {v : ℝ} (hv : ∀ j ≤ n, v ≠ (j:ℝ)) :
    nodal n v * fractions n v = 1 := by
  induction n with
  | zero =>
    have hv0 : v ≠ 0 := by simpa using hv 0 le_rfl
    simp [nodal, fractions, hv0]
  | succ n ih =>
    rw [show nodal (n+1) v = nodal n v * (1 - v/((n:ℝ)+1)) by
      rw [nodal, nodal, Finset.prod_range_succ, mul_assoc] ]
    rw [mul_assoc, fractions_step hv]
    exact ih fun i hi => hv i (Nat.le_succ_of_le hi)

theorem nodal_zero_at {i : ℕ} (hi : i ≤ n) : nodal n (i:ℝ) = 0 := by
  cases i with
  | zero => simp [nodal]
  | succ j =>
    have h : (j:ℝ)+1 ≠ 0 := by positivity
    unfold nodal
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_of_succ_le hi))
        (by simp [h]), mul_zero]

/-- The class in equation (1.3) on the dilated interval. -/
structure ZeroMeans (n : ℕ) (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Icc 0 n)
  vanish : ∀ j : ℕ, j ≤ n → (∫ t in (0:ℝ)..j, f t) = 0

structure Normalized (n : ℕ) (f : ℝ → ℝ) : Prop extends ZeroMeans n f where
  bound : modulus n f (Icc 0 n) ≤ 1

theorem Normalized.step (H : Normalized n f) {x h : ℝ}
    (hx : ∀ j : ℕ, j ≤ n → x + j*h ∈ Icc (0:ℝ) n) :
    |diff n h f x| ≤ 1 := by
  have he := (le_modulus (f := f) hx).trans H.bound
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_one] at he

/-- A forbidden maximum in the normalization of Section 7. -/
structure Peak (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : Prop extends Normalized n f where
  loc : x ∈ Icc (0:ℝ) (n/2)
  maxAbs : ∀ t ∈ Icc (0:ℝ) n, |f t| ≤ 1
  value : f x = 1

theorem dilate_mem (hn : 0 < n) {x : ℝ} (hx : x ∈ Icc (0:ℝ) n) :
    x / n ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg hx.1 (by positivity), (div_le_one (by positivity : 0 < (n:ℝ))).mpr hx.2⟩

theorem int_segment (H : ZeroMeans n f) {x y : ℝ}
    (hx : x ∈ Icc (0:ℝ) n) (hy : y ∈ Icc (0:ℝ) n) :
    IntervalIntegrable f volume x y :=
  (H.cont.mono (uIcc_subset_Icc hx hy)).intervalIntegrable

theorem scale_continuous (H : ZeroMeans n f) :
    ContinuousOn (fun x : ℝ => f (n*x)) (Icc 0 1) := by
  refine H.cont.comp (f := fun x => (n:ℝ)*x) (by fun_prop) ?_
  intro x hx
  exact ⟨mul_nonneg (by positivity) hx.1,
    mul_le_of_le_one_right (by positivity) hx.2⟩

theorem scale_modulus (hn : 0 < n) (f : ℝ → ℝ) :
    modulus n (fun x : ℝ => f (n*x)) (Icc 0 1) = modulus n f (Icc 0 n) := by
  have hp : (0:ℝ) < n := by positivity
  have hs : (fun t : ℝ => n*t + 0) ⁻¹' Icc (0:ℝ) n = Icc (0:ℝ) 1 := by
    ext x
    simp only [mem_preimage, mem_Icc, add_zero]
    constructor
    · intro h
      exact ⟨nonneg_of_mul_nonneg_right h.1 hp, (mul_le_iff_le_one_right hp).mp h.2⟩
    · intro h
      exact ⟨mul_nonneg hp.le h.1, (mul_le_iff_le_one_right hp).mpr h.2⟩
  have he := modulus_comp_affine (n := n) (J := Icc 0 n) (f := f) hp.ne' 0
  rw [hs] at he
  simpa only [add_zero] using he

theorem scale_vanish (hn : 0 < n) (H : ZeroMeans n f) {j : ℕ} (hj : j ≤ n) :
    (∫ t in (0:ℝ)..node n j, f (n*t)) = 0 := by
  have hp : (n:ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left f hp, node, mul_zero,
      mul_div_cancel₀ _ hp, H.vanish j hj, smul_zero]

theorem Normalized.node_bound (H : Normalized n f) (hn : 0 < n)
    {i : ℕ} (hi : i ≤ n) : (n.choose i : ℝ) * |f i| < 1 := by
  have h := node_strict hn (scale_continuous H.toZeroMeans)
    (fun _ hj => scale_vanish hn H.toZeroMeans hj) zero_lt_one
    (by rw [scale_modulus hn, ENNReal.ofReal_one]; exact H.bound) hi
  rwa [node, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at h

theorem ray_integral (hn : 0 < n) (H : ZeroMeans n f) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) n) {j : ℕ} (hj : j ≤ n) (hne : v ≠ (j:ℝ)) :
    (∫ r in (0:ℝ)..1, f (n * ray (v/n) (node n j) r)) =
      (∫ t in (0:ℝ)..v, f t) / (v-j) := by
  have hp : (n:ℝ) ≠ 0 := by positivity
  have he (r : ℝ) : (n:ℝ) * ray (v/n) (node n j) r = v + ((j:ℝ)-v)*r := by
    unfold ray node
    field_simp
  simp_rw [he]
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (int_segment H ⟨le_rfl, hv.1.trans hv.2⟩ hv)
    (int_segment H hv (y := j) ⟨by positivity, by exact_mod_cast hj⟩)
  rw [H.vanish j hj] at hi
  rw [intervalIntegral.integral_comp_add_mul f (sub_ne_zero.mpr hne.symm),
      mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul]
  rw [show (∫ t in v..(j:ℝ), f t) = -(∫ t in (0:ℝ)..v, f t) by linarith,
      ← neg_sub v (j:ℝ), inv_neg, neg_mul_neg, div_eq_mul_inv, mul_comm]

/-- The formula remains valid at the nodes because both sides then vanish. -/
theorem primitive_identity (hn : 0 < n) (H : ZeroMeans n f)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) n) :
    (∫ t in (0:ℝ)..v, f t) =
       nodal n v * ∫ r in (0:ℝ)..1, contracted n (fun t => f (n*t)) (v/n) r := by
  by_cases hnz : ∀ j ≤ n, v ≠ (j:ℝ)
  · have hcont := fun j (hj : j ∈ Finset.range (n+1)) =>
      contracted_term_continuous (scale_continuous H) (dilate_mem hn hv)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    simp only [contracted_sum]
    rw [intervalIntegral.integral_finsetSum
      (f := fun j r => (-1:ℝ)^j * (n.choose j : ℝ) * f (n * ray (v/n) (node n j) r))
      (fun j hj => ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le zero_le_one]; exact hcont j hj))]
    symm
    calc
      _ = nodal n v * (fractions n v * ∫ t in (0:ℝ)..v, f t) := by
        unfold fractions
        rw [Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [intervalIntegral.integral_const_mul, ray_integral hn H hv hj' (hnz j hj')]
        ring
      _ = _ := by rw [← mul_assoc, partial_fractions hnz, one_mul]
  · push Not at hnz
    obtain ⟨i, hi, rfl⟩ := hnz
    rw [H.vanish i hi, nodal_zero_at hi, zero_mul]

theorem Normalized.primitive_bound (H : Normalized n f) (hn : 0 < n)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) n) :
    |∫ t in (0:ℝ)..v, f t| ≤ |nodal n v| := by
  have hs := contracted_strict hn (scale_continuous H.toZeroMeans) zero_lt_one
    (by rw [scale_modulus hn, ENNReal.ofReal_one]; exact H.bound) (dilate_mem hn hv)
  rw [primitive_identity hn H.toZeroMeans hv, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hs.le

/-- The matching means determine the polynomial uniquely. Integrating a
contracted difference of a polynomial gives zero at each grid point. -/
theorem meanPoly_unique (hn : 0 < n) (hf : ContinuousOn f (Icc 0 1))
    {P : ℝ[X]} (hd : P.degree < n)
    (hcell : ∀ j < n, (∫ t in node n j..node n (j+1), f t - P.eval t) = 0) :
    P = meanPoly n f := by
  let g (t : ℝ) := f t - P.eval t
  have hc : ContinuousOn g (Icc 0 1) := hf.sub P.continuous.continuousOn
  have hz : ∀ j ≤ n, (∫ t in (0:ℝ)..node n j, g t) = 0 := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' := Nat.le_of_succ_le hj
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (integrable_on_segment hc ⟨le_rfl, zero_le_one⟩ (node_mem hj'))
        (integrable_on_segment hc (node_mem hj') (node_mem hj)),
        ih hj', zero_add]
      exact hcell j hj
  have he (i : ℕ) (hi : i ≤ n) : P.eval (node n i) = (meanPoly n f).eval (node n i) := by
    have hh := contracted_at_node hn hc hz hi
    have hh' := contracted_at_node hn (residual_continuous n hf)
      (fun _ hj => residual_primitive_zero hn hf hj) hi
    unfold residual at hh'
    simp only [contracted, g, diff_sub_polynomial _ _ _ _ hd,
      diff_sub_polynomial _ _ _ _ (meanPoly_degree hn f)] at hh hh'
    have hne : (-1:ℝ)^i * (n.choose i : ℝ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast (Nat.choose_pos hi).ne')
    exact sub_right_inj.mp (mul_left_cancel₀ hne (hh.symm.trans hh'))
  have deg : ∀ p : ℝ[X], p.degree < n →
      p.degree < ((Finset.range n).card : WithBot ℕ) := by simp
  rw [Lagrange.eq_interpolate (node_injective hn).injOn (deg P hd),
      Lagrange.eq_interpolate (node_injective hn).injOn
        (deg (meanPoly n f) (meanPoly_degree hn f))]
  exact Lagrange.interpolate_eq_of_values_eq_on _ _ fun i hi =>
    he i (Finset.mem_range.mp hi).le

/-- Lemma 1 of the paper. -/
theorem lemma_one (hn : 0 < n) (H : Normalized n f) :
    (∀ v ∈ Icc (0:ℝ) n, |∫ t in (0:ℝ)..v, f t| ≤ |nodal n v|) ∧
    (∀ i : ℕ, i ≤ n → (n.choose i : ℝ) * |f i| < 1) :=
  ⟨fun _ hv => H.primitive_bound hn hv, fun _ hi => H.node_bound hn hi⟩

def prim (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, f t

theorem ZeroMeans.segment (H : ZeroMeans n f) {a b : ℝ}
    (ha : a ∈ Icc (0:ℝ) n) (hb : b ∈ Icc (0:ℝ) n) :
    (∫ t in a..b, f t) = prim f b - prim f a := by
  have he := intervalIntegral.integral_add_adjacent_intervals
    (int_segment H ⟨le_rfl, by positivity⟩ ha) (int_segment H ha hb)
  unfold prim
  exact eq_sub_of_add_eq' he

theorem nodal_four (v : ℝ) :
    nodal 4 v = v*(v-1)*(v-2)*(v-3)*(v-4)/24 := by
  norm_num [nodal, Finset.prod_range_succ]
  ring

theorem quartic_factor {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 2) :
    |r*(4-r^2)*(r^2-1)/24| ≤ 4/25 := by
  have hp : 0 ≤ 4-r^2 := by nlinarith
  rcases le_total r 1 with h | h
  · have hh : r^2 ≤ 1 := by nlinarith
    rw [abs_of_nonpos (by
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr hp)
          (sub_nonpos.mpr hh)) (by norm_num))]
    have h1 : r*(1-r^2) ≤ 3/4 := by
      nlinarith [mul_nonneg hr (sq_nonneg (r-1)), sq_nonneg (r-1/2)]
    nlinarith [mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hh)) (sq_nonneg r)]
  · have hq : 0 ≤ r^2-1 := by nlinarith
    rw [abs_of_nonneg (by positivity)]
    have hb : r ≤ 5/3+3/10*(r^2-25/9) := by nlinarith [sq_nonneg (3*r-5)]
    have hc := mul_le_mul_of_nonneg_right hb (mul_nonneg hp hq)
    have hd := mul_nonneg (sq_nonneg (r^2-8/3))
      (show 0 ≤ 3/10*(r^2-8/3)+26/15 by nlinarith)
    linarith only [hc, hd, hp]

end Whitney.Kryakin
