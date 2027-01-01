import WhitneyLean
import Kryakin.Inside
import Kryakin.Weights

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

open scoped Topology

/-!
Lemmas 5 and 7. On the moving grid 0, s, ..., ns we write the nodal
identity in transposed form. For s = t/v this gives the derivatives
of two finite sums. The first yields the mean on [0,t], the second
the value of f at t. Both vanish at v = t.

In the notation of the paper, mass j is b_j Φ(js), row j is A_j(s),
and factor j is Q(v)/(v-j) with its polynomial value at the node.
-/

def mass (n : ℕ) (f : ℝ → ℝ) (s : ℝ) (j : ℕ) := coeff n j * prim f (j*s)

def row (n : ℕ) (f : ℝ → ℝ) (s : ℝ) (j : ℕ) := fixed n f j (j*s) s

def dd (n : ℕ) (w : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ Finset.range (n+1), (w i - w j)/((i:ℝ)-j)

def pairing (n : ℕ) (u w : ℕ → ℝ) := ∑ j ∈ Finset.range (n+1), u j * w j

theorem origin_fits {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) {j : ℕ} (hj : j ≤ n) :
    Fits n j (j*s) s :=
  ⟨hj,hs,by simp, by rw [sub_self, zero_add]; exact mul_le_of_le_one_right (by positivity) hs'⟩


theorem signed_row {j : ℕ} (hj : j ≤ n) :
    ∑ i ∈ Finset.range (n+1), (1:ℝ)/((i:ℝ)-j) = -harmonicSum j + harmonicSum (n-j) := by
  have he := Finset.sum_range_add (fun i => (1:ℝ)/((i:ℝ)-j)) j (n-j+1)
  rw [show j+(n-j+1)=n+1 by omega] at he
  rw [he, ← Finset.sum_range_reflect _ j, Finset.sum_range_succ'
    (f := fun i => (1:ℝ)/((↑(j+i:ℕ):ℝ)-j))]
  simp only [sub_self, div_zero, add_zero]
  congr 1
  · rw [harmonicSum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [show j-1-i=j-(i+1) by omega, Nat.cast_sub hi', Nat.cast_succ,
      sub_right_comm, sub_self, zero_sub, div_neg]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_add, Nat.cast_succ, add_sub_cancel_left]

theorem dd_expand (n : ℕ) (w : ℕ → ℝ) {j : ℕ} (hj : j ≤ n) :
    dd n w j = (∑ i ∈ Finset.range (n+1), w i/((i:ℝ)-j)) -
      w j*(harmonicSum (n-j)-harmonicSum j) := by
  unfold dd
  simp only [sub_div, Finset.sum_sub_distrib]
  rw [show harmonicSum (n-j)-harmonicSum j = -harmonicSum j + harmonicSum (n-j) by ring, ← signed_row hj, Finset.mul_sum]
  simp only [mul_one_div]

theorem ZeroMeans.row_eq (H : ZeroMeans n f) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    {i : ℕ} (hi : i ≤ n) :
    s*row n f s i = s*(coeff n i * f (i*s)) +
      (∑ j ∈ Finset.range (n+1), mass n f s j / ((j:ℝ)-i)) +
        (harmonicSum (n-i)-harmonicSum i)*mass n f s i := by
  simpa only [row, mass, sub_self, zero_add, mul_assoc] using
    node_identity H (origin_fits hs hs' hi)

theorem ZeroMeans.transpose_row (H : ZeroMeans n f) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (w : ℕ → ℝ) :
    pairing n (mass n f s) (dd n w) =
      s * (pairing n (fun i => coeff n i * f (i*s)) w - pairing n (row n f s) w) := by
  let T (i j : ℕ) := mass n f s j * (w i/((i:ℝ)-j))
  let B (i : ℕ) := mass n f s i * w i * (harmonicSum (n-i)-harmonicSum i)
  have he : pairing n (mass n f s) (dd n w) =
      (∑ j ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n+1), T i j) -
       ∑ j ∈ Finset.range (n+1), B j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [dd_expand n w (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_sub,
      Finset.mul_sum]
    simp only [T,B,mul_assoc]
  rw [he, Finset.sum_comm, ← Finset.sum_sub_distrib, pairing, pairing,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hsum : ∑ j ∈ Finset.range (n+1), T i j =
      -w i * ∑ j ∈ Finset.range (n+1), mass n f s j/((j:ℝ)-i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold T
    rw [← neg_sub (j:ℝ) i, div_neg]
    ring
  rw [hsum]
  unfold B
  linear_combination w i * (H.row_eq hs hs' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

theorem ZeroMeans.sum_row (H : ZeroMeans n f) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    ∑ j ∈ Finset.range (n+1), row n f s j = diff n s f 0 := by
  have he := H.transpose_row hs hs' (fun _ => 1)
  simp only [pairing, dd, sub_self, zero_div, Finset.sum_const_zero, mul_zero,
    mul_one] at he
  have hh := sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hs.ne')
  simpa only [diff, zero_add, coeff] using hh.symm

/-- The factor left after removing v-j from Q, including its polynomial
value at v=j. This convention keeps all formulas valid at the nodes. -/
def factor (n : ℕ) (v : ℝ) (j : ℕ) :=
  (∏ i ∈ Finset.range n, (-1:ℝ)/((i:ℝ)+1)) *
  ∏ i ∈ (Finset.range (n+1)).erase j, (v-(i:ℝ))

theorem factor_mul {j : ℕ} (hj : j ≤ n) (v : ℝ) :
    (v-j)*factor n v j = nodal n v := by
  unfold factor nodal
  rw [mul_left_comm, Finset.mul_prod_erase _ (fun i : ℕ => v-(i:ℝ)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)),
    Finset.prod_range_succ' (fun i : ℕ => v-(i:ℝ)), Nat.cast_zero, sub_zero, ← mul_assoc,
    mul_comm _ v, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.cast_succ]
  field_simp
  ring

theorem factor_zero {i j : ℕ} (hi : i ≤ n) (hne : i ≠ j) :
    factor n i j = 0 := by
  unfold factor
  rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr
    (Nat.lt_succ_of_le hi)⟩) (by simp), mul_zero]

theorem factor_one (hn : 0 < n) : factor n 1 1 = -1/(n:ℝ) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num [factor, Finset.range_add_one]
    | succ k =>
      have hp := ih (by omega)
      unfold factor at hp ⊢
      rw [Finset.prod_range_succ, Finset.range_add_one (n := k+1+1),
        Finset.erase_insert_of_ne (by omega : k+1+1 ≠ 1),
        Finset.prod_insert (by simp)]
      push_cast at hp ⊢
      rw [mul_comm (1-((k:ℝ)+1+1)), mul_mul_mul_comm, hp]
      field_simp
      ring

theorem factor_diff (n : ℕ) (v : ℝ) {j : ℕ} (hj : j ≤ n) :
    HasDerivAt (fun t => factor n t j) (dd n (factor n v) j) v := by
  let c := ∏ i ∈ Finset.range n, (-1:ℝ)/((i:ℝ)+1)
  let r := Finset.range (n+1)
  have he := (HasDerivAt.finsetProd (u := r.erase j)
    (f := fun i t => t-(i:ℝ)) (f' := fun _ => (1:ℝ))
    (fun i _ => (hasDerivAt_id' v).sub_const (i:ℝ))).const_mul c
  simp only [Finset.prod_apply, smul_eq_mul, mul_one] at he
  convert he using 1
  · rfl
  unfold dd
  have hjr : j ∈ r := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  rw [← Finset.sum_erase_add _ _ hjr, sub_self, zero_div, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hne,hir⟩ := Finset.mem_erase.mp hi
  have hin : (i:ℝ)-j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  rw [div_eq_iff hin]
  change c * (∏ l ∈ r.erase i, (v-(l:ℝ))) - c * (∏ l ∈ r.erase j, (v-(l:ℝ))) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hne,hjr⟩ : j ∈ r.erase i),
    ← Finset.mul_prod_erase _ _ hi, Finset.erase_right_comm (a := i) (b := j)]
  ring

theorem dd_factor (n : ℕ) (v : ℝ) {j : ℕ} (hj : j ≤ n) :
    dd n (fun i => (i:ℝ)*factor n v i) j = v*dd n (factor n v) j := by
  unfold dd
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← mul_div_assoc]
  congr 1
  linarith only [factor_mul hi' v, factor_mul hj v]

theorem dd_diff {w : ℝ → ℕ → ℝ} {w' : ℕ → ℝ} {v : ℝ}
    (hw : ∀ i ≤ n, HasDerivAt (fun z => w z i) (w' i) v) {j : ℕ} (hj : j ≤ n) :
    HasDerivAt (fun z => dd n (w z) j) (dd n w' j) v := by
  refine HasDerivAt.fun_sum (A := fun i z => (w z i-w z j)/((i:ℝ)-j)) ?_
  intro i hi
  exact ((hw i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).sub (hw j hj)).div_const _

def tangent (n : ℕ) (v : ℝ) (i : ℕ) := v*dd n (factor n v) i

theorem tangent_diff (n : ℕ) (v : ℝ) {j : ℕ} (hj : j ≤ n) :
    HasDerivAt (fun z => tangent n z j)
      (dd n (fun i => (i:ℝ)*dd n (factor n v) i) j) v := by
  have he := dd_diff (w := fun z i => (i:ℝ)*factor n z i)
    (w' := fun i => (i:ℝ)*dd n (factor n v) i)
    (fun i hi => (factor_diff n v hi).const_mul _) hj
  exact he.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => (dd_factor n z hj).symm)

theorem dd_tangent (n : ℕ) (v : ℝ) (j : ℕ) :
    dd n (fun i => (i:ℝ)*tangent n v i) j =
      v*dd n (fun i => (i:ℝ)*dd n (factor n v) i) j := by
  unfold tangent
  rw [dd]
  conv_rhs => rhs; rw [dd]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem ZeroMeans.prim_continuous (H : ZeroMeans n f) :
    ContinuousOn (prim f) (Icc 0 (n:ℝ)) := by
  have h := H.cont.integrableOn_Icc (μ := volume)
  rw [← uIcc_of_le (Nat.cast_nonneg n)] at h
  have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) h
  rw [uIcc_of_le (Nat.cast_nonneg n)] at hc
  exact hc

theorem ZeroMeans.prim_diff (H : ZeroMeans n f) {x : ℝ} (hx : x ∈ Ioo 0 (n:ℝ)) :
    HasDerivAt (prim f) (f x) x := by
  apply intervalIntegral.integral_hasDerivAt_right
  · exact (H.cont.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le
  · exact (H.cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
  · exact H.cont.continuousAt (Icc_mem_nhds hx.1 hx.2)

theorem ZeroMeans.mass_diff (H : ZeroMeans n f) {t v : ℝ} (ht : 0 < t)
    (hv : t < v) {i : ℕ} (hi : i ≤ n) :
    HasDerivAt (fun z => mass n f (t/z) i)
      (-(t/v^2) * (coeff n i*f (i*(t/v))) * i) v := by
  have hv0 := ht.trans hv
  by_cases hi0 : i = 0
  · subst i
    simpa [mass] using hasDerivAt_const v (coeff n 0*prim f 0)
  have hi' : 0 < (i:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi0
  have hx : (i:ℝ)*(t/v) ∈ Ioo 0 (n:ℝ) :=
    ⟨by positivity, (mul_lt_of_lt_one_right hi' ((div_lt_one hv0).mpr hv)).trans_le
      (by exact_mod_cast hi)⟩
  have hd := ((hasDerivAt_const v t).div (hasDerivAt_id' v) hv0.ne').const_mul (i:ℝ)
  have hp := ((H.prim_diff hx).comp v hd).const_mul (coeff n i)
  convert hp using 1
  · rfl
  ring

def potential (n : ℕ) (f : ℝ → ℝ) (t : ℝ) (w : ℝ → ℕ → ℝ) (v : ℝ) :=
  pairing n (mass n f (t/v)) (w v) / t

def weightedRow (n : ℕ) (f : ℝ → ℝ) (t : ℝ) (w : ℝ → ℕ → ℝ) (v : ℝ) :=
  -(1/v^2) * pairing n (row n f (t/v)) (fun i => (i:ℝ)*w v i)

theorem ZeroMeans.potential_diff (H : ZeroMeans n f) {t v : ℝ} (ht : 0 < t)
    (hv : t < v) {w : ℝ → ℕ → ℝ} {w' : ℕ → ℝ}
    (hw : ∀ i ≤ n, HasDerivAt (fun z => w z i) (w' i) v)
    (hd : ∀ j ≤ n, dd n (fun i => (i:ℝ)*w v i) j = v*w' j) :
    HasDerivAt (potential n f t w) (weightedRow n f t w v) v := by
  let g (i : ℕ) := coeff n i*f (i*(t/v))
  let b (i : ℕ) := (i:ℝ)*w v i
  have hv0 := ht.trans hv
  have hsum : HasDerivAt (fun z => pairing n (mass n f (t/z)) (w z))
      (-(t/v^2)*pairing n g b + pairing n (mass n f (t/v)) w') v := by
    unfold pairing
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum (A := fun i z => mass n f (t/z) i*w z i) ?_
    intro i hi
    have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    convert (H.mass_diff ht hv hi').fun_mul (hw i hi') using 1
    unfold g b
    ring
  have htpose := H.transpose_row (div_pos ht hv0) ((div_le_one hv0).mpr hv.le) b
  have hmul : pairing n (mass n f (t/v)) (dd n b) = v*pairing n (mass n f (t/v)) w' := by
    rw [pairing, pairing, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [show dd n b j = _ from hd j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    ring
  rw [hmul] at htpose
  change _ = t/v * (pairing n g b - pairing n (row n f (t/v)) b) at htpose
  have he : weightedRow n f t w v =
      (-(t/v^2)*pairing n g b + pairing n (mass n f (t/v)) w') / t := by
    change -(1/v^2) * pairing n (row n f (t/v)) b = _
    field_simp at htpose ⊢
    linarith only [htpose]
  rw [he]
  exact hsum.div_const t

theorem ZeroMeans.mean_diff (H : ZeroMeans n f) {t v : ℝ} (ht : 0 < t)
    (hv : t < v) :
    HasDerivAt (potential n f t (factor n)) (weightedRow n f t (factor n) v) v :=
  H.potential_diff ht hv (fun _ hi => factor_diff n v hi) (fun _ hi => dd_factor n v hi)

theorem ZeroMeans.point_diff (H : ZeroMeans n f) {t v : ℝ} (ht : 0 < t)
    (hv : t < v) :
    HasDerivAt (potential n f t (tangent n)) (weightedRow n f t (tangent n) v) v :=
  H.potential_diff ht hv (fun _ hi => tangent_diff n v hi) (fun j _ => dd_tangent n v j)

theorem pairing_one (hn : 0 < n) (w : ℕ → ℝ) :
    pairing n w (factor n 1) = w 1*(-1/(n:ℝ)) := by
  unfold pairing
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega)), factor_one hn]
  intro j _ hj
  have he := factor_zero (n := n) (i := 1) (j := j) hn hj.symm
  rw [Nat.cast_one] at he
  rw [he, mul_zero]

theorem ZeroMeans.mass_one (H : ZeroMeans n f) {i : ℕ} (hi : i ≤ n) :
    mass n f 1 i = 0 := by
  simp [mass, prim, H.vanish i hi]

theorem ZeroMeans.potential_start (H : ZeroMeans n f) {t : ℝ} (ht : 0 < t)
    (w : ℝ → ℕ → ℝ) : potential n f t w t = 0 := by
  unfold potential pairing
  rw [div_self ht.ne', Finset.sum_eq_zero, zero_div]
  intro i hi
  rw [H.mass_one (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), zero_mul]

theorem ZeroMeans.mean_end (H : ZeroMeans n f) (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    potential n f t (factor n) 1 = lineMean f 0 t := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hm := H.lineMean_mul (a := 0) ⟨le_rfl,by positivity⟩ ⟨ht.le,ht'.trans hn'⟩
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  simp only [sub_zero, show prim f 0 = 0 by simp [prim] ] at hm
  rw [potential, div_one, pairing_one hn]
  simp only [mass, coeff, Nat.choose_one_right, pow_one, Nat.cast_one, one_mul, ← hm]
  field_simp

theorem ZeroMeans.point_end (H : ZeroMeans n f) (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    potential n f t (tangent n) 1 = f t + row n f t 1 / n := by
  have he := H.transpose_row ht ht' (factor n 1)
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  rw [pairing_one hn, pairing_one hn] at he
  rw [potential, div_one, show tangent n 1 = dd n (factor n 1) by
    funext j; simp [tangent], he]
  simp only [coeff, Nat.choose_one_right, pow_one, Nat.cast_one, one_mul]
  field_simp
  ring

theorem scale_mem {t v : ℝ} (ht : 0 < t) (hv : v ∈ Icc t 1) :
    t/v ∈ Ioc 0 1 :=
  ⟨div_pos ht (ht.trans_le hv.1), (div_le_one (ht.trans_le hv.1)).mpr hv.1⟩

theorem grid_cont {t : ℝ} (ht : 0 < t) (i : ℕ) :
    ContinuousOn (fun v => (i:ℝ)*(t/v)) (Icc t 1) :=
  continuousOn_const.mul (continuousOn_const.div continuousOn_id (fun _ hv => (ht.trans_le hv.1).ne'))

theorem grid_maps {t : ℝ} (ht : 0 < t) {i : ℕ} (hi : i ≤ n) :
    MapsTo (fun v => (i:ℝ)*(t/v)) (Icc t 1) (Icc 0 (n:ℝ)) := by
  intro v hv
  obtain ⟨hs, hs'⟩ := scale_mem ht hv
  exact ⟨mul_nonneg (Nat.cast_nonneg _) hs.le,
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hs').trans (by exact_mod_cast hi)⟩

theorem ZeroMeans.mass_cont (H : ZeroMeans n f) {t : ℝ} (ht : 0 < t) {i : ℕ} (hi : i ≤ n) :
    ContinuousOn (fun v => mass n f (t/v) i) (Icc t 1) :=
  continuousOn_const.mul (H.prim_continuous.comp (grid_cont ht i) (grid_maps ht hi))

theorem ZeroMeans.row_cont (H : ZeroMeans n f) {t : ℝ} (ht : 0 < t) {i : ℕ} (hi : i ≤ n) :
    ContinuousOn (fun v => row n f (t/v) i) (Icc t 1) := by
  have hc : ContinuousOn (fun v => t/v) (Icc t 1) :=
    continuousOn_const.div continuousOn_id (fun _ hv => (ht.trans_le hv.1).ne')
  have hf : ContinuousOn (fun v => coeff n i*f (i*(t/v))) (Icc t 1) :=
    continuousOn_const.mul (H.cont.comp (grid_cont ht i) (grid_maps ht hi))
  have hs : ContinuousOn (fun v => ∑ j ∈ Finset.range (n+1),
      mass n f (t/v) j/((j:ℝ)-i)) (Icc t 1) := by
    refine continuousOn_finsetSum _ fun j hj => ?_
    exact (H.mass_cont ht (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).div_const _
  have hb : ContinuousOn (fun v => (harmonicSum (n-i)-harmonicSum i)*mass n f (t/v) i)
      (Icc t 1) := continuousOn_const.mul (H.mass_cont ht hi)
  apply ((((hc.mul hf).add hs).add hb).div hc (fun _ hv => (scale_mem ht hv).1.ne')).congr
  intro v hv
  obtain ⟨hv0,hv1⟩ := scale_mem ht hv
  exact (eq_div_iff hv0.ne').mpr (by rw [mul_comm]; exact H.row_eq hv0 hv1 hi)

theorem ZeroMeans.potential_cont (H : ZeroMeans n f) {t : ℝ} (ht : 0 < t)
    {w : ℝ → ℕ → ℝ} (hc : ∀ i ≤ n, Continuous (fun v => w v i)) :
    ContinuousOn (potential n f t w) (Icc t 1) := by
  unfold potential pairing
  refine ContinuousOn.div_const (continuousOn_finsetSum _ ?_) _
  intro i hi
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact (H.mass_cont ht hi').mul (hc i hi').continuousOn

theorem factor_cont (n i : ℕ) : Continuous (fun v => factor n v i) := by
  unfold factor
  fun_prop

theorem tangent_cont (n i : ℕ) : Continuous (fun v => tangent n v i) := by
  unfold tangent dd factor
  fun_prop

theorem ZeroMeans.weighted_cont (H : ZeroMeans n f) {t : ℝ} (ht : 0 < t)
    {w : ℝ → ℕ → ℝ} (hc : ∀ i ≤ n, Continuous (fun v => w v i)) :
    ContinuousOn (weightedRow n f t w) (Icc t 1) := by
  unfold weightedRow pairing
  have hb : ContinuousOn (fun v => -(1/v^2)) (Icc t 1) := by
    refine ContinuousOn.neg (ContinuousOn.div continuousOn_const (continuousOn_id.pow 2) ?_)
    exact fun _ hv => pow_ne_zero 2 (ht.trans_le hv.1).ne'
  apply hb.mul
  refine continuousOn_finsetSum _ fun i hi => ?_
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact (H.row_cont ht hi').mul (continuousOn_const.mul (hc i hi').continuousOn)

/-- The two interpolation formulas before singling out the middle node. -/
theorem ZeroMeans.scale_integrals (H : ZeroMeans n f) (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    (∫ v in t..1, weightedRow n f t (factor n) v) = lineMean f 0 t ∧
    (∫ v in t..1, weightedRow n f t (tangent n) v) = f t + row n f t 1 / n := by
  have hc : ∀ i ≤ n, Continuous (fun v => factor n v i) := fun i _ => factor_cont n i
  have hd : ∀ i ≤ n, Continuous (fun v => tangent n v i) := fun i _ => tangent_cont n i
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht' (H.potential_cont ht hc)
      (fun _ hv => H.mean_diff ht hv.1) ((H.weighted_cont ht hc).intervalIntegrable_of_Icc ht'),
      H.potential_start ht, sub_zero, H.mean_end hn ht ht']
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht' (H.potential_cont ht hd)
      (fun _ hv => H.point_diff ht hv.1) ((H.weighted_cont ht hd).intervalIntegrable_of_Icc ht'),
      H.potential_start ht, sub_zero, H.point_end hn ht ht']

/-! Recovery of the average in the first row. -/

def indices (n : ℕ) := (Finset.range (n+1)).erase 0

theorem mem_indices {i : ℕ} : i ∈ indices n ↔ 0 < i ∧ i ≤ n := by
  simp [indices, Nat.pos_iff_ne_zero]

theorem split_indices (n : ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range (n+1), g j = (∑ j ∈ indices n, g j) + g 0 :=
  (Finset.sum_erase_add _ _ (Finset.mem_range.mpr (by omega : 0 < n+1))).symm

def firstMass (n : ℕ) (f : ℝ → ℝ) (s : ℝ) :=
  ∑ j ∈ indices n, mass n f s j / (j:ℝ)

theorem ZeroMeans.origin_equation (H : ZeroMeans n f) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    s*row n f s 0 = s*f 0 + firstMass n f s := by
  have he := H.row_eq hs hs' (Nat.zero_le n)
  rw [split_indices] at he
  simpa only [firstMass, Nat.cast_zero, zero_mul, sub_zero, div_zero, add_zero,
    show coeff n 0 = 1 by simp [coeff], one_mul, show mass n f s 0 = 0 by simp [mass, prim],
    mul_zero] using he

theorem ZeroMeans.origin_one (H : ZeroMeans n f) : row n f 1 0 = f 0 := by
  have he := H.origin_equation zero_lt_one le_rfl
  have hz : firstMass n f 1 = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [H.mass_one (mem_indices.mp hi).2, zero_div]
  simpa [hz] using he

theorem ZeroMeans.firstMass_diff (H : ZeroMeans n f) {t v : ℝ} (ht : 0 < t) (hv : t < v) :
    HasDerivAt (fun z => firstMass n f (t/z))
      (-(t/v^2)*(diff n (t/v) f 0-f 0)) v := by
  have hs : diff n (t/v) f 0 - f 0 =
      ∑ i ∈ indices n, coeff n i * f (i*(t/v)) := by
    rw [diff, split_indices]
    simp [coeff]
  rw [hs, Finset.mul_sum]
  refine HasDerivAt.fun_sum (A := fun i z => mass n f (t/z) i / (i:ℝ)) ?_
  intro i hi
  obtain ⟨hi0,hi'⟩ := mem_indices.mp hi
  have hp := (H.mass_diff ht hv hi').div_const (i:ℝ)
  rw [mul_div_cancel_right₀ _ (by positivity : (i:ℝ) ≠ 0)] at hp
  exact hp

theorem ZeroMeans.origin_diff (H : ZeroMeans n f) {t v : ℝ} (ht : 0 < t) (hv : t < v) :
    HasDerivAt (fun z => row n f (t/z) 0)
      ((row n f (t/v) 0-diff n (t/v) f 0)/v) v := by
  have hv0 := ht.trans hv
  have he (z : ℝ) (hz : t < z) :
      firstMass n f (t/z) = (t/z)*(row n f (t/z) 0 - f 0) := by
    rw [mul_sub, H.origin_equation (div_pos ht (ht.trans hz))
      ((div_le_one (ht.trans hz)).mpr hz.le)]
    ring
  have hd := (((hasDerivAt_id' v).fun_mul (H.firstMass_diff ht hv)).div_const t).add_const (f 0)
  rw [he v hv] at hd
  have hval : (row n f (t/v) 0-diff n (t/v) f 0)/v =
      (1*((t/v)*(row n f (t/v) 0-f 0)) + v*(-(t/v^2)*(diff n (t/v) f 0-f 0))) / t := by
    field_simp
    ring
  rw [hval]
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hv] with z hz
  change row n f (t/z) 0 = z * firstMass n f (t/z) / t + f 0
  rw [he z hz]
  have hz0 := ht.trans hz
  field_simp
  ring

/-! The products P_j, φ and V_j of Lemma 5. We retain the term
j = m in sums with coefficient d_j, which is zero for this term. -/

def omitted (n j : ℕ) (v : ℝ) :=
  ∏ i ∈ (indices n).erase j, (1 - v/(i:ℝ))

def phi (n : ℕ) := omitted n (middle n)

def psi (n : ℕ) (v : ℝ) := -deriv (phi n) v

def kernel (n j : ℕ) (v : ℝ) :=
  ∏ i ∈ ((indices n).erase j).erase (middle n), (1 - v/(i:ℝ))

def slope (n j : ℕ) := recip j - recip (middle n)

def pointKernel (n j : ℕ) (v : ℝ) := 2*kernel n j v + v*deriv (kernel n j) v

theorem phi_smooth (n : ℕ) : ContDiff ℝ 1 (phi n) := by
  unfold phi omitted
  fun_prop

theorem kernel_smooth (n j : ℕ) : ContDiff ℝ 1 (kernel n j) := by
  unfold kernel
  fun_prop

theorem phi_one (hn : 3 ≤ n) : phi n 1 = 0 := by
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr
    ⟨show 1 ≠ middle n by unfold middle; omega, mem_indices.mpr ⟨by omega,by omega⟩⟩) (by simp)

theorem factor_omitted (v : ℝ) {j : ℕ} (hj : j ∈ indices n) :
    -(j:ℝ) * factor n v j = v*omitted n j v := by
  have hc : (∏ i ∈ Finset.range n, (-1:ℝ)/((i:ℝ)+1)) =
      ∏ i ∈ indices n, (-1:ℝ)/(i:ℝ) := by
    refine Finset.prod_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
    · intro i hi
      exact mem_indices.mpr ⟨by omega, Finset.mem_range.mp hi⟩
    · intro i _ k _ he
      omega
    · intro i hi
      obtain ⟨hi0,hi'⟩ := mem_indices.mp hi
      exact ⟨i-1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _
      simp
  have hj0 := (mem_indices.mp hj).1
  have hz : 0 ∈ (Finset.range (n+1)).erase j :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  have he : omitted n j v =
      (∏ i ∈ (indices n).erase j, (-1:ℝ)/(i:ℝ)) *
      ∏ i ∈ (indices n).erase j, (v-(i:ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi0 := (mem_indices.mp (Finset.mem_of_mem_erase hi)).1
    field_simp
    ring
  rw [factor, hc, ← Finset.mul_prod_erase _ _ hj, ← Finset.mul_prod_erase _ _ hz,
    Finset.erase_right_comm (a := j) (b := 0), he, Nat.cast_zero, sub_zero]
  unfold indices
  field_simp

theorem omitted_split {j : ℕ} (hj : j ∈ indices n) (v : ℝ) :
    omitted n j v = phi n v + slope n j*v*kernel n j v := by
  by_cases he : j = middle n
  · simp [he, phi, slope]
  have hn := mem_indices.mp hj
  have hm : middle n ∈ indices n := mem_indices.mpr (by unfold middle; omega)
  unfold phi omitted slope recip kernel
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm he, hm⟩ : middle n ∈ (indices n).erase j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨he,hj⟩ : j ∈ (indices n).erase (middle n)),
    Finset.erase_right_comm (a := middle n) (b := j)]
  ring

theorem factor_split {j : ℕ} (hj : j ∈ indices n) (v : ℝ) :
    -(j:ℝ)*factor n v j = v*(phi n v + slope n j*v*kernel n j v) := by
  rw [factor_omitted v hj, omitted_split hj]

theorem tangent_split {j : ℕ} (hj : j ∈ indices n) (v : ℝ) :
    -(j:ℝ)*tangent n v j =
      v*(phi n v + v*deriv (phi n) v + slope n j*v*pointKernel n j v) := by
  have ha := ((phi_smooth n).differentiable one_ne_zero v).hasDerivAt
  have hb := ((kernel_smooth n j).differentiable one_ne_zero v).hasDerivAt
  have hd := (hasDerivAt_id' v).fun_mul
    (ha.fun_add (((hasDerivAt_id' v).const_mul (slope n j)).fun_mul hb))
  have hl := (factor_diff n v (mem_indices.mp hj).2).const_mul (-(j:ℝ))
  have he := (hl.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => (factor_split hj z).symm)).unique hd
  unfold tangent pointKernel
  linear_combination v * he

def remainderSum (n : ℕ) (f : ℝ → ℝ) (t : ℝ) (K : ℕ → ℝ → ℝ) (v : ℝ) :=
  ∑ j ∈ indices n, slope n j * (K j v * row n f (t/v) j)

theorem ZeroMeans.weighted_split (H : ZeroMeans n f) {t v : ℝ} (ht : 0 < t)
    (hv : t ≤ v) {w : ℝ → ℕ → ℝ} {a : ℝ} {K : ℕ → ℝ → ℝ}
    (hw : ∀ j ∈ indices n, -(j:ℝ)*w v j = v*(a+slope n j*v*K j v)) :
    weightedRow n f t w v =
      a*((diff n (t/v) f 0 - row n f (t/v) 0)/v) + remainderSum n f t K v := by
  have hv0 := ht.trans_le hv
  rw [weightedRow, pairing, split_indices, Nat.cast_zero, zero_mul, mul_zero, add_zero,
    ← H.sum_row (div_pos ht hv0) ((div_le_one hv0).mpr hv), split_indices,
    add_sub_cancel_right, Finset.sum_div, Finset.mul_sum, Finset.mul_sum,
    remainderSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  field_simp
  linear_combination row n f (t/v) j * hw j hj

def meanPotential (n : ℕ) (f : ℝ → ℝ) (t v : ℝ) :=
  potential n f t (factor n) v + phi n v * row n f (t/v) 0

def pointPotential (n : ℕ) (f : ℝ → ℝ) (t v : ℝ) :=
  potential n f t (tangent n) v + phi n v * (row n f (t/v) 0 - f 0)

theorem ZeroMeans.scale_mean_diff (H : ZeroMeans n f) {t v : ℝ} (ht : 0 < t) (hv : t < v) :
    HasDerivAt (meanPotential n f t)
      (-(psi n v * row n f (t/v) 0) + remainderSum n f t (kernel n) v) v := by
  have ha := ((phi_smooth n).differentiable one_ne_zero v).hasDerivAt
  have hd := (H.mean_diff ht hv).fun_add (ha.fun_mul (H.origin_diff ht hv))
  rw [H.weighted_split ht hv.le (K := kernel n) (fun _ hj => factor_split hj v)] at hd
  convert hd using 1
  · rfl
  unfold psi
  ring

theorem ZeroMeans.scale_point_diff (H : ZeroMeans n f) {t v : ℝ} (ht : 0 < t) (hv : t < v) :
    HasDerivAt (pointPotential n f t)
      (psi n v * (f 0 - diff n (t/v) f 0) + remainderSum n f t (pointKernel n) v) v := by
  have ha := ((phi_smooth n).differentiable one_ne_zero v).hasDerivAt
  have hd := (H.point_diff ht hv).fun_add (ha.fun_mul ((H.origin_diff ht hv).sub_const (f 0)))
  rw [H.weighted_split ht hv.le (K := pointKernel n) (fun _ hj => tangent_split hj v)] at hd
  convert hd using 1
  · rfl
  have hv0 := ht.trans hv
  unfold psi
  field_simp
  ring

theorem psi_cont (n : ℕ) : Continuous (psi n) :=
  ((phi_smooth n).continuous_deriv le_rfl).neg

theorem pointKernel_cont (n j : ℕ) : Continuous (pointKernel n j) :=
  (continuous_const.mul (kernel_smooth n j).continuous).add
    (continuous_id.mul ((kernel_smooth n j).continuous_deriv le_rfl))

theorem ZeroMeans.diff_cont (H : ZeroMeans n f) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun v => diff n (t/v) f 0) (Icc t 1) := by
  have hc : ContinuousOn (fun v => ∑ j ∈ Finset.range (n+1), row n f (t/v) j)
      (Icc t 1) :=
    continuousOn_finsetSum _ fun _ hj => H.row_cont ht (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  exact hc.congr fun _ hv => (H.sum_row (scale_mem ht hv).1 (scale_mem ht hv).2).symm

theorem ZeroMeans.remainder_integral (H : ZeroMeans n f) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    {K : ℕ → ℝ → ℝ} (hc : ∀ i, Continuous (K i)) :
    IntervalIntegrable (remainderSum n f t K) volume t 1 ∧
    (∫ v in t..1, remainderSum n f t K v) =
      ∑ i ∈ indices n, slope n i * ∫ v in t..1, K i v*row n f (t/v) i := by
  have hi (i : ℕ) (h : i ∈ indices n) :
      ContinuousOn (fun v => slope n i * (K i v*row n f (t/v) i)) (Icc t 1) :=
    continuousOn_const.mul ((hc i).continuousOn.mul (H.row_cont ht (mem_indices.mp h).2))
  constructor
  · exact (continuousOn_finsetSum _ hi).intervalIntegrable_of_Icc ht'
  · unfold remainderSum
    rw [intervalIntegral.integral_finsetSum (fun i h => (hi i h).intervalIntegrable_of_Icc ht')]
    exact Finset.sum_congr rfl fun _ _ => intervalIntegral.integral_const_mul _ _

theorem ZeroMeans.scale_mean (H : ZeroMeans n f) (hn : 3 ≤ n)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    lineMean f 0 t =
      phi n t*f 0 - (∫ v in t..1, psi n v*row n f (t/v) 0) +
      ∑ j ∈ indices n, slope n j * ∫ v in t..1, kernel n j v*row n f (t/v) j := by
  have ha := H.row_cont ht (Nat.zero_le n)
  have hc : ContinuousOn (meanPotential n f t) (Icc t 1) :=
    (H.potential_cont ht (w := factor n) (fun i _ => factor_cont n i)).add
      ((phi_smooth n).continuous.continuousOn.mul ha)
  have h0 : IntervalIntegrable (fun v => -(psi n v * row n f (t/v) 0)) volume t 1 :=
    (((psi_cont n).continuousOn.mul ha).neg).intervalIntegrable_of_Icc
    (μ := volume) ht'
  obtain ⟨hr,he⟩ := H.remainder_integral ht ht' (K := kernel n)
    (fun i => (kernel_smooth n i).continuous)
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht' hc
    (fun _ hv => H.scale_mean_diff ht hv.1) (h0.add hr)
  rw [intervalIntegral.integral_add h0 hr, intervalIntegral.integral_neg, he,
    meanPotential, meanPotential, H.mean_end (by omega) ht ht', phi_one hn,
    H.potential_start ht, div_self ht.ne', H.origin_one, zero_mul, add_zero, zero_add] at hf
  linarith only [hf]

theorem ZeroMeans.scale_point (H : ZeroMeans n f) (hn : 3 ≤ n)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    f t = (∫ v in t..1, psi n v*(f 0 - diff n (t/v) f 0)) - row n f t 1 / n +
      ∑ j ∈ indices n, slope n j * ∫ v in t..1, pointKernel n j v*row n f (t/v) j := by
  have ha := H.row_cont ht (Nat.zero_le n)
  have hc : ContinuousOn (pointPotential n f t) (Icc t 1) :=
    (H.potential_cont ht (w := tangent n) (fun i _ => tangent_cont n i)).add
      ((phi_smooth n).continuous.continuousOn.mul (ha.sub continuousOn_const))
  have h0 : IntervalIntegrable (fun v => psi n v*(f 0 - diff n (t/v) f 0)) volume t 1 :=
    ((psi_cont n).continuousOn.mul (continuousOn_const.sub (H.diff_cont ht))).intervalIntegrable_of_Icc ht'
  obtain ⟨hr,he⟩ := H.remainder_integral ht ht' (pointKernel_cont n)
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht' hc
    (fun _ hv => H.scale_point_diff ht hv.1) (h0.add hr)
  rw [intervalIntegral.integral_add h0 hr, he, pointPotential, pointPotential,
    H.point_end (by omega) ht ht', phi_one hn, H.potential_start ht,
    div_self ht.ne', H.origin_one, zero_mul, add_zero, sub_self, mul_zero, add_zero, sub_zero] at hf
  linarith only [hf]

/-- Lemma 5. Only continuity and vanishing cell means are needed. -/
theorem lemma_five (H : ZeroMeans n f) (hn : 3 ≤ n)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    lineMean f 0 t =
      phi n t*f 0 - (∫ v in t..1, psi n v*row n f (t/v) 0) +
      (∑ j ∈ indices n, slope n j * ∫ v in t..1, kernel n j v*row n f (t/v) j) ∧
    f t = (∫ v in t..1, psi n v*(f 0 - diff n (t/v) f 0)) - row n f t 1 / n +
      ∑ j ∈ indices n, slope n j * ∫ v in t..1, pointKernel n j v*row n f (t/v) j :=
  ⟨H.scale_mean hn ht ht', H.scale_point hn ht ht'⟩

/-! The one-sided estimate of Lemma 7. -/

def tailIntegral (n : ℕ) (t : ℝ) := ∫ v in t..1, phi n v

def meanError (n : ℕ) :=
  ∑ j ∈ indices n, weight n j * ∫ v in (0:ℝ)..1, kernel n j v

theorem unit_factor_nonneg {v : ℝ} (hv : v ≤ 1) {i : ℕ} (hi : 0 < i) :
    0 ≤ 1 - v/(i:ℝ) :=
  sub_nonneg.mpr ((div_le_one (by positivity : 0 < (i:ℝ))).mpr (hv.trans (by exact_mod_cast hi)))

theorem kernel_nonneg (n j : ℕ) {v : ℝ} (hv : v ≤ 1) : 0 ≤ kernel n j v := by
  refine Finset.prod_nonneg fun i hi => unit_factor_nonneg hv ?_
  exact (mem_indices.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))).1

theorem psi_nonneg (n : ℕ) {v : ℝ} (hv : v ≤ 1) : 0 ≤ psi n v := by
  let r := (indices n).erase (middle n)
  have he := HasDerivAt.finsetProd (u := r)
    (f := fun i z => 1-z/(i:ℝ)) (f' := fun i => -(1/(i:ℝ)))
    (fun i _ => ((hasDerivAt_id' v).div_const (i:ℝ)).const_sub 1)
  have hh : phi n = ∏ i ∈ r, fun z : ℝ => 1-z/(i:ℝ) := by
    funext z
    simp [phi, omitted, r, Finset.prod_apply]
  rw [psi, hh, he.deriv, neg_nonneg]
  refine Finset.sum_nonpos fun i _ => ?_
  rw [smul_eq_mul]
  refine mul_nonpos_of_nonneg_of_nonpos (Finset.prod_nonneg ?_) (neg_nonpos.mpr (by positivity))
  intro j hj
  exact unit_factor_nonneg hv (mem_indices.mp
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))).1

theorem Normalized.step_zero (H : Normalized n f) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    |diff n s f 0| ≤ 1 := by
  refine H.step fun j hj => ?_
  rw [zero_add]
  exact ⟨by positivity, (mul_le_of_le_one_right (Nat.cast_nonneg _) hs').trans
    (by exact_mod_cast hj)⟩

theorem Normalized.origin_deficit (H : Normalized n f) {t v : ℝ}
    (ht : 0 < t) (hv : v ∈ Icc t 1) :
    t*(1-row n f (t/v) 0) ≤ v*(1-f 0) := by
  have hc : ContinuousOn (fun z => (1-row n f (t/z) 0)/z) (Icc t 1) :=
    (continuousOn_const.sub (H.row_cont ht (Nat.zero_le n))).div continuousOn_id
      (fun z hz => (ht.trans_le hz.1).ne')
  have ha : AntitoneOn (fun z => (1-row n f (t/z) 0)/z) (Icc t 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun z => (diff n (t/z) f 0-1)/z^2)
      (convex_Icc _ _) hc ?_ ?_
    · intro z hz
      rw [interior_Icc] at hz
      have hz0 := ht.trans hz.1
      have hd := ((H.origin_diff ht hz.1).const_sub 1).div (hasDerivAt_id' z) hz0.ne'
      apply HasDerivAt.hasDerivWithinAt
      convert hd using 1
      field_simp
      ring
    · intro z hz
      obtain ⟨hs,hs'⟩ := scale_mem ht (interior_subset hz)
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (le_trans (le_abs_self _) (H.step_zero hs.le hs'))) (sq_nonneg _)
  have he := ha (left_mem_Icc.mpr (hv.1.trans hv.2)) hv hv.1
  dsimp only at he
  rw [div_self ht.ne', H.origin_one, div_le_div_iff₀ (ht.trans_le hv.1) ht] at he
  linarith only [he]

theorem Normalized.row_alpha (H : Normalized n f) {t v : ℝ} (ht : 0 < t)
    (hv : v ∈ Icc t 1) {j : ℕ} (hj : j ≤ n) : |row n f (t/v) j| ≤ alpha n j :=
  H.fixed_alpha (origin_fits (scale_mem ht hv).1 (scale_mem ht hv).2 hj)

theorem Normalized.integral_row_le (H : Normalized n f) {t : ℝ} (ht : 0 < t)
    (ht' : t ≤ 1) {j : ℕ} (hj : j ≤ n) {k : ℝ → ℝ} (hk : Continuous k)
    (hk' : ∀ v ∈ Icc (0:ℝ) 1, 0 ≤ k v) :
    |∫ v in t..1, k v * row n f (t/v) j| ≤ alpha n j * ∫ v in (0:ℝ)..1, k v := by
  have ha : IntervalIntegrable (fun v => k v * row n f (t/v) j) volume t 1 :=
    (hk.continuousOn.mul (H.row_cont ht hj)).intervalIntegrable_of_Icc ht'
  have hb : (∫ v in t..1, k v) ≤ ∫ v in (0:ℝ)..1, k v := by
    have hc : 0 ≤ ∫ v in (0:ℝ)..t, k v :=
      intervalIntegral.integral_nonneg ht.le fun v hv => hk' v ⟨hv.1,hv.2.trans ht'⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hk.intervalIntegrable 0 t) (hk.intervalIntegrable t 1)]
    exact le_add_of_nonneg_left hc
  refine (intervalIntegral.abs_integral_le_integral_abs ht').trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (alpha_bounds n j).1)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ht' ha.abs
    ((hk.intervalIntegrable t 1).const_mul _) fun v hv => ?_
  have hkv := hk' v ⟨ht.le.trans hv.1,hv.2⟩
  rw [abs_mul, abs_of_nonneg hkv, mul_comm]
  exact mul_le_mul_of_nonneg_right (H.row_alpha ht hv hj) hkv

theorem Normalized.mean_error_le (H : Normalized n f) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    (∑ j ∈ indices n, slope n j * ∫ v in t..1, kernel n j v * row n f (t/v) j) ≤
      meanError n := by
  refine Finset.sum_le_sum fun j hj => ?_
  have h := H.integral_row_le ht ht' (mem_indices.mp hj).2
    (kernel_smooth n j).continuous (fun _ hv => kernel_nonneg n j hv.2)
  apply (le_abs_self _).trans
  rw [abs_mul, weight, mul_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem Normalized.main_mean_le (H : Normalized n f) (hn : 3 ≤ n) {t : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) :
    t*(phi n t*f 0 - (∫ v in t..1, psi n v*row n f (t/v) 0)) ≤
      (1-f 0)*tailIntegral n t := by
  let c := 1-f 0
  have hu : IntervalIntegrable (fun v => c*phi n v) volume t 1 :=
    ((phi_smooth n).continuous.intervalIntegrable t 1).const_mul _
  have hv : IntervalIntegrable (fun v => psi n v*(t-c*v)) volume t 1 :=
    ((psi_cont n).mul (continuous_const.sub (continuous_const.mul continuous_id))).intervalIntegrable t 1
  have hd (v : ℝ) :
      HasDerivAt (fun z => (c*z-t)*phi n z) (c*phi n v + psi n v*(t-c*v)) v := by
    have hp := ((phi_smooth n).differentiable one_ne_zero v).hasDerivAt
    convert (((hasDerivAt_id' v).const_mul c).sub_const t).fun_mul hp using 1
    unfold psi
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => hd v) (hu.add hv)
  rw [intervalIntegral.integral_add hu hv, intervalIntegral.integral_const_mul, phi_one hn] at he
  have hw : IntervalIntegrable (fun v => psi n v*row n f (t/v) 0) volume t 1 :=
    ((psi_cont n).continuousOn.mul (H.row_cont ht (Nat.zero_le n))).intervalIntegrable_of_Icc ht'
  have hle := intervalIntegral.integral_mono_on ht' hv (hw.const_mul t) (by
    intro v h
    have hp := psi_nonneg n h.2
    have hh : t-c*v ≤ t*row n f (t/v) 0 := by
      unfold c
      linarith only [H.origin_deficit ht h]
    rw [mul_left_comm t]
    exact mul_le_mul_of_nonneg_left hh hp)
  rw [intervalIntegral.integral_const_mul] at hle
  unfold c at he hle
  unfold tailIntegral
  linarith only [he, hle]

/-- Lemma 7, with J(t) = tailIntegral n t and D = meanError n. -/
theorem lemma_seven (H : Normalized n f) (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    (∫ v in (0:ℝ)..t, f v) ≤ (1-f 0)*tailIntegral n t + t*meanError n := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have he := H.lineMean_mul (a := 0) ⟨le_rfl,by positivity⟩ ⟨ht.le,ht'.trans hn'⟩
  rw [sub_zero, show prim f 0 = 0 by simp [prim], sub_zero, H.scale_mean hn ht ht', mul_add] at he
  change prim f t ≤ _
  rw [← he]
  exact add_le_add (H.main_mean_le hn ht ht') (mul_le_mul_of_nonneg_left
    (H.mean_error_le ht ht') ht.le)

end Whitney.Kryakin
