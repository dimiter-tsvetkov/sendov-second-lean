import WhitneyLean
import Kryakin.Basic
import Kryakin.Primitive
import Kryakin.Reduction
import Kryakin.Orders
import Kryakin.Means
import Kryakin.Three
import Kryakin.Four
import Kryakin.Saving
import Kryakin.Grid
import Kryakin.Five
import Kryakin.Six
import Kryakin.SevenToNine
import Kryakin.TenEleven
import Kryakin.Twelve
import Kryakin.Thirteen
import Kryakin.Fourteen
import Kryakin.Results
import Kryakin.Adjacent
import Kryakin.Weights
import Kryakin.Inside
import Kryakin.Scale
import Kryakin.Deviation
import Kryakin.Bernstein
import Kryakin.BernsteinOps
import Kryakin.Numeric
import Kryakin.Finite
import Kryakin.TwentyFiveToThirty
import Kryakin.Pair
import Kryakin.ThirtyOneToFifty
import Kryakin.FiftyOneToSixty
import Kryakin.Theorem
import Kryakin.LargeMean

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

open Real

/-! Estimates for products with factors 1-v/i on the unit interval. -/

theorem sq_grid_bound (n : ℕ) :
    ∑ i ∈ indices n, (recip i)^2 ≤ 5/3 := by
  let f := fun i : ℕ => (recip (i+1))^2
  have he (k : ℕ) (hk : 5 ≤ k) :
      ∑ i ∈ Finset.range k, f i ≤ 5/3 - 1/(k:ℝ) := by
    induction hk with
    | refl => norm_num [Finset.sum_range_succ,f,recip]
    | @step k hk ih =>
      have hp : (0:ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 5) hk)
      have hd : f k ≤ 1/(k:ℝ) - 1/((k:ℝ)+1) := by
        unfold f recip
        push_cast
        field_simp
        linarith
      rw [Finset.sum_range_succ,Nat.cast_succ]
      linarith only [ih,hd]
  rw [sum_indices]
  let k := max n 5
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (f := f)
    (Finset.range_mono (le_max_left n 5)) (fun i _ _ => sq_nonneg _)) ?_
  exact (he k (le_max_right _ _)).trans (sub_le_self _ (by positivity))

theorem grid_exponential {s : Finset ℕ} (hs : ∀ i ∈ s, 0 < i)
    {v : ℝ} (hv : v ≤ 1) :
    gridProduct s v ≤ exp (-(∑ i ∈ s, recip i)*v) := by
  rw [neg_mul,Finset.sum_mul,← Finset.sum_neg_distrib,Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i hi => unit_factor_nonneg hv (hs _ hi)) ?_
  intro i _
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [recip]
  exact le_of_eq (by ring)

theorem grid_defect (s : Finset ℕ) (v : ℝ) :
    -deriv (gridProduct s) v - (∑ i ∈ s, recip i)*gridProduct s v =
      ∑ i ∈ s, (recip i)^2*v*gridProduct (s.erase i) v := by
  rw [(grid_deriv s v).deriv,neg_neg,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have he : gridProduct s v = (1-v/(i:ℝ))*gridProduct (s.erase i) v :=
    (Finset.mul_prod_erase s (fun k : ℕ => 1-v/(k:ℝ)) hi).symm
  rw [he,recip]
  ring

theorem grid_defect_le {s : Finset ℕ} (hs : s ⊆ indices n)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    -deriv (gridProduct s) v - (∑ i ∈ s, recip i)*gridProduct s v ≤
      (5/3)*v*exp (-((∑ i ∈ s, recip i)-1)*v) := by
  have hp : ∀ i ∈ s, 0 < i := fun i hi => (mem_indices.mp (hs hi)).1
  have ht := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (recip i)^2)
    hs (fun i _ _ => sq_nonneg _)).trans (sq_grid_bound n)
  have hv0 := hv.1
  rw [grid_defect]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht hv0) (Real.exp_pos _).le)
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := recip_anti (i := 1) (j := i) (by decide) (hp i hi)
  rw [show recip 1 = 1 by norm_num [recip] ] at hi'
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (grid_exponential (s := s.erase i)
    (fun j hj => hp _ (Finset.mem_of_mem_erase hj)) hv.2).trans ?_
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (by linarith only [erase_sum_lower s i,hi']) hv0

theorem exp_neg_one_upper : exp (-1) ≤ 3/8 := by
  rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  linarith

theorem exp_neg_two_upper : exp (-2) ≤ 17/125 := by
  rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2) 7
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  linarith

theorem exp_neg_four_upper : exp (-4) ≤ 19/1000 := by
  rw [show (-4:ℝ) = -2 + -2 by norm_num,Real.exp_add]
  nlinarith only [exp_neg_two_upper,exp_pos (-2)]

/-- A nonnegative majorant on the whole interval [0,2].
This avoids locating the positive root of 2-r-2 exp(-r). -/
theorem exp_gap_nonneg {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 2) :
    0 ≤ (2-r)*exp (-r) - 2*exp (-(2*r)) + r/50 := by
  rw [show -(2*r) = -r + -r by ring,Real.exp_add]
  have hp := Real.exp_pos (-r)
  have hconv := convexOn_exp.2
  rcases le_total r 1 with h|h
  · have he := hconv (x := -1) (mem_univ _) (y := 0) (mem_univ _)
      (a := r) (b := 1-r) hr (by linarith) (by ring)
    simp only [smul_eq_mul,mul_neg_one,mul_zero,add_zero,exp_zero,mul_one] at he
    have hh : exp (-r) ≤ 1-r/2 := by nlinarith only [he,hr,exp_neg_one_upper]
    nlinarith only [hr,mul_le_mul_of_nonneg_left hh hp.le]
  · have he := hconv (x := -1) (mem_univ _) (y := -2) (mem_univ _)
      (a := 2-r) (b := r-1) (by linarith) (by linarith) (by ring)
    simp only [smul_eq_mul,show (2-r)*(-1)+(r-1)*(-2) = -r by ring] at he
    let u := 17/125+(6/25)*(2-r)
    have hh : exp (-r) ≤ u := by
      unfold u
      linarith only [he,hu,mul_le_mul_of_nonneg_left exp_neg_one_upper (sub_nonneg.mpr hu),
        mul_le_mul_of_nonneg_left exp_neg_two_upper (sub_nonneg.mpr h)]
    have hq : 0 ≤ (2-r)*u - 2*(u*u) + r/50 := by
      unfold u
      nlinarith only [sq_nonneg (r-233/120)]
    have he' := mul_nonneg (sub_nonneg.mpr hh) hp.le
    rcases le_total (2-r) (2*u) with hx|hx
    · nlinarith only [hq,he',mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hx)]
    · nlinarith only [hr,mul_nonneg (sub_nonneg.mpr (le_trans
        (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)) hx)) hp.le]

theorem kernel_area_lower {j : ℕ} {s z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (hs : 5 ≤ s)
    (hs' : s = ∑ i ∈ ((indices n).erase j).erase (middle n), recip i) :
    1-exp (-s*z)-5/48 ≤ s*(∫ v in (0:ℝ)..z, kernel n j v) := by
  let V := kernel n j
  let D := fun v : ℝ => (5/3)*v*exp (-4*v)
  have hc : ContDiff ℝ 1 V := kernel_smooth n j
  have hd : Continuous D := by unfold D; fun_prop
  have hdv (v : ℝ) :
      HasDerivAt (fun t : ℝ => -(5/48)*(1+4*t)*exp (-4*t)) (D v) v := by
    have hu := hasDerivAt_id' v
    convert (((hu.const_mul 4).const_add 1).const_mul (-(5/48):ℝ)).fun_mul
      (hu.const_mul (-4)).exp using 1
    unfold D
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := z)
    (fun t _ => hdv t) (hd.intervalIntegrable _ _)
  have hv := (hc.continuous_deriv le_rfl).intervalIntegrable (μ := volume) 0 z
  have ha := hc.continuous.intervalIntegrable (μ := volume) 0 z
  have hsub : ((indices n).erase j).erase (middle n) ⊆ indices n :=
    fun _ hi => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
  have he : (∫ v in (0:ℝ)..z, -deriv V v - s*V v) ≤ (∫ v in (0:ℝ)..z, D v) := by
    refine intervalIntegral.integral_mono_on hz.1 (hv.neg.sub (ha.const_mul s))
      (hd.intervalIntegrable _ _) ?_
    intro v h
    have hv0 := h.1
    have hg := grid_defect_le hsub (v := v) ⟨hv0,h.2.trans hz.2⟩
    rw [← hs'] at hg
    refine hg.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    exact mul_le_mul_of_nonneg_right (by linarith) hv0
  have hv' : IntervalIntegrable (fun v => -deriv V v) volume 0 z := hv.neg
  rw [intervalIntegral.integral_sub hv' (ha.const_mul s),intervalIntegral.integral_neg,
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ => hc.differentiable one_ne_zero x) hv,
    intervalIntegral.integral_const_mul,show V 0 = 1 by simp [V,kernel],hi] at he
  have hu : V z ≤ exp (-s*z) := by
    rw [hs']
    exact grid_exponential (s := ((indices n).erase j).erase (middle n))
      (fun _ hh => (mem_indices.mp (hsub hh)).1) hz.2
  norm_num only [mul_zero,add_zero,exp_zero,mul_one] at he
  have hz0 := hz.1
  have hp : 0 ≤ (1+4*z)*exp (-4*z) := by positivity
  linarith only [hu,hp,he]

def gapMajorant (s v : ℝ) := (2-s*v)*exp (-s*v) + s*v/50

theorem gapMajorant_cont (s : ℝ) : Continuous (gapMajorant s) := by
  unfold gapMajorant
  fun_prop

theorem gapMajorant_integral {s : ℝ} (hs : 5 ≤ s) :
    s*(∫ v in (0:ℝ)..2/s, gapMajorant s v) = 1 + exp (-2) + 1/25 := by
  have hp : 0 < s := by linarith
  have hd (v : ℝ) : HasDerivAt
      (fun t => (s*t-1)*exp (-s*t) + (s*t)^2/100) (s*gapMajorant s v) v := by
    have hu := (hasDerivAt_id' v).const_mul s
    convert (((hu.sub_const 1).fun_mul ((hasDerivAt_id' v).const_mul (-s)).exp).add
      ((hu.fun_pow 2).div_const 100)) using 1
    unfold gapMajorant
    ring
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
      (((gapMajorant_cont s).intervalIntegrable _ _).const_mul s),
    neg_mul,mul_div_cancel₀ _ hp.ne']
  norm_num
  ring

theorem gapMajorant_bound {j : ℕ} {s : ℝ} (hs : 5 ≤ s)
    (hs' : s = ∑ i ∈ ((indices n).erase j).erase (middle n), recip i) :
    (∫ v in (0:ℝ)..2/s, gapMajorant s v - 2*kernel n j (2*v)) ≤ 3/50 := by
  have hp : 0 < s := by linarith
  have hz : 4/s ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one hp).mpr (by linarith)⟩
  have ha := kernel_area_lower hz hs hs'
  rw [neg_mul,mul_div_cancel₀ _ hp.ne'] at ha
  have hc : Continuous (fun t : ℝ => 2*kernel n j (2*t)) :=
    continuous_const.mul ((kernel_smooth n j).continuous.comp
      (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_sub ((gapMajorant_cont s).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (kernel n j) (by norm_num : (2:ℝ) ≠ 0),
    smul_eq_mul,mul_inv_cancel_left₀ (by norm_num : (2:ℝ) ≠ 0),mul_zero,
    show 2*(2/s) = 4/s by ring]
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sub,gapMajorant_integral hs]
  linarith only [hs,ha,exp_neg_two_upper,exp_neg_four_upper]

theorem kernel_exp_upper (n j : ℕ) {s v : ℝ}
    (hs' : s = ∑ i ∈ ((indices n).erase j).erase (middle n), recip i) (hv : v ≤ 1) :
    kernel n j v ≤ exp (-s*v) := by
  rw [hs']
  exact grid_exponential (s := ((indices n).erase j).erase (middle n))
    (fun _ hi => (mem_indices.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))).1) hv

theorem pointKernel_upper (n j : ℕ) {s v : ℝ}
    (hs' : s = ∑ i ∈ ((indices n).erase j).erase (middle n), recip i)
    (hv : v ∈ Icc (0:ℝ) 1) : pointKernel n j v ≤ (2-s*v)*kernel n j v := by
  have he := grid_decay (s := ((indices n).erase j).erase (middle n))
    (fun _ hi => (mem_indices.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))).1)
    hv.1 hv.2
  rw [← hs'] at he
  change s*kernel n j v ≤ -deriv (kernel n j) v at he
  unfold pointKernel
  linarith only [mul_le_mul_of_nonneg_left he hv.1]

theorem gap_le_majorant (n j : ℕ) {s : ℝ} (hs : 5 ≤ s)
    (hs' : s = ∑ i ∈ ((indices n).erase j).erase (middle n), recip i)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) (2/s)) :
    max (leftKernel n j v) 0 ≤ gapMajorant s v - 2*kernel n j (2*v) := by
  have hp : 0 < s := by linarith
  have h2 : 2/s ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
  have hc : s*v ≤ 2 := by rw [mul_comm]; exact (le_div_iff₀ hp).mp hv.2
  have hu : v ∈ Icc (0:ℝ) 1 := ⟨hv.1,by linarith [hv.2]⟩
  have h0 := mul_nonneg hp.le hv.1
  unfold gapMajorant leftKernel
  apply max_le
  · have hb := mul_le_mul_of_nonneg_left (kernel_exp_upper n j hs' hu.2)
      (sub_nonneg.mpr hc)
    linarith only [hb,pointKernel_upper n j hs' hu,h0]
  · have hb := kernel_exp_upper n j hs' (show 2*v ≤ 1 by linarith [hv.2])
    rw [show -s*(2*v) = -(2*(s*v)) by ring] at hb
    rw [neg_mul]
    linarith only [exp_gap_nonneg h0 hc,hb]

theorem pointKernel_vanish (n j : ℕ) {s : ℝ} (hs : 5 ≤ s)
    (hs' : s = ∑ i ∈ ((indices n).erase j).erase (middle n), recip i)
    {v : ℝ} (hv : v ∈ Icc (2/s) 1) : pointKernel n j v ≤ 0 := by
  have hp : 0 < s := by linarith
  have he := (div_le_iff₀ hp).mp hv.1
  have h0 : 0 ≤ v := le_trans (by positivity) hv.1
  exact (pointKernel_upper n j hs' ⟨h0,hv.2⟩).trans
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (kernel_nonneg _ _ hv.2))

theorem split_large (n j : ℕ) {s : ℝ} (hs : 5 ≤ s)
    (hs' : s = ∑ i ∈ ((indices n).erase j).erase (middle n), recip i) :
    posSplit (leftKernel n j) (pointKernel n j) ≤ 3/50 := by
  have hp : 0 < s := by linarith
  have h2 : 2/s ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
  have hc : Continuous (fun t : ℝ => 2*kernel n j (2*t)) :=
    continuous_const.mul ((kernel_smooth n j).continuous.comp
      (continuous_const.mul continuous_id))
  have hl : Continuous (fun t => max (leftKernel n j t) 0) :=
    (leftKernel_cont n j).max continuous_const
  have hb : (∫ v in (0:ℝ)..2/s, max (leftKernel n j v) 0) ≤ 3/50 := by
    refine le_trans ?_ (gapMajorant_bound hs hs')
    exact intervalIntegral.integral_mono_on (by positivity)
      (hl.intervalIntegrable _ _)
      (((gapMajorant_cont s).sub hc).intervalIntegrable _ _)
      (fun v hv => gap_le_majorant n j hs hs' hv)
  have ht : (∫ v in (2/s:ℝ)..1/2, max (leftKernel n j v) 0) = 0 := by
    have he : (∫ v in (2/s:ℝ)..1/2, max (leftKernel n j v) 0) =
        ∫ _ in (2/s:ℝ)..1/2, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le h2] at hv
      apply max_eq_right
      exact sub_nonpos.mpr ((pointKernel_vanish n j hs hs' ⟨hv.1,by linarith [hv.2]⟩).trans
        (mul_nonneg (by norm_num) (kernel_nonneg _ _ (by linarith [hv.2]))))
    simpa using he
  have hr : (∫ v in (1/2:ℝ)..1, max (pointKernel n j v) 0) = 0 := by
    have he : (∫ v in (1/2:ℝ)..1, max (pointKernel n j v) 0) =
        ∫ _ in (1/2:ℝ)..1, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at hv
      exact max_eq_right (pointKernel_vanish n j hs hs' ⟨h2.trans hv.1,hv.2⟩)
    simpa using he
  unfold posSplit posIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hl.intervalIntegrable 0 (2/s)) (hl.intervalIntegrable _ (1/2)),ht,hr,add_zero,add_zero]
  exact hb

theorem errorR_large (hn : 250 ≤ n) : errorR n ≤ 123/1000 := by
  have ht : (∑ j ∈ indices n, weight n j * posSplit (leftKernel n j) (pointKernel n j)) ≤
      (41/40)*(3/50) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (weight_large hn) (by norm_num))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (weight_nonneg _ _)
    exact split_large n j (kernel_sum_large hn (mem_indices.mp hj).1) rfl
  unfold errorR
  linarith only [ht]

end Whitney.Kryakin
