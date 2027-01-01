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
import Kryakin.Packed
import Kryakin.Orders61To126
import Kryakin.Orders127To159
import Kryakin.Orders160To182
import Kryakin.Orders183To201
import Kryakin.Orders202To216
import Kryakin.Orders217To229
import Kryakin.Orders230To240
import Kryakin.Orders241To249
import Kryakin.PackingProof
import Kryakin.Through249
import Kryakin.LargeMean
import Kryakin.LargeR

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

open scoped Topology

/-! Estimate of M for n ≥ 250. First compare the product and its derivative
with the exponential. The correction v² H(v)/(2+v) controls the derivative
without using a theorem on the zeros of a derivative. -/

open Real

def rate (n : ℕ) := ∑ i ∈ (indices n).erase (middle n), recip i

def slopeSum (s : Finset ℕ) (v : ℝ) :=
  ∑ i ∈ s, (recip i)^2*gridProduct (s.erase i) v

def majorError (k v : ℝ) := (5/6)*v^2*exp (-k*v)

theorem majorError_deriv (k v : ℝ) : HasDerivAt (majorError k)
    ((5/6)*v*(2-k*v)*exp (-k*v)) v := by
  have hu := hasDerivAt_id' v
  convert ((hu.fun_pow 2).const_mul (5/6:ℝ)).fun_mul (hu.const_mul (-k)).exp using 1
  · rfl
  ring

theorem slopeSum_differentiable (s : Finset ℕ) : Differentiable ℝ (slopeSum s) := by
  unfold slopeSum
  exact Differentiable.fun_sum (fun i _ =>
    (show Differentiable ℝ (gridProduct (s.erase i)) from
      fun v => (grid_deriv _ v).differentiableAt).const_mul _)

theorem slopeSum_decay {s : Finset ℕ} (hs : ∀ i ∈ s, 0 < i)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    ((∑ i ∈ s, recip i)-1)*slopeSum s v ≤ -deriv (slopeSum s) v := by
  have hd : HasDerivAt (slopeSum s)
      (∑ i ∈ s, (recip i)^2*deriv (gridProduct (s.erase i)) v) v :=
    HasDerivAt.fun_sum fun i _ =>
      ((grid_deriv (s.erase i) v).differentiableAt.hasDerivAt.const_mul _)
  rw [hd.deriv, ← Finset.sum_neg_distrib]
  unfold slopeSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_left_comm,← mul_neg]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine le_trans ?_ (grid_decay (s := s.erase i)
    (fun j hj => hs j (Finset.mem_of_mem_erase hj)) hv.1 hv.2)
  have he := recip_anti (i := 1) (j := i) (by decide) (hs i hi)
  rw [show recip 1 = 1 by norm_num [recip] ] at he
  apply mul_le_mul_of_nonneg_right (by linarith only [he,erase_sum_lower s i])
  exact Finset.prod_nonneg fun j hj =>
    unit_factor_nonneg hv.2 (hs j (Finset.mem_of_mem_erase hj))

theorem phi_zero_large (n : ℕ) : phi n 0 = 1 := by simp [phi,omitted]

theorem phi_defect (n : ℕ) (v : ℝ) :
    psi n v - rate n * phi n v =
      v*slopeSum ((indices n).erase (middle n)) v := by
  rw [psi,rate,show phi n = gridProduct ((indices n).erase (middle n)) from rfl,grid_defect]
  unfold slopeSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem phi_defect_le (n : ℕ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    psi n v - rate n * phi n v ≤ (5/3)*v*exp (-(rate n-1)*v) :=
  grid_defect_le (n := n) (Finset.erase_subset _ _) hv

theorem exp_compare {g g' : ℝ → ℝ} (s : ℝ)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (g' t) t)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ g' t + s*g t)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : g 0 * exp (-s*v) ≤ g v := by
  have hh (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun z => g z * exp (s*z)) ((g' t + s*g t)*exp (s*t)) t := by
    convert (hd t ht).fun_mul ((hasDerivAt_id' t).const_mul s).exp using 1
    ring
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc 0 1 : Convex ℝ (Icc (0:ℝ) 1))
    (f := fun z => g z * exp (s*z)) (f' := fun t => (g' t + s*g t)*exp (s*t))
    (fun t ht => (hh t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hh t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => mul_nonneg (hs t (interior_subset ht)) (exp_pos _).le)
  have he := hm (left_mem_Icc.mpr zero_le_one) hv hv.1
  simp only [mul_zero,exp_zero,mul_one] at he
  rw [neg_mul,exp_neg,← div_eq_mul_inv]
  exact (div_le_iff₀ (exp_pos _)).mpr he

theorem phi_lower (n : ℕ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    exp (-rate n*v) - majorError (rate n-1) v ≤ phi n v := by
  let k := rate n - 1
  let g := fun t => phi n t + majorError k t
  have he := exp_compare (g := g)
    (g' := fun t => -psi n t + (5/6)*t*(2-k*t)*exp (-k*t)) (rate n)
    (fun t _ => (phi_deriv n t).fun_add (majorError_deriv k t)) (by
      intro t ht
      have hh := phi_defect_le n ht
      have hp := mul_nonneg (sq_nonneg t) (exp_pos (-(rate n-1)*t)).le
      unfold g majorError k
      linarith only [hh,hp]) hv
  rw [show g 0 = 1 by simp [g,phi_zero_large,majorError],one_mul] at he
  exact sub_le_iff_le_add.mpr he

theorem phi_correction (n : ℕ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    phi n v + v^2/(2+v)*slopeSum ((indices n).erase (middle n)) v ≤ exp (-rate n*v) := by
  let S := (indices n).erase (middle n)
  let H := slopeSum S
  let g := fun t => -(phi n t + t^2/(2+t)*H t)
  let g' := fun t => -(-psi n t + ((2*t*(2+t)-t^2)/(2+t)^2 * H t +
      t^2/(2+t)*deriv H t))
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt g (g' t) t := by
    have hu := hasDerivAt_id' t
    have hpos : 2+t ≠ 0 := by linarith [ht.1]
    have he : HasDerivAt (fun z : ℝ => z^2/(2+z)) ((2*t*(2+t)-t^2)/(2+t)^2) t := by
      convert (hu.fun_pow 2).div (hu.const_add 2) hpos using 1
      ring
    exact ((phi_deriv n t).fun_add (he.fun_mul
      ((slopeSum_differentiable S t).hasDerivAt))).neg
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ g' t + rate n*g t := by
    have hh : (rate n-1)*H t ≤ -deriv H t :=
      slopeSum_decay (s := S)
        (fun i hi => (mem_indices.mp (Finset.mem_of_mem_erase hi)).1) ht
    have hh0 : 0 ≤ H t := Finset.sum_nonneg fun i hi =>
      mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun j hj =>
        unit_factor_nonneg ht.2 (mem_indices.mp
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))).1)
    have he : psi n t - rate n * phi n t = t*H t := phi_defect n t
    have hp : 0 < 2+t := by linarith [ht.1]
    unfold g' g
    rw [show psi n t = t*H t + rate n * phi n t by linarith only [he] ]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hh
      (show 0 ≤ t^2*(2+t) by positivity),mul_nonneg (sq_nonneg t) hh0]
  have h := exp_compare (rate n) hd hs hv
  rw [show g 0 = -1 by simp [g,phi_zero_large],neg_one_mul] at h
  exact neg_le_neg_iff.mp h

def densityAllowance (k v : ℝ) := max ((5/6)*v*(2-k*v)*exp (-k*v)) 0

theorem density_upper (hn : 250 ≤ n) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    psi n v ≤ rate n * exp (-rate n*v) + densityAllowance (rate n-1) v := by
  let k := rate n - 1
  let d := psi n v - rate n * phi n v
  have hs : 6 ≤ rate n := phi_sum_large hn
  have hv0 := hv.1
  have hp : 0 < 2+v := by linarith
  have he := phi_correction n hv
  have hd : 0 ≤ d := sub_nonneg.mpr (grid_decay (s := (indices n).erase (middle n))
    (fun _ hi => (mem_indices.mp (Finset.mem_of_mem_erase hi)).1) hv0 hv.2)
  have hc : (2+v)*(psi n v - rate n*exp (-rate n*v)) ≤ (2-k*v)*d := by
    have ha := mul_le_mul_of_nonneg_left he hp.le
    rw [mul_add,← mul_assoc (2+v) (v^2/(2+v)),mul_div_cancel₀ _ hp.ne'] at ha
    have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ rate n by linarith)
    unfold k d
    linarith only [hb,congrArg (fun z => rate n*v*z) (phi_defect n v)]
  rw [← sub_le_iff_le_add']
  unfold densityAllowance
  rcases le_total (2-k*v) 0 with h|h
  · apply le_max_of_le_right
    exact nonpos_of_mul_nonpos_right (hc.trans (mul_nonpos_of_nonpos_of_nonneg h hd)) hp
  · apply le_max_of_le_left
    have hu := mul_le_mul_of_nonneg_left (phi_defect_le n hv) h
    change (2-k*v)*d ≤ (2-k*v)*((5/3)*v*exp (-k*v)) at hu
    apply le_of_mul_le_mul_left _ hp
    change (2+v)*(psi n v - rate n*exp (-rate n*v)) ≤
      (2+v)*((5/6)*v*(2-k*v)*exp (-k*v))
    have ht : 0 ≤ v*((5/6)*v*(2-k*v)*exp (-k*v)) := by positivity
    linarith only [hc,hu,ht]

theorem densityAllowance_cont (k : ℝ) : Continuous (densityAllowance k) := by
  unfold densityAllowance
  fun_prop

theorem densityAllowance_bound {k : ℝ} (hk : 5 ≤ k) :
    (∫ v in (0:ℝ)..1, densityAllowance k v) ≤ 23/1250 := by
  have hp : 0 < k := by linarith
  have hu : 2/k ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hc := densityAllowance_cont k
  have he : (∫ v in (2/k:ℝ)..1, densityAllowance k v) = 0 := by
    have hh : (∫ v in (2/k:ℝ)..1, densityAllowance k v) = ∫ _ in (2/k:ℝ)..1, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hu] at hv
      have hv0 : 0 ≤ v := le_trans (by positivity) hv.1
      have hl := (div_le_iff₀ hp).mp hv.1
      exact max_eq_right (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (exp_pos _).le)
    simpa using hh
  have hd (v : ℝ) (hv : v ∈ [[(0:ℝ),2/k]]) :
      HasDerivAt (majorError k) (densityAllowance k v) v := by
    rw [uIcc_of_le (by positivity : 0 ≤ 2/k)] at hv
    have hl := (le_div_iff₀ hp).mp hv.2
    have hv0 := hv.1
    have hs : 0 ≤ 2-k*v := by linarith
    rw [densityAllowance,max_eq_left (by positivity)]
    exact majorError_deriv k v
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (2/k)) (hc.intervalIntegrable _ 1), he,add_zero,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _),
    majorError,majorError,neg_mul,mul_div_cancel₀ _ hp.ne']
  have hh : 2/k ≤ 2/5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk
  have hb : (2/k)^2 ≤ (2/5:ℝ)^2 := pow_le_pow_left₀ (by positivity) hh 2
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,sub_zero]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num)) exp_neg_two_upper
    (exp_pos _).le (by norm_num)).trans (by norm_num)

/-! On the exponential model the two splitting points are 5/2 and 3.
Only bounds on the primitive and its derivative at those scales are needed. -/

def expNumerator (r : ℝ) :=
  2*r^2*exp (-r) + (1+2*r)*exp (-(2*r)) - 1

def expPrimitive (r : ℝ) := (1-exp (-(2*r)))/(2*r) - exp (-r)

theorem expNumerator_deriv (r : ℝ) :
    HasDerivAt expNumerator (2*r*exp (-r)*(2-r-2*exp (-r))) r := by
  have hu := hasDerivAt_id' r
  unfold expNumerator
  convert ((((hu.fun_pow 2).const_mul 2).fun_mul hu.neg.exp).fun_add
    (((hu.const_mul 2).const_add 1).fun_mul (hu.const_mul 2).neg.exp)).sub_const 1 using 1
  · simp only [Pi.neg_apply]
    rw [show -(2*r) = -r + -r by ring,Real.exp_add]
    ring

theorem expPrimitive_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt expPrimitive (expNumerator r / (2*r^2)) r := by
  have hu := hasDerivAt_id' r
  unfold expPrimitive
  convert ((((hu.const_mul 2).neg.exp.const_sub 1).div
    (hu.const_mul 2) (by positivity : 2*r ≠ 0)).sub hu.neg.exp) using 1
  · unfold expNumerator
    simp only [Pi.neg_apply]
    field_simp
    ring

theorem exp_at_split : 2/25 ≤ exp (-(5/2)) ∧ exp (-(5/2)) ≤ 1/12 := by
  rw [exp_neg]
  have he := Real.exp_bound' (x := 1/2) (by norm_num) (by norm_num)
    (n := 5) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  constructor
  · rw [← one_div,le_div_iff₀ (exp_pos _)]
    have hh := pow_le_pow_left₀ (exp_pos _).le he 5
    rw [← exp_natCast_mul,show (↑(5:ℕ):ℝ)*(1/2) = 5/2 by norm_num] at hh
    linarith only [hh]
  · rw [← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    have hh := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 5/2) 8
    norm_num [Finset.sum_range_succ,Nat.factorial] at hh
    linarith only [hh]

theorem exp_split_sign :
    0 ≤ expNumerator (5/2) ∧ expNumerator (5/2) ≤ 1/12 := by
  unfold expNumerator
  rw [show -(2*(5/2:ℝ)) = -(5/2) + -(5/2) by ring,Real.exp_add]
  obtain ⟨hl,hu⟩ := exp_at_split
  constructor
  · nlinarith
  · nlinarith

theorem exp_three_sign : expNumerator 3 ≤ 0 := by
  have he : exp (-3) ≤ 1/20 := by
    rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    have hh := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3) 10
    norm_num [Finset.sum_range_succ,Nat.factorial] at hh
    linarith only [hh]
  unfold expNumerator
  rw [show -(2*(3:ℝ)) = -3 + -3 by ring,Real.exp_add]
  nlinarith [exp_pos (-3)]

theorem expPrimitive_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ expPrimitive r := by
  let g := fun t => 1-exp (-(2*t))-2*t*exp (-t)
  have hd (t : ℝ) : HasDerivAt g (2*exp (-t)*(exp (-t)-1+t)) t := by
    have hu := hasDerivAt_id' t
    unfold g
    convert (((hu.const_mul 2).neg.exp.const_sub 1).sub
      ((hu.const_mul 2).fun_mul hu.neg.exp)) using 1
    simp only [Pi.neg_apply]
    rw [show -(2*t) = -t + -t by ring,Real.exp_add]
    ring
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc 0 r) (f := g) (f' := fun t => 2*exp (-t)*(exp (-t)-1+t))
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ =>
      mul_nonneg (by positivity) (by linarith only [Real.add_one_le_exp (-t)]))
  have he := hm (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.le
  rw [show g 0 = 0 by simp [g] ] at he
  unfold g at he
  rw [expPrimitive,sub_nonneg,le_div_iff₀ (by positivity)]
  linarith only [he]

theorem expPrimitive_split : expPrimitive (5/2) ≤ 3/25 := by
  unfold expPrimitive
  linarith only [exp_at_split.1,exp_pos (-(2*(5/2:ℝ)))]

theorem exp_secant {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hp : 0 < v) :
    u*(2-v-2*exp (-v)) ≤ v*(2-u-2*exp (-u)) := by
  have hconv := convexOn_exp.2
  have ht := hconv (x := -v) (y := 0) (mem_univ _) (mem_univ _)
    (a := u/v) (b := 1-u/v) (by positivity)
    (sub_nonneg.mpr ((div_le_one hp).mpr hv)) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one,mul_neg,
    div_mul_cancel₀ _ hp.ne'] at ht
  field_simp at ht
  linarith only [ht]

theorem expNumerator_small {r : ℝ} (hr : 0 < r) (hu : r ≤ 5/2) :
    0 ≤ expNumerator r := by
  have hf : Differentiable ℝ expNumerator :=
    fun t => (expNumerator_deriv t).differentiableAt
  rcases le_total 0 (2-r-2*exp (-r)) with he|he
  · have hm : MonotoneOn expNumerator (Icc 0 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hf.continuous.continuousOn
        hf.differentiableOn ?_
      intro t ht
      obtain ⟨hl,hu'⟩ := interior_subset ht
      rw [(expNumerator_deriv t).deriv]
      apply mul_nonneg (by positivity)
      exact nonneg_of_mul_nonneg_right
        ((mul_nonneg hl he).trans (exp_secant hl hu' hr)) hr
    simpa [show expNumerator 0 = 0 by simp [expNumerator] ] using
      hm (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.le
  · have hm : AntitoneOn expNumerator (Icc r (5/2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hf.continuous.continuousOn
        hf.differentiableOn ?_
      intro t ht
      have hl := (interior_subset ht).1
      have ht' := hr.trans_le hl
      rw [(expNumerator_deriv t).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      exact nonpos_of_mul_nonpos_right
        ((exp_secant hr.le hl ht').trans (mul_nonpos_of_nonneg_of_nonpos ht'.le he)) hr
    exact exp_split_sign.1.trans (hm (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu)

theorem expNumerator_anti : AntitoneOn expNumerator (Ici (5/2)) := by
  have hf : Differentiable ℝ expNumerator :=
    fun t => (expNumerator_deriv t).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) hf.continuous.continuousOn
    hf.differentiableOn ?_
  intro t ht
  have hl : 5/2 ≤ t := interior_subset ht
  have hp : 0 ≤ t := by linarith
  rw [(expNumerator_deriv t).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [exp_pos (-t)])

theorem expNumerator_tail {r : ℝ} (hr : 3 ≤ r) : expNumerator r ≤ 0 :=
  (expNumerator_anti (show (3:ℝ) ∈ Ici (5/2) by norm_num)
    (show r ∈ Ici (5/2) from by change (5:ℝ)/2 ≤ r; linarith) hr).trans exp_three_sign

theorem expNumerator_middle {r : ℝ} (hr : 5/2 ≤ r) : expNumerator r / (2*r^2) ≤ 1/150 := by
  have hp : 0 < r := by linarith
  have hu := (expNumerator_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr) hr).trans exp_split_sign.2
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hu, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2) hr 2]

/-! The average of the error has a primitive with a uniform bound.
Use the same formula on both sides of 1/2 by stopping the moment at 1. -/

def scaledError (k u : ℝ) := (5/6)*u*exp (-k*u)

def errorPrimitive (k v : ℝ) :=
  (∫ u in (0:ℝ)..2*v, scaledError k u) -
    (∫ u in (0:ℝ)..2*v, majorError k u)/(2*v)

def meanAllowance (k v : ℝ) :=
  (∫ u in (0:ℝ)..2*v, majorError k u)/(2*v^2)

theorem majorError_cont (k : ℝ) : Continuous (majorError k) :=
  continuous_iff_continuousAt.mpr fun t => (majorError_deriv k t).continuousAt

theorem scaledError_cont (k : ℝ) : Continuous (scaledError k) := by
  unfold scaledError
  fun_prop

theorem errorPrimitive_deriv (k : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (errorPrimitive k) (meanAllowance k v) v := by
  have hd (f : ℝ → ℝ) (hf : Continuous f) :
      HasDerivAt (fun x => ∫ u in (0:ℝ)..2*x, f u) (f (2*v)*(2*1)) v :=
    (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).comp v
      ((hasDerivAt_id' v).const_mul 2)
  unfold errorPrimitive
  convert ((hd _ (scaledError_cont k)).sub
    ((hd _ (majorError_cont k)).div ((hasDerivAt_id' v).const_mul 2)
      (by positivity : 2*v ≠ 0))) using 1
  unfold meanAllowance
  rw [show majorError k (2*v) = (2*v)*scaledError k (2*v) by unfold majorError scaledError; ring]
  field_simp
  ring

theorem meanAllowance_nonneg (k : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ meanAllowance k v := by
  unfold meanAllowance
  refine div_nonneg (intervalIntegral.integral_nonneg (by positivity) ?_) (by positivity)
  intro x _
  unfold majorError
  positivity

theorem errorPrimitive_nonneg (k : ℝ) {v : ℝ} (hv : 0 < v) :
    0 ≤ errorPrimitive k v := by
  rw [errorPrimitive,sub_nonneg,div_le_iff₀ (by positivity),mul_comm _ (2*v),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by positivity)
    ((majorError_cont k).intervalIntegrable _ _)
    (((scaledError_cont k).intervalIntegrable _ _).const_mul _) ?_
  intro u hu
  rw [show majorError k u = u * scaledError k u by unfold majorError scaledError; ring]
  have h0 := hu.1
  exact mul_le_mul_of_nonneg_right hu.2 (by unfold scaledError; positivity)

theorem errorPrimitive_bound {k : ℝ} (hk : 5 ≤ k) :
    errorPrimitive k 1 ≤ 1/30 := by
  have hp : 0 < k := by linarith
  have hd (u : ℝ) : HasDerivAt
      (fun z : ℝ => -(5/6)/k^2*(1+k*z)*exp (-k*z)) (scaledError k u) u := by
    have hu := hasDerivAt_id' u
    convert (((hu.const_mul k).const_add 1).const_mul (-(5/6)/k^2)).fun_mul
      (hu.const_mul (-k)).exp using 1
    unfold scaledError
    field_simp
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2*1)
    (fun z _ => hd z) ((scaledError_cont k).intervalIntegrable _ _)
  have hc : 0 ≤ (∫ u in (0:ℝ)..2*1, majorError k u) / (2*1) := by
    refine div_nonneg (intervalIntegral.integral_nonneg (by norm_num) ?_) (by norm_num)
    intro x _
    unfold majorError
    positivity
  rw [errorPrimitive,he]
  simp only [mul_zero,add_zero,exp_zero,mul_one,neg_div,neg_mul]
  have ht : (5/6)/k^2 ≤ 1/30 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hq : 0 ≤ (5/6)/k^2*(1+k*2)*exp (-(k*2)) := by positivity
  linarith only [hc,ht,hq]

theorem moment_parts (n : ℕ) (u : ℝ) :
    moment n u = (∫ t in (0:ℝ)..u, phi n t) - u*phi n u := by
  have hc : Continuous (fun t => t*psi n t) := continuous_id.mul (psi_cont n)
  have hd (t : ℝ) : HasDerivAt (fun z => z*phi n z) (phi n t - t*psi n t) t := by
    convert (hasDerivAt_id' t).fun_mul (phi_deriv n t) using 1
    ring
  have ha := (phi_smooth n).continuous.intervalIntegrable (μ := volume) 0 u
  have hb := hc.intervalIntegrable (μ := volume) 0 u
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (ha.sub hb)
  rw [intervalIntegral.integral_sub ha hb,zero_mul,sub_zero] at he
  unfold moment
  linarith only [he]

def lowerDensityIntegral (s u : ℝ) := exp (-s*u) - majorError (s-1) u

theorem lower_cont (s : ℝ) : Continuous (lowerDensityIntegral s) :=
  (continuous_const.mul continuous_id).rexp.sub (majorError_cont _)

theorem lower_tail (s : ℝ) {u : ℝ} (hu : 1 ≤ u) : lowerDensityIntegral s u ≤ 0 := by
  have he : exp (-s*u) = exp (-u) * exp (-(s-1)*u) := by
    rw [← exp_add]
    congr 1
    ring
  have hv := (Real.exp_le_exp.mpr (by linarith : -u ≤ -1)).trans exp_neg_one_upper
  rw [lowerDensityIntegral,majorError,he,sub_nonpos]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (exp_pos _).le

theorem lower_integral {s : ℝ} (hs : 0 < s) (u : ℝ) :
    (∫ t in (0:ℝ)..u, lowerDensityIntegral s t) =
       (1-exp (-s*u))/s - ∫ t in (0:ℝ)..u, majorError (s-1) t := by
  have hd (t : ℝ) : HasDerivAt (fun z => -exp (-s*z)/s) (exp (-s*t)) t := by
    convert (((hasDerivAt_id' t).const_mul (-s)).exp.neg.div_const s) using 1
    field_simp
  have hc : Continuous (fun t => exp (-s*t)) := by fun_prop
  unfold lowerDensityIntegral
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
    ((majorError_cont _).intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable _ _),mul_zero,exp_zero]
  ring

theorem moment_lower (hn : 250 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (1-exp (-rate n*t))/rate n - (∫ z in (0:ℝ)..t, majorError (rate n-1) z)
      - t*exp (-rate n*t) ≤ moment n (min t 1) := by
  have hs : 6 ≤ rate n := phi_sum_large hn
  rw [← lower_integral (by linarith : 0 < rate n),moment_parts]
  have hc := lower_cont (rate n)
  have hu (b : ℝ) (hb : b ∈ Icc (0:ℝ) 1) :
      (∫ z in (0:ℝ)..b, lowerDensityIntegral (rate n) z) ≤ ∫ z in (0:ℝ)..b, phi n z :=
    intervalIntegral.integral_mono_on hb.1 (hc.intervalIntegrable _ _)
      ((phi_smooth n).continuous.intervalIntegrable _ _)
      (fun z hz => phi_lower n ⟨hz.1,hz.2.trans hb.2⟩)
  rcases le_total t 1 with h|h
  · rw [min_eq_left h]
    refine sub_le_sub (hu _ ⟨ht,h⟩) (mul_le_mul_of_nonneg_left ?_ ht)
    exact grid_exponential (s := (indices n).erase (middle n))
      (fun _ hi => (mem_indices.mp (Finset.mem_of_mem_erase hi)).1) h
  · rw [min_eq_right h,phi_one (by omega),mul_zero,sub_zero]
    have he := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 1) (hc.intervalIntegrable 1 t)
    have hl := intervalIntegral.integral_mono_on (μ := volume) h
      (hc.intervalIntegrable _ _) (g := fun _ => (0:ℝ)) intervalIntegrable_const
      (fun z hz => lower_tail _ hz.1)
    simp only [intervalIntegral.integral_zero] at hl
    linarith only [hu 1 ⟨zero_le_one,le_rfl⟩,he,hl,mul_nonneg ht (exp_pos (-rate n*t)).le]

def fullMain (n : ℕ) (v : ℝ) := if v ≤ 1/2 then mainL n v else mainR n v

theorem fullMain_cont (n : ℕ) : Continuous (fullMain n) := by
  unfold fullMain
  apply Continuous.if_le (mainL_cont n) (mainR_cont n) continuous_id continuous_const
  intro x hx
  change x = 1/2 at hx
  rw [hx,mainL,mainR,average_mid]

theorem fullMain_eq (n : ℕ) {v : ℝ} (hv : 0 < v) :
    fullMain n v = psi n v - moment n (min (2*v) 1)/(2*v^2) := by
  unfold fullMain
  split
  · next h => rw [mainL,averageL_eq n hv,min_eq_left (by linarith)]
  · next h => rw [mainR,averageR_eq n (by linarith),min_eq_right (by linarith)]

theorem fullMain_integral (n : ℕ) :
    errorM n = 2*(∫ v in (0:ℝ)..1, max (fullMain n v) 0) := by
  have hc := (fullMain_cont n).max (continuous_const (y := (0:ℝ)))
  rw [errorM,posSplit,← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (1/2)) (hc.intervalIntegrable _ 1)]
  congr 1
  apply congrArg₂ (· + ·)
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hx
    change max (mainL n x) 0 = max (fullMain n x) 0
    rw [fullMain,ite_eq_left hx.2]
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at hx
    change max (mainR n x) 0 = max (fullMain n x) 0
    rcases hx.1.eq_or_lt with he|he
    · rw [← he,fullMain,ite_eq_left le_rfl,mainL,mainR,average_mid]
    · rw [fullMain,ite_eq_right (not_le_of_gt he)]

theorem main_dominance (hn : 250 ≤ n) {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) :
    max (fullMain n v) 0 ≤ densityAllowance (rate n-1) v + meanAllowance (rate n-1) v +
      max (rate n * (expNumerator (rate n*v)/(2*(rate n*v)^2))) 0 := by
  have hp : 0 < rate n := by linarith only [show 6 ≤ rate n from phi_sum_large hn]
  have hv0 := hv.1
  have hU := density_upper hn (v := v) ⟨hv0.le,hv.2⟩
  have hL := moment_lower hn (t := 2*v) (by positivity)
  have he : rate n * exp (-rate n*v) -
      ((1-exp (-rate n*(2*v)))/rate n - (∫ z in (0:ℝ)..2*v, majorError (rate n-1) z)
        - 2*v*exp (-rate n*(2*v))) / (2*v^2) =
      meanAllowance (rate n-1) v + rate n * (expNumerator (rate n*v)/(2*(rate n*v)^2)) := by
    unfold expNumerator meanAllowance
    rw [neg_mul,show -rate n*(2*v) = -(2*(rate n*v)) by ring]
    field_simp
    ring
  apply max_le
  · rw [fullMain_eq n hv0]
    refine le_trans ?_ (add_le_add le_rfl (le_max_left _ _))
    linarith only [hU,div_le_div_of_nonneg_right hL (by positivity : 0 ≤ 2*v^2),he]
  · exact add_nonneg (add_nonneg (le_max_right _ _) (meanAllowance_nonneg _ hv0.le))
      (le_max_right _ _)

/-! Integrate the comparison on the three subintervals.
Taking the limit from the right avoids dividing by zero at the origin. -/

def mainAccum (n : ℕ) (v : ℝ) :=
  (∫ t in (0:ℝ)..v, max (fullMain n t) 0) -
    ∫ t in (0:ℝ)..v, densityAllowance (rate n-1) t

def mainDelta (n : ℕ) (v : ℝ) := mainAccum n v - errorPrimitive (rate n-1) v

def mainSlope (n : ℕ) (v : ℝ) :=
  max (fullMain n v) 0 - densityAllowance (rate n-1) v - meanAllowance (rate n-1) v

theorem mainAccum_deriv (n : ℕ) (v : ℝ) :
    HasDerivAt (mainAccum n) (max (fullMain n v) 0 - densityAllowance (rate n-1) v) v := by
  have hd (f : ℝ → ℝ) (hf : Continuous f) :
      HasDerivAt (fun x => ∫ t in (0:ℝ)..x, f t) (f v) v :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  exact (hd _ ((fullMain_cont n).max continuous_const)).sub
    (hd _ (densityAllowance_cont _))

theorem mainDelta_deriv (n : ℕ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (mainDelta n) (mainSlope n v) v :=
  (mainAccum_deriv n v).sub (errorPrimitive_deriv _ hv)

theorem delta_comparison (hn : 250 ≤ n) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) {g g' : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hu : ∀ t ∈ Icc a b,
      max (rate n * (expNumerator (rate n*t)/(2*(rate n*t)^2))) 0 ≤ g' t) :
    mainDelta n b - g b ≤ mainDelta n a - g a := by
  have he (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun z => mainDelta n z - g z) (mainSlope n t - g' t) t :=
    (mainDelta_deriv n (ha.trans_le ht.1)).sub (hd t ht)
  have hm : AntitoneOn (fun z => mainDelta n z - g z) (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (f' := fun t => mainSlope n t - g' t)
      (fun t ht => (he t ht).continuousAt.continuousWithinAt)
      (fun t ht => (he t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have hh := interior_subset ht
    have hc := main_dominance hn (v := t) ⟨ha.trans_le hh.1,hh.2.trans hb⟩
    unfold mainSlope
    linarith only [hc,hu t hh]
  exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

theorem delta_first (hn : 250 ≤ n) {b : ℝ} (hb : 0 < b) (hu : b ≤ 1)
    (hx : rate n*b = 5/2) : mainDelta n b ≤ 3/25 := by
  have hp : 0 < rate n := by linarith only [show 6 ≤ rate n from phi_sum_large hn]
  have he (a : ℝ) (ha : a ∈ Ioc (0:ℝ) b) :
      mainDelta n b - 3/25 ≤ mainAccum n a := by
    have hc := delta_comparison hn ha.1 ha.2 hu
      (g := fun z => expPrimitive (rate n*z))
      (g' := fun t => rate n*(expNumerator (rate n*t)/(2*(rate n*t)^2)))
      (by
        intro t ht
        have h0 := mul_pos hp (ha.1.trans_le ht.1)
        convert (expPrimitive_deriv h0).comp t ((hasDerivAt_id' t).const_mul (rate n)) using 1
        · rfl
        ring)
      (by
        intro t ht
        have h0 := mul_pos hp (ha.1.trans_le ht.1)
        have h1 := (mul_le_mul_of_nonneg_left ht.2 hp.le).trans_eq hx
        exact max_le le_rfl (mul_nonneg hp.le
          (div_nonneg (expNumerator_small h0 h1) (by positivity))))
    rw [hx] at hc
    unfold mainDelta at hc ⊢
    linarith only [hc,errorPrimitive_nonneg (rate n-1) ha.1,
      expPrimitive_nonneg (mul_pos hp ha.1),expPrimitive_split]
  have hl := ge_of_tendsto
    ((mainAccum_deriv n 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
    (Filter.Eventually.mono (Ioc_mem_nhdsGT hb) he)
  rw [show mainAccum n 0 = 0 by simp [mainAccum] ] at hl
  linarith only [hl]

theorem delta_middle (hn : 250 ≤ n) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hx : rate n*a = 5/2) (hy : rate n*b = 3) : mainDelta n b ≤ 37/300 := by
  have hp : 0 < rate n := by linarith only [show 6 ≤ rate n from phi_sum_large hn]
  have hc := delta_comparison hn ha hab hb
    (g := fun z => (rate n/150)*z) (g' := fun _ => rate n/150)
    (fun t _ => by simpa using (hasDerivAt_id' t).const_mul (rate n/150))
    (by
      intro t ht
      have h := hx.symm.le.trans (mul_le_mul_of_nonneg_left ht.1 hp.le)
      apply max_le _ (by positivity)
      simpa only [one_div,div_eq_mul_inv,one_mul] using
        mul_le_mul_of_nonneg_left (expNumerator_middle h) hp.le)
  linarith only [hc,hx,hy,delta_first hn ha (hab.trans hb) hx]

theorem delta_end (hn : 250 ≤ n) : mainDelta n 1 ≤ 37/300 := by
  have hs : 6 ≤ rate n := phi_sum_large hn
  have hp : 0 < rate n := by linarith
  let a := (5/2)/rate n
  let b := 3/rate n
  have ha : 0 < a := by unfold a; positivity
  have hab : a ≤ b := div_le_div_of_nonneg_right (by norm_num) hp.le
  have hb : b ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hx : rate n*a = 5/2 := mul_div_cancel₀ _ hp.ne'
  have hy : rate n*b = 3 := mul_div_cancel₀ _ hp.ne'
  have hc := delta_comparison hn (ha.trans_le hab) hb le_rfl
    (g := fun _ => 0) (g' := fun _ => 0) (fun t _ => hasDerivAt_const _ _)
    (by
      intro t ht
      have h := hy.symm.le.trans (mul_le_mul_of_nonneg_left ht.1 hp.le)
      exact max_le (mul_nonpos_of_nonneg_of_nonpos hp.le
        (div_nonpos_of_nonpos_of_nonneg (expNumerator_tail h) (by positivity))) le_rfl)
  linarith only [hc,delta_middle hn ha hab hb hx hy]

theorem errorM_large (hn : 250 ≤ n) : errorM n ≤ 1313/3750 := by
  have hk : 5 ≤ rate n - 1 := by linarith only [show 6 ≤ rate n from phi_sum_large hn]
  have he := delta_end hn
  unfold mainDelta mainAccum at he
  rw [fullMain_integral]
  linarith only [he,errorPrimitive_bound hk,densityAllowance_bound hk]

theorem kernelBound_large (hn : 250 ≤ n) : kernelBound n < 249/250 := by
  unfold kernelBound
  linarith only [upperMean_large hn,errorM_large hn,errorR_large hn]

theorem kernelBound_lt_one (hn : 15 ≤ n) : kernelBound n < 1 := by
  rcases le_or_gt n 249 with h|h
  · exact kernelBound_lt_one_15_249 hn h
  · exact (kernelBound_large h).trans (by norm_num)

/-- Theorem 1 of V5 for every positive order. -/
theorem theorem_one (hn : 0 < n) :
    IsLeast {K : ℝ≥0∞ | IsMeanBound n K} 1 ∧
    ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) →
      ¬ EqOn g (fun t => (meanPoly n g).eval t) (Icc 0 1) →
      supDist g (fun t => (meanPoly n g).eval t) (Icc 0 1) < modulus n g (Icc 0 1) := by
  rcases le_or_gt n 249 with h|h
  · exact theorem_one_through_249 hn h
  · exact theorem_one_of_kernel (by omega) (kernelBound_lt_one (by omega))

theorem kryakin_constant (hn : 0 < n) : IsLeast {K : ℝ≥0∞ | IsMeanBound n K} 1 :=
  (theorem_one hn).1

open Filter

/-- At the origin the spike has height one and its interpolant tends to zero.
Both the error and the modulus therefore tend to one. -/
theorem spike_limits (hn : 0 < n) :
    Tendsto (fun k : ℝ => supDist (spike k)
        (fun t => (meanPoly n (spike k)).eval t) (Icc 0 1)) atTop (𝓝 1) ∧
    Tendsto (fun k : ℝ => modulus n (spike k) (Icc 0 1)) atTop (𝓝 1) := by
  let E := fun k : ℝ => supDist (spike k)
    (fun t => (meanPoly n (spike k)).eval t) (Icc 0 1)
  let W := fun k : ℝ => modulus n (spike k) (Icc 0 1)
  have he (k : ℝ) : E k ≤ W k := by
    have hc : Continuous (spike k) := by unfold spike; fun_prop
    have hb : IsMeanBound n 1 := (kryakin_constant hn).1
    simpa only [one_mul] using hb (spike k) hc.continuousOn
  have hw : ∀ᶠ k in atTop, W k ≤ 1 := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with k hk
    exact spike_modulus n hk
  have hlim : Tendsto (fun k : ℝ => ENNReal.ofReal (1-(meanPoly n (spike k)).eval 0))
      atTop (𝓝 1) := by
    simpa only [sub_zero,ENNReal.ofReal_one] using ENNReal.tendsto_ofReal
      ((tendsto_const_nhds (x := (1:ℝ))).sub (spike_meanPoly_limit n 0))
  have hl : Tendsto E atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim
      (tendsto_const_nhds (x := (1:ℝ≥0∞)))
    · apply Eventually.of_forall
      intro k
      have hh := le_supDist (f := spike k) (g := fun x => (meanPoly n (spike k)).eval x)
        (left_mem_Icc.mpr zero_le_one)
      rw [Real.eNorm_eq_ofReal_abs] at hh
      simpa only [spike,mul_zero,Real.exp_zero] using
        (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans hh
    · exact hw.mono fun k h => (he k).trans h
  exact ⟨hl,tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (Eventually.of_forall he) hw⟩

/-- The limiting quotient in the final sentence of Theorem 1 of V5. -/
theorem spike_ratio (hn : 0 < n) :
    Tendsto (fun ε : ℝ =>
      let g := fun t : ℝ => exp (-t/ε)
      supDist g (fun t => (meanPoly n g).eval t) (Icc 0 1) / modulus n g (Icc 0 1))
      (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨he,hw⟩ := spike_limits hn
  have hr := ENNReal.Tendsto.div he (Or.inl one_ne_zero) hw (Or.inl ENNReal.one_ne_top)
  rw [div_one] at hr
  have hh := hr.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hsp (ε : ℝ) : (fun t : ℝ => exp (-t/ε)) = spike ε⁻¹ := by
    funext t
    unfold spike
    congr 1
    ring
  simp only [hsp]
  exact hh

/-- All three conclusions of Theorem 1, including the approaching family. -/
theorem theorem_one_v5 (hn : 0 < n) :
    IsLeast {K : ℝ≥0∞ | IsMeanBound n K} 1 ∧
    (∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) →
      ¬ EqOn g (fun t => (meanPoly n g).eval t) (Icc 0 1) →
      supDist g (fun t => (meanPoly n g).eval t) (Icc 0 1) < modulus n g (Icc 0 1)) ∧
    Tendsto (fun ε : ℝ =>
      let g := fun t : ℝ => exp (-t/ε)
      supDist g (fun t => (meanPoly n g).eval t) (Icc 0 1) / modulus n g (Icc 0 1))
      (𝓝[>] 0) (𝓝 1) :=
  ⟨kryakin_constant hn, (theorem_one hn).2, spike_ratio hn⟩

end Whitney.Kryakin
