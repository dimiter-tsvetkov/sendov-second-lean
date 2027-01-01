import SendovSecond.FirstCellDefs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Lemma E: the kernels `2V + uV'`.

For a finite set `S` of positive integers `V_S(u) = ∏_{i ∈ S} (1 - u/i)`, the kernel is
`f_S = 2 V_S + u V_S' = V_S (2 - σ_S)` with `σ_S(u) = Σ_{i ∈ S} u/(i-u)`, and
`K_S(t) = t V_S(t) - ∫_t^1 V_S` is a primitive of `f_S`.  The kernel changes sign at most once.
Note: Lemma E.  Part (c) is obtained here directly from `K_S(τ) ≤ τ V_S(τ)`. -/

open Finset MeasureTheory Set
open scoped Interval
namespace Sendov

/-- `V_S(u) = ∏_{i ∈ S} (1 - u/i)`. -/
noncomputable def kV (S : Finset ℕ) (u : ℝ) : ℝ := ∏ i ∈ S, (1 - u / (i : ℝ))

/-- The derivative `V_S'`, written as a sum. -/
noncomputable def kD (S : Finset ℕ) (u : ℝ) : ℝ := ∑ k ∈ S, kV (S.erase k) u * (-(1 / (k : ℝ)))

/-- The kernel `2 V_S + u V_S'`. -/
noncomputable def kF (S : Finset ℕ) (u : ℝ) : ℝ := 2 * kV S u + u * kD S u

/-- `σ_S(u) = Σ_{i ∈ S} u/(i-u)`. -/
noncomputable def kSig (S : Finset ℕ) (u : ℝ) : ℝ := ∑ i ∈ S, u / ((i : ℝ) - u)

/-- `K_S(t) = t V_S(t) - ∫_t^1 V_S`. -/
noncomputable def kK (S : Finset ℕ) (t : ℝ) : ℝ := t * kV S t - ∫ u in t..1, kV S u

variable {S : Finset ℕ}

theorem kV_hasDerivAt (S : Finset ℕ) (u : ℝ) : HasDerivAt (kV S) (kD S u) u := by
  have h := HasDerivAt.fun_finsetProd (u := S) (f := fun (i : ℕ) (u : ℝ) => 1 - u / (i : ℝ))
    (f' := fun i : ℕ => -(1 / (i : ℝ))) (x := u)
    (fun i _ => ((hasDerivAt_id u).div_const (i : ℝ)).const_sub 1)
  simp only [smul_eq_mul] at h
  exact h

theorem kV_continuous (S : Finset ℕ) : Continuous (kV S) :=
  continuous_iff_continuousAt.mpr fun u => (kV_hasDerivAt S u).continuousAt

theorem kD_continuous (S : Finset ℕ) : Continuous (kD S) :=
  continuous_finsetSum _ fun k _ => (kV_continuous (S.erase k)).mul continuous_const

theorem kF_continuous (S : Finset ℕ) : Continuous (kF S) :=
  (continuous_const.mul (kV_continuous S)).add (continuous_id.mul (kD_continuous S))

theorem deriv_kV (S : Finset ℕ) : deriv (kV S) = kD S :=
  funext fun u => (kV_hasDerivAt S u).deriv

/-- The kernel of `FirstCellDefs.lean` is `kF` for the set `{1,…,n} ∖ {j, m}`. -/
theorem fker_eq_kF (n j m : ℕ) (u : ℝ) :
    fker n j m u = kF (((Finset.Icc 1 n).erase m).erase j) u := by
  have h : Vker n j m = kV (((Finset.Icc 1 n).erase m).erase j) := rfl
  unfold fker kF
  rw [h, deriv_kV]

theorem Vker_eq_kV (n j m : ℕ) (u : ℝ) :
    Vker n j m u = kV (((Finset.Icc 1 n).erase m).erase j) u := rfl

/-! ## Elementary properties on `[0,1]` -/

theorem factor_mem (hS : ∀ i ∈ S, 1 ≤ i) {i : ℕ} (hi : i ∈ S) {u : ℝ} (h0 : 0 ≤ u)
    (h1 : u ≤ 1) : 0 ≤ 1 - u / (i : ℝ) ∧ 1 - u / (i : ℝ) ≤ 1 := by
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hS i hi
  have h2 : u / (i : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h3 : 0 ≤ u / (i : ℝ) := div_nonneg h0 (by linarith)
  exact ⟨by linarith, by linarith⟩

theorem kV_nonneg (hS : ∀ i ∈ S, 1 ≤ i) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : 0 ≤ kV S u :=
  prod_nonneg fun _ hi => (factor_mem hS hi h0 h1).1

theorem kV_le_one (hS : ∀ i ∈ S, 1 ≤ i) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : kV S u ≤ 1 :=
  prod_le_one₀ (fun _ hi => (factor_mem hS hi h0 h1).1) fun _ hi => (factor_mem hS hi h0 h1).2

theorem kV_anti (hS : ∀ i ∈ S, 1 ≤ i) {u v : ℝ} (h0 : 0 ≤ u) (huv : u ≤ v) (h1 : v ≤ 1) :
    kV S v ≤ kV S u := by
  refine Finset.prod_le_prod₀ (fun _ hi => (factor_mem hS hi (h0.trans huv) h1).1) fun i hi => ?_
  have hi1 : (0 : ℝ) < i := by exact_mod_cast hS i hi
  have := div_le_div_of_nonneg_right huv hi1.le
  linarith

/-- `V_S' = -V_S Σ 1/(i-u)` away from the zeros of `V_S`. -/
theorem kD_eq (hS : ∀ i ∈ S, 1 ≤ i) {u : ℝ} (hu : ∀ i ∈ S, (i : ℝ) ≠ u) :
    kD S u = -(kV S u * ∑ k ∈ S, 1 / ((k : ℝ) - u)) := by
  unfold kD
  rw [mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hk1 : (0 : ℝ) < k := by exact_mod_cast hS k hk
  have hku : (k : ℝ) - u ≠ 0 := sub_ne_zero.mpr (hu k hk)
  have h := prod_erase_mul S (fun i : ℕ => 1 - u / (i : ℝ)) hk
  have h' : kV (S.erase k) u * (1 - u / (k : ℝ)) = kV S u := h
  rw [← h']
  field_simp

/-- `f_S = V_S (2 - σ_S)` away from the zeros of `V_S`. -/
theorem kF_eq (hS : ∀ i ∈ S, 1 ≤ i) {u : ℝ} (hu : ∀ i ∈ S, (i : ℝ) ≠ u) :
    kF S u = kV S u * (2 - kSig S u) := by
  have e : kSig S u = u * ∑ k ∈ S, 1 / ((k : ℝ) - u) := by
    unfold kSig
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [mul_one_div]
  unfold kF
  rw [kD_eq hS hu, e]
  ring

theorem kSig_zero (S : Finset ℕ) : kSig S 0 = 0 := by simp [kSig]

theorem kSig_mono (hS : ∀ i ∈ S, 1 ≤ i) {u v : ℝ} (_h0 : 0 ≤ u) (huv : u ≤ v)
    (hv : ∀ i ∈ S, v < (i : ℝ)) : kSig S u ≤ kSig S v := by
  refine sum_le_sum fun i hi => ?_
  have h1 := hv i hi
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hS i hi
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem kSig_nonneg {u : ℝ} (h0 : 0 ≤ u) (hu : ∀ i ∈ S, u < (i : ℝ)) : 0 ≤ kSig S u :=
  sum_nonneg fun i hi => div_nonneg h0 (by linarith [hu i hi])

theorem kSig_continuousOn (hS : ∀ i ∈ S, 1 ≤ i) {b : ℝ} (hb : b < 1) :
    ContinuousOn (kSig S) (Icc 0 b) := by
  unfold kSig
  refine continuousOn_finsetSum _ fun i hi => ?_
  refine continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun x hx => ?_
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hS i hi
  have : x < (i : ℝ) := by linarith [hx.2]
  exact sub_ne_zero.mpr this.ne'

/-! ## The sign of the kernel -/

theorem kF_nonneg (hS : ∀ i ∈ S, 1 ≤ i) {u a : ℝ} (h0 : 0 ≤ u) (hua : u ≤ a) (ha1 : a ≤ 1)
    (ha : ∀ i ∈ S, a < (i : ℝ)) (hσ : kSig S a ≤ 2) : 0 ≤ kF S u := by
  rw [kF_eq hS fun i hi => (lt_of_le_of_lt hua (ha i hi)).ne']
  exact mul_nonneg (kV_nonneg hS h0 (hua.trans ha1))
    (by linarith [kSig_mono hS h0 hua ha])

theorem lt_of_mem (hS : ∀ i ∈ S, 1 ≤ i) {u : ℝ} (hu : u < 1) : ∀ i ∈ S, u < (i : ℝ) := by
  intro i hi
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hS i hi
  linarith

theorem kF_nonpos (hS : ∀ i ∈ S, 1 ≤ i) {b u : ℝ} (h0 : 0 ≤ b) (hb1 : b < 1) (hbu : b ≤ u)
    (hu1 : u ≤ 1) (hσ : 2 ≤ kSig S b) : kF S u ≤ 0 := by
  have hlt : ∀ v ∈ Ico b 1, kF S v ≤ 0 := by
    intro v hv
    have hv' := lt_of_mem hS hv.2
    rw [kF_eq hS fun i hi => (hv' i hi).ne']
    exact mul_nonpos_of_nonneg_of_nonpos (kV_nonneg hS (h0.trans hv.1) hv.2.le)
      (by linarith [kSig_mono hS h0 hv.1 hv'])
  have hcl : IsClosed {v : ℝ | kF S v ≤ 0} := isClosed_le (kF_continuous S) continuous_const
  have hsub : closure (Ico b 1) ⊆ {v : ℝ | kF S v ≤ 0} := closure_minimal hlt hcl
  rw [closure_Ico hb1.ne] at hsub
  exact hsub ⟨hbu, hu1⟩

/-! ## The primitive -/

theorem kK_hasDerivAt (S : Finset ℕ) (t : ℝ) : HasDerivAt (kK S) (kF S t) t := by
  have h1 : HasDerivAt (fun t => t * kV S t) (1 * kV S t + t * kD S t) t :=
    (hasDerivAt_id' t).mul (kV_hasDerivAt S t)
  have h2 : HasDerivAt (fun t => ∫ u in t..1, kV S u) (-kV S t) t :=
    intervalIntegral.integral_hasDerivAt_left ((kV_continuous S).intervalIntegrable _ _)
      (kV_continuous S).stronglyMeasurable.stronglyMeasurableAtFilter
      (kV_continuous S).continuousAt
  exact (h1.sub h2).congr_deriv (by unfold kF; ring)

theorem integral_kF (S : Finset ℕ) (a b : ℝ) : ∫ u in a..b, kF S u = kK S b - kK S a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => kK_hasDerivAt S x)
    ((kF_continuous S).intervalIntegrable _ _)

theorem kK_one (S : Finset ℕ) : kK S 1 = kV S 1 := by simp [kK]

theorem kK_zero (S : Finset ℕ) : kK S 0 = -∫ u in (0 : ℝ)..1, kV S u := by simp [kK]

theorem kK_le (hS : ∀ i ∈ S, 1 ≤ i) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : kK S t ≤ t * kV S t := by
  have h : 0 ≤ ∫ u in t..1, kV S u :=
    intervalIntegral.integral_nonneg h1 fun u hu => kV_nonneg hS (h0.trans hu.1) hu.2
  unfold kK
  linarith

/-! ## The integral of the modulus of the kernel -/

/-- If the kernel is nonnegative on `[x,a]`, nonpositive on `[b,1]` and at most `C` in modulus on
`[a,b]`, then `∫_x^1 |f_S| ≤ K(a) - K(x) + K(b) - K(1) + C (b-a)`. -/
theorem bracket_bound (S : Finset ℕ) {x a b C : ℝ} (hxa : x ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hP : ∀ u ∈ Icc x a, 0 ≤ kF S u) (hN : ∀ u ∈ Icc b 1, kF S u ≤ 0)
    (hM : ∀ u ∈ Icc a b, |kF S u| ≤ C) :
    ∫ u in x..1, |kF S u| ≤ (kK S a - kK S x) + (kK S b - kK S 1) + C * (b - a) := by
  have hc : Continuous fun u => |kF S u| := (kF_continuous S).abs
  have i1 : ∫ u in x..a, |kF S u| = kK S a - kK S x := by
    rw [← integral_kF]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hxa] at hu
    exact abs_of_nonneg (hP u hu)
  have i3 : ∫ u in b..1, |kF S u| = kK S b - kK S 1 := by
    have h : ∫ u in b..1, |kF S u| = ∫ u in b..1, -kF S u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hb1] at hu
      exact abs_of_nonpos (hN u hu)
    rw [h, intervalIntegral.integral_neg, integral_kF]
    ring
  have i2 : ∫ u in a..b, |kF S u| ≤ C * (b - a) := by
    have h := intervalIntegral.integral_mono_on hab (hc.intervalIntegrable a b)
      (intervalIntegrable_const (μ := volume)) (g := fun _ => C) fun u hu => hM u hu
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable x a)
      (hc.intervalIntegrable a 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a b)
      (hc.intervalIntegrable b 1), i1, i3]
  linarith

/-- The bracket `σ(a) ≤ 2 ≤ σ(b) ≤ 4` for the change of sign. -/
theorem bracket_sigma (hS : ∀ i ∈ S, 1 ≤ i) {x a b : ℝ} (hx0 : 0 ≤ x) (hxa : x ≤ a) (hab : a ≤ b)
    (hb1 : b < 1) (h1 : kSig S a ≤ 2) (h2 : 2 ≤ kSig S b) (h3 : kSig S b ≤ 4) :
    ∫ u in x..1, |kF S u| ≤ (kK S a - kK S x) + (kK S b - kK S 1) + 2 * kV S a * (b - a) := by
  have ha0 : 0 ≤ a := hx0.trans hxa
  have hlt := lt_of_mem hS hb1
  refine bracket_bound S hxa hab hb1.le
    (fun u hu => kF_nonneg hS (hx0.trans hu.1) hu.2 (hab.trans hb1.le)
      (fun i hi => lt_of_le_of_lt hab (hlt i hi)) h1)
    (fun u hu => kF_nonpos hS (ha0.trans hab) hb1 hu.1 hu.2 h2) fun u hu => ?_
  have hu0 : 0 ≤ u := ha0.trans hu.1
  have hu1 : u ≤ 1 := hu.2.trans hb1.le
  have hult : ∀ i ∈ S, u < (i : ℝ) := fun i hi => lt_of_le_of_lt hu.2 (hlt i hi)
  rw [kF_eq hS fun i hi => (hult i hi).ne', abs_mul, abs_of_nonneg (kV_nonneg hS hu0 hu1)]
  have hs0 := kSig_nonneg hu0 hult
  have hs1 := kSig_mono hS hu0 hu.2 hlt
  have hv := kV_anti hS ha0 hu.1 hu1
  have hv0 := kV_nonneg hS hu0 hu1
  have habs : |2 - kSig S u| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith
  calc kV S u * |2 - kSig S u| ≤ kV S u * 2 := mul_le_mul_of_nonneg_left habs hv0
    _ ≤ 2 * kV S a := by linarith

/-- No change of sign: all indices are at least `2` and `σ(1) ≤ 2`. -/
theorem positive_sigma (hS : ∀ i ∈ S, 2 ≤ i) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (h : kSig S 1 ≤ 2) : ∫ u in x..1, |kF S u| = kK S 1 - kK S x := by
  have hS1 : ∀ i ∈ S, 1 ≤ i := fun i hi => le_trans (by norm_num) (hS i hi)
  have hlt : ∀ i ∈ S, (1 : ℝ) < (i : ℝ) := by
    intro i hi
    have : (2 : ℝ) ≤ i := by exact_mod_cast hS i hi
    linarith
  rw [← integral_kF]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le hx1] at hu
  exact abs_of_nonneg (kF_nonneg hS1 (hx0.trans hu.1) hu.2 le_rfl hlt h)

/-- Lemma E(a): `∫_0^1 |f_S| ≤ 2 K(τ) - K(0) - K(1)` for some `τ ∈ [0,1]`. -/
theorem exists_peak (hS : ∀ i ∈ S, 1 ≤ i) :
    ∃ τ ∈ Icc (0 : ℝ) 1, ∫ u in (0 : ℝ)..1, |kF S u| ≤ 2 * kK S τ - kK S 0 - kK S 1 := by
  by_cases h : ∃ b ∈ Ico (0 : ℝ) 1, 2 < kSig S b
  · obtain ⟨b, hb, hb2⟩ := h
    have hmem : (2 : ℝ) ∈ Icc (kSig S 0) (kSig S b) := ⟨by rw [kSig_zero]; norm_num, hb2.le⟩
    obtain ⟨τ, hτ, hτ2⟩ := intermediate_value_Icc hb.1 (kSig_continuousOn hS hb.2) hmem
    have hτ1 : τ < 1 := lt_of_le_of_lt hτ.2 hb.2
    refine ⟨τ, ⟨hτ.1, hτ1.le⟩, ?_⟩
    have hbr := bracket_bound S (x := 0) (a := τ) (b := τ) (C := |kF S τ|) hτ.1 le_rfl hτ1.le
      (fun u hu => kF_nonneg hS hu.1 hu.2 hτ1.le (lt_of_mem hS hτ1) hτ2.le)
      (fun u hu => kF_nonpos hS hτ.1 hτ1 hu.1 hu.2 hτ2.ge)
      (fun u hu => by rw [le_antisymm hu.2 hu.1])
    rw [sub_self, mul_zero, add_zero] at hbr
    linarith
  · push Not at h
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    have hlt : ∀ v ∈ Ico (0 : ℝ) 1, 0 ≤ kF S v := fun v hv =>
      kF_nonneg hS hv.1 le_rfl hv.2.le (lt_of_mem hS hv.2) (h v hv)
    have hcl : IsClosed {v : ℝ | 0 ≤ kF S v} := isClosed_le continuous_const (kF_continuous S)
    have hsub : closure (Ico (0 : ℝ) 1) ⊆ {v : ℝ | 0 ≤ kF S v} := closure_minimal hlt hcl
    rw [closure_Ico (zero_ne_one' ℝ)] at hsub
    have hint : ∫ u in (0 : ℝ)..1, |kF S u| = kK S 1 - kK S 0 := by
      rw [← integral_kF]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      exact abs_of_nonneg (hsub hu)
    linarith

/-! ## Lemma E(c) -/

theorem kV_le_exp (hS : ∀ i ∈ S, 1 ≤ i) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    kV S u ≤ Real.exp (-(u * ∑ i ∈ S, 1 / (i : ℝ))) := by
  have e : Real.exp (-(u * ∑ i ∈ S, 1 / (i : ℝ))) = ∏ i ∈ S, Real.exp (-(u / (i : ℝ))) := by
    rw [← Real.exp_sum, mul_sum, ← sum_neg_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by rw [mul_one_div]
  rw [e]
  refine Finset.prod_le_prod₀ (fun _ hi => (factor_mem hS hi h0 h1).1) fun i _ => ?_
  have := Real.add_one_le_exp (-(u / (i : ℝ)))
  linarith

theorem mul_exp_neg_le {s t : ℝ} (hs : 0 < s) :
    t * Real.exp (-(t * s)) ≤ 1 / (Real.exp 1 * s) := by
  have h := Real.add_one_le_exp (t * s - 1)
  rw [Real.exp_sub] at h
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hx : 0 < Real.exp (t * s) := Real.exp_pos _
  rw [Real.exp_neg, le_div_iff₀ (mul_pos he hs)]
  have h2 : t * s * Real.exp 1 ≤ Real.exp (t * s) := by
    have := (le_div_iff₀ he).mp (by linarith : t * s ≤ Real.exp (t * s) / Real.exp 1)
    linarith
  have h3 : t * (Real.exp (t * s))⁻¹ * (Real.exp 1 * s) =
      (t * s * Real.exp 1) * (Real.exp (t * s))⁻¹ := by ring
  rw [h3]
  calc t * s * Real.exp 1 * (Real.exp (t * s))⁻¹
      ≤ Real.exp (t * s) * (Real.exp (t * s))⁻¹ :=
        mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hx.le)
    _ = 1 := mul_inv_cancel₀ hx.ne'

theorem integral_kV_le (hS : ∀ i ∈ S, 1 ≤ i) (hs : 0 < ∑ i ∈ S, 1 / (i : ℝ)) :
    ∫ u in (0 : ℝ)..1, kV S u ≤ 1 / ∑ i ∈ S, 1 / (i : ℝ) := by
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = ∑ i ∈ S, 1 / (i : ℝ) := ⟨_, rfl⟩
  rw [← hsdef] at hs ⊢
  have hcont : Continuous fun u : ℝ => Real.exp (-(u * s)) := by fun_prop
  have h1 : ∫ u in (0 : ℝ)..1, kV S u ≤ ∫ u in (0 : ℝ)..1, Real.exp (-(u * s)) :=
    intervalIntegral.integral_mono_on zero_le_one ((kV_continuous S).intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _) fun u hu => by
        rw [hsdef]
        exact kV_le_exp hS hu.1 hu.2
  have h2 : ∫ u in (0 : ℝ)..1, Real.exp (-(u * s)) = (1 - Real.exp (-s)) / s := by
    have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => -Real.exp (-(u * s)) / s) (Real.exp (-(u * s))) u := by
      intro u _
      have a1 : HasDerivAt (fun u : ℝ => -(u * s)) (-(1 * s)) u :=
        ((hasDerivAt_id u).mul_const s).neg
      have a2 := (a1.exp.neg).div_const s
      refine a2.congr_deriv ?_
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    simp only [one_mul, zero_mul, neg_zero, Real.exp_zero]
    field_simp
    ring
  rw [h2] at h1
  refine h1.trans ?_
  rw [div_le_div_iff_of_pos_right hs]
  linarith [Real.exp_pos (-s)]

/-- Lemma E(c): `∫_0^1 |2V + uV'| ≤ (1 + 2/e)/s - V(1)`, `s = Σ_{i ∈ S} 1/i`. -/
theorem kernel_integral_le (hS : ∀ i ∈ S, 1 ≤ i) (hs : 0 < ∑ i ∈ S, 1 / (i : ℝ)) :
    ∫ u in (0 : ℝ)..1, |kF S u| ≤ (1 + 2 / Real.exp 1) / (∑ i ∈ S, 1 / (i : ℝ)) - kV S 1 := by
  obtain ⟨τ, hτ, hpeak⟩ := exists_peak hS
  have h1 := kK_le hS hτ.1 hτ.2
  have h2 : τ * kV S τ ≤ 1 / (Real.exp 1 * ∑ i ∈ S, 1 / (i : ℝ)) :=
    (mul_le_mul_of_nonneg_left (kV_le_exp hS hτ.1 hτ.2) hτ.1).trans (mul_exp_neg_le hs)
  have h3 := integral_kV_le hS hs
  rw [kK_zero, kK_one] at hpeak
  have e : (1 + 2 / Real.exp 1) / (∑ i ∈ S, 1 / (i : ℝ)) =
      2 * (1 / (Real.exp 1 * ∑ i ∈ S, 1 / (i : ℝ))) + 1 / ∑ i ∈ S, 1 / (i : ℝ) := by
    have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp
    ring
  rw [e]
  linarith

/-- `1 + 2/e < 1.7357589`. -/
theorem one_add_two_div_e : 1 + 2 / Real.exp 1 < 1.7357589 := by
  have h := Real.exp_one_gt_d9
  have h2 : 2 / Real.exp 1 < 2 / 2.7182818283 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) h
  have h3 : (2 : ℝ) / 2.7182818283 < 0.7357589 := by norm_num
  linarith

end Sendov
