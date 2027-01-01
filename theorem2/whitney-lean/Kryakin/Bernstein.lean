import WhitneyLean
import Kryakin.Basic

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

open scoped Topology

/-! Polynomial integration for the finite cases of Lemma 9.
The coefficients in V5 multiply the unnormalized Bernstein basis. -/

def betaIntegral (i j : ℕ) := ∫ z in (0:ℝ)..1, z^i*(1-z)^j

theorem beta_step (i j : ℕ) :
    ((i:ℝ)+1)*betaIntegral i (j+1) = ((j:ℝ)+1)*betaIntegral (i+1) j := by
  let g (z : ℝ) := z^(i+1)*(1-z)^(j+1)
  have hd (z : ℝ) : HasDerivAt g
      (((i:ℝ)+1)*(z^i*(1-z)^(j+1)) - ((j:ℝ)+1)*(z^(i+1)*(1-z)^j)) z := by
    have hz := hasDerivAt_id' z
    convert (hz.fun_pow (i+1)).fun_mul ((hz.const_sub 1).fun_pow (j+1)) using 1
    simp only [Nat.cast_succ, Nat.add_sub_cancel]
    ring
  have ha : Continuous (fun z : ℝ => z^i*(1-z)^(j+1)) := by fun_prop
  have hb : Continuous (fun z : ℝ => z^(i+1)*(1-z)^j) := by fun_prop
  have h₁ := (ha.intervalIntegrable (μ := volume) 0 1).const_mul ((i:ℝ)+1)
  have h₂ := (hb.intervalIntegrable (μ := volume) 0 1).const_mul ((j:ℝ)+1)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z) (h₁.sub h₂)
  rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at he
  apply sub_eq_zero.mp
  simpa [g,betaIntegral] using he

theorem beta_choose (i j : ℕ) :
    ((i+j).choose i : ℝ) * betaIntegral i j = 1/((i:ℝ)+j+1) := by
  induction j generalizing i with
  | zero =>
    simp [betaIntegral, integral_pow]
  | succ j ih =>
    have he := ih (i+1)
    rw [show i+1+j = i+j.succ by omega, Nat.cast_add, Nat.cast_one, add_right_comm (i:ℝ) 1] at he
    have hc := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq (i+j.succ) i)
    rw [show i+j.succ-i = j+1 by omega, Nat.cast_mul, Nat.cast_mul, Nat.cast_succ i,
      Nat.cast_succ j] at hc
    have hh : ((i+j.succ).choose i : ℝ) * betaIntegral i (j+1) =
        ((i+j.succ).choose (i+1) : ℝ) * betaIntegral (i+1) j := by
      apply mul_left_cancel₀ (show (i:ℝ)+1 ≠ 0 by positivity)
      linear_combination ((i+j.succ).choose i : ℝ) * beta_step i j -
        betaIntegral (i+1) j * hc
    rw [hh,he,Nat.cast_succ]
    ring

theorem basis_integral {i d : ℕ} (hi : i ≤ d) :
    (∫ z in (0:ℝ)..1, z^i*(1-z)^(d-i)) = 1/((d:ℝ)+1) / (d.choose i:ℝ) := by
  have hd : (d.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  have he := beta_choose i (d-i)
  rw [Nat.add_sub_of_le hi, ← Nat.cast_add, Nat.add_sub_of_le hi] at he
  rw [eq_div_iff hd, mul_comm]
  exact he

def bernValue (d : ℕ) (p : ℕ → ℝ) (z : ℝ) :=
  ∑ i ∈ Finset.range (d+1), p i * (z^i * (1-z)^(d-i))

def bernSum (d : ℕ) (p : ℕ → ℝ) :=
  (1/((d:ℝ)+1)) * ∑ i ∈ Finset.range (d+1), p i / (d.choose i:ℝ)

theorem bern_cont (d : ℕ) (p : ℕ → ℝ) : Continuous (bernValue d p) := by
  unfold bernValue
  fun_prop

theorem bern_signed (d : ℕ) (p : ℕ → ℝ) :
    (∫ z in (0:ℝ)..1, bernValue d p z) = bernSum d p := by
  have hi (i : ℕ) (_ : i ∈ Finset.range (d+1)) :
      IntervalIntegrable (fun z : ℝ => p i * (z^i*(1-z)^(d-i))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  unfold bernValue bernSum
  rw [intervalIntegral.integral_finsetSum hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i h => ?_
  rw [intervalIntegral.integral_const_mul, basis_integral (Nat.lt_succ_iff.mp (Finset.mem_range.mp h))]
  ring

theorem bern_positive (d : ℕ) (p : ℕ → ℝ) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    max (bernValue d p z) 0 ≤ bernValue d (fun i => max (p i) 0) z := by
  have h (i : ℕ) : 0 ≤ z^i * (1-z)^(d-i) :=
    mul_nonneg (pow_nonneg hz.1 _) (pow_nonneg (sub_nonneg.mpr hz.2) _)
  exact max_le
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (h i))
    (Finset.sum_nonneg fun i _ => mul_nonneg (le_max_right _ _) (h i))

theorem bern_positive_integral (d : ℕ) (p : ℕ → ℝ) :
    (∫ z in (0:ℝ)..1, max (bernValue d p z) 0) ≤ bernSum d (fun i => max (p i) 0) := by
  rw [← bern_signed]
  exact intervalIntegral.integral_mono_on zero_le_one
    (((bern_cont d p).max continuous_const).intervalIntegrable _ _)
    ((bern_cont d _).intervalIntegrable _ _) (fun _ hz => bern_positive d p hz)

theorem cell_substitution (g : ℝ → ℝ) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    (∫ r in a..a+h, g r) = h * ∫ z in (0:ℝ)..1, g (a+h*z) := by
  rw [intervalIntegral.integral_comp_add_mul g hh.ne' a, smul_eq_mul, mul_zero,
    add_zero, mul_one, mul_inv_cancel_left₀ hh.ne']

theorem signed_cell {g : ℝ → ℝ} {a h : ℝ} (hh : 0 < h)
    {d : ℕ} {p : ℕ → ℝ}
    (he : ∀ z ∈ Icc (0:ℝ) 1, g (a+h*z) = bernValue d p z) :
    (∫ r in a..a+h, g r) = h * bernSum d p := by
  rw [cell_substitution g a hh, ← bern_signed]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun z hz => he z hz

/-- An upper bound on the positive part over a cell of length h.
With h=1/B and c=1 this is (bern) in Lemma 9. -/
theorem positive_cell {g : ℝ → ℝ} {a h c : ℝ} (hh : 0 < h) (hc : 0 ≤ c)
    {d : ℕ} {p : ℕ → ℝ} (hg : ContinuousOn g (Icc a (a+h)))
    (he : ∀ z ∈ Icc (0:ℝ) 1, max (g (a+h*z)) 0 ≤ c * max (bernValue d p z) 0) :
    (∫ r in a..a+h, max (g r) 0) ≤ h * (c * bernSum d (fun i => max (p i) 0)) := by
  rw [cell_substitution _ a hh]
  refine mul_le_mul_of_nonneg_left ?_ hh.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bern_positive_integral d p) hc)
  rw [← intervalIntegral.integral_const_mul]
  have hmap : MapsTo (fun z => a+h*z) (Icc (0:ℝ) 1) (Icc a (a+h)) :=
    fun z hz => ⟨le_add_of_nonneg_right (mul_nonneg hh.le hz.1),
      add_le_add le_rfl (mul_le_of_le_one_right hh.le hz.2)⟩
  have hint : ContinuousOn (fun z => max (g (a+h*z)) 0) (Icc (0:ℝ) 1) :=
    (hg.comp (by fun_prop) hmap).sup continuousOn_const
  exact intervalIntegral.integral_mono_on zero_le_one (hint.intervalIntegrable_of_Icc zero_le_one)
    ((((bern_cont d p).max continuous_const).intervalIntegrable _ _).const_mul _) he

theorem bern_cell {g : ℝ → ℝ} {a h : ℝ} (hh : 0 < h)
    {d : ℕ} {p : ℕ → ℝ} (hg : Continuous g)
    (he : ∀ z ∈ Icc (0:ℝ) 1, g (a+h*z) = bernValue d p z) :
    (∫ r in a..a+h, max (g r) 0) ≤ h * bernSum d (fun i => max (p i) 0) := by
  simpa only [one_mul] using positive_cell (g := g) (a := a) (d := d) (p := p) hh zero_le_one
    hg.continuousOn (fun z hz => by rw [he z hz,one_mul])

/-- On the right half of the interval the polynomial numerator is
2r²g(r). The denominator stays positive even on the first cell. -/
theorem bern_div_cell {g : ℝ → ℝ} {a h : ℝ} (ha : 0 < a) (hh : 0 < h)
    {d : ℕ} {p : ℕ → ℝ} (hg : Continuous g)
    (he : ∀ z ∈ Icc (0:ℝ) 1, 2*(a+h*z)^2*g (a+h*z) = bernValue d p z) :
    (∫ r in a..a+h, max (g r) 0) ≤
      h * (1/(2*a^2) * bernSum d (fun i => max (p i) 0)) := by
  refine positive_cell hh (by positivity) hg.continuousOn ?_
  intro z hz
  have haz : a ≤ a+h*z := le_add_of_nonneg_right (mul_nonneg hh.le hz.1)
  have hc : 2*a^2 ≤ 2*(a+h*z)^2 := by nlinarith
  rw [← he z hz, one_div, ← div_eq_inv_mul]
  apply (le_div_iff₀ (by positivity : 0 < 2*a^2)).mpr
  rcases le_total (g (a+h*z)) 0 with h|h
  · rw [max_eq_right h, zero_mul]
    exact le_max_right _ _
  · rw [max_eq_left h, mul_comm]
    exact (mul_le_mul_of_nonneg_right hc h).trans (le_max_left _ _)

def bernMesh (B k : ℕ) := (k:ℝ)/B

theorem bernMesh_next (B k : ℕ) : bernMesh B (k+1) = bernMesh B k + 1/B := by
  simp [bernMesh, add_div]

theorem mesh_upper {g : ℝ → ℝ} (hg : Continuous g) {m n B : ℕ} (hmn : m ≤ n)
    {u : ℕ → ℝ}
    (hu : ∀ k ∈ Finset.Ico m n,
      (∫ r in bernMesh B k..bernMesh B k + 1/B, max (g r) 0) ≤ u k) :
    (∫ r in bernMesh B m..bernMesh B n, max (g r) 0) ≤ ∑ k ∈ Finset.Ico m n, u k := by
  have hc : Continuous (fun r => max (g r) 0) := hg.max continuous_const
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico (a := bernMesh B) hmn
    (fun _ _ => hc.intervalIntegrable _ _)]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [bernMesh_next]
  exact hu k hk

theorem bern_mesh {g : ℝ → ℝ} (hg : Continuous g) {m n B d : ℕ} (hmn : m ≤ n) (hB : 0 < B)
    {p : ℕ → ℕ → ℝ} (he : ∀ k ∈ Finset.Ico m n, ∀ z ∈ Icc (0:ℝ) 1,
      g (bernMesh B k + (1/B)*z) = bernValue d (p k) z) :
    (∫ r in bernMesh B m..bernMesh B n, max (g r) 0) ≤
      ∑ k ∈ Finset.Ico m n, 1/(B:ℝ) * bernSum d (fun i => max (p k i) 0) :=
  mesh_upper hg hmn (fun k hk => bern_cell (by positivity) hg (he k hk))

theorem bern_div_mesh {g : ℝ → ℝ} (hg : Continuous g) {m n B d : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (hB : 0 < B)
    {p : ℕ → ℕ → ℝ} (he : ∀ k ∈ Finset.Ico m n, ∀ z ∈ Icc (0:ℝ) 1,
      2*(bernMesh B k + (1/B)*z)^2*g (bernMesh B k + (1/B)*z) = bernValue d (p k) z) :
    (∫ r in bernMesh B m..bernMesh B n, max (g r) 0) ≤
      ∑ k ∈ Finset.Ico m n, 1/(B:ℝ) *
        (1/(2*(bernMesh B k)^2) * bernSum d (fun i => max (p k i) 0)) := by
  refine mesh_upper hg hmn fun k hk => bern_div_cell ?_ (by positivity) hg (he k hk)
  have hk0 := hm.trans_le (Finset.mem_Ico.mp hk).1
  unfold bernMesh
  positivity

/-! Change of basis on an arbitrary cell. -/

def powers (d : ℕ) (u : ℕ → ℝ) (r : ℝ) :=
  ∑ i ∈ Finset.range (d+1), u i * r^i

def shiftedPowers (d : ℕ) (u : ℕ → ℝ) (a h : ℝ) (k : ℕ) :=
  ∑ i ∈ Finset.range (d+1), u i * (i.choose k : ℝ) * a^(i-k) * h^k

def raisedPower (d i k : ℕ) : ℝ :=
  if i ≤ k then ((d-i).choose (k-i) : ℝ) else 0

def powerToBern (d : ℕ) (u : ℕ → ℝ) (k : ℕ) :=
  ∑ i ∈ Finset.range (d+1), u i * raisedPower d i k

theorem powers_shift (d : ℕ) (u : ℕ → ℝ) (a h z : ℝ) :
    powers d (shiftedPowers d u a h) z = powers d u (a+h*z) := by
  unfold powers shiftedPowers
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, add_comm a (h*z)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [add_pow, Finset.mul_sum]
  have he : ∑ k ∈ Finset.range (i+1), u i * ((h*z)^k * a^(i-k) * (i.choose k : ℝ)) =
      ∑ k ∈ Finset.range (d+1), u i * ((h*z)^k * a^(i-k) * (i.choose k : ℝ)) := by
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun k _ hk => ?_
    have hki : i < k := by simp at hk; omega
    simp [Nat.choose_eq_zero_of_lt hki]
  rw [he]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow]
  ring

theorem raised_power {d i : ℕ} (hi : i ≤ d) (z : ℝ) :
    bernValue d (raisedPower d i) z = z^i := by
  let g (k : ℕ) := raisedPower d i k * (z^k * (1-z)^(d-k))
  have hs : ∑ k ∈ Finset.range i, g k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    simp [g, raisedPower, Nat.not_le.mpr (Finset.mem_range.mp hk)]
  have he := Finset.sum_range_add g i (d-i+1)
  rw [show i+(d-i+1)=d+1 by omega, hs, zero_add] at he
  change ∑ k ∈ Finset.range (d+1), g k = _
  rw [he]
  have h1 : (z + (1-z))^(d-i) = 1 := by rw [add_sub_cancel, one_pow]
  conv_rhs => rw [← mul_one (z^i), ← h1, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold g raisedPower
  rw [ite_eq_left (by omega : i ≤ i+k), Nat.add_sub_cancel_left,
    show d-(i+k)=d-i-k by omega, pow_add]
  ring

theorem power_to_bern (d : ℕ) (u : ℕ → ℝ) (z : ℝ) :
    bernValue d (powerToBern d u) z = powers d u z := by
  unfold bernValue powerToBern powers
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← raised_power (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) z, bernValue,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

def cellCoefficients (d : ℕ) (u : ℕ → ℝ) (a h : ℝ) :=
  powerToBern d (shiftedPowers d u a h)

theorem cell_from_powers (d : ℕ) (u : ℕ → ℝ) (a h z : ℝ) :
    powers d u (a+h*z) = bernValue d (cellCoefficients d u a h) z := by
  rw [cellCoefficients, power_to_bern, powers_shift]

/-- In the first half, averaging a monomial of degree i multiplies
it by 2^(i+1)/(i+2). -/
def leftPowers (u : ℕ → ℝ) (i : ℕ) :=
  u i * (1-(2:ℝ)^(i+1)/((i:ℝ)+2))

theorem average_monomial (r c : ℝ) (i : ℕ) :
    (∫ z in (0:ℝ)..1, 2*z*(c*(2*r*z)^i)) =
      c * ((2:ℝ)^(i+1)/((i:ℝ)+2))*r^i := by
  have he : (fun z : ℝ => 2*z*(c*(2*r*z)^i)) =
      fun z => (c*2^(i+1)*r^i)*z^(i+1) := by
    funext z
    rw [mul_pow, mul_pow, pow_succ, pow_succ]
    ring
  rw [he, intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (by omega),
    sub_zero, Nat.cast_add, Nat.cast_one, show (i:ℝ)+1+1=i+2 by ring]
  ring

theorem left_transform (d : ℕ) (u : ℕ → ℝ) (r : ℝ) :
    powers d u r - (∫ z in (0:ℝ)..1, 2*z*powers d u (2*r*z)) =
      powers d (leftPowers u) r := by
  have hi (i : ℕ) (_ : i ∈ Finset.range (d+1)) :
      IntervalIntegrable (fun z : ℝ => 2*z*(u i*(2*r*z)^i)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  unfold powers
  simp only [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum hi, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [average_monomial,leftPowers]
  ring

theorem signed_powers (d : ℕ) (u : ℕ → ℝ) :
    (∫ r in (0:ℝ)..1, powers d u r) = ∑ i ∈ Finset.range (d+1), u i/((i:ℝ)+1) := by
  have hi (i : ℕ) (_ : i ∈ Finset.range (d+1)) :
      IntervalIntegrable (fun r : ℝ => u i*r^i) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  unfold powers
  rw [intervalIntegral.integral_finsetSum hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (by omega),
      sub_zero, mul_one_div]

end Whitney.Kryakin
