import WhitneyLean
import Kryakin.BernsteinOps

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

open scoped Topology

/-! Coefficients of the averaging operator on the left half.
The identity 2B(z) + z B'(z) = 2P(z) is triangular in the
unnormalized Bernstein basis. -/

def averageCoeffs (d : ℕ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => p 0
  | i+1 => (2*p (i+1) + ((d:ℝ)-i)*averageCoeffs d p i) / ((i:ℝ)+3)

theorem average_coeff_step (d : ℕ) (p : ℕ → ℝ) (i : ℕ) :
    let b := averageCoeffs (d+1) p
    2*b i + bernLinear d (bernDiff d b) 0 1 i = 2*p i := by
  dsimp only
  cases i with
  | zero => simp [bernLinear, averageCoeffs]
  | succ k =>
    simp only [bernLinear, zero_mul, ite_self, zero_add, Nat.succ_pos, ite_true,
      one_mul, Nat.add_sub_cancel, bernDiff]
    rw [averageCoeffs]
    push_cast
    field_simp
    ring

theorem bern_average_eq (d : ℕ) (p : ℕ → ℝ) (z : ℝ) :
    let b := averageCoeffs (d+1) p
    2*bernValue (d+1) b z + z*bernValue d (bernDiff d b) z = 2*bernValue (d+1) p z := by
  intro b
  have he := bern_linear d (bernDiff d b) 0 1 z
  rw [zero_mul, one_mul, zero_add] at he
  rw [← he]
  unfold bernValue
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← add_mul, ← mul_assoc, average_coeff_step]
  ring

theorem bern_average (d : ℕ) (p : ℕ → ℝ) (z : ℝ) :
    (∫ u in (0:ℝ)..1, 2*u*bernValue (d+1) p (z*u)) =
      bernValue (d+1) (averageCoeffs (d+1) p) z := by
  let b := averageCoeffs (d+1) p
  let g (u : ℝ) := u^2*bernValue (d+1) b (z*u)
  have hc : Continuous (fun u : ℝ => 2*u*bernValue (d+1) p (z*u)) :=
    (continuous_const.mul continuous_id).mul ((bern_cont _ _).comp
      (continuous_const.mul continuous_id))
  have hd (u : ℝ) : HasDerivAt g (2*u*bernValue (d+1) p (z*u)) u := by
    have hu := hasDerivAt_id' u
    have hb := (bern_deriv d b (z*u)).comp u (hu.const_mul z)
    convert (hu.fun_pow 2).fun_mul hb using 1
    · rfl
    simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    have he := bern_average_eq d p (z*u)
    change 2*bernValue (d+1) b (z*u) + z*u*bernValue d (bernDiff d b) (z*u) = _ at he
    linear_combination -u * he
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      (hc.intervalIntegrable _ _)]
  simp [g,b]

theorem bern_sub (d : ℕ) (p q : ℕ → ℝ) (z : ℝ) :
    bernValue d (fun i => p i - q i) z = bernValue d p z - bernValue d q z := by
  simp only [bernValue, sub_mul, Finset.sum_sub_distrib]

theorem bern_mul (d : ℕ) (p : ℕ → ℝ) (c z : ℝ) :
    bernValue d (fun i => c * p i) z = c * bernValue d p z := by
  simp only [bernValue, Finset.mul_sum, mul_assoc]

theorem bern_constant (d : ℕ) (c z : ℝ) :
    bernValue d (fun i => c * (d.choose i : ℝ)) z = c := by
  rw [bern_mul]
  have he : bernValue d (fun i => (d.choose i : ℝ)) z = 1 := by
    have hh := raised_power (Nat.zero_le d) z
    simpa [bernValue,raisedPower] using hh
  rw [he,mul_one]

theorem list_cell {l : List ℕ} (hl : l.Nodup) (a h z : ℝ) :
    productValue l.toFinset (a+h*z) = bernValue l.length (productCoeffs a h l) z := by
  unfold productValue
  rw [List.prod_toFinset _ hl]
  exact product_coeffs a h z l

def cellDensity (d : ℕ) (l : List ℕ) (a h : ℝ) (i : ℕ) :=
  (-1/h) * bernDiff d (productCoeffs a h l) i

theorem density_eval {l : List ℕ} (hl : l.Nodup) {d : ℕ} (hs : l.length = d+1)
    (a : ℝ) {h : ℝ} (hh : 0 < h) (z : ℝ) :
    -deriv (productValue l.toFinset) (a+h*z) = bernValue d (cellDensity d l a h) z := by
  have hc := (hasDerivAt_const z a).fun_add ((hasDerivAt_id' z).const_mul h)
  have he := ((((product_smooth l.toFinset).differentiable one_ne_zero (a+h*z)).hasDerivAt).comp z hc).unique
    ((bern_deriv d (productCoeffs a h l) z).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun u => by
        change productValue l.toFinset (a+h*u) = _
        rw [list_cell hl,hs])))
  unfold cellDensity
  rw [bern_mul, ← he]
  field_simp
  ring

def leftDensity (d : ℕ) (l : List ℕ) (i : ℕ) :=
  cellDensity d l 0 (1/2) i - averageCoeffs d (cellDensity d l 0 1) i

theorem left_density_eval {l : List ℕ} (hl : l.Nodup) {d : ℕ} (hs : l.length = d+1)
    (hd : 0 < d) {g : ℝ → ℝ} (hg : ∀ r, g r = -deriv (productValue l.toFinset) r) (z : ℝ) :
    g (0+1/2*z) - (∫ u in (0:ℝ)..1, 2*u*g (2*(0+1/2*z)*u)) =
      bernValue d (leftDensity d l) z := by
  have h₁ (u : ℝ) : g (2*(0+1/2*z)*u) = bernValue d (cellDensity d l 0 1) (z*u) := by
    rw [hg, ← density_eval hl hs 0 zero_lt_one]
    congr 2
    ring
  simp_rw [h₁]
  unfold leftDensity
  rw [bern_sub,hg,density_eval hl hs 0 (by norm_num : (0:ℝ) < 1/2)]
  cases d with
  | zero => omega
  | succ k => rw [bern_average]

def rightDensity (d : ℕ) (l : List ℕ) (J a h : ℝ) (i : ℕ) :=
  2*bernLinear (d+1) (bernLinear d (cellDensity d l a h) a (a+h)) a (a+h) i -
    J*((d+2).choose i : ℝ)

theorem right_density_eval {l : List ℕ} (hl : l.Nodup) {d : ℕ} (hs : l.length = d+1)
    (J a : ℝ) {h : ℝ} (hh : 0 < h) {g : ℝ → ℝ}
    (hg : ∀ r, g r = -deriv (productValue l.toFinset) r) (z : ℝ) :
    2*(a+h*z)^2*g (a+h*z) - J =
      bernValue (d+2) (rightDensity d l J a h) z := by
  unfold rightDensity
  rw [bern_sub,bern_constant,bern_mul,bern_linear,bern_linear,hg,density_eval hl hs a hh]
  ring

def sliceArea (l : List ℕ) :=
  bernSum l.length (productCoeffs 0 1 l)

def positiveArea (d : ℕ) (u : ℕ → ℝ) :=
  bernSum d (fun i => max (u i) 0)

def boundLeft (d : ℕ) (l : List ℕ) :=
  (1/2:ℝ)*positiveArea d (leftDensity d l)

def boundRight (d : ℕ) (l : List ℕ) (J : ℝ) (B k : ℕ) :=
  (1/(B:ℝ)) * (1/(2*(bernMesh B k)^2) *
    positiveArea (d+2) (rightDensity d l J (bernMesh B k) (1/B)))

def boundM (d : ℕ) (l : List ℕ) (m : ℕ) :=
  2*(boundLeft d l + ∑ k ∈ Finset.Ico m (2*m), boundRight d l (sliceArea l) (2*m) k)

theorem slice_eq {l : List ℕ} (hl : l.Nodup) :
    (∫ v in (0:ℝ)..1, productValue l.toFinset v) = sliceArea l := by
  have he := signed_cell (g := productValue l.toFinset) (a := 0)
    zero_lt_one (fun z _ => list_cell hl 0 1 z)
  simpa [sliceArea] using he

theorem mesh_half {m : ℕ} (hm : 0 < m) : bernMesh (2*m) m = 1/2 := by
  unfold bernMesh
  push_cast
  field_simp

theorem mesh_one {m : ℕ} (hm : 0 < m) : bernMesh (2*m) (2*m) = 1 :=
  div_self (by positivity : ((↑(2*m:ℕ)):ℝ) ≠ 0)

theorem mesh_zero (m : ℕ) : bernMesh (2*m) 0 = 0 := by simp [bernMesh]

theorem mesh_step {m : ℕ} (hm : 0 < m) {k : ℕ} (hk : m ≤ k)
    {z : ℝ} (hz : 0 ≤ z) : 1/2 ≤ bernMesh (2*m) k + 1/(↑(2*m:ℕ):ℝ)*z := by
  apply le_add_of_le_of_nonneg _ (by positivity)
  rw [← mesh_half hm]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hk) (by positivity)

theorem bound_left_valid {l : List ℕ} (hl : l.Nodup) {d : ℕ} (hs : l.length = d+1) (hd : 0 < d)
    {g L : ℝ → ℝ} (hg : ∀ r, g r = -deriv (productValue l.toFinset) r) (hc : Continuous L)
    (hL : ∀ r, L r = g r - ∫ u in (0:ℝ)..1, 2*u*g (2*r*u)) :
    (∫ r in (0:ℝ)..1/2, max (L r) 0) ≤ boundLeft d l := by
  have he (z : ℝ) (_ : z ∈ Icc (0:ℝ) 1) :
      L (0+1/2*z) = bernValue d (leftDensity d l) z :=
    (hL _).trans (left_density_eval hl hs hd hg z)
  simpa only [zero_add,boundLeft,positiveArea] using
    bern_cell (a := 0) (by norm_num : (0:ℝ) < 1/2) hc he

theorem bound_right_valid {l : List ℕ} (hl : l.Nodup) {d m : ℕ} (hs : l.length = d+1) (hm : 0 < m)
    {g R : ℝ → ℝ} (hg : ∀ r, g r = -deriv (productValue l.toFinset) r) (hc : Continuous R)
    (hR : ∀ r : ℝ, 1/2 ≤ r → R r = g r - sliceArea l / (2*r^2)) :
    (∫ r in (1/2:ℝ)..1, max (R r) 0) ≤
      ∑ k ∈ Finset.Ico m (2*m), boundRight d l (sliceArea l) (2*m) k := by
  rw [← mesh_half hm, ← mesh_one hm]
  refine bern_div_mesh hc hm (by omega) (by omega : 0 < 2*m)
    (p := fun k => rightDensity d l (sliceArea l)
      (bernMesh (2*m) k) (1/(↑(2*m:ℕ):ℝ))) (d := d+2) ?_
  intro k hk z hz
  have hv := mesh_step hm (Finset.mem_Ico.mp hk).1 hz.1
  have hr := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hv
  rw [hR _ hv, mul_sub, mul_div_cancel₀ _ (by positivity)]
  exact right_density_eval hl hs _ _ (by positivity) hg z

/-- The factor 2 outside the positive parts will be included in the sum over j. -/
def boundGapCell (l : List ℕ) (B k : ℕ) (left : Bool) :=
  let a := bernMesh B k
  let h := 1/(B:ℝ)
  let p := productCoeffs a h l
  let q := if left then productCoeffs (2*a) (2*h) l else (fun _ => 0)
  h * positiveArea l.length (bernGap (l.length-1) p q a h)

def boundGap (l : List ℕ) (m : ℕ) :=
  (∑ k ∈ Finset.Ico 0 m, boundGapCell l (2*m) k true) +
    ∑ k ∈ Finset.Ico m (2*m), boundGapCell l (2*m) k false

theorem bound_gap_valid {l : List ℕ} (hl : l.Nodup) (hs : 0 < l.length)
    {m : ℕ} (hm : 0 < m) :
    let V := productValue l.toFinset
    (∫ r in (0:ℝ)..1/2, max (2*V r + r*deriv V r - 2*V (2*r)) 0) +
      (∫ r in (1/2:ℝ)..1, max (2*V r + r*deriv V r) 0) ≤ boundGap l m := by
  intro V
  have hc : ContDiff ℝ 1 V := product_smooth l.toFinset
  have hp : Continuous (fun r => 2*V r + r*deriv V r) :=
    (continuous_const.mul hc.continuous).add (continuous_id.mul (hc.continuous_deriv le_rfl))
  have hd : Continuous (fun r => V (2*r)) := hc.continuous.comp (continuous_const.mul continuous_id)
  have he : Continuous (fun r => 2*V r + r*deriv V r - 2*V (2*r)) :=
    hp.sub (continuous_const.mul hd)
  let B := 2*m
  let h := 1/(B:ℝ)
  let d := l.length-1
  have hlen : d+1 = l.length := Nat.sub_add_cancel hs
  have hh : 0 < h := by unfold h B; positivity
  have ha (a : ℝ) (z : ℝ) : V (a+h*z) = bernValue (d+1) (productCoeffs a h l) z := by
    rw [hlen]
    exact list_cell hl _ _ _
  rw [← mesh_half hm, ← mesh_one hm, boundGap]
  refine add_le_add ?_ ?_
  · have hleft := mesh_upper (B := B) he (Nat.zero_le m)
      (u := fun k => boundGapCell l B k true) (by
        intro k _
        let a := bernMesh B k
        have hg (z : ℝ) : V (2*(a+h*z)) =
            bernValue (d+1) (productCoeffs (2*a) (2*h) l) z := by
          rw [hlen, show 2*(a+h*z)=2*a+2*h*z by ring]
          exact list_cell hl _ _ _
        have hcell := bern_difference_integral d _ _ hh hc hd (ha a) hg
        rw [hlen] at hcell
        exact hcell)
    unfold B at hleft
    rw [mesh_zero] at hleft
    exact hleft
  · refine mesh_upper hp (by omega) fun k _ => ?_
    have hcell := bern_difference_integral d _ (fun _ => 0) hh hc
      (W := fun _ => 0) continuous_const (ha (bernMesh B k)) (fun _ => by simp [bernValue])
    rw [hlen] at hcell
    simp only [mul_zero,sub_zero] at hcell
    exact hcell

/-- The denominator in the right-hand kernel uses the same J as the mean. -/
theorem first_moment_area {l : List ℕ} (hl : l.Nodup)
    (hz : productValue l.toFinset 1 = 0) :
    (∫ v in (0:ℝ)..1, v*(-deriv (productValue l.toFinset) v)) = sliceArea l := by
  let V := productValue l.toFinset
  have hc : ContDiff ℝ 1 V := product_smooth _
  have hd (v : ℝ) :
      HasDerivAt (fun z => z*V z) (V v - v*(-deriv V v)) v := by
    convert (hasDerivAt_id' v).fun_mul ((hc.differentiable one_ne_zero v).hasDerivAt) using 1
    ring
  have ha := hc.continuous.intervalIntegrable (μ := volume) 0 1
  have hb : Continuous (fun v => v*(-deriv V v)) :=
    continuous_id.mul (hc.continuous_deriv le_rfl).neg
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => hd v) (ha.sub (hb.intervalIntegrable 0 1))
  rw [intervalIntegral.integral_sub ha (hb.intervalIntegrable 0 1),
    show V 1 = 0 from hz, mul_zero, zero_mul, sub_zero] at he
  exact (sub_eq_zero.mp he).symm.trans (slice_eq hl)

/-! Explicit arithmetic over the rationals. A table of a row of coefficients
avoids expanding the same subproduct repeatedly. Values outside the row
are immaterial to the sums, but we retain their defining formula. -/

structure CoeffRow where
  data : List ℚ
  rest : ℕ → ℚ

def CoeffRow.atIndex (p : CoeffRow) (i : ℕ) :=
  match p.data[i]? with
  | some v => v
  | none => p.rest i

def tabulateRow (d : ℕ) (u : ℕ → ℚ) : CoeffRow :=
  ⟨List.ofFn (fun k : Fin (d+1) => u k),u⟩

theorem tabulateRow_eq (d : ℕ) (u : ℕ → ℚ) : (tabulateRow d u).atIndex = u := by
  funext k
  simp only [CoeffRow.atIndex,tabulateRow,List.getElem?_ofFn]
  by_cases hk : k < d+1 <;> simp [hk]

def qChoose (d i : ℕ) := d.descFactorial i / i.factorial

def qLinear (d : ℕ) (p : ℕ → ℚ) (a b : ℚ) (i : ℕ) :=
  (if i ≤ d then a*p i else 0) + (if 0 < i then b*p (i-1) else 0)

def qRows (a h : ℚ) : List ℕ → CoeffRow
  | [] => tabulateRow 0 (fun _ => 1)
  | j :: l =>
    let prev := qRows a h l
    tabulateRow (l.length+1) (qLinear l.length prev.atIndex (1-a/j) (1-(a+h)/j))

def qProduct (a h : ℚ) (l : List ℕ) := (qRows a h l).atIndex

def qDiff (d : ℕ) (p : ℕ → ℚ) (i : ℕ) :=
  ((i:ℚ)+1)*p (i+1) - ((d:ℚ)+1-i)*p i

def qSum (d : ℕ) (p : ℕ → ℚ) :=
  (1/((d:ℚ)+1)) * ∑ i ∈ Finset.range (d+1), p i / (qChoose d i:ℚ)

def qArea (l : List ℕ) := qSum l.length (qProduct 0 1 l)

def qPositive (d : ℕ) (p : ℕ → ℚ) := qSum d (fun i => max (p i) 0)

def qAverage (d : ℕ) (p : ℕ → ℚ) : ℕ → ℚ
  | 0 => p 0
  | i+1 => (2*p (i+1) + ((d:ℚ)-i)*qAverage d p i) / ((i:ℚ)+3)

def qDensity (d : ℕ) (l : List ℕ) (a h : ℚ) : ℕ → ℚ :=
  let p := qProduct a h l
  fun i => (-1/h) * qDiff d p i

def qLeft (d : ℕ) (l : List ℕ) :=
  let u := qDensity d l 0 (1/2)
  let v := qDensity d l 0 1
  (1/2:ℚ) * qPositive d (fun i => u i - qAverage d v i)

def qRight (d : ℕ) (l : List ℕ) (J : ℚ) (B k : ℕ) :=
  let a := (k:ℚ)/B
  let h := 1/(B:ℚ)
  let p := qLinear d (qDensity d l a h) a (a+h)
  let q := qLinear (d+1) p a (a+h)
  h * (1/(2*a^2) * qPositive (d+2) (fun i => 2*q i - J*(qChoose (d+2) i : ℚ)))

def qMain (d : ℕ) (l : List ℕ) (m : ℕ) :=
  let J := qArea l
  2 * (qLeft d l + ∑ k ∈ Finset.Ico m (2*m), qRight d l J (2*m) k)

def qGapCell (l : List ℕ) (B k : ℕ) (left : Bool) :=
  let a := (k:ℚ)/B
  let h := 1/(B:ℚ)
  let p := qProduct a h l
  let q := if left then qProduct (2*a) (2*h) l else (fun _ => 0)
  let r := qLinear (l.length-1) (qDiff (l.length-1) p) (a/h) ((a+h)/h)
  h * qPositive l.length (fun i => 2*(p i-q i) + r i)

def qGap (l : List ℕ) (m : ℕ) :=
  (∑ k ∈ Finset.Ico 0 m, qGapCell l (2*m) k true) +
    ∑ k ∈ Finset.Ico m (2*m), qGapCell l (2*m) k false

def qLeftWeight (n j : ℕ) : ℕ → ℚ
  | 0 => 1
  | k+1 => min 1 (((n:ℚ)/(j+1) + j*qLeftWeight n (j+1) k)/(n-j))

def qWeight (n j : ℕ) :=
  let i := min j (n-j)
  qLeftWeight n i (n/2-i) * |1/(j:ℚ) - 1/(↑((n+1)/2:ℕ):ℚ)|

def mainIndices (n : ℕ) := ((List.range (n+1)).erase 0).erase ((n+1)/2)

def gapIndices (n j : ℕ) := (mainIndices n).erase j

def qTerm (n m j : ℕ) :=
  let w := qWeight n j
  if w = 0 then 0 else
    let l := gapIndices n j
    w * (qArea l / 2 + 2*qGap l m)

/-- The mesh has 2m cells. The threshold is exactly 1. -/
def qBound (n m : ℕ) :=
  let l := mainIndices n
  (1-qArea l)/2 + qMain (n-2) l m +
    ∑ i ∈ Finset.range n, qTerm n m (i+1)

/-! Each rational sum represents the corresponding real bound exactly. -/

theorem qChoose_eq (d i : ℕ) : qChoose d i = d.choose i :=
  (Nat.choose_eq_descFactorial_div_factorial d i).symm

theorem qLinear_cast (d : ℕ) (p : ℕ → ℚ) (a b : ℚ) (i : ℕ) :
    (qLinear d p a b i : ℝ) = bernLinear d (fun k => p k) a b i := by
  unfold qLinear bernLinear
  split_ifs <;> push_cast <;> rfl

theorem qProduct_cast (a h : ℚ) (l : List ℕ) (i : ℕ) :
    (qProduct a h l i : ℝ) = productCoeffs a h l i := by
  induction l generalizing i with
  | nil => simp [qProduct,qRows,tabulateRow_eq,productCoeffs]
  | cons j l ih =>
    unfold qProduct at *
    rw [qRows,tabulateRow_eq,qLinear_cast,productCoeffs]
    simp only [ih]
    push_cast
    rfl

theorem qDiff_cast (d : ℕ) (p : ℕ → ℚ) (i : ℕ) :
    (qDiff d p i : ℝ) = bernDiff d (fun k => p k) i := by
  simp [qDiff,bernDiff]

theorem qSum_cast (d : ℕ) (p : ℕ → ℚ) :
    (qSum d p : ℝ) = bernSum d (fun i => p i) := by
  simp [qSum,bernSum,qChoose_eq]

theorem qArea_cast (l : List ℕ) : (qArea l : ℝ) = sliceArea l := by
  simp [qArea,qSum_cast,qProduct_cast,sliceArea]

theorem qPositive_cast (d : ℕ) (p : ℕ → ℚ) :
    (qPositive d p : ℝ) = positiveArea d (fun i => p i) := by
  simp [qPositive,qSum_cast,positiveArea]

theorem qAverage_cast (d : ℕ) (p : ℕ → ℚ) (i : ℕ) :
    (qAverage d p i : ℝ) = averageCoeffs d (fun k => p k) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [qAverage,averageCoeffs]
    push_cast
    rw [ih]

theorem qDensity_cast (d : ℕ) (l : List ℕ) (a h : ℚ) (i : ℕ) :
    (qDensity d l a h i : ℝ) = cellDensity d l a h i := by
  simp [qDensity,qDiff_cast,qProduct_cast,cellDensity]

theorem qLeft_cast (d : ℕ) (l : List ℕ) :
    (qLeft d l : ℝ) = boundLeft d l := by
  simp [qLeft,qPositive_cast,qAverage_cast,qDensity_cast,boundLeft,positiveArea,leftDensity]

theorem qRight_cast (d : ℕ) (l : List ℕ) (J : ℚ) (B k : ℕ) :
    (qRight d l J B k : ℝ) = boundRight d l J B k := by
  simp [qRight,qPositive_cast,qLinear_cast,qDensity_cast,qChoose_eq,boundRight,
    bernMesh,positiveArea,rightDensity]

theorem qMain_cast (d : ℕ) (l : List ℕ) (m : ℕ) :
    (qMain d l m : ℝ) = boundM d l m := by
  simp [qMain,qLeft_cast,qRight_cast,qArea_cast,boundM]

theorem qGapCell_cast (l : List ℕ) (B k : ℕ) (left : Bool) :
    (qGapCell l B k left : ℝ) = boundGapCell l B k left := by
  cases left <;> simp [qGapCell,qPositive_cast,qLinear_cast,qDiff_cast,qProduct_cast,
    boundGapCell,bernMesh,positiveArea,bernGap]

theorem qGap_cast (l : List ℕ) (m : ℕ) :
    (qGap l m : ℝ) = boundGap l m := by
  simp [qGap,qGapCell_cast,boundGap]

end Whitney.Kryakin
