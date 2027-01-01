import WhitneyLean
import Kryakin.Means
import Kryakin.Reduction

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/-! Bounds for the polynomial Q and for the paired terms of Lemma 3. -/

theorem nodal_succ (n : ℕ) (v : ℝ) :
    nodal (n+1) v = nodal n v * (1 - v/((n:ℝ)+1)) := by
  simp only [nodal, Finset.prod_range_succ, mul_assoc]

theorem nodal_shift (n : ℕ) (v : ℝ) :
    nodal (n+1) (v+1) = -(v+1)/((n:ℝ)+1) * nodal n v := by
  induction n with
  | zero => simp [nodal]; ring
  | succ n ih =>
    rw [nodal_succ, ih, nodal_succ n v]
    push_cast
    field_simp
    ring

theorem nodal_uniform (hn : 4 ≤ n) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ n) :
    |nodal n v| ≤ 4/25 := by
  induction hn generalizing v with
  | refl =>
    norm_num at hv'
    rw [nodal_four]
    rcases le_total v 2 with h | h
    · convert quartic_factor (r := 2-v) (by linarith) (by linarith) using 2
      ring
    · rw [← abs_neg]
      convert quartic_factor (r := v-2) (by linarith) (by linarith) using 2
      ring
  | @step n hn ih =>
    push_cast at hv'
    have h1 : (4:ℝ) ≤ n := by exact_mod_cast hn
    have hu : v / ((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr hv'
    have hl : 0 ≤ v / ((n:ℝ)+1) := by positivity
    rcases le_total v n with h | h
    · rw [nodal_succ, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self 1 hl)).trans (ih hv h)
    · have he := nodal_shift n (v-1)
      rw [sub_add_cancel] at he
      rw [he, abs_mul, neg_div, abs_neg, abs_of_nonneg hl]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (ih (by linarith) (by linarith))

theorem Normalized.prim_uniform (H : Normalized n f) (hn : 4 ≤ n)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) n) : |prim f v| ≤ 4/25 :=
  (H.primitive_bound (by omega) hv).trans (nodal_uniform hn hv.1 hv.2)

def block (j k : ℕ) (w : ℝ) : ℝ :=
  ∏ i ∈ Finset.range k, (1 + w / ((j:ℝ)+i+1))

theorem block_nonneg (j k : ℕ) {w : ℝ} (hw : -1 ≤ w) :
    0 ≤ block j k w := by
  refine Finset.prod_nonneg fun i _ => ?_
  have h : (-1:ℝ) ≤ w/((j:ℝ)+i+1) := (le_div_iff₀ (by positivity)).mpr
    (by linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j])
  linarith

theorem block_succ (j k : ℕ) (w : ℝ) :
    block j (k+1) w = block j k w * (1 + w / ((j:ℝ)+k+1)) :=
  Finset.prod_range_succ _ _

theorem block_split (j k : ℕ) (w : ℝ) :
    block 0 (j+k) w = block 0 j w * block j k w := by
  simp [block, Finset.prod_range_add]

theorem block_diagonal (j : ℕ) {w : ℝ} (hw : |w| ≤ 1) :
    block 0 j w * block 0 j (-w) ≤ 1 := by
  induction j with
  | zero => simp [block]
  | succ j ih =>
    rw [block_succ, block_succ, mul_mul_mul_comm, neg_div]
    refine (mul_le_of_le_one_right (mul_nonneg (block_nonneg 0 j (abs_le.mp hw).1)
      (block_nonneg 0 j (by linarith [(abs_le.mp hw).2]))) ?_).trans ih
    nlinarith [sq_nonneg (w / ((↑(0:ℕ):ℝ)+j+1))]

theorem nodal_product (j m : ℕ) (u : ℝ) :
    ((m+j).choose j : ℝ) * nodal (m+j) (j+u) =
      (-1:ℝ)^j * u * block 0 j u * block 0 m (-u) := by
  induction j with
  | zero => simp [nodal, block, sub_eq_add_neg, neg_div]
  | succ j ih =>
    rw [Nat.add_succ, Nat.cast_succ, show (j:ℝ)+1+u = j+u+1 by ring,
      nodal_shift, block_succ, pow_succ]
    have hc : ((m+j:ℕ) + 1 : ℝ) * ((m+j).choose j : ℝ) =
        ((m+j+1).choose (j+1) : ℝ) * (j+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (m+j) j
    rw [show ((m+j+1).choose (j+1) : ℝ) =
      ((m+j:ℕ)+1 : ℝ) * ((m+j).choose j : ℝ) / (j+1) from
        (eq_div_iff (by positivity)).mpr hc.symm]
    rw [show ((m+j:ℕ)+1 : ℝ) * ((m+j).choose j : ℝ) / (j+1) *
        (-(j+u+1)/((m+j:ℕ)+1 : ℝ) * nodal (m+j) (j+u)) =
        -(1+u/((j:ℝ)+1)) * (((m+j).choose j : ℝ) * nodal (m+j) (j+u)) by
          field_simp
          ring, ih, Nat.cast_zero, zero_add]
    ring

/-- For m = j + k, the factors of the two products after the j common
pairs have been discarded. The proof uses only 1 - 1/i and 1 + 1/i. -/
theorem tails (j k : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v)
    (h : ((j:ℝ)+k)*v ≤ j*u) :
    let m := (j:ℝ)+k
    let a := block j k (-u)
    let b := block j k v
    j ≤ m*a ∧ a ≤ 1 ∧ j*b ≤ m ∧ m*a+j*b ≤ m+j := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    push_cast at h ⊢
    let m := (j:ℝ)+k
    let a := block j k (-u)
    let b := block j k v
    have hm : 0 ≤ m := by unfold m; positivity
    have hj : 0 ≤ (j:ℝ) := by positivity
    have ha : 0 ≤ a := block_nonneg j k (by linarith)
    have h1 : (m+1)*v ≤ j*u := by unfold m; linarith
    obtain ⟨hl, hr, hp, hsum⟩ := ih (by linarith)
    change (j:ℝ) ≤ m*a at hl
    change a ≤ 1 at hr
    change (j:ℝ)*b ≤ m at hp
    change m*a+j*b ≤ m+j at hsum
    rw [block_succ, block_succ, ← add_assoc]
    have he : (m+1)*(a*(1 + -u/(m+1))) = m*a+a-u*a := by field_simp; ring
    have hb : (j:ℝ)*(b*(1+v/(m+1))) = j*b + j*b*v/(m+1) := by ring
    have hq : (j:ℝ)*b*v/(m+1) ≤ u*a := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hp hv,
        mul_le_mul_of_nonneg_left hl hu, h1, hv, mul_nonneg hu ha]
    have h2 := mul_le_of_le_one_left ha hu'
    change (j:ℝ) ≤ (m+1)*(a*(1 + -u/(m+1))) ∧ a*(1 + -u/(m+1)) ≤ 1 ∧
      (j:ℝ)*(b*(1+v/(m+1))) ≤ m+1 ∧
      (m+1)*(a*(1 + -u/(m+1))) + j*(b*(1+v/(m+1))) ≤ m+1+j
    rw [he, hb]
    exact ⟨by linarith, (mul_le_of_le_one_right ha (by
      rw [neg_div]; linarith [div_nonneg hu (show 0 ≤ m+1 by positivity)])).trans hr,
      by linarith, by linarith⟩

theorem Normalized.weighted_prim (H : Normalized n f) {j m : ℕ}
    (hn : 0 < n) (he : m+j=n) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : (j:ℝ)+u ≤ n) :
    (n.choose j : ℝ) * |prim f (j+u)| ≤ u * block 0 j u * block 0 m (-u) := by
  have hh : (n.choose j : ℝ)*nodal n (j+u) =
      (-1:ℝ)^j * u * block 0 j u * block 0 m (-u) := he ▸ nodal_product j m u
  refine (mul_le_mul_of_nonneg_left (H.primitive_bound hn
    (v := j+u) ⟨by positivity, hv⟩) (Nat.cast_nonneg (n.choose j))).trans ?_
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n.choose j)), ← abs_mul, hh,
      abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hu, abs_of_nonneg (block_nonneg 0 j (by linarith : -1 ≤ u)),
      abs_of_nonneg (block_nonneg 0 m (by linarith : -1 ≤ -u))]

theorem Normalized.weighted_pair (H : Normalized n f) {j m : ℕ}
    (hn : 0 < n) (he : m+j=n) (hj : 0 < j) (hjm : j ≤ m) {u v : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hvu : v ≤ u) (h : m*v ≤ j*u) :
    (n.choose j : ℝ) * |prim f (j+u)| / j + (n.choose m : ℝ) * |prim f (m+v)| / m
    ≤ u/j + v/m := by
  have hm := hj.trans_le hjm
  have h1 := H.weighted_prim hn he hu hu' (by rw [← he, Nat.cast_add]; linarith [show (1:ℝ) ≤ m by exact_mod_cast hm])
  have h2 := H.weighted_prim hn ((Nat.add_comm j m).trans he) hv (hvu.trans hu')
    (by rw [← he, Nat.cast_add]; linarith [show (1:ℝ) ≤ j by exact_mod_cast hj])
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjm
  push_cast at h ⊢
  obtain ⟨_, ha, _, hh⟩ := tails j k hu hu' hv h
  rw [block_split j k] at h1 h2
  have ha0 := block_nonneg j k (by linarith : -1 ≤ -u)
  have hb0 := block_nonneg j k (by linarith : -1 ≤ v)
  have h3 := mul_le_mul_of_nonneg_left (block_diagonal j (w := u) (by
    rw [abs_of_nonneg hu]; exact hu')) (mul_nonneg hu ha0)
  have h4 := mul_le_mul_of_nonneg_left (block_diagonal j (w := v) (by
    rw [abs_of_nonneg hv]; exact hvu.trans hu')) (mul_nonneg hv hb0)
  have t1 : (n.choose j : ℝ) * |prim f (j+u)| ≤ u * block j k (-u) := by
    linarith only [h1,h3]
  have t2 : (n.choose (j+k) : ℝ) * |prim f (↑(j+k:ℕ)+v)| ≤ v * block j k v := by
    linarith only [h2,h4]
  push_cast at t2
  refine (add_le_add (div_le_div_of_nonneg_right t1 (by positivity))
    (div_le_div_of_nonneg_right t2 (by positivity))).trans ?_
  have h5 := mul_le_mul_of_nonneg_left ha (mul_nonneg
    (show 0 ≤ (j:ℝ)+k by positivity) (sub_nonneg.mpr hvu))
  field_simp
  linarith only [h5, mul_le_mul_of_nonneg_left hh hv]

def edge (n : ℕ) (f : ℝ → ℝ) (x : ℝ) (j : ℕ) : ℝ :=
  (n.choose j : ℝ) * |prim f (x+j*(1-x/n))| / j

def share (n : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  x * (1/(j:ℝ) - 1/(n:ℝ))

theorem Normalized.edge_le (H : Normalized n f) {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) {j m : ℕ} (hj : 0 < j) (hjm : j ≤ m) (he : m+j=n) :
    edge n f x j + edge n f x m ≤ share n x j + share n x m := by
  have hn : 0 < n := by omega
  have hm := hj.trans_le hjm
  have en : (m:ℝ)+j = n := by exact_mod_cast he
  let u := (m:ℝ)*x/n
  let v := (j:ℝ)*x/n
  have hu : u ≤ 1 := by
    unfold u
    rw [div_le_one (by positivity)]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hx').trans (by
      linarith [Nat.cast_nonneg (α := ℝ) j])
  have hv : v ≤ u := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hjm : (j:ℝ) ≤ m) hx) (by positivity)
  have hh := H.weighted_pair hn he hj hjm (u := u) (v := v)
    (by unfold u; positivity) hu (by unfold v; positivity) hv
    (by unfold u v; exact le_of_eq (by ring))
  unfold edge share
  rw [show x+j*(1-x/n) = j+u by unfold u; field_simp; linarith [congrArg (· * x) en],
      show x+m*(1-x/n) = m+v by unfold v; field_simp; linarith [congrArg (· * x) en] ]
  refine hh.trans (le_of_eq (congrArg₂ (· + ·) ?_ ?_))
  · unfold u
    field_simp
    linarith [congrArg (· * x) en]
  · unfold v
    field_simp
    linarith [congrArg (· * x) en]

theorem Normalized.edge_pair (H : Normalized n f) {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) {j m : ℕ} (hj : 0 < j) (hm : 0 < m) (he : m+j=n) :
    edge n f x j + edge n f x m ≤ share n x j + share n x m := by
  rcases le_total j m with hl|hr
  · exact H.edge_le hx hx' hj hl he
  · rw [add_comm, add_comm (share n x j)]
    exact H.edge_le hx hx' hm hr ((Nat.add_comm _ _).trans he)

def harmonicSum (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, 1/((i:ℝ)+1)

/-- Lemma 3, including the two limiting values of x. -/
theorem Normalized.saving (H : Normalized n f) (hn : 0 < n) {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∑ i ∈ Finset.range n, edge n f x (i+1) ≤ x*(harmonicSum n-1) := by
  let g (i : ℕ) := edge n f x (i+1)
  let r (i : ℕ) := share n x (i+1)
  have hp : ∑ i ∈ Finset.range (n-1), (g i + g (n-1-1-i)) ≤
      ∑ i ∈ Finset.range (n-1), (r i + r (n-1-1-i)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    exact H.edge_pair hx hx' (Nat.succ_pos i) (Nat.succ_pos _) (by omega)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_reflect,
    Finset.sum_range_reflect] at hp
  have ht : g (n-1) = r (n-1) := by
    unfold g r edge share
    rw [Nat.sub_add_cancel hn, show x+n*(1-x/n) = n by field_simp; ring,
        show prim f n = 0 from H.vanish n le_rfl]
    simp
  have hsum : ∑ i ∈ Finset.range n, g i ≤ ∑ i ∈ Finset.range n, r i := by
    rw [← Nat.sub_add_cancel hn, Finset.sum_range_succ, Finset.sum_range_succ, ht]
    linarith
  refine hsum.trans_eq ?_
  unfold r share harmonicSum
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_range, mul_one_div, div_self (by positivity : (n:ℝ) ≠ 0)]
  simp

theorem Peak.stepPrimitive_le {x s : ℝ} (H : Peak n f x) (hn : 0 < n)
    (hx : x ≤ 1) (hs : 0 ≤ s) (he : x+n*s ≤ n) :
    stepPrimitive n f x s ≤ x*(harmonicSum n-1) := by
  have ht : x+n*(1-x/n) = n := by field_simp; ring
  have hst : s ≤ 1-x/n := le_of_mul_le_mul_left (by linarith) (by positivity : (0:ℝ) < n)
  refine (sub_nonneg.mp (H.stepPrimitive_bounds hs hst ht.le).1).trans ?_
  refine (le_abs_self _).trans ?_
  unfold stepPrimitive
  rw [abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun i => edge n f x (i+1)) ?_).trans
    (H.toNormalized.saving hn H.loc.1 hx)
  intro i _
  unfold edge
  rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)+1)]
  push_cast
  exact le_of_eq (by ring)

end Whitney.Kryakin
