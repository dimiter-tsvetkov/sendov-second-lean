import WhitneyLean
import Kryakin.Saving
import Kryakin.Adjacent

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/-! Finite differences on a displaced grid. In Lean the term with
zero denominator in fractions n i equals zero. -/

def coeff (n i : ℕ) : ℝ := (-1:ℝ)^i * n.choose i

theorem coeff_abs (n i : ℕ) : |coeff n i| = n.choose i := by
  simp [coeff, abs_mul, abs_pow]

theorem coeff_step {i : ℕ} (hi : i ≤ n+1) :
    coeff (n+1) i * ((n:ℝ)+1-i) = coeff n i * (n+1:ℝ) := by
  have hh := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq n i).symm
  rw [Nat.cast_mul, Nat.cast_sub hi, Nat.cast_mul, Nat.cast_succ] at hh
  unfold coeff
  rw [mul_assoc, hh, mul_assoc]

theorem fractions_node_step {i : ℕ} (hi : i ≤ n) :
    ((n:ℝ)+1-i)*fractions (n+1) i = ((n:ℝ)+1)*fractions n i + coeff (n+1) i := by
  have hz : (∑ j ∈ Finset.range (n+2), coeff (n+1) j) = 0 := by
    simpa [coeff] using (add_pow (-1:ℝ) 1 (n+1)).symm
  have he : fractions n i = ∑ j ∈ Finset.range (n+2), coeff n j / ((i:ℝ)-j) := by
    rw [Finset.sum_range_succ]
    simp [fractions, coeff]
  have hi' : i ∈ Finset.range (n+2) := Finset.mem_range.mpr (by omega)
  have he' := Finset.sum_ite_eq_of_mem (Finset.range (n+2)) i (coeff (n+1)) hi'
  rw [he, ← he', ← add_zero (((n:ℝ)+1-i)*fractions (n+1) i)]
  conv_lhs => rhs; rw [← hz]
  rw [fractions, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  change ((n:ℝ)+1-i)*(coeff (n+1) j / ((i:ℝ)-j)) + _ = _
  by_cases h : i = j
  · subst j
    simp
  rw [ite_eq_right h]
  have hnz : (i:ℝ)-j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  have hj' : j ≤ n+1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  field_simp
  linear_combination coeff_step hj'

theorem harmonic_succ (n : ℕ) :
    harmonicSum (n+1) = harmonicSum n + 1/((n:ℝ)+1) := Finset.sum_range_succ _ _

theorem fractions_node_left (n : ℕ) : fractions n 0 = harmonicSum n := by
  induction n with
  | zero => simp [fractions, harmonicSum]
  | succ n ih =>
    have hh := fractions_node_step (i := 0) (n := n) (by omega)
    rw [Nat.cast_zero, sub_zero, ih, show coeff (n+1) 0 = 1 by simp [coeff] ] at hh
    rw [harmonic_succ]
    apply mul_left_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0)
    rw [hh, mul_add, mul_one_div, div_self (by positivity)]

theorem fractions_node_right (n : ℕ) : fractions n n = -coeff n n * harmonicSum n := by
  rw [← fractions_node_left, fractions, ← Finset.sum_range_reflect _ (n+1),
    fractions, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.add_sub_cancel, Nat.choose_symm h, Nat.cast_sub h]
  have hs : (-1:ℝ)^(n-j) = (-1:ℝ)^n * (-1:ℝ)^j := by
    conv_rhs => lhs; rw [← Nat.sub_add_cancel h, pow_add]
    rw [mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one]
  rw [hs, sub_sub_cancel, zero_sub, div_neg]
  simp only [coeff, Nat.choose_self, Nat.cast_one]
  ring

theorem fractions_node {i : ℕ} (hi : i ≤ n) :
    fractions n i = coeff n i * (harmonicSum (n-i) - harmonicSum i) := by
  induction n with
  | zero =>
    have hz : i = 0 := by omega
    subst i
    simp [fractions, harmonicSum]
  | succ n ih =>
    by_cases h : i = n+1
    · subst i
      rw [fractions_node_right, Nat.sub_self, show harmonicSum 0 = 0 by simp [harmonicSum] ]
      ring
    have hu : i ≤ n := by omega
    have hp : (n:ℝ)+1-i ≠ 0 := by
      have hh : (i:ℝ) ≤ n := by exact_mod_cast hu
      linarith
    apply mul_left_cancel₀ hp
    rw [fractions_node_step hu, ih hu, show n+1-i=n-i+1 by omega, harmonic_succ,
      Nat.cast_sub hu, show (n:ℝ)-i+1 = n+1-i by ring]
    have hc := coeff_step hi
    have ht := mul_div_cancel₀ (1:ℝ) hp
    linear_combination -(harmonicSum (n-i)-harmonicSum i)*hc - coeff (n+1) i*ht

theorem node_identity (H : ZeroMeans n f) {i : ℕ} {p h : ℝ} (G : Fits n i p h) :
    h * fixed n f i p h = h * coeff n i * f p +
      (∑ j ∈ Finset.range (n+1), coeff n j * prim f (p-i*h+j*h) / ((j:ℝ)-i)) +
        (harmonicSum (n-i)-harmonicSum i) * (coeff n i * prim f p) := by
  have hd : (harmonicSum (n-i)-harmonicSum i) * (coeff n i * prim f p) =
      fractions n i * prim f p := by rw [fractions_node G.index]; ring
  have hi := Finset.mem_range.mpr (Nat.lt_succ_of_le G.index)
  have he : h*coeff n i*f p = ∑ j ∈ Finset.range (n+1),
      if i=j then h*coeff n i*f p else 0 :=
    (Finset.sum_ite_eq_of_mem _ i (fun _ => h*coeff n i*f p) hi).symm
  rw [hd, he, fractions, Finset.sum_mul, fixed, meanDifference_left, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  change h * (coeff n j * _) = _ + coeff n j / ((i:ℝ)-j) * _
  by_cases hij : i = j
  · subst j
    simp [lineMean_self]
    ring
  rw [ite_eq_right hij, zero_add, ← neg_sub (j:ℝ) i, div_neg]
  have hne := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hij : (j:ℝ) ≠ i)
  have hc := H.lineMean_mul G.mem (progression_mem G.left G.pos.le G.right j
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  field_simp
  rw [mul_comm (i:ℝ) h, mul_comm (j:ℝ) h] at hc
  linear_combination coeff n j * hc

theorem node_row_sum {i : ℕ} (hi : i ≤ n) :
    ∑ j ∈ Finset.range (n+1), 1 / |(j:ℝ)-i| = harmonicSum i + harmonicSum (n-i) := by
  have he := Finset.sum_range_add (fun j => 1/|(j:ℝ)-i|) i (n-i+1)
  rw [show i+(n-i+1)=n+1 by omega] at he
  rw [he, ← Finset.sum_range_reflect _ i, Finset.sum_range_succ'
    (f := fun j => 1 / |(↑(i+j:ℕ):ℝ)-i|)]
  simp only [sub_self, abs_zero, div_zero, add_zero]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [show i-1-j=i-(j+1) by omega, Nat.cast_sub hj', Nat.cast_succ,
      sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)+1)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_add, Nat.cast_succ, add_sub_cancel_left, abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)+1)]

theorem harmonic_mono {j : ℕ} (hj : j ≤ n) : harmonicSum j ≤ harmonicSum n := by
  induction hj with
  | refl => exact le_rfl
  | @step k _ ih =>
    rw [harmonic_succ]
    exact ih.trans (le_add_of_nonneg_right (by positivity))

theorem Normalized.node_row (H : Normalized n f) {i : ℕ} {p h B : ℝ} (G : Fits n i p h)
    (hb : ∀ j ≤ n, |coeff n j * prim f (p-i*h+j*h)| ≤ B*h) :
    (n.choose i : ℝ)*|f p| ≤ 1 + 2*B*max (harmonicSum i) (harmonicSum (n-i)) := by
  let u := ∑ j ∈ Finset.range (n+1), coeff n j * prim f (p-i*h+j*h) / ((j:ℝ)-i)
  have ht : |u| ≤ (B*h)*(harmonicSum i+harmonicSum (n-i)) := by
    rw [← node_row_sum G.index, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [abs_div, mul_one_div]
    exact div_le_div_of_nonneg_right (hb j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (abs_nonneg _)
  have h0 := hb i G.index
  rw [sub_add_cancel] at h0
  have hd := mul_le_mul_of_nonneg_left h0 (abs_nonneg (harmonicSum (n-i)-harmonicSum i))
  rw [← abs_mul] at hd
  have hf := mul_le_mul_of_nonneg_left (H.fixed_bound G) G.pos.le
  rw [mul_one, ← abs_of_pos G.pos, ← abs_mul, abs_of_pos G.pos] at hf
  have hm := node_identity H.toZeroMeans G
  have hr : h*coeff n i*f p = h*fixed n f i p h - u -
      (harmonicSum (n-i)-harmonicSum i)*(coeff n i*prim f p) := by
    unfold u
    linarith only [hm]
  have hw := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hf ht)) hd)
  rw [← hr, abs_mul, abs_mul, abs_of_pos G.pos, coeff_abs, mul_assoc] at hw
  apply le_of_mul_le_mul_left _ G.pos
  rcases le_total (harmonicSum i) (harmonicSum (n-i)) with hh | hh
  · rw [max_eq_right hh]
    rw [abs_of_nonneg (sub_nonneg.mpr hh)] at hw
    linarith only [hw]
  · rw [max_eq_left hh]
    rw [abs_of_nonpos (sub_nonpos.mpr hh)] at hw
    linarith only [hw]

theorem choose_inside {i : ℕ} (hi : 0 < i) (hi' : i < n) : n ≤ n.choose i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i =>
      by_cases h : i = 0
      · simp [h]
      rw [Nat.choose_succ_succ]
      exact Nat.add_le_add (ih (by omega) (by omega)) (Nat.choose_pos (by omega))

theorem harmonic_inside (hn : 3 ≤ n) :
    1+16/15 * harmonicSum (n-1) ≤ 13/15 * (n:ℝ) := by
  induction hn with
  | refl => norm_num [harmonicSum, Finset.sum_range_succ]
  | @step n hn ih =>
    rw [Nat.succ_sub_one, Nat.cast_succ]
    have hstep := harmonic_succ (n-1)
    rw [Nat.sub_add_cancel (show 1 ≤ n from le_trans (by decide : 1 ≤ 3) hn), Nat.cast_sub (show 1 ≤ n from le_trans (by decide : 1 ≤ 3) hn),
      Nat.cast_one, sub_add_cancel] at hstep
    rw [hstep]
    have hh : (1:ℝ)/n ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
    linarith

/-- Linear interpolation between the products at 0 and 1. -/
theorem block_chord (j k : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    block j k u ≤ 1 + (k:ℝ)*u/(j+1) := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [block_succ, Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
    field_simp
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hu) (sub_nonneg.mpr hu')]

theorem block_drop (j k : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    block j k (-u) ≤ 1 := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [block_succ, neg_div]
    refine (mul_le_of_le_one_right (block_nonneg _ _ (by linarith : -1 ≤ -u)) ?_).trans ih
    exact add_le_of_nonpos_right (neg_nonpos.mpr (by positivity))

theorem block_pair_drop {j : ℕ} (hj : 0 < j) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    block 0 j u * block 0 j (-u) ≤ 1-u^2 := by
  induction hj with
  | refl =>
    simp [block]
    nlinarith
  | @step j _ ih =>
    rw [block_succ, block_succ, mul_mul_mul_comm, neg_div]
    refine (mul_le_of_le_one_right (mul_nonneg (block_nonneg 0 j (by linarith : -1 ≤ u))
      (block_nonneg 0 j (by linarith : -1 ≤ -u))) ?_).trans ih
    nlinarith [sq_nonneg (u / ((↑(0:ℕ):ℝ)+j+1))]

theorem short_side_product {m j : ℕ} {u h : ℝ} (hj : m ≤ j) (hn : 0 < m+j)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hh : h ≤ 1) (hh' : 0 ≤ h)
    (hb : ((m:ℝ)+j)*u ≤ m*h) :
    u * block 0 j u * block 0 m (-u) ≤ h/2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [block_split m k, mul_assoc, mul_comm (block 0 m u), mul_assoc,
    ← mul_assoc u (block m k u)]
  refine (mul_le_of_le_one_right (by
    exact mul_nonneg hu (block_nonneg m k (by linarith)))
    (block_diagonal _ (by rwa [abs_of_nonneg hu]))).trans ?_
  refine (mul_le_mul_of_nonneg_left (block_chord m k hu hu') hu).trans ?_
  push_cast at hb
  have hm := Nat.cast_nonneg (α := ℝ) m
  have hk := Nat.cast_nonneg (α := ℝ) k
  have he : (2*(m:ℝ)+k)*u ≤ m := by nlinarith
  have h0 : 0 < 2*(m:ℝ)+k := by
    have hp : (0:ℝ) < m+((m:ℝ)+k) := by exact_mod_cast hn
    linarith
  have hi : (2*(m:ℝ)+k)*(k*u/(m+1)) ≤ k := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left he hk]
  apply le_of_mul_le_mul_left _ h0
  have hr : (2*(m:ℝ)+k)*u ≤ m*h := by linarith
  have hs := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 1+(k:ℝ)*u/(m+1))
  have ht := mul_le_mul_of_nonneg_right hi (mul_nonneg hm hh')
  apply le_of_mul_le_mul_left _ h0
  linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*(m:ℝ)+k),
    ht, mul_nonneg (sq_nonneg (k:ℝ)) hh']

theorem Normalized.displaced (H : Normalized n f) (hn : 3 ≤ n)
    {s : ℝ} (hs : 0 ≤ s) (hs' : ((n:ℝ)+1)*s ≤ 1) (j : ℕ) (hj : j ≤ n) :
    |coeff n j * prim f (n*s+j*(1-s))| ≤ 8/15*(1-s) := by
  let m := n-j
  let u := (m:ℝ)*s
  have he : m+j=n := Nat.sub_add_cancel hj
  have hh : (m:ℝ)+j=n := by exact_mod_cast he
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hq : s ≤ 1/4 := by nlinarith
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : (j:ℝ)+u ≤ n := by
    unfold u
    linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) m) (show s ≤ 1 by linarith)]
  have hu' : u ≤ 1 := by
    unfold u
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hs]
  rw [abs_mul, coeff_abs, show (n:ℝ)*s+j*(1-s) = j+u by unfold u; rw [← hh]; ring]
  refine (H.weighted_prim (by omega) he hu hu' hv).trans ?_
  rcases le_total m j with hjm|hjm
  · have hb : ((m:ℝ)+j)*u ≤ m*(1-s) := by
      unfold u
      rw [hh]
      linarith only [mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α := ℝ) m)]
    exact (short_side_product hjm (by omega) hu hu' (by linarith) (by linarith) hb).trans
      (by linarith)
  · by_cases hz : j = 0
    · have hpos : 0 < m := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hpos
      rw [hz, hk, block_split 1 k]
      have h0 : block 0 0 u = 1 := by simp [block]
      have h1 : block 0 1 (-u) = 1-u := by simp [block, sub_eq_add_neg]
      rw [h0, h1, mul_one, ← mul_assoc]
      have h2 := mul_le_of_le_one_right (mul_nonneg hu (sub_nonneg.mpr hu'))
        (block_drop 1 k hu hu')
      nlinarith [sq_nonneg (2*u-1)]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hjm
      rw [hk, block_split j k, ← mul_assoc, mul_assoc u (block 0 j u)]
      have h2 := mul_nonneg (block_nonneg 0 j (by linarith : -1 ≤ u))
        (block_nonneg 0 j (by linarith : -1 ≤ -u))
      refine (mul_le_of_le_one_right (mul_nonneg hu h2) (block_drop j k hu hu')).trans ?_
      refine (mul_le_mul_of_nonneg_left (block_pair_drop (by omega : 0 < j) hu hu') hu).trans ?_
      have hc : u*(1-u^2) ≤ 2/5 := by
        by_cases hl : u ≤ 2/5
        · nlinarith [pow_nonneg hu 3]
        · nlinarith [mul_nonneg (sq_nonneg (5*u-3)) (show 0 ≤ 5*u+6 by positivity)]
      linarith

theorem Normalized.inside_cell (H : Normalized n f) (hn : 3 ≤ n) {i : ℕ}
    (hi : 0 < i) (hi' : i < n) {w : ℝ} (hw : 0 ≤ w)
    (hb : ((n:ℝ)+1)*w ≤ n-(i:ℝ)) : |f (i+w)| ≤ 13/15 := by
  let s := w/((n:ℝ)-i)
  have hp : (0:ℝ) < n-(i:ℝ) := sub_pos.mpr (by exact_mod_cast hi')
  have hs : 0 ≤ s := div_nonneg hw hp.le
  have hs' : ((n:ℝ)+1)*s ≤ 1 := by
    unfold s
    rw [← mul_div_assoc, div_le_one hp]
    exact hb
  have hz : (i:ℝ)+w-i*(1-s) = n*s := by
    have hu : ((n:ℝ)-i)*s = w := mul_div_cancel₀ _ hp.ne'
    linarith
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have G : Fits n i (i+w) (1-s) := by
    refine ⟨hi'.le, by nlinarith, ?_, ?_⟩
    · rw [hz]; positivity
    · rw [hz]; linarith
  have hh := H.node_row (B := 8/15) G (by rw [hz]; exact H.displaced hn hs hs')
  have hsum : max (harmonicSum i) (harmonicSum (n-i)) ≤ harmonicSum (n-1) :=
    max_le (harmonic_mono (by omega)) (harmonic_mono (by omega))
  have hchoose : (n:ℝ) ≤ n.choose i := by exact_mod_cast choose_inside hi hi'
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n)
  linarith only [hh, hsum, harmonic_inside hn, mul_le_mul_of_nonneg_right hchoose (abs_nonneg (f (i+w)))]

/-- Lemma 2 in V5, including the endpoints of the inner interval. -/
theorem lemma_two (hn : 2 ≤ n) (H : Normalized n f) {x : ℝ}
    (hx : 1 ≤ x) (hx' : x ≤ (n:ℝ)-1) : |f x| ≤ 13/15 := by
  by_cases hn' : n=2
  · subst n
    norm_num at hx'
    rw [le_antisymm hx' hx]
    have hu := H.node_bound (by decide) (i := 1) (by decide)
    norm_num at hu
    linarith
  have hn3 : 3 ≤ n := by omega
  let i := ⌊x⌋₊
  let w := x-(i:ℝ)
  have he : x = (i:ℝ)+w := by unfold w; ring
  have hw : 0 ≤ w := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hi : 0 < i := by
    have hu : x < (i:ℝ)+1 := Nat.lt_floor_add_one _
    by_contra! h
    have hz : i = 0 := by omega
    rw [hz, Nat.cast_zero] at hu
    linarith
  have hi' : i < n := by
    have h : (i:ℝ) < n := by linarith
    exact_mod_cast h
  by_cases hl : ((n:ℝ)+1)*w ≤ n-(i:ℝ)
  · rw [he]
    exact H.inside_cell hn3 hi hi' hw hl
  let j := n-i-1
  have hi1 : i+1 < n := by
    by_contra! hc
    have hi2 : i+1 = n := by omega
    have hc' : (i:ℝ)+1 = n := by exact_mod_cast hi2
    have hw0 : w = 0 := by linarith
    rw [hw0] at hl
    linarith
  have hj : (j:ℝ) = n-(i:ℝ)-1 := by
    unfold j
    rw [Nat.cast_sub (by omega : 1 ≤ n-i), Nat.cast_sub hi'.le, Nat.cast_one]
  have hw' : 0 ≤ 1-w := by
    have h : x < (i:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hb := H.reflect.inside_cell hn3 (by unfold j; omega : 0 < j) (by unfold j; omega)
    hw' (by linarith)
  rwa [show (n:ℝ)-(j+(1-w)) = x by linarith] at hb

theorem Peak.first_cell {x : ℝ} (H : Peak n f x) (hn : 2 ≤ n) : x < 1 := by
  by_contra! hx
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hh := lemma_two hn H.toNormalized hx (by linarith [H.loc.2])
  rw [H.value, abs_one] at hh
  norm_num at hh

end Whitney.Kryakin
