import SendovSecond.Explicit

/-! # The orders two and three, and the ends of the interval for the order four.

Identities between differences of `e = f - L_n[f]` on `[0,1]` and a point of maximum of `|e|`.
No interpolation in the mean is used here.  Note: Section 9. -/

open Finset Set Polynomial
open scoped ENNReal
namespace Sendov

/-- What is used about `e = f - L_n[f]`: the `n`th differences are at most `ω`, `e` is zero at
the points `m/(n-1)`, and `|e| ≤ M` on `[0,1]`. -/
structure SmallErr (n : ℕ) (e : ℝ → ℝ) (ω M : ℝ) : Prop where
  step : ∀ x h : ℝ, 0 < h → 0 ≤ x → x + n * h ≤ 1 → |diff n h e x| ≤ ω
  zero : ∀ m : ℕ, m < n → e ((m : ℝ) / ((n : ℝ) - 1)) = 0
  bound : ∀ x ∈ Icc (0 : ℝ) 1, |e x| ≤ M

section general

variable {n : ℕ} {e : ℝ → ℝ} {ω M : ℝ}

theorem SmallErr.omega_nonneg (hn : 0 < n) (E : SmallErr n e ω M) : 0 ≤ ω := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (abs_nonneg _).trans (E.step 0 (1 / n) (by positivity) le_rfl ?_)
  rw [zero_add, mul_one_div, div_self h0.ne']

/-- The function `e(1-x)` has the same properties. -/
theorem SmallErr.reflect (hn : 2 ≤ n) (E : SmallErr n e ω M) :
    SmallErr n (fun t => e (1 - t)) ω M := by
  refine ⟨fun x h hh hx hx' => ?_, fun m hm => ?_, fun x hx => ?_⟩
  · have e1 : diff n h (fun t => e (1 - t)) x = diff n (-h) e (1 - x) := by
      unfold diff
      refine sum_congr rfl fun j _ => ?_
      change (-1 : ℝ) ^ j * (n.choose j : ℝ) * e (1 - (x + j * h)) = _
      rw [show (1 : ℝ) - (x + j * h) = 1 - x + j * -h by ring]
    have e2 := diff_reverse n h e (1 - x - n * h)
    rw [show (1 : ℝ) - x - n * h + n * h = 1 - x by ring] at e2
    have e3 : |diff n (-h) e (1 - x)| = |diff n h e (1 - x - n * h)| := by
      rw [e2, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [e1, e3]
    exact E.step _ h hh (by linarith) (by linarith)
  · have h2 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h1 : (1 : ℝ) - (m : ℝ) / ((n : ℝ) - 1) = ((n - 1 - m : ℕ) : ℝ) / ((n : ℝ) - 1) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      field_simp
      push_cast
      ring
    show e (1 - (m : ℝ) / ((n : ℝ) - 1)) = 0
    rw [h1]
    exact E.zero _ (by omega)
  · exact E.bound _ ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- A bound that holds at every point of maximum of `|e|` holds everywhere. -/
theorem max_principle (hc : ContinuousOn e (Icc 0 1)) {K : ℝ}
    (H : ∀ M : ℝ, (∀ x ∈ Icc (0 : ℝ) 1, |e x| ≤ M) → ∀ x ∈ Icc (0 : ℝ) 1, |e x| = M → M ≤ K) :
    ∀ x ∈ Icc (0 : ℝ) 1, |e x| ≤ K := by
  obtain ⟨x0, hx0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc.abs
  have hmax' := isMaxOn_iff.mp hmax
  intro x hx
  exact (hmax' x hx).trans (H _ hmax' x0 hx0 rfl)

/-- `e = f - L_n[f]` has the properties of `SmallErr`. -/
theorem smallErr_interp (hn : 2 ≤ n) {f : ℝ → ℝ} (hω : BoundsDiffs n f ω)
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, |f x - (interp n f).eval x| ≤ M) :
    SmallErr n (fun x => f x - (interp n f).eval x) ω M := by
  refine ⟨fun x h hh hx hx' => ?_, fun m hm => ?_, hM⟩
  · rw [diff_sub, diff_poly (interp_degree hn f), sub_zero]
    exact hω x h hh hx hx'
  · show f _ - (interp n f).eval _ = 0
    rw [interp_eval hn hm, sub_self]

/-- A pointwise bound `|f - L_n[f]| ≤ K ω` for every bound `ω` of the differences gives
`IsInterpBound`. -/
theorem isInterpBound_of_pointwise {K : ℝ} (hK : 0 ≤ K)
    (H : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → ∀ ω : ℝ, BoundsDiffs n f ω →
      ∀ x ∈ Icc (0 : ℝ) 1, |f x - (interp n f).eval x| ≤ K * ω) :
    IsInterpBound n (ENNReal.ofReal K) := by
  intro f hf
  refine iSup₂_le fun x hx => ?_
  have h := H f hf _ (bounds_modulus hf) x hx
  rw [Real.eNorm_eq_ofReal_abs]
  refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_toReal (modulus_finite hf)]

end general

variable {e : ℝ → ℝ} {ω M : ℝ}

theorem diff_two_eq (h x : ℝ) (e : ℝ → ℝ) :
    diff 2 h e x = e x - 2 * e (x + h) + e (x + 2 * h) := by
  simp [diff, Finset.sum_range_succ]
  ring

theorem diff_three_eq (h x : ℝ) (e : ℝ → ℝ) :
    diff 3 h e x = e x - 3 * e (x + h) + 3 * e (x + 2 * h) - e (x + 3 * h) := by
  simp [diff, Finset.sum_range_succ, Nat.choose]
  ring

theorem diff_four_eq (h x : ℝ) (e : ℝ → ℝ) :
    diff 4 h e x = e x - 4 * e (x + h) + 6 * e (x + 2 * h) - 4 * e (x + 3 * h) + e (x + 4 * h) := by
  simp [diff, Finset.sum_range_succ, Nat.choose]
  ring

/-- The value of `e` at the point `k x`. -/
def pt (e : ℝ → ℝ) (x : ℝ) (k : ℕ) : ℝ := e ((k : ℝ) * x)

theorem pt_zero (e : ℝ → ℝ) (x : ℝ) : pt e x 0 = e 0 := by simp [pt]

theorem pt_one (e : ℝ → ℝ) (x : ℝ) : pt e x 1 = e x := by simp [pt]

theorem pt_bound {n : ℕ} (E : SmallErr n e ω M) {x : ℝ} (hx : 0 ≤ x) {k : ℕ}
    (hk : (k : ℝ) * x ≤ 1) : |pt e x k| ≤ M :=
  E.bound _ ⟨by positivity, hk⟩

/-! ## The order two -/

/-- (9.1): `D_x e(0) = -2 e(x) + e(2x)`. -/
theorem two_end (E : SmallErr 2 e ω M) {x : ℝ} (hx : 0 < x) (hx' : 2 * x ≤ 1) :
    2 * |e x| ≤ ω + M := by
  have d := E.step 0 x hx le_rfl (by push_cast; linarith)
  have z := E.zero 0 (by norm_num)
  have b := E.bound (2 * x) ⟨by linarith, hx'⟩
  rw [diff_two_eq] at d
  simp only [zero_add, Nat.cast_zero, zero_div] at d z
  rw [z] at d
  rw [abs_le] at d b
  have h2 : |e x| ≤ (ω + M) / 2 := by
    rw [abs_le]
    constructor <;> linarith [d.1, d.2, b.1, b.2]
  linarith

/-- The order two at a point of maximum. -/
theorem two_max (E : SmallErr 2 e ω M) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (h : |e x| = M) :
    M ≤ ω := by
  have hω := E.omega_nonneg (by norm_num)
  have key : ∀ {e : ℝ → ℝ}, SmallErr 2 e ω M → ∀ {x : ℝ}, 0 ≤ x → 2 * x ≤ 1 → |e x| = M →
      M ≤ ω := by
    intro e E x h0 h1 h
    rcases h0.eq_or_lt with h2 | h2
    · have z := E.zero 0 (by norm_num)
      simp only [Nat.cast_zero, zero_div] at z
      rw [← h2, z, abs_zero] at h
      linarith
    · have := two_end E h2 h1
      rw [h] at this
      linarith
  rcases le_total (2 * x) 1 with h1 | h1
  · exact key E hx.1 h1 h
  · refine key (E.reflect le_rfl) (x := 1 - x) (by linarith [hx.2]) (by linarith) ?_
    show |e (1 - (1 - x))| = M
    rw [sub_sub_cancel, h]

/-- `|f - L_2[f]| ≤ ω` on `[0,1]` if `ω` bounds the second differences of `f`. -/
theorem order_two_interp {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {ω : ℝ}
    (hω : BoundsDiffs 2 f ω) : ∀ x ∈ Icc (0 : ℝ) 1, |f x - (interp 2 f).eval x| ≤ ω := by
  have hc : ContinuousOn (fun x => f x - (interp 2 f).eval x) (Icc 0 1) :=
    hf.sub (interp 2 f).continuous.continuousOn
  exact max_principle hc fun M hM x0 hx0 h0 => two_max (smallErr_interp le_rfl hω hM) hx0 h0

/-! ## The order three -/

theorem three_step (E : SmallErr 3 e ω M) {x : ℝ} (hx : 0 < x) (a b : ℕ) (hb : 0 < b)
    (hab : ((a + 3 * b : ℕ) : ℝ) * x ≤ 1) :
    |pt e x a - 3 * pt e x (a + b) + 3 * pt e x (a + 2 * b) - pt e x (a + 3 * b)| ≤ ω := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h := E.step ((a : ℝ) * x) ((b : ℝ) * x) (by positivity) (by positivity)
    (by push_cast at hab ⊢; linarith)
  rw [diff_three_eq] at h
  have e1 : ((a + b : ℕ) : ℝ) * x = (a : ℝ) * x + (b : ℝ) * x := by push_cast; ring
  have e2 : ((a + 2 * b : ℕ) : ℝ) * x = (a : ℝ) * x + 2 * ((b : ℝ) * x) := by push_cast; ring
  have e3 : ((a + 3 * b : ℕ) : ℝ) * x = (a : ℝ) * x + 3 * ((b : ℝ) * x) := by push_cast; ring
  unfold pt
  rw [e1, e2, e3]
  exact h

/-- (9.2) and (9.5): `|e(x)| ≤ (ω + M)/2` for `1/4 ≤ x ≤ 1/2`. -/
theorem three_mid (E : SmallErr 3 e ω M) {x : ℝ} (hx : 1 / 4 ≤ x) (hx' : x ≤ 1 / 2) :
    2 * |e x| ≤ ω + M := by
  have hω := E.omega_nonneg (by norm_num)
  have hM : 0 ≤ M := (abs_nonneg _).trans (E.bound 0 ⟨le_rfl, zero_le_one⟩)
  have z : e (1 / 2) = 0 := by
    have := E.zero 1 (by norm_num)
    norm_num at this
    exact this
  rcases hx'.eq_or_lt with h | h
  · rw [h, z, abs_zero]
    linarith
  · have d1 := E.step (2 * x - 1 / 2) (1 / 2 - x) (by linarith) (by linarith)
      (by push_cast; linarith)
    have d2 := E.step x (1 / 2 - x) (by linarith) (by linarith) (by push_cast; linarith)
    rw [diff_three_eq] at d1 d2
    rw [show 2 * x - 1 / 2 + (1 / 2 - x) = x by ring,
      show 2 * x - 1 / 2 + 2 * (1 / 2 - x) = 1 / 2 by ring,
      show 2 * x - 1 / 2 + 3 * (1 / 2 - x) = 1 - x by ring, z] at d1
    rw [show x + (1 / 2 - x) = 1 / 2 by ring, show x + 2 * (1 / 2 - x) = 1 - x by ring,
      show x + 3 * (1 / 2 - x) = 3 / 2 - 2 * x by ring, z] at d2
    have b1 := E.bound (2 * x - 1 / 2) ⟨by linarith, by linarith⟩
    have b2 := E.bound (3 / 2 - 2 * x) ⟨by linarith, by linarith⟩
    rw [abs_le] at d1 d2 b1 b2
    have h2 : |e x| ≤ (ω + M) / 2 := by
      rw [abs_le]
      constructor <;> linarith [d1.1, d1.2, d2.1, d2.2, b1.1, b1.2, b2.1, b2.2]
    linarith

/-- (9.3): `8 |e(x)| ≤ 4 ω + 6 |e(2x)| + |e(4x)|` for `0 < x ≤ 1/4`. -/
theorem three_quarter (E : SmallErr 3 e ω M) {x : ℝ} (hx : 0 < x) (hx' : 4 * x ≤ 1) :
    8 * |e x| ≤ 4 * ω + 6 * |e (2 * x)| + M := by
  have d1 : |pt e x 0 - 3 * pt e x 1 + 3 * pt e x 2 - pt e x 3| ≤ ω :=
    three_step E hx 0 1 (by norm_num) (by push_cast; linarith)
  have d2 : |pt e x 1 - 3 * pt e x 2 + 3 * pt e x 3 - pt e x 4| ≤ ω :=
    three_step E hx 1 1 (by norm_num) (by push_cast; linarith)
  have b4 : |pt e x 4| ≤ M := pt_bound E hx.le (by push_cast; linarith)
  have z : pt e x 0 = 0 := by
    rw [pt_zero]
    simpa using E.zero 0 (by norm_num)
  have e2 : e (2 * x) = pt e x 2 := by simp [pt]
  rw [← pt_one e x, e2]
  have a2 := abs_le.mp (le_refl |pt e x 2|)
  rw [abs_le] at d1 d2 b4
  have h2 : |pt e x 1| ≤ (4 * ω + 6 * |pt e x 2| + M) / 8 := by
    rw [abs_le]
    constructor <;> linarith [d1.1, d1.2, d2.1, d2.2, b4.1, b4.2, a2.1, a2.2]
  linarith

/-- (9.4): `24 |e(x)| ≤ 13 ω + 16 M` for `0 < x ≤ 1/6`. -/
theorem three_sixth (E : SmallErr 3 e ω M) {x : ℝ} (hx : 0 < x) (hx' : 6 * x ≤ 1) :
    24 * |e x| ≤ 13 * ω + 16 * M := by
  have d1 : |pt e x 0 - 3 * pt e x 1 + 3 * pt e x 2 - pt e x 3| ≤ ω :=
    three_step E hx 0 1 (by norm_num) (by push_cast; linarith)
  have d2 : |pt e x 1 - 3 * pt e x 2 + 3 * pt e x 3 - pt e x 4| ≤ ω :=
    three_step E hx 1 1 (by norm_num) (by push_cast; linarith)
  have d3 : |pt e x 0 - 3 * pt e x 2 + 3 * pt e x 4 - pt e x 6| ≤ ω :=
    three_step E hx 0 2 (by norm_num) (by push_cast; linarith)
  have b2 : |pt e x 2| ≤ M := pt_bound E hx.le (by push_cast; linarith)
  have b6 : |pt e x 6| ≤ M := pt_bound E hx.le (by push_cast; linarith)
  have z : pt e x 0 = 0 := by
    rw [pt_zero]
    simpa using E.zero 0 (by norm_num)
  rw [← pt_one e x]
  rw [abs_le] at d1 d2 d3 b2 b6
  have h2 : |pt e x 1| ≤ (13 * ω + 16 * M) / 24 := by
    rw [abs_le]
    constructor <;>
      linarith [d1.1, d1.2, d2.1, d2.2, d3.1, d3.2, b2.1, b2.2, b6.1, b6.2]
  linarith

/-- The order three at a point of maximum. -/
theorem three_max (E : SmallErr 3 e ω M) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (h : |e x| = M) :
    M ≤ 7 / 4 * ω := by
  have hω := E.omega_nonneg (by norm_num)
  have key : ∀ {e : ℝ → ℝ}, SmallErr 3 e ω M → ∀ {x : ℝ}, 0 ≤ x → 2 * x ≤ 1 → |e x| = M →
      M ≤ 7 / 4 * ω := by
    intro e E x h0 h1 h
    rcases h0.eq_or_lt with h2 | h2
    · have z := E.zero 0 (by norm_num)
      simp only [Nat.cast_zero, zero_div] at z
      rw [← h2, z, abs_zero] at h
      linarith
    · rcases le_or_gt (6 * x) 1 with h3 | h3
      · have := three_sixth E h2 h3
        rw [h] at this
        linarith
      · rcases lt_or_ge (4 * x) 1 with h4 | h4
        · have a := three_quarter E h2 h4.le
          have b := three_mid E (x := 2 * x) (by linarith) (by linarith)
          rw [h] at a
          linarith
        · have := three_mid E (x := x) (by linarith) (by linarith)
          rw [h] at this
          linarith
  rcases le_total (2 * x) 1 with h1 | h1
  · exact key E hx.1 h1 h
  · refine key (E.reflect (by norm_num)) (x := 1 - x) (by linarith [hx.2]) (by linarith) ?_
    show |e (1 - (1 - x))| = M
    rw [sub_sub_cancel, h]

/-- `|f - L_3[f]| ≤ (7/4) ω` on `[0,1]` if `ω` bounds the third differences of `f`. -/
theorem order_three_interp {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {ω : ℝ}
    (hω : BoundsDiffs 3 f ω) :
    ∀ x ∈ Icc (0 : ℝ) 1, |f x - (interp 3 f).eval x| ≤ 7 / 4 * ω := by
  have hc : ContinuousOn (fun x => f x - (interp 3 f).eval x) (Icc 0 1) :=
    hf.sub (interp 3 f).continuous.continuousOn
  exact max_principle hc fun M hM x0 hx0 h0 =>
    three_max (smallErr_interp (by norm_num) hω hM) hx0 h0

/-! ## The order four near the ends -/

theorem four_step (hω : BoundsDiffs 4 e ω) {x : ℝ} (hx : 0 < x) (a b : ℕ) (hb : 0 < b)
    (hab : ((a + 4 * b : ℕ) : ℝ) * x ≤ 1) :
    |pt e x a - 4 * pt e x (a + b) + 6 * pt e x (a + 2 * b) - 4 * pt e x (a + 3 * b)
      + pt e x (a + 4 * b)| ≤ ω := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h : |diff 4 ((b : ℝ) * x) e ((a : ℝ) * x)| ≤ ω :=
    hω ((a : ℝ) * x) ((b : ℝ) * x) (by positivity) (by positivity)
      (by push_cast at hab ⊢; linarith)
  rw [diff_four_eq] at h
  have e1 : ((a + b : ℕ) : ℝ) * x = (a : ℝ) * x + (b : ℝ) * x := by push_cast; ring
  have e2 : ((a + 2 * b : ℕ) : ℝ) * x = (a : ℝ) * x + 2 * ((b : ℝ) * x) := by push_cast; ring
  have e3 : ((a + 3 * b : ℕ) : ℝ) * x = (a : ℝ) * x + 3 * ((b : ℝ) * x) := by push_cast; ring
  have e4 : ((a + 4 * b : ℕ) : ℝ) * x = (a : ℝ) * x + 4 * ((b : ℝ) * x) := by push_cast; ring
  unfold pt
  rw [e1, e2, e3, e4]
  exact h

/-- The identity (9.6) on the points `kx`, `0 ≤ k ≤ 20`:
`87 |e(x)| ≤ 67 ω + 53 M` for `0 < x ≤ 1/20`.  Only `e(0) = 0`, the bound of the fourth
differences and `|e| ≤ M` are used. -/
theorem four_near_zero (hω : BoundsDiffs 4 e ω) (h0 : e 0 = 0)
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, |e t| ≤ M) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 20) :
    87 * |e x| ≤ 67 * ω + 53 * M := by
  have hb : ∀ k : ℕ, (k : ℝ) * x ≤ 1 → |pt e x k| ≤ M := fun k hk => hM _ ⟨by positivity, hk⟩
  have d1 : |pt e x 0 - 4 * pt e x 1 + 6 * pt e x 2 - 4 * pt e x 3 + pt e x 4| ≤ ω :=
    four_step hω hx 0 1 (by norm_num) (by push_cast; linarith)
  have d2 : |pt e x 1 - 4 * pt e x 2 + 6 * pt e x 3 - 4 * pt e x 4 + pt e x 5| ≤ ω :=
    four_step hω hx 1 1 (by norm_num) (by push_cast; linarith)
  have d3 : |pt e x 4 - 4 * pt e x 5 + 6 * pt e x 6 - 4 * pt e x 7 + pt e x 8| ≤ ω :=
    four_step hω hx 4 1 (by norm_num) (by push_cast; linarith)
  have d4 : |pt e x 6 - 4 * pt e x 7 + 6 * pt e x 8 - 4 * pt e x 9 + pt e x 10| ≤ ω :=
    four_step hω hx 6 1 (by norm_num) (by push_cast; linarith)
  have d5 : |pt e x 0 - 4 * pt e x 2 + 6 * pt e x 4 - 4 * pt e x 6 + pt e x 8| ≤ ω :=
    four_step hω hx 0 2 (by norm_num) (by push_cast; linarith)
  have d6 : |pt e x 1 - 4 * pt e x 3 + 6 * pt e x 5 - 4 * pt e x 7 + pt e x 9| ≤ ω :=
    four_step hω hx 1 2 (by norm_num) (by push_cast; linarith)
  have d7 : |pt e x 2 - 4 * pt e x 4 + 6 * pt e x 6 - 4 * pt e x 8 + pt e x 10| ≤ ω :=
    four_step hω hx 2 2 (by norm_num) (by push_cast; linarith)
  have d8 : |pt e x 0 - 4 * pt e x 3 + 6 * pt e x 6 - 4 * pt e x 9 + pt e x 12| ≤ ω :=
    four_step hω hx 0 3 (by norm_num) (by push_cast; linarith)
  have d9 : |pt e x 0 - 4 * pt e x 4 + 6 * pt e x 8 - 4 * pt e x 12 + pt e x 16| ≤ ω :=
    four_step hω hx 0 4 (by norm_num) (by push_cast; linarith)
  have d10 : |pt e x 4 - 4 * pt e x 8 + 6 * pt e x 12 - 4 * pt e x 16 + pt e x 20| ≤ ω :=
    four_step hω hx 4 4 (by norm_num) (by push_cast; linarith)
  have b2 : |pt e x 2| ≤ M := hb 2 (by push_cast; linarith)
  have b4 : |pt e x 4| ≤ M := hb 4 (by push_cast; linarith)
  have b8 : |pt e x 8| ≤ M := hb 8 (by push_cast; linarith)
  have b9 : |pt e x 9| ≤ M := hb 9 (by push_cast; linarith)
  have b16 : |pt e x 16| ≤ M := hb 16 (by push_cast; linarith)
  have b20 : |pt e x 20| ≤ M := hb 20 (by push_cast; linarith)
  have z : pt e x 0 = 0 := by rw [pt_zero, h0]
  rw [← pt_one e x]
  rw [abs_le] at d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 b2 b4 b8 b9 b16 b20
  have h2 : |pt e x 1| ≤ (67 * ω + 53 * M) / 87 := by
    rw [abs_le]
    constructor
    · linarith [d1.2, d2.2, d3.2, d4.1, d5.2, d6.1, d7.2, d8.2, d9.2, d10.2,
        b2.1, b4.1, b8.1, b9.2, b16.2, b20.1]
    · linarith [d1.1, d2.1, d3.1, d4.2, d5.1, d6.2, d7.1, d8.1, d9.1, d10.1,
        b2.2, b4.2, b8.2, b9.1, b16.1, b20.2]
  linarith

theorem four_end (E : SmallErr 4 e ω M) {x : ℝ} (hx : 0 < x) (hx' : 20 * x ≤ 1) :
    87 * |e x| ≤ 67 * ω + 53 * M :=
  four_near_zero E.step (by simpa using E.zero 0 (by norm_num)) E.bound hx (by linarith)

/-- The order four at a point of maximum that is closer than `1/20` to an end of `[0,1]`. -/
theorem four_max (E : SmallErr 4 e ω M) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hx' : 20 * x ≤ 1 ∨ 19 ≤ 20 * x) (h : |e x| = M) : M ≤ 67 / 34 * ω := by
  have key : ∀ {e : ℝ → ℝ}, SmallErr 4 e ω M → ∀ {x : ℝ}, 0 ≤ x → 20 * x ≤ 1 → |e x| = M →
      M ≤ 67 / 34 * ω := by
    intro e E x h0 h1 h
    have hω := E.omega_nonneg (by norm_num)
    rcases h0.eq_or_lt with h2 | h2
    · have z := E.zero 0 (by norm_num)
      simp only [Nat.cast_zero, zero_div] at z
      rw [← h2, z, abs_zero] at h
      linarith
    · have := four_end E h2 h1
      rw [h] at this
      linarith
  rcases hx' with h1 | h1
  · exact key E hx.1 h1 h
  · refine key (E.reflect (by norm_num)) (x := 1 - x) (by linarith [hx.2]) (by linarith) ?_
    show |e (1 - (1 - x))| = M
    rw [sub_sub_cancel, h]

/-- The order four: if `|f - L_4[f]| ≤ 2 ω` on `[1/20, 19/20]`, then on all of `[0,1]`. -/
theorem order_four_ends {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {ω : ℝ}
    (hω : BoundsDiffs 4 f ω)
    (hmid : ∀ x ∈ Icc (1 / 20 : ℝ) (19 / 20), |f x - (interp 4 f).eval x| ≤ 2 * ω) :
    ∀ x ∈ Icc (0 : ℝ) 1, |f x - (interp 4 f).eval x| ≤ 2 * ω := by
  have hc : ContinuousOn (fun x => f x - (interp 4 f).eval x) (Icc 0 1) :=
    hf.sub (interp 4 f).continuous.continuousOn
  refine max_principle hc fun M hM x0 hx0 h0 => ?_
  have E := smallErr_interp (by norm_num) hω hM
  have hω0 := E.omega_nonneg (by norm_num)
  by_cases hc' : 20 * x0 ≤ 1 ∨ 19 ≤ 20 * x0
  · have := four_max E hx0 hc' h0
    linarith
  · push Not at hc'
    rw [← h0]
    exact hmid x0 ⟨by linarith [hc'.1], by linarith [hc'.2]⟩

/-! ## The forms used in the assembly -/

theorem order2_point {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) {ω : ℝ}
    (hω : BoundsDiffs 2 f ω) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |f x - (interp 2 f).eval x| ≤ 2 * ω := by
  have h1 := order_two_interp hf hω x hx
  have h2 := bounds_nonneg (by norm_num) hω
  linarith

theorem order3_point {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) {ω : ℝ}
    (hω : BoundsDiffs 3 f ω) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |f x - (interp 3 f).eval x| ≤ 2 * ω := by
  have h1 := order_three_interp hf hω x hx
  have h2 := bounds_nonneg (by norm_num) hω
  linarith

/-! ## The statements with the modulus -/

/-- `‖f - L_2[f]‖ ≤ ω_2(f)`, that is, `W'_2 ≤ 1`. -/
theorem isInterpBound_two : IsInterpBound 2 1 := by
  have h := isInterpBound_of_pointwise (n := 2) zero_le_one
    fun f hf ω hω x hx => by simpa using order_two_interp hf hω x hx
  simpa using h

/-- `‖f - L_3[f]‖ ≤ 2 ω_3(f)` (the proof gives the constant `7/4`). -/
theorem isInterpBound_three : IsInterpBound 3 2 := by
  have h := isInterpBound_of_pointwise (n := 3) zero_le_two
    fun f hf ω hω x hx => (order_three_interp hf hω x hx).trans (by
      have := bounds_nonneg (by norm_num) hω
      linarith)
  simpa using h

end Sendov
