import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The inequalities for third differences behind `W 3 ≤ 2 / 3`

A function `u` on `[0, 3]` with values in `[0, 4]` whose third differences are at most `3`
in absolute value cannot take the values `4, 0, 4, 0` at `0 < p < q < 3`.
The proof follows A. Solyanik, *On the third Whitney constant*, Zenodo (2026),
doi:10.5281/zenodo.25446132. It uses only the values of `u` at finitely many points.
-/

namespace Whitney

/-- `0 ≤ u ≤ 4` on `[0, 3]`, and inequality (1) of the paper holds for every arithmetic
progression `a, b, c, d` in `[0, 3]`, with a step of any sign. -/
structure ThirdBound (u : ℝ → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ t → t ≤ 3 → 0 ≤ u t
  le_four : ∀ t, 0 ≤ t → t ≤ 3 → u t ≤ 4
  four : ∀ a b c d, 0 ≤ a → a ≤ 3 → 0 ≤ d → d ≤ 3 → b - a = c - b → c - b = d - c →
    u c ≤ 1 + u b + (u d - u a) / 3

namespace ThirdBound

variable {u : ℝ → ℝ} {p q : ℝ}

/-- The reflection `u(t) ↦ 4 - u(3 - t)`. -/
theorem reflect (H : ThirdBound u) : ThirdBound fun t => 4 - u (3 - t) where
  nonneg t h0 h3 := by linarith [H.le_four (3 - t) (by linarith) (by linarith)]
  le_four t h0 h3 := by linarith [H.nonneg (3 - t) (by linarith) (by linarith)]
  four a b c d ha ha3 hd hd3 h1 h2 := by
    have := H.four (3 - d) (3 - c) (3 - b) (3 - a) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    linarith

/-- Whitney's doubling: `4 u(x) ≤ u(2x)` at the points `x = 2 ^ k p`. -/
theorem double (H : ThirdBound u) (h0 : u 0 = 4) (hp : 0 < p) (hup : u p = 0) (k : ℕ) :
    2 * (2 ^ k * p) ≤ 3 → 4 * u (2 ^ k * p) ≤ u (2 * (2 ^ k * p)) := by
  induction k with
  | zero =>
    intro h
    simp only [pow_zero, one_mul] at h ⊢
    rw [hup]
    linarith [H.nonneg (2 * p) (by linarith) h]
  | succ k ih =>
    intro h
    have hy : 0 < 2 ^ k * p := by positivity
    have e : (2 : ℝ) ^ (k + 1) * p = 2 * (2 ^ k * p) := by ring
    rw [e] at h ⊢
    set y := 2 ^ k * p
    have h1 := ih (by linarith)
    have h2 := H.four 0 y (2 * y) (3 * y) le_rfl (by norm_num) (by linarith) (by linarith)
      (by ring) (by ring)
    have h3 := H.four y (2 * y) (3 * y) (2 * (2 * y)) (by linarith) (by linarith) (by linarith)
      (by linarith) (by ring) (by ring)
    linarith

/-- Inequalities (3) of the paper. -/
theorem small (H : ThirdBound u) (h0 : u 0 = 4) (hp : 0 < p) (hup : u p = 0) (k : ℕ)
    (hx : 2 ^ k * p ≤ 1) :
    u (2 ^ k * p) ≤ 1 / 3 ∧ 4 * u (2 ^ k * p) ≤ u (2 * (2 ^ k * p)) ∧
      u (2 * (2 ^ k * p)) ≤ 4 / 3 ∧ 1 + 9 * u (2 ^ k * p) ≤ u (3 * (2 ^ k * p)) := by
  have hy : 0 < 2 ^ k * p := by positivity
  have h1 := H.double h0 hp hup k (by linarith)
  set y := 2 ^ k * p
  have h2 := H.four 0 y (2 * y) (3 * y) le_rfl (by norm_num) (by linarith) (by linarith)
    (by ring) (by ring)
  have h3 := H.le_four (3 * y) (by linarith) (by linarith)
  exact ⟨by linarith, h1, by linarith, by linarith⟩

/-- The point `q` lies to the right of `2`. -/
theorem two_lt (H : ThirdBound u) (h0 : u 0 = 4) (hp : 0 < p) (hup : u p = 0)
    (hpq : p < q) (huq : u q = 4) : 2 < q := by
  by_contra hq
  have hq2 : q ≤ 2 := not_lt.mp hq
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (x := q / p) (y := 2)
    ((one_le_div hp).mpr hpq.le) one_lt_two
  rw [le_div_iff₀ hp] at hk1
  rw [div_lt_iff₀ hp] at hk2
  have hy : u (2 ^ k * p) ≤ 4 / 3 := by
    cases k with
    | zero => rw [pow_zero, one_mul, hup]; norm_num
    | succ k =>
      have e : (2 : ℝ) ^ (k + 1) * p = 2 * (2 ^ k * p) := by ring
      rw [e] at hk1 ⊢
      exact (H.small h0 hp hup k (by linarith)).2.2.1
  have e : (2 : ℝ) ^ (k + 1) * p = 2 * (2 ^ k * p) := by ring
  rw [e] at hk2
  set y := 2 ^ k * p
  have h1 := H.four (2 * y - q) y q (2 * q - y) (by linarith) (by linarith) (by linarith)
    (by linarith) (by ring) (by ring)
  have h2 := H.nonneg (2 * y - q) (by linarith) (by linarith)
  have h3 := H.le_four (2 * q - y) (by linarith) (by linarith)
  linarith

/-- The main case of the proof, `u(1) ≥ 13/6`. -/
theorem false_of_large (H : ThirdBound u) (h0 : u 0 = 4) (hp : 0 < p) (hp1 : p < 1)
    (hup : u p = 0) (h3 : u 3 = 0) (h1 : 13 / 6 ≤ u 1) : False := by
  obtain ⟨k, hx1, hx2⟩ : ∃ k : ℕ, 1 / 2 ≤ 2 ^ k * p ∧ 2 ^ k * p < 1 := by
    rcases le_or_gt (1 / 2) p with h | h
    · exact ⟨0, by simpa using h, by simpa using hp1⟩
    · obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (x := 1 / (2 * p)) (y := 2)
        ((one_le_div (by linarith)).mpr (by linarith)) one_lt_two
      rw [le_div_iff₀ (by linarith)] at hk1
      rw [div_lt_iff₀ (by linarith)] at hk2
      have e : (2 : ℝ) ^ (k + 1) * p = 2 * (2 ^ k * p) := by ring
      rcases lt_or_eq_of_le hk1 with hk | hk
      · exact ⟨k + 1, by linarith, by rw [e]; linarith⟩
      · exact ⟨k, by linarith, by linarith⟩
  obtain ⟨s1, s2, s3, s4⟩ := H.small h0 hp hup k hx2.le
  set x := 2 ^ k * p
  have a1 := H.four 0 1 2 3 le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
  have a2 := H.four (2 * x - 1) x 1 (2 - x) (by linarith) (by linarith) (by linarith)
    (by linarith) (by ring) (by ring)
  have a3 := H.nonneg (2 * x - 1) (by linarith) (by linarith)
  have a4 := H.le_four (2 - x) (by linarith) (by linarith)
  -- inequality (4) of the paper
  have b1 : 7 / 2 - 3 * u x ≤ u (2 - x) := by linarith
  have b2 : u 2 ≤ 7 / 3 := by linarith
  rcases le_or_gt (2 / 3) x with hx | hx
  · have c1 := H.four (3 * x - 2) x (2 - x) (4 - 3 * x) (by linarith) (by linarith)
      (by linarith) (by linarith) (by ring) (by ring)
    have c2 := H.nonneg (3 * x - 2) (by linarith) (by linarith)
    have c3 := H.four (3 * x) 2 (4 - 3 * x) (6 - 6 * x) (by linarith) (by linarith)
      (by linarith) (by linarith) (by ring) (by ring)
    have c4 := H.le_four (6 - 6 * x) (by linarith) (by linarith)
    linarith
  · have c1 := H.four (5 * x - 2) (2 * x) (2 - x) (4 - 4 * x) (by linarith) (by linarith)
      (by linarith) (by linarith) (by ring) (by ring)
    have c2 := H.nonneg (5 * x - 2) (by linarith) (by linarith)
    have c3 := H.le_four (4 - 4 * x) (by linarith) (by linarith)
    have d1 := H.four 0 x (2 * x) (3 * x) le_rfl (by norm_num) (by linarith) (by linarith)
      (by ring) (by ring)
    have d2 := H.four 0 (3 * x / 2) (3 * x) (9 * x / 2) le_rfl (by norm_num) (by linarith)
      (by linarith) (by ring) (by ring)
    have d3 := H.le_four (9 * x / 2) (by linarith) (by linarith)
    have d4 := H.four (x / 2) x (3 * x / 2) (2 * x) (by linarith) (by linarith) (by linarith)
      (by linarith) (by ring) (by ring)
    have d5 := H.nonneg (x / 2) (by linarith) (by linarith)
    linarith

/-- The values `4, 0, 4, 0` are impossible. -/
theorem false_of_alternation (H : ThirdBound u) (hp : 0 < p) (hpq : p < q) (hq : q < 3)
    (h0 : u 0 = 4) (hup : u p = 0) (huq : u q = 4) (h3 : u 3 = 0) : False := by
  have hq2 := H.two_lt h0 hp hup hpq huq
  have hp1 : 2 < 3 - p := H.reflect.two_lt (p := 3 - q) (q := 3 - p) (by simp [h3])
    (by linarith) (by simp [huq]) (by linarith) (by simp [hup])
  have a1 := H.four 0 1 2 3 le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
  rcases le_or_gt (13 / 6) (u 1) with h | h
  · exact H.false_of_large h0 hp (by linarith) hup h3 h
  · refine H.reflect.false_of_large (p := 3 - q) (by simp [h3]) (by linarith) (by linarith)
      (by simp [huq]) (by simp [h0]) ?_
    have e : (3 : ℝ) - 1 = 2 := by norm_num
    simp only [e]
    linarith

end ThirdBound

end Whitney
