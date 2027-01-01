import Mathlib.Analysis.Complex.ExponentialBounds
import SendovSecond.Large7

/-! # The orders `n ≥ 300`, part 8: harmonic numbers and logarithms; the numerical constants.
-/

open Finset Set Polynomial
open scoped ENNReal
namespace Whitney.Second
open Kryakin

variable {n : ℕ}

theorem harm_sub_le_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    harmonicSum b - harmonicSum a ≤ Real.log ((b:ℝ)/a) := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  induction b, hab using Nat.le_induction with
  | base => simp [div_self ha'.ne']
  | succ b hab ih =>
    have hb : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    rw [harmonic_succ]
    have h := Real.one_sub_inv_le_log_of_pos (x := ((b:ℝ)+1)/b) (by positivity)
    have e : Real.log (((b+1 : ℕ):ℝ)/a) = Real.log ((b:ℝ)/a) + Real.log (((b:ℝ)+1)/b) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
    have e2 : 1 - (((b:ℝ)+1)/b)⁻¹ = 1/((b:ℝ)+1) := by
      field_simp
      ring
    rw [e]
    linarith

theorem log_le_harm_sub {a b : ℕ} (hab : a ≤ b) :
    Real.log (((b:ℝ)+1)/((a:ℝ)+1)) ≤ harmonicSum b - harmonicSum a := by
  induction b, hab using Nat.le_induction with
  | base =>
    have : (a:ℝ) + 1 ≠ 0 := by positivity
    simp [div_self this]
  | succ b hab ih =>
    rw [harmonic_succ]
    have h := Real.log_le_sub_one_of_pos (x := ((b:ℝ)+2)/((b:ℝ)+1)) (by positivity)
    have e : Real.log ((((b+1 : ℕ):ℝ)+1)/((a:ℝ)+1)) =
        Real.log (((b:ℝ)+1)/((a:ℝ)+1)) + Real.log (((b:ℝ)+2)/((b:ℝ)+1)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
      ring
    have e2 : ((b:ℝ)+2)/((b:ℝ)+1) - 1 = 1/((b:ℝ)+1) := by
      field_simp
      ring
    rw [e]
    linarith

/-- `2^j ≤ r^k` gives a lower bound of `log r`. -/
theorem log_ge_of_pow {r : ℝ} (j k : ℕ) (hk : 0 < k) (h : (2:ℝ)^j ≤ r^k) :
    (j:ℝ)/k * 0.6931 ≤ Real.log r := by
  have h1 := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at h1
  have h2 := Real.log_two_gt_d9
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [div_mul_eq_mul_div, div_le_iff₀ hk']
  have : (j:ℝ) * 0.6931 ≤ (j:ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg j)
  linarith

/-- The six differences of harmonic numbers used for `n ≥ 300`. -/
theorem harm_consts (hn : 300 ≤ n) :
    0.28 ≤ harmonicSum (n-1) - harmonicSum (n - n/4 - 1) ∧
    harmonicSum (n-1) - harmonicSum (n-1-(n-1)/2) ≤ 0.6932 ∧
    1.3 ≤ harmonicSum (n-1) - harmonicSum ((n-1)/2 - n/4) ∧
    harmonicSum (n-1) - harmonicSum ((n-1)/2) ≤ 0.697 ∧
    harmonicSum (n-1) - harmonicSum (n/4) ≤ 1.394 ∧
    1.3 ≤ harmonicSum (n-1) - harmonicSum (n/4+1) := by
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨k, hk⟩ : ∃ k, k = (n-1)/2 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = n/4 := ⟨_, rfl⟩
  rw [← hk, ← hl]
  have hl1 : 4*l ≤ n := by omega
  have hl2 : n ≤ 4*l + 3 := by omega
  have hk1 : 2*k + 1 ≤ n := by omega
  have hk2 : n ≤ 2*k + 2 := by omega
  have hl1' : 4*(l:ℝ) ≤ n := by exact_mod_cast hl1
  have hl2' : (n:ℝ) ≤ 4*l + 3 := by exact_mod_cast hl2
  have hk1' : 2*(k:ℝ) + 1 ≤ n := by exact_mod_cast hk1
  have hk2' : (n:ℝ) ≤ 2*k + 2 := by exact_mod_cast hk2
  have cN : ((n-1 : ℕ):ℝ) = (n:ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hlog2 := Real.log_two_lt_d9
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := log_le_harm_sub (a := n - l - 1) (b := n - 1) (by omega)
    have c1 : ((n - l - 1 : ℕ):ℝ) + 1 = (n:ℝ) - l := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [cN, c1, sub_add_cancel] at h
    have hr : (1200:ℝ)/903 ≤ (n:ℝ)/((n:ℝ) - l) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have h2 := Real.log_le_log (by norm_num) hr
    have h3 := log_ge_of_pow (r := 1200/903) 9 22 (by norm_num) (by norm_num)
    norm_num at h3
    linarith
  · have h := harm_sub_le_log (a := n - 1 - k) (b := n - 1) (by omega) (by omega)
    have c1 : ((n - 1 - k : ℕ):ℝ) = (n:ℝ) - 1 - k := by
      rw [Nat.cast_sub (by omega), cN]
    rw [cN, c1] at h
    have hr : ((n:ℝ) - 1)/((n:ℝ) - 1 - k) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h2 := Real.log_le_log (div_pos (by linarith) (by linarith)) hr
    linarith
  · have h := log_le_harm_sub (a := k - l) (b := n - 1) (by omega)
    have c1 : ((k - l : ℕ):ℝ) = (k:ℝ) - l := Nat.cast_sub (by omega)
    rw [cN, c1, sub_add_cancel] at h
    have hr : (1200:ℝ)/305 ≤ (n:ℝ)/((k:ℝ) - l + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have h2 := Real.log_le_log (by norm_num) hr
    have h3 := log_ge_of_pow (r := 1200/305) 17 9 (by norm_num) (by norm_num)
    norm_num at h3
    linarith
  · have h := harm_sub_le_log (a := k) (b := n - 1) (by omega) (by omega)
    rw [cN] at h
    have hkpos : (149:ℝ) ≤ k := by exact_mod_cast (show 149 ≤ k by omega)
    have hr : ((n:ℝ) - 1)/k ≤ 2 * (1 + 1/298) := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h2 := Real.log_le_log (div_pos (by linarith) (by linarith)) hr
    rw [Real.log_mul (by norm_num) (by norm_num)] at h2
    have h3 := Real.log_le_sub_one_of_pos (x := 1 + 1/298) (by norm_num)
    linarith
  · have h := harm_sub_le_log (a := l) (b := n - 1) (by omega) (by omega)
    rw [cN] at h
    have hlpos : (74:ℝ) ≤ l := by exact_mod_cast (show 74 ≤ l by omega)
    have hr : ((n:ℝ) - 1)/l ≤ 2 * (2 * (1 + 1/148)) := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h2 := Real.log_le_log (div_pos (by linarith) (by linarith)) hr
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)] at h2
    have h3 := Real.log_le_sub_one_of_pos (x := 1 + 1/148) (by norm_num)
    linarith
  · have h := log_le_harm_sub (a := l + 1) (b := n - 1) (by omega)
    rw [cN, sub_add_cancel] at h
    push_cast at h
    have hr : (1200:ℝ)/308 ≤ (n:ℝ)/((l:ℝ) + 1 + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have h2 := Real.log_le_log (by norm_num) hr
    have h3 := log_ge_of_pow (r := 1200/308) 17 9 (by norm_num) (by norm_num)
    norm_num at h3
    linarith

set_option maxRecDepth 100000 in
theorem H299_bounds : (6.27:ℝ) ≤ harmonicSum 299 ∧ harmonicSum 299 ≤ 6.28 := by
  have h1 := Hlo_le 299
  have h2 := le_Hhi 299
  have a1 : 627 * SC ≤ 100 * Hlo 299 := by decide +kernel
  have a2 : 100 * Hhi 299 ≤ 628 * SC := by decide +kernel
  have a1' : (627:ℝ) * SC ≤ 100 * (Hlo 299 : ℝ) := by exact_mod_cast a1
  have a2' : (100:ℝ) * (Hhi 299 : ℝ) ≤ 628 * SC := by exact_mod_cast a2
  have hS := SC_pos
  constructor <;> nlinarith

/-- `H_N (2 H_N + 3) ≤ 0.33 n` for `n ≥ 300`. -/
theorem harm_quad : ∀ n : ℕ, 300 ≤ n →
    harmonicSum (n-1) * (2 * harmonicSum (n-1) + 3) ≤ 0.33 * n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨h1, h2⟩ := H299_bounds
    norm_num
    nlinarith
  | succ n hn ih =>
    have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
    have hx0 := harm_nonneg (n-1)
    have e : harmonicSum (n + 1 - 1) = harmonicSum (n-1) + 1/(n:ℝ) := by
      have := harmonic_succ (n-1)
      rw [show n - 1 + 1 = n by omega] at this
      rw [Nat.add_sub_cancel, this]
      congr 2
      rw [Nat.cast_sub (by omega)]
      simp
    rw [e]
    set x := harmonicSum (n-1)
    have hx : x ≤ (n:ℝ)/20 := by
      by_contra hc
      push Not at hc
      nlinarith
    have hinv : (1:ℝ)/n ≤ 1/300 := one_div_le_one_div_of_le (by norm_num) hn'
    have hinv0 : (0:ℝ) < 1/n := by positivity
    have hxn : x * (1/(n:ℝ)) ≤ 1/20 := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]
      linarith
    push_cast
    nlinarith

end Whitney.Second
