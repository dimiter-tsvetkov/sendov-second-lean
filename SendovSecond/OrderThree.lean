import SendovSecond.Lemma4

/-! # The order three (Section 5): `β_1 = 23/24`.
Paper: Section 5. -/

open Finset Set Polynomial
open scoped ENNReal
namespace Whitney.Second
open Kryakin

/-- `2 |g(3/2)| ≤ 23/24` for every normalized `g` of order three (step `1/2`, nodes
`1/2, 1, 3/2, 2`): `∫_0^{1/2} D_r g(3/2-2r) dr = (3/2) g(3/2) - (3/2) G(3/2) - (1/2) G(1/2)`,
`|G(1/2)| ≤ Q(1/2) = 5/32`, `|G(3/2)| ≤ |Q(3/2)| = 3/32`. -/
theorem three_bound {g : ℝ → ℝ} (H : Normalized 3 g) : (2:ℝ) * |g (3/2)| ≤ 23/24 := by
  have G : Fits 3 2 (3/2 : ℝ) (1/2) := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hid := node_identity H.toZeroMeans G
  have hfix := H.fixed_bound G
  have hb1 : |prim g (1/2)| ≤ |nodal 3 (1/2)| :=
    H.primitive_bound (by norm_num) ⟨by norm_num, by norm_num⟩
  have hb2 : |prim g (3/2)| ≤ |nodal 3 (3/2)| :=
    H.primitive_bound (by norm_num) ⟨by norm_num, by norm_num⟩
  have hQ1 : nodal 3 (1/2) = 5/32 := by norm_num [nodal, Finset.prod_range_succ]
  have hQ2 : nodal 3 (3/2) = -3/32 := by norm_num [nodal, Finset.prod_range_succ]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hid
  have e0 : prim g (3/2 - ((2:ℕ):ℝ) * (1/2) + ((0:ℕ):ℝ) * (1/2)) = prim g (1/2) := by
    congr 1
    norm_num
  have e1 : prim g (3/2 - ((2:ℕ):ℝ) * (1/2) + ((1:ℕ):ℝ) * (1/2)) = 0 := by
    rw [show (3/2 - ((2:ℕ):ℝ) * (1/2) + ((1:ℕ):ℝ) * (1/2) : ℝ) = ((1:ℕ):ℝ) by norm_num]
    exact H.vanish 1 (by norm_num)
  have e3 : prim g (3/2 - ((2:ℕ):ℝ) * (1/2) + ((3:ℕ):ℝ) * (1/2)) = 0 := by
    rw [show (3/2 - ((2:ℕ):ℝ) * (1/2) + ((3:ℕ):ℝ) * (1/2) : ℝ) = ((2:ℕ):ℝ) by norm_num]
    exact H.vanish 2 (by norm_num)
  have c0 : coeff 3 0 = 1 := by norm_num [coeff]
  have c2 : coeff 3 2 = 3 := by norm_num [coeff, Nat.choose]
  have hh1 : harmonicSum (3-2) = 1 := by norm_num [harmonicSum]
  have hh2 : harmonicSum 2 = 3/2 := by norm_num [harmonicSum, Finset.sum_range_succ]
  rw [e0, e1, e3, c0, c2, hh1, hh2] at hid
  norm_num at hid
  rw [hQ1, abs_of_pos (show (0:ℝ) < 5/32 by norm_num)] at hb1
  rw [hQ2, abs_of_neg (show (-3/32 : ℝ) < 0 by norm_num)] at hb2
  rw [abs_le] at hfix hb1 hb2
  have hg : |g (3/2)| ≤ 23/48 := by
    rw [abs_le]
    constructor <;> linarith
  linarith

/-- The numbers `β_1 = 23/24`, `β_2 = 1` for the order three. -/
noncomputable def betaThree (m : ℕ) : ℝ := if m = 1 then 23/24 else 1

theorem betaCert_three : BetaCert 3 betaThree where
  last := by norm_num [betaThree]
  bound := by
    intro g H m hm hm'
    have hm1 : m = 1 := by omega
    subst hm1
    have e : tnode 3 1 = 3/2 := by norm_num [tnode]
    have h := three_bound H
    rw [e]
    norm_num [betaThree, Nat.choose]
    linarith
  c1 := by
    intro M hM
    have hM' : M ≤ 2 := hM
    interval_cases M <;> norm_num [betaThree, Finset.sum_range_succ]
  c2 := fun h => absurd h (by norm_num)

/-- The inequality of Theorem 1 for `n = 3`. -/
theorem order_three : IsDiffBound 3 1 := isDiffBound_of_cert le_rfl betaCert_three

end Whitney.Second
