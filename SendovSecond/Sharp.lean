import SendovSecond.OrderThree

/-! # Sharpness of the constant in Theorem 1, and the reduction of Theorem 1 to certificates.
Paper: the sharpness of the constant
(the exponential example `f_ε(x) = e^{-x/ε}`, the library's `spike`). -/

open Finset Set Polynomial
open scoped ENNReal
namespace Whitney.Second
open Kryakin

/-- No factor smaller than one is admissible in Theorem 1, for any `n ≥ 2`. -/
theorem one_le_of_isDiffBound {n : ℕ} (hn : 2 ≤ n) {K : ENNReal} (hK : IsDiffBound n K) :
    1 ≤ K := by
  by_cases htop : K = ⊤
  · exact htop ▸ le_top
  have hlim : Filter.Tendsto (fun k : ℝ => 1 - (meanPoly n (spike k)).eval 0) Filter.atTop
      (nhds 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).sub (spike_meanPoly_limit n 0)
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_iff_le_toReal htop]
  apply le_of_tendsto hlim
  filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with k hk
  have hc : Continuous (spike k) := by unfold spike; fun_prop
  have h := (le_supDist (f := fun x => (interp n (spike k)).eval x)
    (g := fun x => (meanPoly n (spike k)).eval x) (I := Set.Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one)).trans (hK _ hc.continuousOn)
  have he := h.trans (mul_le_of_le_one_right' (spike_modulus n hk.le))
  have h0 : (interp n (spike k)).eval 0 = 1 := by
    have h1 := interp_eval (m := 0) hn (by omega) (spike k)
    simpa [spike] using h1
  have he' : ‖(interp n (spike k)).eval 0 - (meanPoly n (spike k)).eval 0‖ₑ ≤ K := he
  rw [h0, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_iff_le_toReal htop] at he'
  exact (le_abs_self _).trans he'

/-- Theorem 1 for `n = 2`. -/
theorem theorem1_two : IsLeast {K : ENNReal | IsDiffBound 2 K} 1 :=
  ⟨order_two, fun _ hK => one_le_of_isDiffBound le_rfl hK⟩

/-- Theorem 1 for `n = 3`. -/
theorem theorem1_three : IsLeast {K : ENNReal | IsDiffBound 3 K} 1 :=
  ⟨order_three, fun _ hK => one_le_of_isDiffBound (by norm_num) hK⟩

/-- Theorem 1 follows from certificates (Lemma 4) for all orders `n ≥ 4`. -/
theorem theorem1_of_certs (h : ∀ n : ℕ, 4 ≤ n → ∃ β : ℕ → ℝ, BetaCert n β) : Theorem1 := by
  intro n hn
  refine ⟨?_, fun _ hK => one_le_of_isDiffBound hn hK⟩
  rcases Nat.lt_or_ge n 4 with h4 | h4
  · interval_cases n
    · exact order_two
    · exact order_three
  · obtain ⟨β, hβ⟩ := h n h4
    exact isDiffBound_of_cert (by omega) hβ

end Whitney.Second
