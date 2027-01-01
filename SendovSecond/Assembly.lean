import SendovSecond.FirstCell
import SendovSecond.InnerCells
import SendovSecond.SmallOrders

/-! # The assembly: `‖f - L_n[f]‖ ≤ 2 ω_n(f)` from Proposition 1, Lemma G and the small orders.
Note, Sections 8 and 9.  The two numerical facts `B_n < 1` (`n ≥ 5`) and
`λ_0(3/40) + B_4(1/10) ≤ 2` are hypotheses here; they are proved in `KernelLarge` and `KernelRun1`. -/

open Finset Polynomial
open scoped ENNReal
namespace Sendov

/-! ## Reflection and dilation of `L[g]` -/

theorem tnode_injOn {n : ℕ} (hn : 2 ≤ n) :
    Set.InjOn (fun m : ℕ => tnode n m) (Finset.range n) := by
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n:ℝ) - 1 ≠ 0 := by linarith
  have h0 : (n:ℝ) ≠ 0 := by linarith
  intro a _ b _ hab
  have h : (a:ℝ) * n / ((n:ℝ) - 1) = (b:ℝ) * n / ((n:ℝ) - 1) := hab
  rw [div_left_inj₀ h1, mul_left_inj' h0] at h
  exact_mod_cast h

theorem interpN_eval_node {n m : ℕ} (hn : 2 ≤ n) (hm : m < n) (g : ℝ → ℝ) :
    (interpN n g).eval (tnode n m) = g (tnode n m) :=
  Lagrange.eval_interpolate_at_node (s := Finset.range n) (v := fun m : ℕ => tnode n m)
    (fun m : ℕ => g (tnode n m)) (tnode_injOn hn) (Finset.mem_range.mpr hm)

/-- `L[g(n - ·)](n - t) = L[g](t)`. -/
theorem interpN_reflect {n : ℕ} (hn : 2 ≤ n) (g : ℝ → ℝ) (t : ℝ) :
    (interpN n (fun s => g ((n:ℝ) - s))).eval ((n:ℝ) - t) = (interpN n g).eval t := by
  set P := interpN n g with hP
  have hPd : P.natDegree ≤ n - 1 := by
    have h := Lagrange.degree_interpolate_le (s := Finset.range n) (v := fun m : ℕ => tnode n m)
      (fun m : ℕ => g (tnode n m)) (tnode_injOn hn)
    simp only [Finset.card_range] at h
    exact Polynomial.natDegree_le_of_degree_le h
  have hQ : P.comp (C (n:ℝ) - X) = interpN n (fun s => g ((n:ℝ) - s)) := by
    unfold interpN
    refine Lagrange.eq_interpolate_of_eval_eq _ (tnode_injOn hn) ?_ ?_
    · have h1 : (P.comp (C (n:ℝ) - X)).natDegree ≤ n - 1 := by
        refine (Polynomial.natDegree_comp_le).trans ?_
        have h2 : (C (n:ℝ) - X : Polynomial ℝ).natDegree ≤ 1 := by
          refine (Polynomial.natDegree_sub_le _ _).trans ?_
          simp
        calc P.natDegree * (C (n:ℝ) - X : Polynomial ℝ).natDegree
            ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ h2
          _ ≤ n - 1 := by simpa using hPd
      rw [Finset.card_range]
      exact lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le h1)
        (by exact_mod_cast (show n - 1 < n by omega))
    · intro m hm
      have hm' := Finset.mem_range.mp hm
      rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
      show P.eval ((n:ℝ) - tnode n m) = g ((n:ℝ) - tnode n m)
      rw [← tnode_reflect hn (by omega), hP, interpN_eval_node hn (by omega)]
  rw [← hQ, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    sub_sub_cancel]

/-- The passage from `[0,1]` to `[0,n]` for the interpolation polynomial. -/
theorem interpN_dilate {n : ℕ} (hn : 2 ≤ n) (f : ℝ → ℝ) (c x : ℝ) :
    (interpN n (fun t => c * f (t / n))).eval (n * x) = c * (interp n f).eval x := by
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by linarith
  have hn1 : (n:ℝ) - 1 ≠ 0 := by linarith
  show (Lagrange.interpolate (Finset.range n) (fun m : ℕ => tnode n m)
      (fun m : ℕ => c * f (tnode n m / n))).eval (n * x) =
    c * (Lagrange.interpolate (Finset.range n) (fun m : ℕ => (m:ℝ) / ((n:ℝ) - 1))
      (fun m : ℕ => f ((m:ℝ) / ((n:ℝ) - 1)))).eval x
  have hnode : (fun m : ℕ => tnode n m) = fun m : ℕ => (n:ℝ) * ((m:ℝ) / ((n:ℝ) - 1)) := by
    funext m
    unfold tnode
    ring
  have hdata : (fun m : ℕ => c * f (tnode n m / n)) =
      fun m : ℕ => c * f ((m:ℝ) / ((n:ℝ) - 1)) := by
    funext m
    congr 2
    unfold tnode
    field_simp
  rw [hdata, hnode, interpolate_scale _ _ _ hn0, interpolate_smul]

/-! ## From normalized functions on `[0,n]` to `f ∈ C[0,1]` -/

/-- A bound `|g - L[g]| ≤ K` at the points `n x`, `x ∈ S`, for all normalized `g` gives
`|f - L_n[f]| ≤ K ω` on `S` for every `f ∈ C[0,1]` whose `n`th differences are at most `ω`. -/
theorem pointwise_of_normalized {n : ℕ} (hn : 2 ≤ n) {S : Set ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hN : ∀ g : ℝ → ℝ, Normalized n g → ∀ x ∈ S, |g (n * x) - (interpN n g).eval (n * x)| ≤ K)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) {ω : ℝ} (hω : BoundsDiffs n f ω) :
    ∀ x ∈ S, |f x - (interp n f).eval x| ≤ K * ω := by
  have hn0 : 0 < n := by omega
  have hnr : (0:ℝ) < n := by exact_mod_cast hn0
  have key : ∀ M : ℝ, 0 < M → ω ≤ M → ∀ x ∈ S, |f x - (interp n f).eval x| ≤ K * M := by
    intro M h0 hωM x hx
    have hle : modulus n f (Set.Icc 0 1) ≤ ENNReal.ofReal M :=
      (modulus_le_of_bounds hn0 hω).trans (ENNReal.ofReal_le_ofReal hωM)
    have hnorm : Normalized n (fun t => M⁻¹ * residual n f (t / n)) := by
      refine ⟨dilate_residual hn0 hf M⁻¹, ?_⟩
      rw [dilate_modulus hn0]
      refine (mul_le_mul_right hle _).trans ?_
      rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (inv_pos.mpr h0),
        inv_mul_cancel₀ h0.ne', ENNReal.ofReal_one]
    have h4 := hN _ hnorm x hx
    beta_reduce at h4
    rw [interpN_dilate hn, mul_div_cancel_left₀ x hnr.ne', ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr h0)] at h4
    have hres : f x - (interp n f).eval x =
        residual n f x - (interp n (residual n f)).eval x := by
      rw [← interp_residual hn]
      unfold residual
      ring
    rw [hres]
    calc |residual n f x - (interp n (residual n f)).eval x|
        = M * (M⁻¹ * |residual n f x - (interp n (residual n f)).eval x|) := by field_simp
      _ ≤ M * K := mul_le_mul_of_nonneg_left h4 h0.le
      _ = K * M := mul_comm _ _
  have hω0 := bounds_nonneg hn0 hω
  intro x hx
  rcases hω0.eq_or_lt with h | h
  · rw [← h, mul_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := key (ε / (K + 1)) (by positivity) (by rw [← h]; positivity) x hx
    rw [zero_add]
    refine h1.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  · exact key ω h le_rfl x hx

/-! ## The three ranges on `[0,n]` -/

/-- If `|g - L[g]| ≤ 2` on `[a,1]` for all normalized `g`, then on `[a, n-a]`
(Lemma G and (F3) for the inner cells, the reflection for the last cell). -/
theorem two_of_first {n : ℕ} (hn : 4 ≤ n) {a : ℝ}
    (hfirst : ∀ g : ℝ → ℝ, Normalized n g → ∀ t : ℝ, a ≤ t → t ≤ 1 →
      |g t - (interpN n g).eval t| ≤ 2)
    {g : ℝ → ℝ} (H : Normalized n g) {t : ℝ} (ht0 : a ≤ t) (ht1 : t ≤ n - a) :
    |g t - (interpN n g).eval t| ≤ 2 := by
  have hnr : (4:ℝ) ≤ n := by exact_mod_cast hn
  rcases le_total t 1 with h1 | h1
  · exact hfirst g H t ht0 h1
  · rcases le_total t ((n:ℝ) - 1) with h2 | h2
    · have a1 := inner_bound hn H h1 h2
      have a2 := interpN_abs_le (by omega) H (t := t) ⟨by linarith, by linarith⟩
      have a3 := abs_sub (g t) ((interpN n g).eval t)
      linarith
    · have h := hfirst _ H.reflect ((n:ℝ) - t) (by linarith) (by linarith)
      rw [interpN_reflect (by omega)] at h
      simpa only [sub_sub_cancel] using h

/-- The orders `n ≥ 5`: `|g - L[g]| ≤ 2` on `[0,n]` if `B_n ≤ 1`. -/
theorem normalized_two {n : ℕ} (hn : 5 ≤ n) (hB : BnBound n ≤ 1) {g : ℝ → ℝ}
    (H : Normalized n g) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) n) :
    |g t - (interpN n g).eval t| ≤ 2 := by
  refine two_of_first (by omega) (a := 0) (fun g H t h0 h1 => ?_) H ht.1 (by linarith [ht.2])
  rcases h0.eq_or_lt with h | h
  · have hnr : (5:ℝ) ≤ n := by exact_mod_cast hn
    have a1 : |g 0| ≤ 1 := by
      have h := H.node_bound (by omega) (i := 0) (Nat.zero_le n)
      simpa using h.le
    have a2 := interpN_abs_le (by omega) H (t := 0) ⟨le_rfl, by linarith⟩
    have a3 := abs_sub (g 0) ((interpN n g).eval 0)
    rw [← h]
    linarith
  · have := first_cell_one (by omega) H h h1
    linarith

/-- `λ_0` for `N = 3`. -/
theorem lambda0_three {v : ℝ} (hv : v < 1) : lambda0 3 v = 1 - v ^ 2 + v ^ 3 / 3 := by
  have h1 : (1:ℝ) - v ≠ 0 := by linarith
  have h2 : (2:ℝ) - v ≠ 0 := by linarith
  have h3 : (3:ℝ) - v ≠ 0 := by linarith
  unfold lambda0 pp
  simp only [Finset.sum_range_succ, Finset.prod_range_succ, Finset.sum_range_zero,
    Finset.prod_range_zero]
  norm_num
  field_simp
  ring

/-- The order `4`: `|g - L[g]| ≤ 2` on `[1/5, 19/5]` if `λ_0(3/40) + B_4(1/10) ≤ 2`. -/
theorem normalized_four (h4 : lambda0 3 (3 / 40) + BnFun 4 (1 / 10) ≤ 2) {g : ℝ → ℝ}
    (H : Normalized 4 g) {t : ℝ} (ht0 : 1 / 5 ≤ t) (ht1 : t ≤ 19 / 5) :
    |g t - (interpN 4 g).eval t| ≤ 2 := by
  refine two_of_first (n := 4) le_rfl (a := 1 / 5) (fun g H t h0 h1 => ?_) H ht0
    (by norm_num; linarith)
  have h := first_cell (n := 4) (by norm_num) H (by linarith) h1
  have hB : BnFun 4 t ≤ BnFun 4 (1 / 10) := BnFun_anti 4 (by linarith)
  have hv : (((4:ℕ):ℝ) - 1) * t / ((4:ℕ):ℝ) = 3 * t / 4 := by norm_num
  have hl : lambda0 (4 - 1) (3 * t / 4) ≤ lambda0 3 (3 / 40) := by
    rw [show 4 - 1 = 3 by norm_num, lambda0_three (by linarith), lambda0_three (by norm_num)]
    nlinarith [sq_nonneg (t - 1 / 10), sq_nonneg t]
  rw [hv] at h
  linarith

/-! ## The statement on `[0,1]` -/

/-- `|f - L_n[f]| ≤ 2 ω` on `[0,1]` for every `n ≥ 2`, from the two numerical facts. -/
theorem interp_two_point (hB : ∀ n : ℕ, 5 ≤ n → BnBound n < 1)
    (h4 : lambda0 3 (3 / 40) + BnFun 4 (1 / 10) ≤ 2) {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) {ω : ℝ} (hω : BoundsDiffs n f ω) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, |f x - (interp n f).eval x| ≤ 2 * ω := by
  rcases Nat.lt_or_ge n 5 with h5 | h5
  · have hcase : n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases hcase with rfl | rfl | rfl
    · exact fun x hx => order2_point hf hω hx
    · exact fun x hx => order3_point hf hω hx
    · refine order_four_ends hf hω ?_
      refine pointwise_of_normalized (n := 4) (by norm_num) zero_le_two (fun g H x hx => ?_) hf hω
      have h1 := hx.1
      have h2 := hx.2
      exact normalized_four h4 H (by push_cast; linarith) (by push_cast; linarith)
  · refine pointwise_of_normalized hn zero_le_two (fun g H x hx => ?_) hf hω
    have hnr : (0:ℝ) ≤ n := Nat.cast_nonneg n
    exact normalized_two h5 (hB n h5).le H
      ⟨mul_nonneg hnr hx.1, mul_le_of_le_one_right hnr hx.2⟩

/-- Theorem 2 from the two numerical facts. -/
theorem theorem2_of (hB : ∀ n : ℕ, 5 ≤ n → BnBound n < 1)
    (h4 : lambda0 3 (3 / 40) + BnFun 4 (1 / 10) ≤ 2) : Theorem2 := by
  intro n hn
  have h := isInterpBound_of_pointwise (n := n) zero_le_two
    fun f hf ω hω x hx => interp_two_point hB h4 hn hf hω x hx
  have e : ENNReal.ofReal 2 = 2 := by simp
  rw [e] at h
  exact sInf_le h

end Sendov
