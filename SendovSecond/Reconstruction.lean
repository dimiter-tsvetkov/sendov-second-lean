import SendovSecond.KernelAlgebra

/-! # Lemma C (the reconstruction formula) and the bound (P1a).
Note, Sections 4 and 5.  The grid is `0, s, …, ns`, `0 < s ≤ 1`.  The average `A_j(s)`
with the node `j` fixed is written with `g` and its primitive (`Agrid`); by `node_identity` it is
`fixed n g j (j s) s`.  The formula is obtained from one application of the fundamental theorem of
calculus to the function `Ψ(u) = φ(u) g(0) + (u/x) Σ_j π_j(u) E_j(x/u)` on `[x,1]`. -/

open Finset MeasureTheory
open scoped Topology
namespace Sendov

variable {n : ℕ} {g : ℝ → ℝ}

/-- `E_j(s)`: the combination of the values of the primitive at the points `i s` in
`node_identity` for the grid `0, s, …, ns`. -/
noncomputable def Ecomb (n : ℕ) (g : ℝ → ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  (∑ i ∈ range (n + 1), coeff n i * prim g (i * s) / ((i:ℝ) - j)) +
    (harmonicSum (n - j) - harmonicSum j) * (coeff n j * prim g (j * s))

/-- The derivative of `E_j`. -/
noncomputable def Edot (n : ℕ) (g : ℝ → ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  (∑ i ∈ range (n + 1), (i:ℝ) * (coeff n i * g (i * s)) / ((i:ℝ) - j)) +
    (harmonicSum (n - j) - harmonicSum j) * ((j:ℝ) * (coeff n j * g (j * s)))

/-- `A_j(s)`: the average with the node `j` fixed for the grid `0, s, …, ns`, written with `g` and
its primitive. -/
noncomputable def Agrid (n : ℕ) (g : ℝ → ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  coeff n j * g (j * s) + Ecomb n g j s / s

theorem grid_fits {j : ℕ} (hj : j ≤ n) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) : Fits n j (j * s) s :=
  ⟨hj, hs, by rw [sub_self], by
    rw [sub_self, zero_add]
    exact mul_le_of_le_one_right (Nat.cast_nonneg n) hs1⟩

/-- Lemma A for the grid `0, s, …, ns`. -/
theorem Agrid_eq_fixed (H : ZeroMeans n g) {j : ℕ} (hj : j ≤ n) {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) : Agrid n g j s = fixed n g j (j * s) s := by
  have h := node_identity H (grid_fits hj hs hs1)
  simp only [sub_self, zero_add] at h
  have hs0 := hs.ne'
  have e : fixed n g j (j * s) s = s * fixed n g j (j * s) s / s := by
    rw [mul_div_cancel_left₀ _ hs0]
  rw [e, h, add_assoc, add_div, mul_assoc, mul_div_cancel_left₀ _ hs0]
  rfl

theorem Agrid_abs_le (H : Normalized n g) {j : ℕ} (hj : j ≤ n) {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) : |Agrid n g j s| ≤ ((alphaN n j : ℚ) : ℝ) := by
  rw [Agrid_eq_fixed H.toZeroMeans hj hs hs1]
  exact fixed_le_alpha H (grid_fits hj hs hs1)

theorem Ecomb_one (H : ZeroMeans n g) {j : ℕ} (hj : j ≤ n) : Ecomb n g j 1 = 0 := by
  have h : ∀ i : ℕ, i ≤ n → prim g ((i:ℝ) * 1) = 0 := fun i hi => by
    rw [mul_one]
    exact H.vanish i hi
  unfold Ecomb
  have h0 : ∀ i ∈ range (n + 1), coeff n i * prim g ((i:ℝ) * 1) / ((i:ℝ) - j) = 0 := fun i hi => by
    rw [h i (Nat.lt_succ_iff.mp (mem_range.mp hi)), mul_zero, zero_div]
  rw [h j hj, sum_eq_zero h0]
  simp

theorem Ecomb_sum (n : ℕ) (g : ℝ → ℝ) (s : ℝ) : ∑ j ∈ range (n + 1), Ecomb n g j s = 0 := by
  unfold Ecomb
  rw [sum_add_distrib, sum_comm]
  have h1 : ∀ i ∈ range (n + 1), ∑ j ∈ range (n + 1), coeff n i * prim g (i * s) / ((i:ℝ) - j) =
      -((harmonicSum (n - i) - harmonicSum i) * (coeff n i * prim g (i * s))) := by
    intro i hi
    have h2 := signed_row_sum (Nat.lt_succ_iff.mp (mem_range.mp hi))
    rw [← h2, sum_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← neg_sub (j:ℝ) (i:ℝ), div_neg]
    ring
  rw [sum_congr rfl h1, ← sum_add_distrib]
  exact sum_eq_zero fun i _ => by ring

/-- The sum of the averages with a fixed node is the difference `D_s g(0)`. -/
theorem Agrid_sum (n : ℕ) (g : ℝ → ℝ) (s : ℝ) :
    ∑ j ∈ range (n + 1), Agrid n g j s = diff n s g 0 := by
  unfold Agrid
  rw [sum_add_distrib, ← sum_div, Ecomb_sum, zero_div, add_zero]
  unfold diff coeff
  exact sum_congr rfl fun j _ => by rw [zero_add]

/-! ## Derivatives -/

theorem prim_hasDerivAt (H : ZeroMeans n g) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) n) :
    HasDerivAt (prim g) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (H.integrable (zero_mem n) ⟨ht.1.le, ht.2.le⟩)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (H.cont.mono Set.Ioo_subset_Icc_self) t ht)
    (H.cont.continuousAt (Icc_mem_nhds ht.1 ht.2))

theorem prim_node_hasDerivAt (H : ZeroMeans n g) {i : ℕ} (hi : i ≤ n) {s : ℝ}
    (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun s : ℝ => prim g (i * s)) ((i:ℝ) * g (i * s)) s := by
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    simp only [Nat.cast_zero, zero_mul]
    exact hasDerivAt_const s _
  · have hipos : (0:ℝ) < i := by exact_mod_cast h0
    have hin : (i:ℝ) ≤ n := by exact_mod_cast hi
    have ht : (i:ℝ) * s ∈ Set.Ioo (0:ℝ) n := ⟨mul_pos hipos hs.1, by nlinarith [hs.2]⟩
    have h2 : HasDerivAt (fun y : ℝ => (i:ℝ) * y) (i:ℝ) s := by
      simpa using (hasDerivAt_id s).const_mul (i:ℝ)
    have h := (prim_hasDerivAt H ht).comp s h2
    rw [mul_comm]
    exact h

theorem Ecomb_hasDerivAt (H : ZeroMeans n g) {j : ℕ} (hj : j ≤ n) {s : ℝ}
    (hs : s ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt (Ecomb n g j) (Edot n g j s) s := by
  have h1 : ∀ i ∈ range (n + 1),
      HasDerivAt (fun s : ℝ => coeff n i * prim g (i * s) / ((i:ℝ) - j))
        ((i:ℝ) * (coeff n i * g (i * s)) / ((i:ℝ) - j)) s := fun i hi => by
    have h := ((prim_node_hasDerivAt H (Nat.lt_succ_iff.mp (mem_range.mp hi)) hs).const_mul
      (coeff n i)).div_const ((i:ℝ) - j)
    convert h using 1
    ring
  have h2 : HasDerivAt (fun s : ℝ => (harmonicSum (n - j) - harmonicSum j) *
      (coeff n j * prim g (j * s)))
      ((harmonicSum (n - j) - harmonicSum j) * ((j:ℝ) * (coeff n j * g (j * s)))) s := by
    have h := ((prim_node_hasDerivAt H hj hs).const_mul (coeff n j)).const_mul
      (harmonicSum (n - j) - harmonicSum j)
    convert h using 1
    ring
  exact (HasDerivAt.fun_sum h1).add h2

/-! ## Continuity -/

theorem prim_continuousOn (H : ZeroMeans n g) : ContinuousOn (prim g) (Set.Icc (0:ℝ) n) := by
  have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := g) (a := 0)
    (b := (n:ℝ)) (by
      rw [Set.uIcc_of_le (Nat.cast_nonneg n)]
      exact H.cont.integrableOn_Icc)
  rwa [Set.uIcc_of_le (Nat.cast_nonneg n)] at h

theorem grid_mem {i : ℕ} (hi : i ≤ n) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (i:ℝ) * s ∈ Set.Icc (0:ℝ) n :=
  ⟨mul_nonneg (Nat.cast_nonneg i) hs.1,
    (mul_le_of_le_one_right (Nat.cast_nonneg i) hs.2).trans (by exact_mod_cast hi)⟩

theorem gnode_continuousOn (H : ZeroMeans n g) {i : ℕ} (hi : i ≤ n) :
    ContinuousOn (fun s : ℝ => g (i * s)) (Set.Icc 0 1) :=
  H.cont.comp (f := fun s : ℝ => (i:ℝ) * s) (by fun_prop) fun _ hs => grid_mem hi hs

theorem primnode_continuousOn (H : ZeroMeans n g) {i : ℕ} (hi : i ≤ n) :
    ContinuousOn (fun s : ℝ => prim g (i * s)) (Set.Icc 0 1) :=
  (prim_continuousOn H).comp (f := fun s : ℝ => (i:ℝ) * s) (by fun_prop) fun _ hs => grid_mem hi hs

theorem Ecomb_continuousOn (H : ZeroMeans n g) {j : ℕ} (hj : j ≤ n) :
    ContinuousOn (Ecomb n g j) (Set.Icc 0 1) := by
  have h1 : ContinuousOn (fun s : ℝ => ∑ i ∈ range (n + 1),
      coeff n i * prim g (i * s) / ((i:ℝ) - j)) (Set.Icc 0 1) :=
    continuousOn_finsetSum _ fun i hi => (continuousOn_const.mul
      (primnode_continuousOn H (Nat.lt_succ_iff.mp (mem_range.mp hi)))).div_const _
  have h2 : ContinuousOn (fun s : ℝ => (harmonicSum (n - j) - harmonicSum j) *
      (coeff n j * prim g (j * s))) (Set.Icc 0 1) :=
    continuousOn_const.mul (continuousOn_const.mul (primnode_continuousOn H hj))
  exact h1.add h2

theorem diffgrid_continuousOn (H : ZeroMeans n g) :
    ContinuousOn (fun s : ℝ => diff n s g 0) (Set.Icc 0 1) := by
  have h1 : ContinuousOn (fun s : ℝ => ∑ j ∈ range (n + 1),
      (-1 : ℝ) ^ j * (n.choose j : ℝ) * g (0 + j * s)) (Set.Icc 0 1) :=
    continuousOn_finsetSum _ fun j hj => by
      have h := gnode_continuousOn H (Nat.lt_succ_iff.mp (mem_range.mp hj))
      simp only [zero_add]
      exact continuousOn_const.mul h
  exact h1

theorem Agrid_continuousOn (H : ZeroMeans n g) {j : ℕ} (hj : j ≤ n) :
    ContinuousOn (Agrid n g j) (Set.Ioc 0 1) := by
  have h1 : ContinuousOn (fun s : ℝ => coeff n j * g (j * s)) (Set.Ioc 0 1) :=
    continuousOn_const.mul ((gnode_continuousOn H hj).mono Set.Ioc_subset_Icc_self)
  have h2 : ContinuousOn (fun s : ℝ => Ecomb n g j s / s) (Set.Ioc 0 1) :=
    ((Ecomb_continuousOn H hj).mono Set.Ioc_subset_Icc_self).div continuousOn_id
      fun s hs => hs.1.ne'
  exact h1.add h2

theorem scale_mem {x u : ℝ} (hx : 0 < x) (hu : u ∈ Set.Icc x 1) : x / u ∈ Set.Icc x 1 := by
  have hu0 : 0 < u := hx.trans_le hu.1
  exact ⟨by rw [le_div_iff₀ hu0]; exact mul_le_of_le_one_right hx.le hu.2,
    by rw [div_le_one hu0]; exact hu.1⟩

theorem scale_continuousOn {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun u : ℝ => x / u) (Set.Icc x 1) :=
  continuousOn_const.div continuousOn_id fun _ hu => (hx.trans_le hu.1).ne'

/-- A function continuous on `(0,1]` gives a continuous function of `u ∈ [x,1]` at `x/u`. -/
theorem scale_comp {x : ℝ} (hx : 0 < x) {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Ioc 0 1)) :
    ContinuousOn (fun u : ℝ => F (x / u)) (Set.Icc x 1) :=
  hF.comp (scale_continuousOn hx) fun _ hu =>
    ⟨hx.trans_le (scale_mem hx hu).1, (scale_mem hx hu).2⟩

/-! ## The function `Ψ` -/

/-- The function whose increment over `[x,1]` gives the reconstruction formula. -/
noncomputable def PsiR (n m : ℕ) (g : ℝ → ℝ) (x u : ℝ) : ℝ :=
  phiI n m u * g 0 + (u / x) * ∑ j ∈ range (n + 1), piI n m j u * Ecomb n g j (x / u)

theorem PsiR_hasDerivAt (H : ZeroMeans n g) (m : ℕ) {x u : ℝ} (hx : 0 < x)
    (hu : u ∈ Set.Ioo x 1) :
    HasDerivAt (PsiR n m g x)
      (deriv (phiI n m) u * g 0 +
        ((1 / x) * ∑ j ∈ range (n + 1), piI n m j u * Ecomb n g j (x / u) +
          (u / x) * ∑ j ∈ range (n + 1), (deriv (piI n m j) u * Ecomb n g j (x / u) +
            piI n m j u * (Edot n g j (x / u) * (-x / u ^ 2))))) u := by
  have hu0 : 0 < u := hx.trans hu.1
  have hs : x / u ∈ Set.Ioo (0:ℝ) 1 := ⟨div_pos hx hu0, (div_lt_one hu0).mpr hu.1⟩
  have hφ : HasDerivAt (phiI n m) (deriv (phiI n m) u) u :=
    (prodI_differentiable _ u).hasDerivAt
  have hdiv : HasDerivAt (fun u : ℝ => x / u) (-x / u ^ 2) u := by
    have h := (hasDerivAt_inv hu0.ne').const_mul x
    convert h using 1
    · funext y
      rw [div_eq_mul_inv]
    · ring
  have hE : ∀ j ∈ range (n + 1), HasDerivAt (fun u : ℝ => Ecomb n g j (x / u))
      (Edot n g j (x / u) * (-x / u ^ 2)) u := fun j hj =>
    (Ecomb_hasDerivAt H (Nat.lt_succ_iff.mp (mem_range.mp hj)) hs).comp u hdiv
  have hsum : HasDerivAt (fun u : ℝ => ∑ j ∈ range (n + 1), piI n m j u * Ecomb n g j (x / u))
      (∑ j ∈ range (n + 1), (deriv (piI n m j) u * Ecomb n g j (x / u) +
        piI n m j u * (Edot n g j (x / u) * (-x / u ^ 2)))) u :=
    HasDerivAt.fun_sum fun j hj => ((piI_differentiable n m j u).hasDerivAt).mul (hE j hj)
  have hlin : HasDerivAt (fun u : ℝ => u / x) (1 / x) u := (hasDerivAt_id u).div_const x
  exact (hφ.mul_const (g 0)).add (hlin.mul hsum)

/-- The derivative of `Ψ` is `φ'(u) S(x/u) + Σ_{j ≠ m} c_j (2 V_j + u V_j')(u) A_j(x/u)`. -/
theorem PsiR_deriv_eq (n : ℕ) (g : ℝ → ℝ) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) {x u : ℝ}
    (hx : 0 < x) (hu : 0 < u) :
    deriv (phiI n m) u * g 0 +
        ((1 / x) * ∑ j ∈ range (n + 1), piI n m j u * Ecomb n g j (x / u) +
          (u / x) * ∑ j ∈ range (n + 1), (deriv (piI n m j) u * Ecomb n g j (x / u) +
            piI n m j u * (Edot n g j (x / u) * (-x / u ^ 2)))) =
      deriv (phiI n m) u * diff n (x / u) g 0 +
        ∑ j ∈ (Icc 1 n).erase m, ((cI j m : ℚ) : ℝ) * (fker n j m u * Agrid n g j (x / u)) := by
  have hs0 : x / u ≠ 0 := (div_pos hx hu).ne'
  have halg := recon_algebra n hu.ne' hx.ne' (fun j => piI n m j u)
    (fun j => deriv (piI n m j) u) (fun i => coeff n i * prim g (i * (x / u)))
    (fun i => coeff n i * g (i * (x / u))) (fun j => Agrid n g j (x / u))
    (fun j => harmonicSum (n - j) - harmonicSum j)
    (fun j _ => by
      show x / u * Agrid n g j (x / u) =
        x / u * (coeff n j * g (j * (x / u))) + Ecomb n g j (x / u)
      unfold Agrid
      field_simp)
    (fun i hi h0 => piI_kappa m (Nat.pos_of_ne_zero h0) (Nat.lt_succ_iff.mp (mem_range.mp hi)) u)
  have e0 : g 0 = coeff n 0 * g (((0:ℕ):ℝ) * (x / u)) := by simp [coeff]
  have key : deriv (piI n m 0) u * (coeff n 0 * g (((0:ℕ):ℝ) * (x / u))) +
      ((1 / x) * ∑ j ∈ range (n + 1), piI n m j u * Ecomb n g j (x / u) +
        (u / x) * ∑ j ∈ range (n + 1), (deriv (piI n m j) u * Ecomb n g j (x / u) +
          piI n m j u * (Edot n g j (x / u) * (-x / u ^ 2)))) =
      (1 / u) * ∑ j ∈ range (n + 1), (piI n m j u + u * deriv (piI n m j) u) * Agrid n g j (x / u) -
        (piI n m 0 u / u) * ∑ j ∈ range (n + 1), coeff n j * g (j * (x / u)) := halg
  have hS : ∑ j ∈ range (n + 1), coeff n j * g (j * (x / u)) = diff n (x / u) g 0 := by
    unfold diff coeff
    exact sum_congr rfl fun j _ => by rw [zero_add]
  have hsub : (Icc 1 n).erase m ⊆ range (n + 1) := fun j hj =>
    mem_range.mpr (by have := (mem_Icc.mp (mem_of_mem_erase hj)).2; omega)
  have h2 : ∑ j ∈ range (n + 1), (piI n m j u + u * deriv (piI n m j) u -
      (phiI n m u + u * deriv (phiI n m) u)) * Agrid n g j (x / u) =
      ∑ j ∈ (Icc 1 n).erase m,
        u * (((cI j m : ℚ) : ℝ) * (fker n j m u * Agrid n g j (x / u))) := by
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun j hj => ?_
      rw [piI_pos n m (by have := mem_Icc_erase hj; omega), kappa_split hj hm1 hmn u]
      ring
    · intro j hj hnj
      have hcase : j = 0 ∨ j = m := by
        by_contra hcon
        push Not at hcon
        exact hnj (mem_erase.mpr ⟨hcon.2,
          mem_Icc.mpr ⟨by omega, Nat.lt_succ_iff.mp (mem_range.mp hj)⟩⟩)
      rcases hcase with rfl | rfl
      · rw [piI_zero]
        ring
      · rw [piI_pos n j (by omega)]
        ring
  have hκ : ∑ j ∈ range (n + 1), (piI n m j u + u * deriv (piI n m j) u) * Agrid n g j (x / u) =
      (phiI n m u + u * deriv (phiI n m) u) * diff n (x / u) g 0 +
        u * ∑ j ∈ (Icc 1 n).erase m,
          ((cI j m : ℚ) : ℝ) * (fker n j m u * Agrid n g j (x / u)) := by
    rw [mul_sum, ← h2, ← Agrid_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e0, ← piI_zero n m, key, hκ, hS, piI_zero]
  have hu0 := hu.ne'
  field_simp
  ring

theorem fker_continuous (n j m : ℕ) : Continuous (fker n j m) :=
  (continuous_const.mul (prodI_continuous _)).add
    (continuous_id.mul (prodI_deriv_continuous _))

theorem PsiR_continuousOn (H : ZeroMeans n g) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    ContinuousOn (PsiR n m g x) (Set.Icc x 1) := by
  have h1 : ContinuousOn (fun u : ℝ => phiI n m u * g 0) (Set.Icc x 1) :=
    ((prodI_continuous _).mul continuous_const).continuousOn
  have h2 : ContinuousOn (fun u : ℝ => ∑ j ∈ range (n + 1),
      piI n m j u * Ecomb n g j (x / u)) (Set.Icc x 1) :=
    continuousOn_finsetSum _ fun j hj =>
      (piI_differentiable n m j).continuous.continuousOn.mul (scale_comp hx
        ((Ecomb_continuousOn H (Nat.lt_succ_iff.mp (mem_range.mp hj))).mono
          Set.Ioc_subset_Icc_self))
  have h3 : ContinuousOn (fun u : ℝ => u / x) (Set.Icc x 1) :=
    (continuous_id.div_const x).continuousOn
  exact h1.add (h3.mul h2)

/-! ## Lemma C -/

/-- Lemma C, the reconstruction formula (4.2): for `0 < x ≤ 1` and `2 ≤ m ≤ n`
`g(x) = φ(x) g(0) + ∫_x^1 φ'(u) S(x/u) du - A_1(x)/n
  + Σ_{j ≠ m} c_j ∫_x^1 (2V_j + uV_j')(u) A_j(x/u) du`. -/
theorem reconstruction (H : ZeroMeans n g) {m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) {x : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) :
    g x = phiI n m x * g 0 + (∫ u in x..1, deriv (phiI n m) u * diff n (x / u) g 0) -
      Agrid n g 1 x / n + ∑ j ∈ (Icc 1 n).erase m,
        ((cI j m : ℚ) : ℝ) * ∫ u in x..1, fker n j m u * Agrid n g j (x / u) := by
  have hn1 : 1 ≤ n := by omega
  have hnpos : (n:ℝ) ≠ 0 := by positivity
  have hcS : ContinuousOn (fun u : ℝ => diff n (x / u) g 0) (Set.Icc x 1) :=
    scale_comp hx ((diffgrid_continuousOn H).mono Set.Ioc_subset_Icc_self)
  have hc1 : ContinuousOn (fun u : ℝ => deriv (phiI n m) u * diff n (x / u) g 0) (Set.Icc x 1) :=
    (prodI_deriv_continuous _).continuousOn.mul hcS
  have hcA : ∀ j ∈ (Icc 1 n).erase m,
      ContinuousOn (fun u : ℝ => fker n j m u * Agrid n g j (x / u)) (Set.Icc x 1) := fun j hj =>
    (fker_continuous n j m).continuousOn.mul
      (scale_comp hx (Agrid_continuousOn H (mem_Icc.mp (mem_of_mem_erase hj)).2))
  have hi1 := hc1.intervalIntegrable_of_Icc (μ := volume) hx1
  have hi2 : ∀ j ∈ (Icc 1 n).erase m, IntervalIntegrable
      (fun u : ℝ => ((cI j m : ℚ) : ℝ) * (fker n j m u * Agrid n g j (x / u))) volume x 1 :=
    fun j hj => ((hcA j hj).intervalIntegrable_of_Icc hx1).const_mul _
  have hc2 : ContinuousOn (fun u : ℝ => ∑ j ∈ (Icc 1 n).erase m,
      ((cI j m : ℚ) : ℝ) * (fker n j m u * Agrid n g j (x / u))) (Set.Icc x 1) :=
    continuousOn_finsetSum _ fun j hj => continuousOn_const.mul (hcA j hj)
  have hi3 := hc2.intervalIntegrable_of_Icc (μ := volume) hx1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx1 (PsiR_continuousOn H m hx)
    (fun u hu => by
      have h := PsiR_hasDerivAt H m hx hu
      rw [PsiR_deriv_eq n g (by omega) hmn hx (hx.trans hu.1)] at h
      exact h) (hi1.add hi3)
  rw [intervalIntegral.integral_add hi1 hi3, intervalIntegral.integral_finsetSum hi2] at hftc
  simp only [intervalIntegral.integral_const_mul] at hftc
  -- the values of `Ψ` at the ends
  have hΨ1 : PsiR n m g x 1 = g x + Agrid n g 1 x / n := by
    have hz : ∀ j ∈ range (n + 1), j ≠ 1 → piI n m j 1 * Ecomb n g j (x / 1) = 0 := by
      intro j _ hj1
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        rw [piI_zero, phiI_one_eq_zero hn1 (by omega), zero_mul]
      · rw [piI_pos n m (by omega), phiI_one_eq_zero hn1 hj1, zero_mul]
    have hc : coeff n 1 = -(n:ℝ) := by simp [coeff]
    unfold PsiR
    rw [phiI_one_eq_zero hn1 (by omega), sum_eq_single_of_mem 1 (mem_range.mpr (by omega)) hz,
      piI_pos n m (by omega), phiI_one_one hn1, div_one]
    unfold Agrid
    rw [hc, Nat.cast_one, one_mul]
    field_simp
    ring
  have hΨx : PsiR n m g x x = phiI n m x * g 0 := by
    unfold PsiR
    rw [div_self hx.ne', sum_eq_zero fun j hj => by
      rw [Ecomb_one H (Nat.lt_succ_iff.mp (mem_range.mp hj)), mul_zero]]
    ring
  rw [hΨ1, hΨx] at hftc
  linarith

end Sendov
