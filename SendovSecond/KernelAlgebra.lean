import SendovSecond.FixedNode

/-! # The products `Π_j`, `φ`, `V_j` and the algebraic identity behind the reconstruction formula.
Note, Section 4.  `Π_j(u) = ∏_{i ≠ j} (1 - u/i)` is `phiI n j u`. -/

open Finset
namespace Sendov

/-- `∏_{i ∈ S} (1 - u/i)`. -/
noncomputable def prodI (S : Finset ℕ) (u : ℝ) : ℝ := ∏ i ∈ S, (1 - u / (i : ℝ))

theorem phiI_eq (n m : ℕ) : phiI n m = prodI ((Icc 1 n).erase m) := rfl

theorem Vker_eq (n j m : ℕ) : Vker n j m = prodI (((Icc 1 n).erase m).erase j) := rfl

theorem prodI_erase {S : Finset ℕ} {k : ℕ} (hk : k ∈ S) (u : ℝ) :
    (1 - u / (k:ℝ)) * prodI (S.erase k) u = prodI S u :=
  Finset.mul_prod_erase S (fun i => 1 - u / (i:ℝ)) hk

theorem prodI_hasDerivAt (S : Finset ℕ) (u : ℝ) :
    HasDerivAt (prodI S) (∑ k ∈ S, prodI (S.erase k) u * (-1 / (k:ℝ))) u := by
  have h := HasDerivAt.fun_finsetProd (u := S) (f := fun (i : ℕ) (u : ℝ) => 1 - u / (i:ℝ))
    (f' := fun i => -1 / (i:ℝ)) (x := u) (fun i _ => by
      have := ((hasDerivAt_id u).div_const (i:ℝ)).const_sub 1
      simpa [neg_div] using this)
  have e : prodI S = fun u : ℝ => ∏ i ∈ S, (1 - u / (i:ℝ)) := rfl
  rw [e]
  simpa [prodI, smul_eq_mul] using h

theorem prodI_deriv (S : Finset ℕ) (u : ℝ) :
    deriv (prodI S) u = ∑ k ∈ S, prodI (S.erase k) u * (-1 / (k:ℝ)) :=
  (prodI_hasDerivAt S u).deriv

theorem prodI_differentiable (S : Finset ℕ) : Differentiable ℝ (prodI S) :=
  fun u => (prodI_hasDerivAt S u).differentiableAt

theorem prodI_continuous (S : Finset ℕ) : Continuous (prodI S) :=
  (prodI_differentiable S).continuous

theorem prodI_deriv_continuous (S : Finset ℕ) : Continuous (deriv (prodI S)) := by
  have h : deriv (prodI S) = fun u => ∑ k ∈ S, prodI (S.erase k) u * (-1 / (k:ℝ)) :=
    funext (prodI_deriv S)
  rw [h]
  exact continuous_finsetSum _ fun k _ => (prodI_continuous _).mul continuous_const

theorem factor_nonneg {i : ℕ} (hi : 1 ≤ i) {u : ℝ} (hu : u ≤ 1) : 0 ≤ 1 - u / (i:ℝ) := by
  have h1 : (1:ℝ) ≤ i := by exact_mod_cast hi
  rw [sub_nonneg, div_le_one (by linarith)]
  linarith

theorem factor_le_one {i : ℕ} {u : ℝ} (hu : 0 ≤ u) : 1 - u / (i:ℝ) ≤ 1 := by
  have : 0 ≤ u / (i:ℝ) := div_nonneg hu (Nat.cast_nonneg i)
  linarith

theorem prodI_nonneg {S : Finset ℕ} (hS : ∀ i ∈ S, 1 ≤ i) {u : ℝ} (hu : u ≤ 1) : 0 ≤ prodI S u :=
  prod_nonneg fun i hi => factor_nonneg (hS i hi) hu

theorem prodI_le_one {S : Finset ℕ} (hS : ∀ i ∈ S, 1 ≤ i) {u : ℝ} (h0 : 0 ≤ u) (hu : u ≤ 1) :
    prodI S u ≤ 1 :=
  prod_le_one₀ (fun i hi => factor_nonneg (hS i hi) hu) fun _ _ => factor_le_one h0

/-- On `[0,1]` the product does not increase. -/
theorem prodI_deriv_nonpos {S : Finset ℕ} (hS : ∀ i ∈ S, 1 ≤ i) {u : ℝ} (hu : u ≤ 1) :
    deriv (prodI S) u ≤ 0 := by
  rw [prodI_deriv]
  refine sum_nonpos fun k hk => ?_
  have h1 : 0 ≤ prodI (S.erase k) u := prodI_nonneg (fun i hi => hS i (mem_of_mem_erase hi)) hu
  have h2 : (-1 / (k:ℝ)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg k)
  exact mul_nonpos_of_nonneg_of_nonpos h1 h2

theorem mem_Icc_erase {n m i : ℕ} (hi : i ∈ (Icc 1 n).erase m) : 1 ≤ i :=
  (mem_Icc.mp (mem_of_mem_erase hi)).1

/-! ## The harmonic sums -/

theorem signed_row_sum {n i : ℕ} (hi : i ≤ n) :
    ∑ j ∈ range (n + 1), 1 / ((j:ℝ) - i) = harmonicSum (n - i) - harmonicSum i := by
  induction n, hi using Nat.le_induction with
  | base =>
    rw [sum_range_succ, sub_self, div_zero, add_zero, Nat.sub_self, ← sum_range_reflect]
    simp only [harmonicSum, range_zero, sum_empty, zero_sub]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    have : ((i - 1 - j : ℕ) : ℝ) = (i : ℝ) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp
    rw [this, show (i : ℝ) - 1 - j - i = -((j : ℝ) + 1) by ring, div_neg]
  | succ n hn ih =>
    rw [sum_range_succ, ih, show n + 1 - i = n - i + 1 by omega, harmonic_succ, Nat.cast_sub hn]
    push_cast
    ring

theorem range_succ_eq_insert (n : ℕ) : range (n + 1) = insert 0 (Icc 1 n) := by
  ext k
  simp only [mem_range, mem_insert, mem_Icc]
  omega

theorem sum_range_eq_Icc (n : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range (n + 1), f j = f 0 + ∑ j ∈ Icc 1 n, f j := by
  rw [range_succ_eq_insert, sum_insert (by simp)]

/-! ## The identity `(u Π_i)' = i (Σ_{j ≠ i} Π_j/(j-i) + (H_i - H_{n-i}) Π_i)` -/

theorem phiI_kappa {n i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ n) (u : ℝ) :
    phiI n i u + u * deriv (phiI n i) u = i * ((∑ j ∈ Icc 1 n, phiI n j u / ((j:ℝ) - i)) +
      (harmonicSum i - harmonicSum (n - i)) * phiI n i u) := by
  set S := Icc 1 n with hS
  have hiS : i ∈ S := mem_Icc.mpr ⟨h1, hi⟩
  have hipos : (i:ℝ) ≠ 0 := by positivity
  have hd : deriv (phiI n i) u = ∑ j ∈ S.erase i, prodI ((S.erase i).erase j) u * (-1 / (j:ℝ)) :=
    (prodI_hasDerivAt (S.erase i) u).deriv
  have hterm : ∀ j ∈ S.erase i, (i:ℝ) * (phiI n j u / ((j:ℝ) - i)) =
      u * (prodI ((S.erase i).erase j) u * (-1 / (j:ℝ))) +
        (i:ℝ) * (1 / ((j:ℝ) - i)) * phiI n i u := by
    intro j hj
    have hji : j ≠ i := (mem_erase.mp hj).1
    have hjS : j ∈ S := (mem_erase.mp hj).2
    have hj1 : 1 ≤ j := (mem_Icc.mp hjS).1
    have hjpos : (j:ℝ) ≠ 0 := by positivity
    have hne : (j:ℝ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hji)
    have w1 : phiI n i u = (1 - u / (j:ℝ)) * prodI ((S.erase i).erase j) u :=
      (prodI_erase hj u).symm
    have w2 : phiI n j u = (1 - u / (i:ℝ)) * prodI ((S.erase i).erase j) u := by
      have : i ∈ S.erase j := mem_erase.mpr ⟨hji.symm, hiS⟩
      rw [erase_right_comm]
      exact (prodI_erase this u).symm
    rw [w1, w2]
    field_simp
    ring
  have hsum : ∑ j ∈ S, phiI n j u / ((j:ℝ) - i) = ∑ j ∈ S.erase i, phiI n j u / ((j:ℝ) - i) :=
    (sum_erase S (by simp)).symm
  have hharm : ∑ j ∈ S.erase i, 1 / ((j:ℝ) - i) =
      harmonicSum (n - i) - harmonicSum i + 1 / (i:ℝ) := by
    have h2 := signed_row_sum hi
    rw [sum_range_eq_Icc] at h2
    rw [sum_erase S (by simp)]
    have e : (1:ℝ) / (((0:ℕ):ℝ) - i) = -(1 / (i:ℝ)) := by
      rw [Nat.cast_zero, zero_sub, div_neg]
    rw [e] at h2
    linarith
  rw [hsum, mul_add, mul_sum, sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← hd, ← sum_mul,
    ← mul_sum, hharm]
  field_simp
  ring

/-- `π_0 = φ` and `π_j = Π_j` for `j ≥ 1`. -/
noncomputable def piI (n m j : ℕ) : ℝ → ℝ := if j = 0 then phiI n m else phiI n j

theorem piI_zero (n m : ℕ) : piI n m 0 = phiI n m := by simp [piI]

theorem piI_pos (n m : ℕ) {j : ℕ} (hj : j ≠ 0) : piI n m j = phiI n j := by simp [piI, hj]

theorem piI_differentiable (n m j : ℕ) : Differentiable ℝ (piI n m j) := by
  unfold piI
  split_ifs
  · exact prodI_differentiable _
  · exact prodI_differentiable _

/-- The identity for `(u Π_i)'` with the sum over `0 ≤ j ≤ n`, where `π_0 = φ`. -/
theorem piI_kappa {n i : ℕ} (m : ℕ) (h1 : 1 ≤ i) (hi : i ≤ n) (u : ℝ) :
    piI n m i u + u * deriv (piI n m i) u =
      i * ((∑ j ∈ range (n + 1), piI n m j u / ((j:ℝ) - i)) -
        (harmonicSum (n - i) - harmonicSum i) * piI n m i u) + piI n m 0 u := by
  have hipos : (i:ℝ) ≠ 0 := by positivity
  have e : ∑ j ∈ Icc 1 n, piI n m j u / ((j:ℝ) - i) = ∑ j ∈ Icc 1 n, phiI n j u / ((j:ℝ) - i) :=
    sum_congr rfl fun j hj => by
      rw [piI_pos n m (by have := (mem_Icc.mp hj).1; omega)]
  rw [sum_range_eq_Icc, e, piI_pos n m (by omega), piI_zero, phiI_kappa h1 hi, Nat.cast_zero,
    zero_sub]
  field_simp
  ring

/-! ## The separation of the common part of the kernels -/

theorem cI_cast (j m : ℕ) : ((cI j m : ℚ) : ℝ) = 1 / (j:ℝ) - 1 / (m:ℝ) := by
  simp [cI]

/-- `Π_j - φ = c_j u V_j`. -/
theorem phiI_sub {n j m : ℕ} (hj : j ∈ (Icc 1 n).erase m) (hm1 : 1 ≤ m) (hmn : m ≤ n) (u : ℝ) :
    phiI n j u = phiI n m u + ((cI j m : ℚ) : ℝ) * (u * Vker n j m u) := by
  have hjm : j ≠ m := (mem_erase.mp hj).1
  have hj1 : 1 ≤ j := mem_Icc_erase hj
  have hm : m ∈ (Icc 1 n).erase j := mem_erase.mpr ⟨hjm.symm, mem_Icc.mpr ⟨hm1, hmn⟩⟩
  have w1 : phiI n m u = (1 - u / (j:ℝ)) * Vker n j m u := (prodI_erase hj u).symm
  have w2 : phiI n j u = (1 - u / (m:ℝ)) * Vker n j m u := by
    rw [Vker_eq, erase_right_comm]
    exact (prodI_erase hm u).symm
  rw [w1, w2, cI_cast]
  ring

/-- `(u Π_j)' = (u φ)' + c_j u (2 V_j + u V_j')`. -/
theorem kappa_split {n j m : ℕ} (hj : j ∈ (Icc 1 n).erase m) (hm1 : 1 ≤ m) (hmn : m ≤ n) (u : ℝ) :
    phiI n j u + u * deriv (phiI n j) u =
      phiI n m u + u * deriv (phiI n m) u + u * (((cI j m : ℚ) : ℝ) * fker n j m u) := by
  have hφ := (prodI_differentiable ((Icc 1 n).erase m) u).hasDerivAt
  have hV := (prodI_differentiable (((Icc 1 n).erase m).erase j) u).hasDerivAt
  have hsum := hφ.add (((hasDerivAt_id u).mul hV).const_mul ((cI j m : ℚ) : ℝ))
  have hfun : phiI n j = fun u => phiI n m u + ((cI j m : ℚ) : ℝ) * (u * Vker n j m u) :=
    funext (phiI_sub hj hm1 hmn)
  have hd : deriv (phiI n j) u = deriv (phiI n m) u +
      ((cI j m : ℚ) : ℝ) * (1 * Vker n j m u + u * deriv (Vker n j m) u) := by
    rw [hfun]
    exact hsum.deriv
  rw [hd, phiI_sub hj hm1 hmn u]
  unfold fker
  ring

/-! ## The values at `u = 1` -/

theorem phiI_one_eq_zero {n j : ℕ} (hn : 1 ≤ n) (hj : j ≠ 1) : phiI n j 1 = 0 := by
  unfold phiI
  exact prod_eq_zero (i := 1) (mem_erase.mpr ⟨hj.symm, mem_Icc.mpr ⟨le_rfl, hn⟩⟩) (by simp)

theorem phiI_one_one {n : ℕ} (hn : 1 ≤ n) : phiI n 1 1 = 1 / (n:ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp [phiI]
  | succ n hn ih =>
    have e : (Icc 1 (n + 1)).erase 1 = insert (n + 1) ((Icc 1 n).erase 1) := by
      ext k
      simp only [mem_erase, mem_Icc, mem_insert]
      omega
    have hnpos : (n:ℝ) ≠ 0 := by positivity
    unfold phiI at ih ⊢
    rw [e, prod_insert (by simp), ih]
    push_cast
    field_simp
    ring

/-! ## The algebra behind the derivative in the proof of the reconstruction formula -/

/-- Here `Γ_i = b_i G(is)`, `γ_i = b_i g(is)`, `A_j` are the averages with a fixed node for the grid
`0, s, …, ns`, `s = x/u`, and `hh j = H_{n-j} - H_j`. -/
theorem recon_algebra (n : ℕ) {u x : ℝ} (hu : u ≠ 0) (hx : x ≠ 0) (π π' Γ γ A hh : ℕ → ℝ)
    (hnode : ∀ j ∈ range (n + 1), (x / u) * A j = (x / u) * γ j +
      ((∑ i ∈ range (n + 1), Γ i / ((i:ℝ) - j)) + hh j * Γ j))
    (hJ : ∀ i ∈ range (n + 1), i ≠ 0 → π i + u * π' i =
      i * ((∑ j ∈ range (n + 1), π j / ((j:ℝ) - i)) - hh i * π i) + π 0) :
    π' 0 * γ 0 + ((1 / x) * ∑ j ∈ range (n + 1),
        π j * ((∑ i ∈ range (n + 1), Γ i / ((i:ℝ) - j)) + hh j * Γ j) +
      (u / x) * ∑ j ∈ range (n + 1),
        (π' j * ((∑ i ∈ range (n + 1), Γ i / ((i:ℝ) - j)) + hh j * Γ j) +
          π j * (((∑ i ∈ range (n + 1), (i:ℝ) * γ i / ((i:ℝ) - j)) + hh j * ((j:ℝ) * γ j)) *
            (-x / u ^ 2)))) =
      (1 / u) * ∑ j ∈ range (n + 1), (π j + u * π' j) * A j -
        (π 0 / u) * ∑ j ∈ range (n + 1), γ j := by
  set E : ℕ → ℝ := fun j => (∑ i ∈ range (n + 1), Γ i / ((i:ℝ) - j)) + hh j * Γ j with hE
  set Ed : ℕ → ℝ := fun j =>
    (∑ i ∈ range (n + 1), (i:ℝ) * γ i / ((i:ℝ) - j)) + hh j * ((j:ℝ) * γ j) with hEd
  -- the sums
  have hA : ∑ j ∈ range (n + 1), (π j + u * π' j) * E j =
      (x / u) * (∑ j ∈ range (n + 1), (π j + u * π' j) * A j -
        ∑ j ∈ range (n + 1), (π j + u * π' j) * γ j) := by
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have h := hnode j hj
    linear_combination (-(π j + u * π' j)) * h
  -- the swap of the sums
  have hswap : ∑ j ∈ range (n + 1), π j * Ed j =
      -∑ i ∈ range (n + 1), γ i * ((i:ℝ) * ((∑ j ∈ range (n + 1), π j / ((j:ℝ) - i)) -
        hh i * π i)) := by
    have h1 : ∑ j ∈ range (n + 1), π j * ∑ i ∈ range (n + 1), (i:ℝ) * γ i / ((i:ℝ) - j) =
        ∑ i ∈ range (n + 1), -(γ i * ((i:ℝ) * ∑ j ∈ range (n + 1), π j / ((j:ℝ) - i))) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← neg_sub (j:ℝ) (i:ℝ), div_neg]
      ring
    simp only [hEd, mul_add, sum_add_distrib]
    rw [h1, ← sum_add_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  -- the identity (J)
  have hK : ∑ i ∈ range (n + 1), γ i * ((i:ℝ) * ((∑ j ∈ range (n + 1), π j / ((j:ℝ) - i)) -
      hh i * π i)) = ∑ j ∈ range (n + 1), (π j + u * π' j) * γ j -
        π 0 * ∑ j ∈ range (n + 1), γ j - u * π' 0 * γ 0 := by
    have hL := sum_range_succ' (fun i : ℕ => γ i * ((i:ℝ) *
      ((∑ j ∈ range (n + 1), π j / ((j:ℝ) - i)) - hh i * π i))) n
    have hR := sum_range_succ' (fun i : ℕ => (π i + u * π' i) * γ i - π 0 * γ i) n
    have h1 : ∑ i ∈ range n, γ (i + 1) * (((i + 1 : ℕ):ℝ) *
        ((∑ j ∈ range (n + 1), π j / ((j:ℝ) - ((i + 1 : ℕ):ℝ))) - hh (i + 1) * π (i + 1))) =
        ∑ i ∈ range n, ((π (i + 1) + u * π' (i + 1)) * γ (i + 1) - π 0 * γ (i + 1)) := by
      refine sum_congr rfl fun i hi => ?_
      have h := hJ (i + 1) (mem_range.mpr (by have := mem_range.mp hi; omega)) (by omega)
      linear_combination (-γ (i + 1)) * h
    rw [mul_sum, ← sum_sub_distrib, hL, hR, h1, Nat.cast_zero]
    ring
  have hsplit : ∑ j ∈ range (n + 1), (π' j * E j + π j * (Ed j * (-x / u ^ 2))) =
      ∑ j ∈ range (n + 1), π' j * E j + (∑ j ∈ range (n + 1), π j * Ed j) * (-x / u ^ 2) := by
    rw [sum_add_distrib, sum_mul]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  have hA' : ∑ j ∈ range (n + 1), π j * E j + u * ∑ j ∈ range (n + 1), π' j * E j =
      ∑ j ∈ range (n + 1), (π j + u * π' j) * E j := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [hA] at hA'
  rw [hsplit, hswap, hK, eq_sub_of_add_eq hA']
  field_simp
  ring

end Sendov
