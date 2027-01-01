import SendovSecond.Lemma2

/-! # Lemma 4 and the certificate theorem.
Paper: Lemma 4. -/

open Finset Set Polynomial
open scoped ENNReal
namespace Whitney.Second
open Kryakin

/-! ## The Lagrange basis at the integers `0,…,N` -/

/-- The value at `x` of the basis polynomial with index `m` for the points `0,…,N`. -/
noncomputable def bas (N m : ℕ) (x : ℝ) : ℝ :=
  ∏ l ∈ (Finset.range (N+1)).erase m, ((m:ℝ) - l)⁻¹ * (x - l)

theorem eval_basis_nat (N m : ℕ) (x : ℝ) :
    (Lagrange.basis (Finset.range (N+1)) (fun l : ℕ => (l:ℝ)) m).eval x = bas N m x := by
  simp [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, bas]

theorem bas_succ {N m : ℕ} (hm : m ≤ N) (x : ℝ) :
    bas (N+1) m x = bas N m x * (((m:ℝ) - ((N+1 : ℕ):ℝ))⁻¹ * (x - ((N+1:ℕ):ℝ))) := by
  unfold bas
  rw [Finset.range_add_one (n := N+1), Finset.erase_insert_of_ne (by omega),
    Finset.prod_insert (by simp), mul_comm]

theorem sum_bas (N : ℕ) (x : ℝ) : ∑ m ∈ Finset.range (N+1), bas N m x = 1 := by
  have h := congrArg (Polynomial.eval x) (Lagrange.sum_basis (s := Finset.range (N+1))
    (v := fun l : ℕ => (l:ℝ)) (fun a _ b _ h => Nat.cast_injective (R := ℝ) h) ⟨0, by simp⟩)
  simpa [Polynomial.eval_finsetSum, eval_basis_nat] using h

/-- Away from the points the basis polynomial is `b_m Q_N(x)/(x-m)`. -/
theorem bas_eq : ∀ (N : ℕ) (x : ℝ), (∀ j : ℕ, j ≤ N → x ≠ j) → ∀ m : ℕ, m ≤ N →
    bas N m x = coeff N m * nodal N x / (x - m) := by
  intro N
  induction N with
  | zero =>
    intro x hx m hm
    have hm0 : m = 0 := by omega
    subst hm0
    have hx0 : x ≠ 0 := by simpa using hx 0 le_rfl
    simp [bas, coeff, nodal, hx0]
  | succ N ih =>
    intro x hx
    have hx' : ∀ j : ℕ, j ≤ N → x ≠ j := fun j hj => hx j (by omega)
    have low : ∀ m : ℕ, m ≤ N →
        bas (N+1) m x = coeff (N+1) m * nodal (N+1) x / (x - m) := by
      intro m hm
      have hxm : x - m ≠ 0 := sub_ne_zero.mpr (hx m (by omega))
      have hmN : (m:ℝ) - ((N:ℝ)+1) ≠ 0 := by
        have : (m:ℝ) < (N:ℝ)+1 := by exact_mod_cast Nat.lt_succ_of_le hm
        linarith
      have hN1 : ((N:ℝ)+1) ≠ 0 := by positivity
      have hc : coeff N m = coeff (N+1) m * ((N:ℝ)+1-m) / ((N:ℝ)+1) :=
        eq_div_of_mul_eq hN1 (coeff_step (by omega)).symm
      rw [bas_succ hm, ih x hx' m hm, nodal_succ, hc]
      push_cast
      have hmN' : ((N:ℝ)+1-m) ≠ 0 := by intro h; apply hmN; linarith
      field_simp
      ring
    intro m hm
    rcases Nat.lt_or_ge m (N+1) with h | h
    · exact low m (by omega)
    · have hmeq : m = N+1 := by omega
      subst hmeq
      have h1 := sum_bas (N+1) x
      have h2 := partial_fractions (n := N+1) hx
      rw [Finset.sum_range_succ] at h1
      unfold fractions at h2
      rw [Finset.sum_range_succ, mul_add] at h2
      have h3 : ∑ m ∈ Finset.range (N+1), bas (N+1) m x = nodal (N+1) x *
          ∑ j ∈ Finset.range (N+1), (-1:ℝ)^j * ((N+1).choose j : ℝ) / (x - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [low j (by have := Finset.mem_range.mp hj; omega)]
        unfold coeff
        ring
      have h4 : bas (N+1) (N+1) x = nodal (N+1) x *
          ((-1:ℝ)^(N+1) * ((N+1).choose (N+1) : ℝ) / (x - ((N+1:ℕ):ℝ))) := by
        linarith only [h1, h2, h3]
      rw [h4]
      unfold coeff
      ring

/-- The interpolation polynomial at `0,…,N`, away from the points. -/
theorem interp_nat_eval (N : ℕ) (y : ℕ → ℝ) {x : ℝ} (hx : ∀ j : ℕ, j ≤ N → x ≠ j) :
    (Lagrange.interpolate (Finset.range (N+1)) (fun l : ℕ => (l:ℝ)) y).eval x =
      ∑ m ∈ Finset.range (N+1), y m * (coeff N m * nodal N x / (x - m)) := by
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, eval_basis_nat,
    bas_eq N x hx m (by have := Finset.mem_range.mp hm; omega)]

/-! ## Elementary inequalities -/

theorem harm_up (k d : ℕ) {D : ℝ} (hD : 0 < D) (h : D ≤ (k:ℝ) + 1) :
    harmonicSum (k+d) ≤ harmonicSum k + d/D := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, harmonic_succ]
    have h1 : 1/(((k+d : ℕ):ℝ)+1) ≤ 1/D := by
      refine one_div_le_one_div_of_le hD ?_
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) d]
    push_cast at h1 ⊢
    rw [add_div]
    linarith

theorem harm_down (a e : ℕ) {D : ℝ} (h : (a:ℝ) + e ≤ D) :
    harmonicSum a + e/D ≤ harmonicSum (a+e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    push_cast at h
    have ih' := ih (by linarith)
    rw [← add_assoc, harmonic_succ]
    have h1 : 1/D ≤ 1/(((a+e : ℕ):ℝ)+1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast
      linarith
    push_cast at h1 ⊢
    rw [add_div]
    linarith

/-- `H_i + H_{N-1-i} ≤ 2 H_{⌊N/2⌋}` for `i ≤ (N-1)/2`. -/
theorem harm_pair {N i : ℕ} (hiN : 2*i + 1 ≤ N) :
    harmonicSum i + harmonicSum (N-1-i) ≤ 2 * harmonicSum (N/2) := by
  have hD : (0:ℝ) < ((N/2 : ℕ):ℝ) + 1/2 := by positivity
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show i ≤ N/2 by omega)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show N/2 ≤ N-1-i by omega)
  have h1 := harm_up (N/2) d hD (by linarith)
  have h2 := harm_down i e (D := ((N/2 : ℕ):ℝ) + 1/2) (by rw [he]; push_cast; linarith)
  rw [← hd] at h1
  rw [← he] at h2
  have hde : (d:ℝ) ≤ e := by exact_mod_cast (show d ≤ e by omega)
  have h3 : (d:ℝ)/(((N/2 : ℕ):ℝ) + 1/2) ≤ (e:ℝ)/(((N/2 : ℕ):ℝ) + 1/2) :=
    div_le_div_of_nonneg_right hde hD.le
  linarith

theorem cubic_bound {u : ℝ} (hu : 0 ≤ u) : u * (1 - u^2) ≤ 0.385 := by
  nlinarith [mul_nonneg (sq_nonneg (u - 97/168)) (show 0 ≤ u + 2*(97/168) by positivity)]

/-- `N |Q_N(i+u)| ≤ u(1-u²)` for `1 ≤ i ≤ (N-1)/2`, from (Qu). -/
theorem nodal_small {N i : ℕ} (hi : 1 ≤ i) (hiN : 2*i + 1 ≤ N) {u : ℝ} (hu : 0 ≤ u)
    (hu' : u ≤ 1) : (N:ℝ) * |nodal N (i + u)| ≤ u * (1 - u^2) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show i ≤ N - i by omega)
  have hN : N - i + i = N := by omega
  have hprod := nodal_product i (N - i) u
  rw [hN] at hprod
  have hchoose : (N:ℝ) ≤ N.choose i := by exact_mod_cast choose_inside (by omega) (by omega)
  have hn1 := block_nonneg 0 i (w := u) (by linarith)
  have hn2 := block_nonneg 0 i (w := -u) (by linarith)
  have hn3 := block_nonneg i k (w := -u) (by linarith)
  have hb1 := block_pair_drop (j := i) (by omega) hu hu'
  have hb2 := block_drop i k hu hu'
  have habs : (N.choose i : ℝ) * |nodal N (i+u)| =
      u * block 0 i u * (block 0 i (-u) * block i k (-u)) := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (N.choose i)), ← abs_mul, hprod, hk,
      block_split, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hu, abs_of_nonneg hn1, abs_of_nonneg (mul_nonneg hn2 hn3)]
  have h2 : block 0 i u * block 0 i (-u) * block i k (-u) ≤ (1 - u^2) * 1 :=
    mul_le_mul hb1 hb2 hn3 (by nlinarith)
  have h3 := mul_le_mul_of_nonneg_left h2 hu
  have h4 := mul_le_mul_of_nonneg_right hchoose (abs_nonneg (nodal N (i+u)))
  nlinarith

/-- `Σ_m 1/|i+u-m| ≤ H_i + 1/u + 1/(1-u) + H_{N-1-i}`. -/
theorem recip_sum {N i : ℕ} (hiN : i + 1 ≤ N) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    ∑ m ∈ Finset.range (N+1), 1 / |(i:ℝ) + u - m| ≤
      harmonicSum i + 1/u + 1/(1-u) + harmonicSum (N-1-i) := by
  have h1 : ∑ m ∈ Finset.range i, 1 / |(i:ℝ) + u - m| ≤ harmonicSum i := by
    unfold harmonicSum
    rw [← Finset.sum_range_reflect (fun m : ℕ => 1 / |(i:ℝ) + u - m|) i]
    refine Finset.sum_le_sum fun l hl => ?_
    have hl' := Finset.mem_range.mp hl
    have e : (((i - 1 - l : ℕ)):ℝ) = (i:ℝ) - 1 - l := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp
    rw [e, abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) l])]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2 : ∑ k ∈ Finset.range (N-1-i), 1 / |(i:ℝ) + u - ((i+1+1+k : ℕ):ℝ)| ≤
      harmonicSum (N-1-i) := by
    unfold harmonicSum
    refine Finset.sum_le_sum fun k _ => ?_
    have e : (i:ℝ) + u - ((i+1+1+k : ℕ):ℝ) = -((k:ℝ) + 2 - u) := by push_cast; ring
    rw [e, abs_neg, abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have e1 : (1:ℝ) / |(i:ℝ) + u - (i:ℕ)| = 1/u := by
    rw [show (i:ℝ) + u - (i:ℕ) = u by ring, abs_of_pos hu]
  have e2 : (1:ℝ) / |(i:ℝ) + u - ((i+1 : ℕ):ℝ)| = 1/(1-u) := by
    rw [show (i:ℝ) + u - ((i+1 : ℕ):ℝ) = -(1-u) by push_cast; ring, abs_neg,
      abs_of_pos (by linarith)]
  rw [show N + 1 = (i + 1 + 1) + (N - 1 - i) by omega, Finset.sum_range_add,
    Finset.sum_range_succ, Finset.sum_range_succ, e1, e2]
  linarith

/-- The second part of the proof of Lemma 4: `i < x < i+1`, `1 ≤ i ≤ (N-1)/2`. -/
theorem interp_mid {N : ℕ} {y : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hy : ∀ m : ℕ, m ≤ N → (N.choose m : ℝ) * |y m| ≤ B)
    (hc2 : B * (2 + 0.77 * harmonicSum (N/2)) ≤ N)
    {i : ℕ} (hi : 1 ≤ i) (hiN : 2*i + 1 ≤ N) {x : ℝ} (hx : x ∈ Set.Ioo (i:ℝ) ((i:ℝ)+1)) :
    |(Lagrange.interpolate (Finset.range (N+1)) (fun l : ℕ => (l:ℝ)) y).eval x| ≤ 1 := by
  obtain ⟨u, rfl⟩ : ∃ u, x = (i:ℝ) + u := ⟨x - i, by ring⟩
  have hu : 0 < u := by linarith [hx.1]
  have hu' : u < 1 := by linarith [hx.2]
  have hne : ∀ j : ℕ, j ≤ N → (i:ℝ) + u ≠ j := by
    intro j _ hj
    have h1 : (i:ℝ) < j := by linarith
    have h2 : (j:ℝ) < (i:ℝ) + 1 := by linarith
    have h1' : i < j := by exact_mod_cast h1
    have h2' : j < i + 1 := by exact_mod_cast h2
    omega
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [interp_nat_eval N y hne]
  set ν := nodal N ((i:ℝ) + u)
  have hterm : ∀ m ∈ Finset.range (N+1),
      |y m * (coeff N m * ν / ((i:ℝ) + u - m))| ≤ B * (|ν| * (1 / |(i:ℝ) + u - m|)) := by
    intro m hm
    have hm' : m ≤ N := by have := Finset.mem_range.mp hm; omega
    rw [abs_mul, abs_div, abs_mul, coeff_abs]
    have e : |y m| * ((N.choose m : ℝ) * |ν| / |(i:ℝ) + u - m|) =
        ((N.choose m : ℝ) * |y m|) * (|ν| * (1 / |(i:ℝ) + u - m|)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (hy m hm') (by positivity)
  have hsum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hrec := recip_sum (N := N) (i := i) (by omega) hu hu'
  have hpair := harm_pair hiN
  have hsmall := nodal_small hi hiN hu.le hu'.le
  have hcub := cubic_bound hu.le
  have hH : 0 ≤ harmonicSum (N/2) := Finset.sum_nonneg fun k _ => by positivity
  set s := u * (1 - u^2) with hs
  have e1 : s * (1/u) = 1 - u^2 := by rw [hs]; field_simp
  have e2 : s * (1/(1-u)) = u * (1 + u) := by
    have : (1:ℝ) - u ≠ 0 := by linarith
    rw [hs]; field_simp; ring
  have hs0 : 0 ≤ s := by rw [hs]; exact mul_nonneg hu.le (by nlinarith)
  set R := ∑ m ∈ Finset.range (N+1), 1 / |(i:ℝ) + u - m| with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun k _ => by positivity
  -- N * |L| ≤ B * (N |ν|) * R ≤ B * s * R
  have h1 : (N:ℝ) * (B * (|ν| * R)) ≤ B * (s * R) := by
    have := mul_le_mul_of_nonneg_right hsmall hR0
    nlinarith [mul_le_mul_of_nonneg_left this hB]
  have h2 : s * R ≤ 2 + 0.77 * harmonicSum (N/2) := by
    have h3 : s * R ≤ s * (harmonicSum i + 1/u + 1/(1-u) + harmonicSum (N-1-i)) :=
      mul_le_mul_of_nonneg_left hrec hs0
    have h4 : s * (harmonicSum i + harmonicSum (N-1-i)) ≤ 0.385 * (2 * harmonicSum (N/2)) :=
      mul_le_mul hcub hpair (by
        have a1 : 0 ≤ harmonicSum i := Finset.sum_nonneg fun k _ => by positivity
        have a2 : 0 ≤ harmonicSum (N-1-i) := Finset.sum_nonneg fun k _ => by positivity
        linarith) (by norm_num)
    nlinarith
  have h5 := mul_le_mul_of_nonneg_left h2 hB
  have h6 : (N:ℝ) * |∑ m ∈ Finset.range (N+1), y m * (coeff N m * ν / ((i:ℝ) + u - m))| ≤ N * 1 := by
    have := mul_le_mul_of_nonneg_left hsum hN.le
    linarith
  exact le_of_mul_le_mul_left h6 hN

/-- Abel's transformation: nonnegative partial sums against a nonincreasing nonnegative
sequence give a nonnegative sum. -/
theorem abel_nonneg (N : ℕ) (c q : ℕ → ℝ) (hS : ∀ M : ℕ, M ≤ N → 0 ≤ ∑ i ∈ Finset.range M, c i)
    (hq : ∀ i : ℕ, i < N → 0 ≤ q i) (hmono : ∀ i : ℕ, i + 1 < N → q (i+1) ≤ q i) :
    0 ≤ ∑ i ∈ Finset.range N, c i * q i := by
  have key : ∀ M : ℕ, M < N →
      (∑ i ∈ Finset.range M, c i) * q M ≤ ∑ i ∈ Finset.range M, c i * q i := by
    intro M
    induction M with
    | zero => intro _; simp
    | succ M ih =>
      intro hM
      have h1 := ih (by omega)
      have h2 := hS (M+1) (by omega)
      have h3 := hmono M hM
      rw [Finset.sum_range_succ] at h2 ⊢
      rw [Finset.sum_range_succ]
      have h4 := mul_le_mul_of_nonneg_left h3 h2
      nlinarith
  cases N with
  | zero => simp
  | succ M =>
    have h1 := key M (by omega)
    have h2 := hS (M+1) le_rfl
    have h3 := hq M (by omega)
    rw [Finset.sum_range_succ] at h2 ⊢
    nlinarith [mul_nonneg h2 h3]

/-- `p(x) = ∏_{l=1}^N (1 - x/l)`. -/
noncomputable def pp (N : ℕ) (x : ℝ) : ℝ := ∏ i ∈ Finset.range N, (1 - x / ((i:ℝ)+1))

/-- `p - x p' ≤ 1` on `[0,1)`, written as `p (1 + x Σ_l 1/(l-x)) ≤ 1`. -/
theorem pp_bound (N : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    0 ≤ pp N x ∧ pp N x ≤ 1 ∧
      pp N x * (1 + x * ∑ i ∈ Finset.range N, 1 / ((i:ℝ) + 1 - x)) ≤ 1 := by
  induction N with
  | zero => simp [pp]
  | succ N ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have hN : (0:ℝ) < (N:ℝ) + 1 := by positivity
    have hNx : (0:ℝ) < (N:ℝ) + 1 - x := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hN' := hN.ne'
    have hNx' := hNx.ne'
    have hd : 0 ≤ x / ((N:ℝ)+1) := div_nonneg hx hN.le
    have hf0 : 0 ≤ 1 - x / ((N:ℝ)+1) := by
      rw [sub_nonneg, div_le_one hN]
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have hpp : pp (N+1) x = pp N x * (1 - x / ((N:ℝ)+1)) := Finset.prod_range_succ _ _
    refine ⟨?_, ?_, ?_⟩
    · rw [hpp]; exact mul_nonneg h0 hf0
    · rw [hpp]; exact (mul_le_of_le_one_right h0 (by linarith)).trans h1
    · rw [hpp, Finset.sum_range_succ]
      have e : pp N x * (1 - x / ((N:ℝ)+1)) * (1 + x * (∑ i ∈ Finset.range N,
          1 / ((i:ℝ) + 1 - x) + 1 / ((N:ℝ) + 1 - x))) =
          (1 - x / ((N:ℝ)+1)) * (pp N x * (1 + x * ∑ i ∈ Finset.range N,
            1 / ((i:ℝ) + 1 - x))) + pp N x * (x / ((N:ℝ)+1)) := by
        field_simp
        ring
      rw [e]
      have a1 := mul_le_mul_of_nonneg_left h2 hf0
      have a2 := mul_le_mul_of_nonneg_right h1 hd
      linarith

/-- The first part of the proof of Lemma 4: `0 < x < 1`; only (c1) is used. -/
theorem interp_first {N : ℕ} {y β : ℕ → ℝ} (h0 : |y 0| ≤ 1)
    (hy : ∀ m : ℕ, 1 ≤ m → m ≤ N → (N.choose m : ℝ) * |y m| ≤ β m)
    (c1 : ∀ M : ℕ, M ≤ N → 0 ≤ ∑ i ∈ Finset.range M, (1 - β (i+1)) / ((i:ℝ)+1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    |(Lagrange.interpolate (Finset.range (N+1)) (fun l : ℕ => (l:ℝ)) y).eval x| ≤ 1 := by
  have hne : ∀ j : ℕ, j ≤ N → x ≠ j := by
    intro j _ hj
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      rw [Nat.cast_zero] at hj
      linarith [hx.1]
    · have : (1:ℝ) ≤ j := by exact_mod_cast h
      linarith [hx.2]
  rw [interp_nat_eval N y hne]
  obtain ⟨hp0, hp1, hp2⟩ := pp_bound N hx.1.le hx.2
  have hνe : nodal N x = x * pp N x := rfl
  have hν0 : 0 ≤ nodal N x := by rw [hνe]; exact mul_nonneg hx.1.le hp0
  rw [Finset.sum_range_succ']
  have ht0 : |y 0 * (coeff N 0 * nodal N x / (x - ((0:ℕ):ℝ)))| ≤ pp N x := by
    have e : coeff N 0 * nodal N x / (x - ((0:ℕ):ℝ)) = pp N x := by
      rw [hνe, Nat.cast_zero, sub_zero]
      unfold coeff
      rw [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, one_mul,
        mul_div_cancel_left₀ _ hx.1.ne']
    rw [e, abs_mul, abs_of_nonneg hp0]
    exact mul_le_of_le_one_left hp0 h0
  have hpos : ∀ i : ℕ, (0:ℝ) < (i:ℝ) + 1 - x := fun i => by
    linarith [hx.2, Nat.cast_nonneg (α := ℝ) i]
  have hterm : ∀ i ∈ Finset.range N,
      |y (i+1) * (coeff N (i+1) * nodal N x / (x - ((i+1:ℕ):ℝ)))| ≤
        β (i+1) * (nodal N x / ((i:ℝ) + 1 - x)) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [abs_mul, abs_div, abs_mul, coeff_abs, abs_of_nonneg hν0]
    have e : |x - ((i+1:ℕ):ℝ)| = (i:ℝ) + 1 - x := by
      rw [abs_sub_comm]
      push_cast
      exact abs_of_pos (hpos i)
    rw [e]
    have e' : |y (i+1)| * ((N.choose (i+1) : ℝ) * nodal N x / ((i:ℝ) + 1 - x)) =
        ((N.choose (i+1) : ℝ) * |y (i+1)|) * (nodal N x / ((i:ℝ) + 1 - x)) := by ring
    rw [e']
    exact mul_le_mul_of_nonneg_right (hy (i+1) (by omega) (by omega))
      (div_nonneg hν0 (hpos i).le)
  have hsum := (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum hterm)) ht0)
  have habel := abel_nonneg N (fun i => (1 - β (i+1)) / ((i:ℝ)+1))
    (fun i => ((i:ℝ)+1) * nodal N x / ((i:ℝ) + 1 - x)) c1
    (fun i _ => div_nonneg (mul_nonneg (by positivity) hν0) (hpos i).le)
    (fun i _ => by
      have h1 := hpos i
      have h2 := hpos (i+1)
      push_cast at h2 ⊢
      rw [div_le_div_iff₀ h2 h1]
      nlinarith [mul_nonneg hν0 hx.1.le])
  have e3 : ∑ i ∈ Finset.range N, (1 - β (i+1)) / ((i:ℝ)+1) *
      (((i:ℝ)+1) * nodal N x / ((i:ℝ) + 1 - x)) =
      ∑ i ∈ Finset.range N, nodal N x / ((i:ℝ)+1-x) -
        ∑ i ∈ Finset.range N, β (i+1) * (nodal N x / ((i:ℝ) + 1 - x)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := (hpos i).ne'
    have h2 : (i:ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have e4 : pp N x * (1 + x * ∑ i ∈ Finset.range N, 1 / ((i:ℝ) + 1 - x)) =
      pp N x + ∑ i ∈ Finset.range N, nodal N x / ((i:ℝ)+1-x) := by
    rw [mul_add, mul_one, ← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hνe]
    ring
  rw [e3] at habel
  linarith

/-! ## The half-range statement, reflection and dilation -/

/-- The left half of Lemma 4 for the points `0,…,N`: `0 ≤ x ≤ N/2`. -/
theorem interp_half {N : ℕ} (hN : 2 ≤ N) {y β : ℕ → ℝ} {B : ℝ} (h0 : |y 0| ≤ 1)
    (hy : ∀ m : ℕ, 1 ≤ m → m ≤ N → (N.choose m : ℝ) * |y m| ≤ β m)
    (c1 : ∀ M : ℕ, M ≤ N → 0 ≤ ∑ i ∈ Finset.range M, (1 - β (i+1)) / ((i:ℝ)+1))
    (c2 : 3 ≤ N → 1 ≤ B ∧ (∀ m : ℕ, 1 ≤ m → m ≤ N → β m ≤ B) ∧
      B * (2 + 0.77 * harmonicSum (N/2)) ≤ N)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : 2 * x ≤ N) :
    |(Lagrange.interpolate (Finset.range (N+1)) (fun l : ℕ => (l:ℝ)) y).eval x| ≤ 1 := by
  set L := Lagrange.interpolate (Finset.range (N+1)) (fun l : ℕ => (l:ℝ)) y
  have cell : ∀ i : ℕ, 2*i + 1 ≤ N → ∀ z ∈ Set.Icc (i:ℝ) ((i:ℝ)+1), |L.eval z| ≤ 1 := by
    intro i hi z hz
    have hopen : ∀ w ∈ Set.Ioo (i:ℝ) ((i:ℝ)+1), |L.eval w| ≤ 1 := by
      intro w hw
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h
        exact interp_first h0 hy c1 (by simpa using hw)
      · obtain ⟨hB1, hβ, hc⟩ := c2 (by omega)
        refine interp_mid (by linarith) (fun m hm => ?_) hc h hi hw
        rcases Nat.eq_zero_or_pos m with h' | h'
        · subst h'
          simpa using h0.trans hB1
        · exact (hy m h' hm).trans (hβ m h' hm)
    have hcl : z ∈ closure (Set.Ioo (i:ℝ) ((i:ℝ)+1)) := by
      rw [closure_Ioo (by linarith)]
      exact hz
    exact le_on_closure hopen (L.continuous.abs.continuousOn) continuousOn_const hcl
  set i := ⌊x⌋₊ with hidef
  have hfl : (i:ℝ) ≤ x := Nat.floor_le hx0
  have hfl' : x < (i:ℝ) + 1 := Nat.lt_floor_add_one x
  by_cases hc : 2*i + 1 ≤ N
  · exact cell i hc x ⟨hfl, hfl'.le⟩
  · have h2i : ((2*i : ℕ):ℝ) ≤ N := by push_cast; linarith
    have h2i' : 2*i ≤ N := by exact_mod_cast h2i
    have hN2 : N = 2*i := by omega
    have hi1 : 1 ≤ i := by omega
    have hxi : x = i := by
      have : (N:ℝ) = 2*i := by exact_mod_cast hN2
      linarith
    have hc' : ((i-1 : ℕ):ℝ) = (i:ℝ) - 1 := by rw [Nat.cast_sub hi1]; simp
    exact cell (i-1) (by omega) x ⟨by rw [hc', hxi]; linarith, by rw [hc', hxi]; linarith⟩

/-- Reflection of the points `0,…,N`. -/
theorem interp_reflect (N : ℕ) (y : ℕ → ℝ) (x : ℝ) :
    (Lagrange.interpolate (Finset.range (N+1)) (fun l : ℕ => (l:ℝ)) y).eval ((N:ℝ) - x) =
      (Lagrange.interpolate (Finset.range (N+1)) (fun l : ℕ => (l:ℝ))
        (fun m => y (N - m))).eval x := by
  have hinj : Set.InjOn (fun l : ℕ => (l:ℝ)) (Finset.range (N+1)) :=
    fun a _ b _ h => Nat.cast_injective (R := ℝ) h
  set P := Lagrange.interpolate (Finset.range (N+1)) (fun l : ℕ => (l:ℝ)) y with hP
  have hPd : P.natDegree ≤ N := by
    have h := Lagrange.degree_interpolate_le (s := Finset.range (N+1)) y hinj
    simp only [Finset.card_range, Nat.add_sub_cancel] at h
    exact Polynomial.natDegree_le_of_degree_le h
  have hQ : P.comp (Polynomial.C (N:ℝ) - Polynomial.X) =
      Lagrange.interpolate (Finset.range (N+1)) (fun l : ℕ => (l:ℝ)) (fun m => y (N - m)) := by
    refine Lagrange.eq_interpolate_of_eval_eq _ hinj ?_ ?_
    · have h1 : (P.comp (Polynomial.C (N:ℝ) - Polynomial.X)).natDegree ≤ N := by
        refine (Polynomial.natDegree_comp_le).trans ?_
        have h2 : (Polynomial.C (N:ℝ) - Polynomial.X).natDegree ≤ 1 := by
          refine (Polynomial.natDegree_sub_le _ _).trans ?_
          simp
        calc P.natDegree * (Polynomial.C (N:ℝ) - Polynomial.X).natDegree
            ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ h2
          _ ≤ N := by simpa using hPd
      rw [Finset.card_range]
      exact lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le h1) (by exact_mod_cast Nat.lt_succ_self N)
    · intro m hm
      have hm' : m ≤ N := by have := Finset.mem_range.mp hm; omega
      rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
        ← Nat.cast_sub hm']
      exact Lagrange.eval_interpolate_at_node y hinj (Finset.mem_range.mpr (by omega))
  rw [← hQ, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]

/-- Interpolation commutes with a dilation of the points. -/
theorem interpolate_scale (s : Finset ℕ) (v r : ℕ → ℝ) {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    (Lagrange.interpolate s (fun i => c * v i) r).eval (c * x) =
      (Lagrange.interpolate s v r).eval x := by
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Lagrange.basis, Polynomial.eval_prod, Lagrange.basisDivisor,
    Polynomial.eval_sub, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← mul_sub, ← mul_sub, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hc, one_mul]

theorem interpolate_smul (s : Finset ℕ) (v r : ℕ → ℝ) (c x : ℝ) :
    (Lagrange.interpolate s v (fun i => c * r i)).eval x =
      c * (Lagrange.interpolate s v r).eval x := by
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ## The certificate and Lemma 4 -/

/-- A certificate for the order `n`: numbers `β_1,…,β_N`, `N = n-1`, as in Lemma 4.
`c1` is (c1): `Σ_{m=1}^M (1-β_m)/m ≥ 0` for `M ≤ N` (index `i = m-1`), and `c2` is (c2) with
`β = max β_m`, required only for `n ≥ 4`.  The bound is needed for `1 ≤ m ≤ N-1` only, because
for `m = N` it is `|g(n)| ≤ 1`.  The symmetry `β_m = β_{N-m}` of the paper is not needed. -/
structure BetaCert (n : ℕ) (β : ℕ → ℝ) : Prop where
  last : β (n-1) = 1
  bound : ∀ g : ℝ → ℝ, Normalized n g → ∀ m : ℕ, 1 ≤ m → m + 2 ≤ n →
    ((n-1).choose m : ℝ) * |g (tnode n m)| ≤ β m
  c1 : ∀ M : ℕ, M ≤ n-1 → 0 ≤ ∑ i ∈ Finset.range M, (1 - β (i+1)) / ((i:ℝ)+1)
  c2 : 4 ≤ n → ∀ m : ℕ, 1 ≤ m → m ≤ n-1 →
    β m / ((n:ℝ)-1) * (2 + 0.77 * harmonicSum ((n-1)/2)) ≤ 1

/-- The polynomial `L[g]` of the paper on `[0,n]`: degree at most `n-1`, interpolation of `g`
at the points `t_m = m n/(n-1)`, `0 ≤ m ≤ n-1`. -/
noncomputable def interpN (n : ℕ) (g : ℝ → ℝ) : Polynomial ℝ :=
  Lagrange.interpolate (Finset.range n) (fun m : ℕ => tnode n m) (fun m : ℕ => g (tnode n m))

theorem cert_half {N : ℕ} (hN : 2 ≤ N) {β : ℕ → ℝ} (hβ : BetaCert (N+1) β) {g : ℝ → ℝ}
    (H : Normalized (N+1) g) {x : ℝ} (hx0 : 0 ≤ x) (hx : 2 * x ≤ N) :
    |(Lagrange.interpolate (Finset.range (N+1)) (fun l : ℕ => (l:ℝ))
      (fun m => g (tnode (N+1) m))).eval x| ≤ 1 := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlast := hβ.last
  simp only [Nat.add_sub_cancel] at hlast
  have hH : 0 ≤ harmonicSum (N/2) := Finset.sum_nonneg fun k _ => by positivity
  have hpos : (0:ℝ) < 2 + 0.77 * harmonicSum (N/2) := by positivity
  refine interp_half hN (β := β) (B := N / (2 + 0.77 * harmonicSum (N/2))) ?_ ?_ ?_ ?_ hx0 hx
  · have h := H.node_bound (by omega) (i := 0) (by omega)
    have e : tnode (N+1) 0 = 0 := by simp [tnode]
    show |g (tnode (N+1) 0)| ≤ 1
    rw [e]
    simpa using h.le
  · intro m hm hmN
    rcases Nat.lt_or_ge m N with h | h
    · have := hβ.bound g H m hm (by omega)
      simpa only [Nat.add_sub_cancel] using this
    · have hmeq : m = N := by omega
      subst hmeq
      have h := H.node_bound (by omega) (i := m+1) le_rfl
      have hm0 : (m:ℝ) ≠ 0 := hNpos.ne'
      have e : tnode (m+1) m = ((m+1 : ℕ):ℝ) := by
        unfold tnode
        push_cast
        rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hm0]
      show (m.choose m : ℝ) * |g (tnode (m+1) m)| ≤ β m
      rw [e, hlast]
      simpa using h.le
  · intro M hM
    exact hβ.c1 M (by omega)
  · intro h3
    have hc2 := hβ.c2 (by omega)
    simp only [Nat.add_sub_cancel] at hc2
    have hcast : ((N+1 : ℕ):ℝ) - 1 = N := by push_cast; ring
    rw [hcast] at hc2
    refine ⟨?_, ?_, ?_⟩
    · have h := hc2 N (by omega) le_rfl
      rw [hlast] at h
      rw [le_div_iff₀ hpos]
      have h' : (1:ℝ)/N * (2 + 0.77 * harmonicSum (N/2)) =
          (2 + 0.77 * harmonicSum (N/2))/N := by ring
      rw [h', div_le_one hNpos] at h
      linarith
    · intro m hm hmN
      have h := hc2 m hm hmN
      rw [le_div_iff₀ hpos]
      have h' : β m / N * (2 + 0.77 * harmonicSum (N/2)) =
          β m * (2 + 0.77 * harmonicSum (N/2)) / N := by ring
      rw [h', div_le_one hNpos] at h
      exact h
    · rw [div_mul_cancel₀ _ hpos.ne']

/-- Lemma 4: if the numbers `β_m` satisfy (c1) and (c2), then `|L[g]| ≤ 1` on `[0,n]` for every
normalized `g`. -/
theorem lemma4 {n : ℕ} (hn : 3 ≤ n) {β : ℕ → ℝ} (hβ : BetaCert n β) {g : ℝ → ℝ}
    (H : Normalized n g) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) n) : |(interpN n g).eval t| ≤ 1 := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hN : 2 ≤ N := by omega
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set c : ℝ := ((N+1 : ℕ):ℝ) / N with hc
  have hcpos : 0 < c := by rw [hc]; positivity
  have hnode : (fun m : ℕ => tnode (N+1) m) = fun m : ℕ => c * (m:ℝ) := by
    funext m
    unfold tnode
    rw [hc]
    push_cast
    rw [add_sub_cancel_right]
    ring
  have heval : (interpN (N+1) g).eval t = (Lagrange.interpolate (Finset.range (N+1))
      (fun l : ℕ => (l:ℝ)) (fun m => g (tnode (N+1) m))).eval (t / c) := by
    unfold interpN
    rw [hnode]
    conv_lhs => rw [show t = c * (t / c) by field_simp]
    exact interpolate_scale _ _ _ hcpos.ne' _
  rw [heval]
  set v := t / c with hv
  have hv0 : 0 ≤ v := div_nonneg ht.1 hcpos.le
  have hvN : v ≤ N := by
    rw [hv, div_le_iff₀ hcpos]
    have e : (N:ℝ) * c = ((N+1 : ℕ):ℝ) := by rw [hc]; field_simp
    rw [e]
    exact ht.2
  rcases le_total (2 * v) N with h | h
  · exact cert_half hN hβ H hv0 h
  · have hr := interp_reflect N (fun m => g (tnode (N+1) m)) ((N:ℝ) - v)
    rw [sub_sub_cancel] at hr
    rw [hr]
    have hdata : Lagrange.interpolate (Finset.range (N+1)) (fun l : ℕ => (l:ℝ))
        (fun m => (fun m => g (tnode (N+1) m)) (N - m)) =
        Lagrange.interpolate (Finset.range (N+1)) (fun l : ℕ => (l:ℝ))
          (fun m => (fun s => g (((N+1 : ℕ):ℝ) - s)) (tnode (N+1) m)) := by
      refine Lagrange.interpolate_eq_of_values_eq_on _ _ fun m hm => ?_
      have hm' : m ≤ N := by have := Finset.mem_range.mp hm; omega
      show g (tnode (N+1) (N - m)) = g (((N+1 : ℕ):ℝ) - tnode (N+1) m)
      congr 1
      unfold tnode
      rw [Nat.cast_sub hm']
      push_cast
      rw [add_sub_cancel_right]
      field_simp
    rw [hdata]
    exact cert_half hN hβ H.reflect (by linarith) (by linarith)

/-- A certificate for the order `n ≥ 3` gives the inequality of Theorem 1 for this `n`
(the passage from `[0,n]` to `[0,1]`). -/
theorem isDiffBound_of_cert {n : ℕ} (hn : 3 ≤ n) {β : ℕ → ℝ} (hβ : BetaCert n β) :
    IsDiffBound n 1 := by
  intro f hf
  rw [one_mul]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  set M : ℝ := (modulus n f (Set.Icc 0 1)).toReal + ε with hMdef
  have hε' : (0:ℝ) < ε := hε
  have h0 : 0 < M := by positivity
  have hM : modulus n f (Set.Icc 0 1) + ε = ENNReal.ofReal M := by
    rw [hMdef, ENNReal.ofReal_add ENNReal.toReal_nonneg hε'.le, ENNReal.ofReal_toReal hfin.ne]
    simp
  have hle : modulus n f (Set.Icc 0 1) ≤ ENNReal.ofReal M := hM ▸ le_self_add
  rw [hM]
  refine iSup₂_le fun x hx => ?_
  rw [interp_residual (by omega), Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn0 : 0 < n := by omega
  have hnr : (0:ℝ) < n := by exact_mod_cast hn0
  have hn1 : (n:ℝ) - 1 ≠ 0 := by
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnorm : Normalized n (fun t => M⁻¹ * residual n f (t/n)) := by
    refine ⟨dilate_residual hn0 hf M⁻¹, ?_⟩
    rw [dilate_modulus hn0]
    refine (mul_le_mul_right hle _).trans ?_
    rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (inv_pos.mpr h0),
      inv_mul_cancel₀ h0.ne', ENNReal.ofReal_one]
  have h4 := lemma4 hn hβ hnorm (t := n * x)
    ⟨mul_nonneg hnr.le hx.1, mul_le_of_le_one_right hnr.le hx.2⟩
  have hrel : (interpN n (fun t => M⁻¹ * residual n f (t/n))).eval (n * x) =
      M⁻¹ * (interp n (residual n f)).eval x := by
    show (Lagrange.interpolate (Finset.range n) (fun m : ℕ => tnode n m)
        (fun m : ℕ => M⁻¹ * residual n f (tnode n m / n))).eval (n * x) =
      M⁻¹ * (Lagrange.interpolate (Finset.range n) (fun m : ℕ => (m:ℝ) / ((n:ℝ) - 1))
        (fun m : ℕ => residual n f ((m:ℝ) / ((n:ℝ) - 1)))).eval x
    have hnode : (fun m : ℕ => tnode n m) = fun m : ℕ => (n:ℝ) * ((m:ℝ) / ((n:ℝ) - 1)) := by
      funext m
      unfold tnode
      ring
    have hdata : (fun m : ℕ => M⁻¹ * residual n f (tnode n m / n)) =
        fun m : ℕ => M⁻¹ * residual n f ((m:ℝ) / ((n:ℝ) - 1)) := by
      funext m
      congr 2
      unfold tnode
      field_simp
    rw [hdata, hnode, interpolate_scale _ _ _ hnr.ne', interpolate_smul]
  rw [hrel, abs_mul, abs_of_pos (inv_pos.mpr h0)] at h4
  calc |(interp n (residual n f)).eval x|
      = M * (M⁻¹ * |(interp n (residual n f)).eval x|) := by field_simp
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left h4 h0.le
    _ = M := mul_one M

end Whitney.Second
