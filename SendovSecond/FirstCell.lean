import SendovSecond.FirstCellPhi
import SendovSecond.Theorem1

/-! # The split inequality (F4), Lemma D and Proposition 1 (the first cell).
Note, (2.3), Lemma D and Proposition 1.  Here `v = (n-1) x / n` and
`p(v) = pp (n-1) v`. -/

open Finset MeasureTheory
namespace Sendov

/-! ## The split form of the first part of Lemma 4 -/

/-- The first part of the proof of Lemma 4 in the split form: for `0 < x < 1` the interpolation
polynomial at `0,…,N` differs from `p(x) y_0` by at most `-x p'(x) = λ_0(x) - p(x)`. -/
theorem interp_first_split {N : ℕ} {y β : ℕ → ℝ}
    (hy : ∀ m : ℕ, 1 ≤ m → m ≤ N → (N.choose m : ℝ) * |y m| ≤ β m)
    (c1 : ∀ M : ℕ, M ≤ N → 0 ≤ ∑ i ∈ Finset.range M, (1 - β (i+1)) / ((i:ℝ)+1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    |(Lagrange.interpolate (Finset.range (N+1)) (fun l : ℕ => (l:ℝ)) y).eval x - pp N x * y 0| ≤
      lambda0 N x - pp N x := by
  have hne : ∀ j : ℕ, j ≤ N → x ≠ j := by
    intro j _ hj
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      rw [Nat.cast_zero] at hj
      linarith [hx.1]
    · have : (1:ℝ) ≤ j := by exact_mod_cast h
      linarith [hx.2]
  rw [interp_nat_eval N y hne]
  obtain ⟨hp0, -, -⟩ := pp_bound N hx.1.le hx.2
  have hνe : nodal N x = x * pp N x := rfl
  have hν0 : 0 ≤ nodal N x := by rw [hνe]; exact mul_nonneg hx.1.le hp0
  rw [Finset.sum_range_succ']
  have e0 : y 0 * (coeff N 0 * nodal N x / (x - ((0:ℕ):ℝ))) = pp N x * y 0 := by
    have e : coeff N 0 * nodal N x / (x - ((0:ℕ):ℝ)) = pp N x := by
      rw [hνe, Nat.cast_zero, sub_zero]
      unfold coeff
      rw [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, one_mul,
        mul_div_cancel_left₀ _ hx.1.ne']
    rw [e, mul_comm]
  rw [e0, add_sub_cancel_right]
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
  have hsum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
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
  have e4 : lambda0 N x = pp N x + ∑ i ∈ Finset.range N, nodal N x / ((i:ℝ)+1-x) := by
    unfold lambda0
    rw [mul_add, mul_one, ← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hνe]
    ring
  rw [e3] at habel
  rw [e4]
  linarith

/-- (2.3): `|L[g](x) - p(v) g(0)| ≤ λ_0(v) - p(v) = -v p'(v)` for `0 < x ≤ 1`, `v = (n-1)x/n`,
for every order `n ≥ 3` that has a certificate. -/
theorem interp_split_cert {n : ℕ} (hn : 3 ≤ n) {β : ℕ → ℝ} (hβ : BetaCert n β) {g : ℝ → ℝ}
    (H : Normalized n g) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    |(interpN n g).eval x - pp (n - 1) (((n:ℝ) - 1) * x / n) * g 0| ≤
      lambda0 (n - 1) (((n:ℝ) - 1) * x / n) - pp (n - 1) (((n:ℝ) - 1) * x / n) := by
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
  have heval : (interpN (N+1) g).eval x = (Lagrange.interpolate (Finset.range (N+1))
      (fun l : ℕ => (l:ℝ)) (fun m => g (tnode (N+1) m))).eval (x / c) := by
    unfold interpN
    rw [hnode]
    conv_lhs => rw [show x = c * (x / c) by field_simp]
    exact interpolate_scale _ _ _ hcpos.ne' _
  have hv : (((N+1 : ℕ):ℝ) - 1) * x / ((N+1 : ℕ):ℝ) = x / c := by
    rw [hc]
    push_cast
    field_simp
    ring
  have hlast := hβ.last
  simp only [Nat.add_sub_cancel] at hlast ⊢
  rw [hv, heval]
  have hv0 : 0 < x / c := div_pos hx hcpos
  have hv1 : x / c < 1 := by
    rw [div_lt_one hcpos, hc, lt_div_iff₀ hNpos]
    push_cast
    nlinarith
  have h0 : g (tnode (N+1) 0) = g 0 := by simp [tnode]
  have h := interp_first_split (N := N) (y := fun m => g (tnode (N+1) m)) (β := β)
    (fun m hm hmN => by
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
      simpa using h.le) (fun M hM => hβ.c1 M (by omega)) ⟨hv0, hv1⟩
  simpa only [h0] using h

/-- Every order `n ≥ 3` has a certificate (Sections 4 and 5 of the paper). -/
theorem cert_exists (n : ℕ) (hn : 3 ≤ n) : ∃ β : ℕ → ℝ, BetaCert n β := by
  rcases Nat.lt_or_ge n 4 with h | h
  · obtain rfl : n = 3 := by omega
    exact ⟨_, betaCert_three⟩
  · rcases Nat.lt_or_ge n 300 with h3 | h3
    · exact cert_4_299 n h (by omega)
    · exact cert_ge_300 n h3

/-- (2.3) for every `n ≥ 3`. -/
theorem interp_split {n : ℕ} (hn : 3 ≤ n) {g : ℝ → ℝ} (H : Normalized n g) {x : ℝ} (hx : 0 < x)
    (hx1 : x ≤ 1) :
    |(interpN n g).eval x - pp (n - 1) (((n:ℝ) - 1) * x / n) * g 0| ≤
      lambda0 (n - 1) (((n:ℝ) - 1) * x / n) - pp (n - 1) (((n:ℝ) - 1) * x / n) := by
  obtain ⟨β, hβ⟩ := cert_exists n hn
  exact interp_split_cert hn hβ H hx hx1

/-- (F3): `|L[g]| ≤ 1` on `[0,n]` for every `n ≥ 3`. -/
theorem interpN_abs_le {n : ℕ} (hn : 3 ≤ n) {g : ℝ → ℝ} (H : Normalized n g) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) n) : |(interpN n g).eval t| ≤ 1 := by
  obtain ⟨β, hβ⟩ := cert_exists n hn
  exact lemma4 hn hβ H ht

/-! ## Lemma D -/

theorem pp_eq_prodI (N : ℕ) (v : ℝ) : pp N v = prodI (Icc 1 N) v := by
  induction N with
  | zero => simp [pp, prodI]
  | succ N ih =>
    have e : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    have hpp : pp (N+1) v = pp N v * (1 - v / ((N:ℝ)+1)) := Finset.prod_range_succ _ _
    rw [hpp, ih, e]
    unfold prodI
    rw [prod_insert (by simp)]
    push_cast
    ring

/-- Lemma D: `0 ≤ φ(x) ≤ p(v)` for `n ≥ 3`, `0 ≤ x ≤ 1`, `v = (n-1)x/n`, `m = ⌊n/2⌋ + 1`. -/
theorem phiI_le_pp {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ phiI n (midIdx n) x ∧ phiI n (midIdx n) x ≤ pp (n - 1) (((n:ℝ) - 1) * x / n) := by
  have hm2 : 2 ≤ midIdx n := by unfold midIdx; omega
  have hmn : midIdx n ≤ n - 1 := by unfold midIdx; omega
  have h2m : n + 1 ≤ 2 * midIdx n := by unfold midIdx; omega
  set m := midIdx n with hmdef
  set R := (Icc 2 (n - 1)).erase m with hR
  have e1 : (Icc 1 n).erase m = insert 1 (insert n R) := by
    ext k
    simp only [hR, mem_erase, mem_Icc, mem_insert]
    omega
  have e2 : Icc 1 (n - 1) = insert 1 (insert m R) := by
    ext k
    simp only [hR, mem_erase, mem_Icc, mem_insert]
    omega
  have hR1 : ∀ k ∈ R, 1 ≤ k := fun k hk => by
    have := (mem_Icc.mp (mem_of_mem_erase hk)).1
    omega
  have hnR : n ∉ R := by
    simp only [hR, mem_erase, mem_Icc, not_and]
    omega
  have h1R : 1 ∉ insert n R := by
    simp only [hR, mem_insert, mem_erase, mem_Icc, not_or, not_and]
    omega
  have hmR : m ∉ R := by simp [hR]
  have h1R' : 1 ∉ insert m R := by
    simp only [hR, mem_insert, mem_erase, mem_Icc, not_or, not_and]
    omega
  have hnr : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hmr : (2:ℝ) ≤ m := by exact_mod_cast hm2
  have hmnr : (m:ℝ) ≤ (n:ℝ) - 1 := by
    have : ((m:ℕ):ℝ) ≤ ((n - 1 : ℕ):ℝ) := by exact_mod_cast hmn
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  have h2mr : (n:ℝ) + 1 ≤ 2 * m := by exact_mod_cast h2m
  set v := ((n:ℝ) - 1) * x / n with hv
  have hvx : v ≤ x := by
    rw [hv, div_le_iff₀ (by linarith)]
    nlinarith
  have hv0 : 0 ≤ v := div_nonneg (mul_nonneg (by linarith) h0) (by linarith)
  have hφ : phiI n m x = (1 - x / ((1:ℕ):ℝ)) * ((1 - x / (n:ℝ)) * prodI R x) := by
    unfold phiI
    rw [e1, prod_insert h1R, prod_insert hnR]
    rfl
  have hp : pp (n - 1) v = (1 - v / ((1:ℕ):ℝ)) * ((1 - v / (m:ℝ)) * prodI R v) := by
    rw [pp_eq_prodI, e2]
    unfold prodI
    rw [prod_insert h1R', prod_insert hmR]
  have hP0 : 0 ≤ prodI R x := prodI_nonneg hR1 h1
  have hPQ : prodI R x ≤ prodI R v := by
    unfold prodI
    refine prod_le_prod₀ (fun k hk => factor_nonneg (hR1 k hk) h1) fun k _ => ?_
    have : v / (k:ℝ) ≤ x / (k:ℝ) := div_le_div_of_nonneg_right hvx (Nat.cast_nonneg k)
    linarith
  refine ⟨prodI_nonneg (fun i hi => mem_Icc_erase hi) h1, ?_⟩
  rw [hφ, hp, Nat.cast_one, div_one, div_one]
  have hid : (1 - v) * (1 - x / m) - (1 - x) * (1 - x / n) =
      ((2 * m - n) * x + ((n:ℝ) - m - 1) * x ^ 2) / (m * n) := by
    rw [hv]
    field_simp
    ring
  have hge : 0 ≤ ((2 * (m:ℝ) - n) * x + ((n:ℝ) - m - 1) * x ^ 2) / (m * n) :=
    div_nonneg (add_nonneg (mul_nonneg (by linarith) h0) (mul_nonneg (by linarith) (sq_nonneg x)))
      (mul_nonneg (by linarith) (by linarith))
  have hxm : x / (m:ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hvm : v / (m:ℝ) ≤ x / (m:ℝ) := div_le_div_of_nonneg_right hvx (by linarith)
  have hkey : (1 - x) * (1 - x / n) ≤ (1 - v) * (1 - v / m) := by
    have h3 : (1 - v) * (1 - x / m) ≤ (1 - v) * (1 - v / m) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hxn : x / (n:ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hl0 : 0 ≤ (1 - x) * (1 - x / n) := mul_nonneg (by linarith) (by linarith)
  calc (1 - x) * ((1 - x / n) * prodI R x) = ((1 - x) * (1 - x / n)) * prodI R x := by ring
    _ ≤ ((1 - v) * (1 - v / m)) * prodI R v := mul_le_mul hkey hPQ hP0 (hl0.trans hkey)
    _ = (1 - v) * ((1 - v / m) * prodI R v) := by ring

/-! ## Proposition 1 -/

/-- `B_n(x)` does not increase. -/
theorem BnFun_anti (n : ℕ) {a b : ℝ} (hab : a ≤ b) : BnFun n b ≤ BnFun n a := by
  unfold BnFun
  refine add_le_add_right (sum_le_sum fun j _ => ?_) _
  refine mul_le_mul_of_nonneg_left ?_ (wI_cast_nonneg n j)
  have hc := (fker_continuous n j (midIdx n)).abs
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) a b) (hc.intervalIntegrable (μ := volume) b 1)
  have h2 : 0 ≤ ∫ u in a..b, |fker n j (midIdx n) u| :=
    intervalIntegral.integral_nonneg hab fun u _ => abs_nonneg _
  linarith

theorem lambda0_le_one (N : ℕ) {v : ℝ} (h0 : 0 ≤ v) (h1 : v < 1) : lambda0 N v ≤ 1 :=
  (pp_bound N h0 h1).2.2

/-- Proposition 1, (5.4): on the first cell `|g(x) - L[g](x)| ≤ λ_0(v) + B_n(x)`, `v = (n-1)x/n`. -/
theorem first_cell {n : ℕ} (hn : 3 ≤ n) {g : ℝ → ℝ} (H : Normalized n g) {x : ℝ} (hx : 0 < x)
    (hx1 : x ≤ 1) :
    |g x - (interpN n g).eval x| ≤ lambda0 (n - 1) (((n:ℝ) - 1) * x / n) + BnFun n x := by
  have hP1a := first_cell_phi (by omega) H hx hx1
  obtain ⟨hφ0, hφp⟩ := phiI_le_pp hn hx.le hx1
  have hsplit := interp_split hn H hx hx1
  have hg0 : |g 0| ≤ 1 := by
    have h := H.node_bound (by omega) (i := 0) (Nat.zero_le n)
    simpa using h.le
  set φ := phiI n (midIdx n) x
  set p := pp (n - 1) (((n:ℝ) - 1) * x / n)
  set L := (interpN n g).eval x
  have e : g x - L = (g x - φ * g 0) - (p - φ) * g 0 - (L - p * g 0) := by ring
  have h1 : |(p - φ) * g 0| ≤ p - φ := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hφp)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hφp) hg0
  have t1 := abs_sub ((g x - φ * g 0) - (p - φ) * g 0) (L - p * g 0)
  have t2 := abs_sub (g x - φ * g 0) ((p - φ) * g 0)
  rw [e]
  linarith

/-- Proposition 1: on the first cell `|g(x) - L[g](x)| ≤ 1 + B_n`. -/
theorem first_cell_one {n : ℕ} (hn : 3 ≤ n) {g : ℝ → ℝ} (H : Normalized n g) {x : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) : |g x - (interpN n g).eval x| ≤ 1 + BnBound n := by
  have h := first_cell hn H hx hx1
  have hnr : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hv0 : 0 ≤ ((n:ℝ) - 1) * x / n := div_nonneg (mul_nonneg (by linarith) hx.le) (by linarith)
  have hv1 : ((n:ℝ) - 1) * x / n < 1 := by
    rw [div_lt_one (by linarith)]
    nlinarith
  have h1 := lambda0_le_one (n - 1) hv0 hv1
  have h2 : BnFun n x ≤ BnBound n := BnFun_anti n hx.le
  linarith

end Sendov
