import SendovSecond.Finite2

/-! # The finite computation, part 3: bounds of `|p_j|` for `m ≤ N/2` (orders 26 to 299).
Instead of the exponentials of Section 5 (iii):
`∏_{l=j+1}^{n-j} (1-u/l) ≤ 1/(1+u(H_{n-j}-H_j))` and the chord bound
`∏_{l=n-j+1}^{j} (1+u/l) ≤ 1 + (2j-n)u/(n-j+1)` (library `block_chord`). -/

open Finset Set Polynomial
open scoped ENNReal
namespace Whitney.Second
open Kryakin

variable {n : ℕ} {g : ℝ → ℝ}

theorem blk_down (j k : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    block j k (-u) * (1 + u * (harmonicSum (j+k) - harmonicSum j)) ≤ 1 := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    have hb := block_nonneg j k (w := -u) (by linarith)
    have hs : 0 ≤ harmonicSum (j+k) - harmonicSum j := sub_nonneg.mpr (harmonic_mono (by omega))
    have hpos : (0:ℝ) < (j:ℝ) + k + 1 := by positivity
    have hx0 : 0 ≤ u / ((j:ℝ) + k + 1) := div_nonneg hu hpos.le
    rw [block_succ, ← add_assoc, harmonic_succ]
    push_cast
    have e : u * (harmonicSum (j+k) + 1/((j:ℝ)+k+1) - harmonicSum j) =
        u * (harmonicSum (j+k) - harmonicSum j) + u / ((j:ℝ) + k + 1) := by ring
    rw [e, neg_div]
    set x := u / ((j:ℝ) + k + 1)
    set s := u * (harmonicSum (j+k) - harmonicSum j)
    have hs0 : 0 ≤ s := mul_nonneg hu hs
    have h1 : block j k (-u) * (1 + -x) * (1 + (s + x)) =
        block j k (-u) * (1 + s) - block j k (-u) * (x*s + x*x) := by ring
    rw [h1]
    have h2 : 0 ≤ block j k (-u) * (x*s + x*x) :=
      mul_nonneg hb (add_nonneg (mul_nonneg hx0 hs0) (mul_nonneg hx0 hx0))
    linarith

theorem pr_low0 (H : Normalized n g) (hn : 1 ≤ n) {u G : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hG : G ≤ harmonicSum n - 1) :
    (n.choose 0 : ℝ) * |prim g (((0:ℕ):ℝ) + u)| * (1 + u * G) ≤ u * (1 - u) := by
  have hw := H.weighted_prim (j := 0) (m := n) (by omega) (by omega) hu hu' (by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith)
  obtain ⟨k, rfl⟩ : ∃ k, n = 1 + k := ⟨n - 1, by omega⟩
  have hb := block_nonneg 1 k (w := -u) (by linarith)
  have hd := blk_down 1 k hu hu'
  have h1 : harmonicSum 1 = 1 := by simp [harmonicSum]
  rw [h1] at hd
  have e0 : block 0 0 u = 1 := by simp [block]
  have e1 : block 0 1 (-u) = 1 - u := by simp [block, sub_eq_add_neg]
  rw [block_split 1 k, e0, e1, mul_one] at hw
  have hx := mul_nonneg (Nat.cast_nonneg (α := ℝ) ((1+k).choose 0)) (abs_nonneg (prim g (((0:ℕ):ℝ) + u)))
  have h2 : block 1 k (-u) * (1 + u * G) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by nlinarith) hb).trans hd
  have h3 : 0 ≤ u * (1 - u) := mul_nonneg hu (by linarith)
  by_cases hG0 : 0 ≤ 1 + u * G
  · calc ((1+k).choose 0 : ℝ) * |prim g (((0:ℕ):ℝ) + u)| * (1 + u * G)
        ≤ u * ((1 - u) * block 1 k (-u)) * (1 + u * G) := mul_le_mul_of_nonneg_right hw hG0
      _ = u * (1 - u) * (block 1 k (-u) * (1 + u * G)) := by ring
      _ ≤ u * (1 - u) * 1 := mul_le_mul_of_nonneg_left h2 h3
      _ = u * (1 - u) := mul_one _
  · have : ((1+k).choose 0 : ℝ) * |prim g (((0:ℕ):ℝ) + u)| * (1 + u * G) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hx (by linarith)
    linarith

theorem pr_low (H : Normalized n g) {j : ℕ} (hj : 1 ≤ j) (hjn : 2*j ≤ n) {u G : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hG : G ≤ harmonicSum (n-j) - harmonicSum j) :
    (n.choose j : ℝ) * |prim g ((j:ℝ) + u)| * (1 + u * G) ≤ u * (1 - u^2) := by
  obtain ⟨k, hk⟩ : ∃ k, n - j = j + k := ⟨n - 2*j, by omega⟩
  have hjr : (j:ℝ) + 1 ≤ n := by exact_mod_cast (show j + 1 ≤ n by omega)
  have hw := H.weighted_prim (j := j) (m := n - j) (by omega) (by omega) hu hu' (by linarith)
  rw [hk] at hw hG
  have hb := block_nonneg j k (w := -u) (by linarith)
  have hn1 := block_nonneg 0 j (w := u) (by linarith)
  have hn2 := block_nonneg 0 j (w := -u) (by linarith)
  have hd := blk_down j k hu hu'
  have hp := block_pair_drop (j := j) (by omega) hu hu'
  rw [block_split j k] at hw
  have hx := mul_nonneg (Nat.cast_nonneg (α := ℝ) (n.choose j)) (abs_nonneg (prim g ((j:ℝ) + u)))
  have h2 : block j k (-u) * (1 + u * G) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by nlinarith) hb).trans hd
  have h3 : 0 ≤ u * (block 0 j u * block 0 j (-u)) := mul_nonneg hu (mul_nonneg hn1 hn2)
  have h4 : u * (block 0 j u * block 0 j (-u)) ≤ u * (1 - u^2) := mul_le_mul_of_nonneg_left hp hu
  by_cases hG0 : 0 ≤ 1 + u * G
  · calc (n.choose j : ℝ) * |prim g ((j:ℝ) + u)| * (1 + u * G)
        ≤ u * block 0 j u * (block 0 j (-u) * block j k (-u)) * (1 + u * G) :=
          mul_le_mul_of_nonneg_right hw hG0
      _ = u * (block 0 j u * block 0 j (-u)) * (block j k (-u) * (1 + u * G)) := by ring
      _ ≤ u * (block 0 j u * block 0 j (-u)) * 1 := mul_le_mul_of_nonneg_left h2 h3
      _ ≤ u * (1 - u^2) := by linarith
  · have : (n.choose j : ℝ) * |prim g ((j:ℝ) + u)| * (1 + u * G) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hx (by linarith)
    have : 0 ≤ u * (1 - u^2) := mul_nonneg hu (by nlinarith)
    linarith

theorem pr_high (H : Normalized n g) {j : ℕ} (hj : j < n) (hjn : n < 2*j) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (n.choose j : ℝ) * |prim g ((j:ℝ) + u)| ≤
      u * (1 - u^2) * (1 + ((2*j - n : ℕ):ℝ) * u / (((n - j : ℕ):ℝ) + 1)) := by
  obtain ⟨k, hk⟩ : ∃ k, j = (n - j) + k := ⟨2*j - n, by omega⟩
  have hk' : 2*j - n = k := by omega
  have hjr : (j:ℝ) + 1 ≤ n := by exact_mod_cast (show j + 1 ≤ n by omega)
  have hw := H.weighted_prim (j := j) (m := n - j) (by omega) (by omega) hu hu' (by linarith)
  have hsplit : block 0 j u = block 0 (n-j) u * block (n-j) k u := by
    conv_lhs => rw [hk]
    exact block_split (n-j) k u
  have hn1 := block_nonneg 0 (n-j) (w := u) (by linarith)
  have hn2 := block_nonneg 0 (n-j) (w := -u) (by linarith)
  have hn3 := block_nonneg (n-j) k (w := u) (by linarith)
  have hp := block_pair_drop (j := n-j) (by omega) hu hu'
  have hc := block_chord (n-j) k hu hu'
  rw [hsplit] at hw
  rw [hk']
  have h1 : 0 ≤ 1 - u^2 := by nlinarith
  calc (n.choose j : ℝ) * |prim g ((j:ℝ) + u)|
      ≤ u * (block 0 (n-j) u * block (n-j) k u) * block 0 (n-j) (-u) := hw
    _ = u * (block 0 (n-j) u * block 0 (n-j) (-u)) * block (n-j) k u := by ring
    _ ≤ u * (1 - u^2) * block (n-j) k u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hu) hn3
    _ ≤ u * (1 - u^2) * (1 + (k:ℝ) * u / (((n - j : ℕ):ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hc (mul_nonneg hu h1)

theorem conv0 {x a D g S : ℝ} (hD : 0 < D) (hS : 0 < S)
    (h : x * (1 + a/D * (g/S)) ≤ a/D * (1 - a/D)) :
    S * x * (D * (D*S + a*g)) ≤ a * (D - a) * S * S := by
  have h1 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ D*D*S*S)
  have e1 : x * (1 + a/D * (g/S)) * (D*D*S*S) = S * x * (D * (D*S + a*g)) := by
    field_simp
  have e2 : a/D * (1 - a/D) * (D*D*S*S) = a * (D - a) * S * S := by
    field_simp
  rwa [e1, e2] at h1

theorem conv1 {x a D g S : ℝ} (hD : 0 < D) (hS : 0 < S)
    (h : x * (1 + a/D * (g/S)) ≤ a/D * (1 - (a/D)^2)) :
    S * x * (D * D * (D*S + a*g)) ≤ a * (D*D - a*a) * S * S := by
  have h1 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ D*D*D*S*S)
  have e1 : x * (1 + a/D * (g/S)) * (D*D*D*S*S) = S * x * (D * D * (D*S + a*g)) := by
    field_simp
  have e2 : a/D * (1 - (a/D)^2) * (D*D*D*S*S) = a * (D*D - a*a) * S * S := by
    field_simp
  rwa [e1, e2] at h1

theorem conv2 {x a D k q S : ℝ} (hD : 0 < D) (hS : 0 < S) (hq : 0 < q)
    (h : x ≤ a/D * (1 - (a/D)^2) * (1 + k * (a/D) / q)) :
    S * x * (D * D * D * D * q) ≤ a * (D*D - a*a) * (q*D + k*a) * S := by
  have h1 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ D*D*D*D*q*S)
  have e2 : a/D * (1 - (a/D)^2) * (1 + k * (a/D) / q) * (D*D*D*D*q*S) =
      a * (D*D - a*a) * (q*D + k*a) * S := by
    field_simp
  rw [e2] at h1
  linarith

/-- Upper bound of `2^40 |p_j|` for `m ≤ N/2`: here `u_j = a/D`, `hu = Hhi j`, `gl = Hlo (n-j)`. -/
def pbN (n j a D hu gl : ℕ) : ℕ :=
  if j = 0 then cd (a*(D-a)*SC*SC) (D*(D*SC + a*(gl-SC)))
  else if 2*j ≤ n then cd (a*(D*D-a*a)*SC*SC) (D*D*(D*SC + a*(gl-hu)))
  else cd (a*(D*D-a*a)*((n-j+1)*D + (2*j-n)*a)*SC) (D*D*D*D*(n-j+1))

theorem tsub_le_real {a c : ℕ} {x : ℝ} (h : (a:ℝ) - c ≤ x) (hx : 0 ≤ x) :
    ((a - c : ℕ):ℝ) ≤ x := by
  rcases le_total c a with h1 | h1
  · rwa [Nat.cast_sub h1]
  · rw [Nat.sub_eq_zero_of_le h1]
    simpa using hx

theorem u_le_one {m j : ℕ} (hm2 : 2*m + 1 ≤ n) : (n-j)*m ≤ (n-1)*(n-m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm2
  have h1 : 2*m+1+k-1 = 2*m+k := by omega
  have h2 : 2*m+1+k-m = m+1+k := by omega
  rw [h1, h2]
  calc (2*m+1+k-j)*m ≤ (2*m+1+k)*m := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ ≤ (2*m+k)*(m+1+k) := by nlinarith

theorem pbN_valid {m j : ℕ} (hm : 1 ≤ m) (hm2 : 2*m + 1 ≤ n) (hj : j < n) :
    PValid n m j (pbN n j ((n-j)*m) ((n-1)*(n-m)) (Hhi j) (Hlo (n-j))) := by
  intro g H
  have haD : (n-j)*m ≤ (n-1)*(n-m) := u_le_one hm2
  have hDpos : 0 < (n-1)*(n-m) := Nat.mul_pos (by omega) (by omega)
  set a := (n-j)*m with ha
  set D := (n-1)*(n-m) with hDd
  have hD' : (0:ℝ) < (D:ℝ) := by exact_mod_cast hDpos
  have haD' : (a:ℝ) ≤ D := by exact_mod_cast haD
  have hu0 : (0:ℝ) ≤ (a:ℝ)/D := by positivity
  have hu1 : (a:ℝ)/D ≤ 1 := (div_le_one hD').mpr haD'
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hnr : (2:ℝ)*m + 1 ≤ n := by exact_mod_cast hm2
  have hjr : (j:ℝ) + 1 ≤ n := by exact_mod_cast (show j + 1 ≤ n by omega)
  have hz : zM n m j = (j:ℝ) + (a:ℝ)/D := by
    unfold zM alphaM
    rw [ha, hDd]
    push_cast [Nat.cast_sub (show j ≤ n by omega), Nat.cast_sub (show 1 ≤ n by omega),
      Nat.cast_sub (show m ≤ n by omega)]
    ring
  have hp : |pM n m g j| = (n.choose j : ℝ) * |prim g ((j:ℝ) + (a:ℝ)/D)| := by
    unfold pM
    rw [abs_mul, coeff_abs, hz]
  have hx0 : 0 ≤ |pM n m g j| := abs_nonneg _
  have hcDa : ((D - a : ℕ):ℝ) = (D:ℝ) - a := Nat.cast_sub haD
  have hcDD : ((D*D - a*a : ℕ):ℝ) = (D:ℝ)*D - (a:ℝ)*a := by
    rw [Nat.cast_sub (Nat.mul_le_mul haD haD)]
    push_cast
    ring
  unfold pbN
  split_ifs with h0 h1
  · -- j = 0
    subst h0
    have hG : (((Hlo (n-0) - SC : ℕ)):ℝ)/SC ≤ harmonicSum n - 1 := by
      rw [div_le_iff₀ SC_pos]
      refine tsub_le_real ?_ ?_
      · have := Hlo_le n
        simp only [Nat.sub_zero]
        linarith
      · have h1 : harmonicSum 1 ≤ harmonicSum n := harmonic_mono (by omega)
        have h2 : harmonicSum 1 = 1 := by simp [harmonicSum]
        exact mul_nonneg (by linarith) SC_pos.le
    have h := pr_low0 H (by omega) hu0 hu1 hG
    rw [Nat.choose_zero_right, Nat.cast_one, one_mul] at h hp
    rw [← hp] at h
    refine cd_real (Nat.mul_pos hDpos (Nat.add_pos_left (Nat.mul_pos hDpos (by unfold SC; positivity)) _)) ?_
    have := conv0 hD' SC_pos h
    push_cast [hcDa]
    linarith
  · -- 1 ≤ j, 2j ≤ n
    have hG : (((Hlo (n-j) - Hhi j : ℕ)):ℝ)/SC ≤ harmonicSum (n-j) - harmonicSum j := by
      rw [div_le_iff₀ SC_pos]
      refine tsub_le_real ?_ ?_
      · have := Hlo_le (n-j)
        have := le_Hhi j
        linarith
      · exact mul_nonneg (sub_nonneg.mpr (harmonic_mono (by omega))) SC_pos.le
    have h := pr_low H (by omega) h1 hu0 hu1 hG
    rw [← hp] at h
    refine cd_real (Nat.mul_pos (Nat.mul_pos hDpos hDpos) (Nat.add_pos_left (Nat.mul_pos hDpos (by unfold SC; positivity)) _)) ?_
    have := conv1 hD' SC_pos h
    push_cast [hcDD]
    linarith
  · -- n < 2j
    have h := pr_high H hj (by omega) hu0 hu1
    rw [← hp] at h
    have hq : (0:ℝ) < ((n - j : ℕ):ℝ) + 1 := by positivity
    refine cd_real (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hDpos hDpos) hDpos) hDpos) (by omega)) ?_
    have := conv2 hD' SC_pos hq h
    push_cast [hcDD]
    linarith

end Whitney.Second
