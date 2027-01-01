import SendovSecond.Finite1

/-! # The finite computation, part 2: formula (gm) in integers.
-/

open Finset Set Polynomial
open scoped ENNReal
namespace Whitney.Second
open Kryakin

variable {n : ℕ} {g : ℝ → ℝ}

theorem tsub_real (a c : ℕ) : (a:ℝ) - c ≤ ((a - c : ℕ) : ℝ) := by
  rcases le_total c a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]
    have : (a:ℝ) ≤ c := by exact_mod_cast h
    simpa using this

/-- The term with index `j` in formula (gm). -/
noncomputable def tauJ (n m : ℕ) (g : ℝ → ℝ) (j : ℕ) : ℝ :=
  if j = m then |harmonicSum (n-m) - harmonicSum m| * |pM n m g m|
  else |pM n m g j| / |(j:ℝ) - m|

theorem pM_last (H : Normalized n g) (m : ℕ) : pM n m g n = 0 := by
  unfold pM zM
  rw [sub_self, zero_mul, add_zero]
  have h := H.vanish n le_rfl
  unfold prim
  rw [h, mul_zero]

/-- Formula (gm) with the sum over `0 ≤ j < n`. -/
theorem gm_sum {m : ℕ} (H : Normalized n g) (hm : 1 ≤ m) (hm' : m + 2 ≤ n) :
    ((n-1).choose m : ℝ) * |g (tnode n m)| ≤ (1 - (m:ℝ)/n) * (thetaM n m)⁻¹ *
      (|avg n g (tnode n m) m (thetaM n m)| + ∑ j ∈ Finset.range n, tauJ n m g j) := by
  have hθ := (tnode_fits hm hm').pos
  have h := (lemma1c H hm hm').2
  have hA : |AM n m g| = (thetaM n m)⁻¹ * |avg n g (tnode n m) m (thetaM n m)| := by
    unfold AM
    rw [abs_mul, abs_inv, abs_of_pos hθ]
  have hmn : m ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hs1 : ∑ j ∈ (Finset.range (n+1)).erase m, |pM n m g j| / |(j:ℝ) - m| =
      ∑ j ∈ (Finset.range n).erase m, |pM n m g j| / |(j:ℝ) - m| := by
    rw [Finset.range_add_one, Finset.erase_insert_of_ne (by omega),
      Finset.sum_insert (by simp), pM_last H, abs_zero, zero_div, zero_add]
  have hs2 : ∑ j ∈ Finset.range n, tauJ n m g j =
      |harmonicSum (n-m) - harmonicSum m| * |pM n m g m| +
        ∑ j ∈ (Finset.range n).erase m, |pM n m g j| / |(j:ℝ) - m| := by
    rw [← Finset.add_sum_erase _ _ hmn]
    congr 1
    · simp [tauJ]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have : j ≠ m := Finset.ne_of_mem_erase hj
      simp [tauJ, this]
  rw [hA, hs1] at h
  rw [hs2]
  refine h.trans (le_of_eq ?_)
  ring

/-- `X` is an upper bound of `2^40 C(N,m) |g(t_m)|` for every normalized `g`. -/
def Valid (n m X : ℕ) : Prop :=
  ∀ g : ℝ → ℝ, Normalized n g → (SC:ℝ) * (((n-1).choose m : ℝ) * |g (tnode n m)|) ≤ X

/-- The right-hand side of (gm) from bounds of the average and of the sum. -/
def Bfin (n m AB T : ℕ) : ℕ := cd ((n-m)*((n-1)*(n-m))*(AB+T)) (n*((n-1)*(n-m)-m))

theorem theta_eq {m : ℕ} (hm : 1 ≤ m) (hm' : m + 2 ≤ n) :
    thetaM n m = ((((n-1)*(n-m) - m : ℕ) : ℝ)) / (((n-1)*(n-m) : ℕ) : ℝ) ∧
      m < (n-1)*(n-m) := by
  have hlt : m < (n-1)*(n-m) := by
    have h1 : m + 1 ≤ n - 1 := by omega
    have h2 : 2 ≤ n - m := by omega
    calc m < (m+1)*2 := by omega
      _ ≤ (n-1)*(n-m) := Nat.mul_le_mul h1 h2
  refine ⟨?_, hlt⟩
  have hn : (m:ℝ) + 2 ≤ n := by exact_mod_cast hm'
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hN : (n:ℝ) - 1 ≠ 0 := by linarith
  have hd : (n:ℝ) - m ≠ 0 := by linarith
  rw [Nat.cast_sub hlt.le]
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show m ≤ n by omega)]
  unfold thetaM alphaM
  field_simp

theorem Bfin_valid {m AB T : ℕ} (hm : 1 ≤ m) (hm' : m + 2 ≤ n)
    (hA : ∀ g : ℝ → ℝ, Normalized n g →
      (SC:ℝ) * |avg n g (tnode n m) m (thetaM n m)| ≤ AB)
    (hT : ∀ g : ℝ → ℝ, Normalized n g → (SC:ℝ) * ∑ j ∈ Finset.range n, tauJ n m g j ≤ T) :
    Valid n m (Bfin n m AB T) := by
  intro g H
  obtain ⟨hθ, hlt⟩ := theta_eq hm hm'
  have hgm := gm_sum H hm hm'
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hDm : (0:ℝ) < (((n-1)*(n-m) - m : ℕ) : ℝ) := by exact_mod_cast (show 0 < (n-1)*(n-m) - m by omega)
  have hD : (0:ℝ) < (((n-1)*(n-m) : ℕ) : ℝ) := by exact_mod_cast (show 0 < (n-1)*(n-m) by omega)
  have hnm : ((n - m : ℕ) : ℝ) = (n:ℝ) - m := Nat.cast_sub (by omega)
  refine cd_real (Nat.mul_pos (by omega) (by omega)) ?_
  set D : ℝ := (((n-1)*(n-m) : ℕ) : ℝ) with hDdef
  set E : ℝ := (((n-1)*(n-m) - m : ℕ) : ℝ) with hEdef
  set X := |avg n g (tnode n m) m (thetaM n m)| + ∑ j ∈ Finset.range n, tauJ n m g j with hX
  have hXle : (SC:ℝ) * X ≤ (AB:ℝ) + T := by
    rw [hX, mul_add]
    exact add_le_add (hA g H) (hT g H)
  have hcoef : (1 - (m:ℝ)/n) * (thetaM n m)⁻¹ = ((n:ℝ) - m) * D / (n * E) := by
    rw [hθ]
    field_simp
  rw [hcoef] at hgm
  have h1 : ((n-1).choose m : ℝ) * |g (tnode n m)| * (n * E) ≤ ((n:ℝ) - m) * D * X := by
    have e : ((n:ℝ) - m) * D / (n * E) * X * (n * E) = ((n:ℝ) - m) * D * X := by
      have := (mul_pos hn0 hDm).ne'
      field_simp
    have := mul_le_mul_of_nonneg_right hgm (mul_pos hn0 hDm).le
    rwa [e] at this
  have h2 : ((n:ℝ) - m) * D * ((SC:ℝ) * X) ≤ ((n:ℝ) - m) * D * ((AB:ℝ) + T) :=
    mul_le_mul_of_nonneg_left hXle (mul_nonneg (by rw [← hnm]; positivity) hD.le)
  have h3 := mul_le_mul_of_nonneg_left h1 SC_pos.le
  have hc1 : ((n*((n-1)*(n-m)-m) : ℕ):ℝ) = n * E := by rw [hEdef, Nat.cast_mul]
  have hc2 : (((n-m)*((n-1)*(n-m))*(AB+T) : ℕ):ℝ) = ((n:ℝ) - m) * D * ((AB:ℝ) + T) := by
    rw [hDdef, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, hnm]
  rw [hc1, hc2]
  calc (SC:ℝ) * (((n-1).choose m : ℝ) * |g (tnode n m)|) * ((n:ℝ) * E)
      = SC * (((n-1).choose m : ℝ) * |g (tnode n m)| * (n * E)) := by ring
    _ ≤ SC * (((n:ℝ) - m) * D * X) := h3
    _ = ((n:ℝ) - m) * D * ((SC:ℝ) * X) := by ring
    _ ≤ ((n:ℝ) - m) * D * ((AB:ℝ) + T) := h2

/-- `2^40 θ` rounded up. -/
def THn (n m : ℕ) : ℕ := cd (SC*((n-1)*(n-m)-m)) ((n-1)*(n-m))

/-- The bound of the average for `m ≤ N/2`: (first) and the recursion with `f` steps. -/
def ABn (n m f : ℕ) : ℕ :=
  min (THn n m) (recG n (m*n) ((n-1)*m) (n-1) 0 f + THn n m - SC*(m*n)/((n-1)*(m+1)))

theorem THn_valid {m : ℕ} (hm : 1 ≤ m) (hm' : m + 2 ≤ n) (H : Normalized n g) :
    (SC:ℝ) * |avg n g (tnode n m) m (thetaM n m)| ≤ THn n m ∧
      (SC:ℝ) * thetaM n m ≤ THn n m := by
  obtain ⟨hθ, hlt⟩ := theta_eq hm hm'
  have hpos := (tnode_fits hm hm').pos
  have hD : (0:ℝ) < (((n-1)*(n-m) : ℕ) : ℝ) := by exact_mod_cast (show 0 < (n-1)*(n-m) by omega)
  have h2 : (SC:ℝ) * thetaM n m ≤ THn n m := by
    refine cd_real (by omega) ?_
    rw [hθ, mul_assoc, div_mul_cancel₀ _ hD.ne']
    push_cast
    exact le_rfl
  refine ⟨?_, h2⟩
  have hA := (lemma1c H hm hm').1
  have e : |avg n g (tnode n m) m (thetaM n m)| = thetaM n m * |AM n m g| := by
    unfold AM
    rw [abs_mul, abs_inv, abs_of_pos hpos, mul_inv_cancel_left₀ hpos.ne']
  rw [e]
  have := mul_le_of_le_one_right hpos.le hA
  exact (mul_le_mul_of_nonneg_left this SC_pos.le).trans h2

theorem ABn_valid {m f : ℕ} (hm : 1 ≤ m) (hm2 : 2*m + 1 ≤ n) (hm' : m + 2 ≤ n)
    (hf : m + f < n) (H : Normalized n g) :
    (SC:ℝ) * |avg n g (tnode n m) m (thetaM n m)| ≤ ABn n m f := by
  obtain ⟨hT1, hT2⟩ := THn_valid hm hm' H
  unfold ABn
  rw [Nat.cast_min]
  refine le_min hT1 ?_
  have hyp := lemma2Hyp_tnode hm hm2 hm'
  have hN : (0:ℝ) < ((n-1 : ℕ):ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
  have hN' : ((n-1 : ℕ):ℝ) = (n:ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have ht : tnode n m = ((m*n : ℕ):ℝ)/((n-1 : ℕ):ℝ) := by
    unfold tnode
    rw [hN']
    push_cast
    ring
  have hτ : (m:ℝ) = (((n-1)*m : ℕ):ℝ)/((n-1 : ℕ):ℝ) := by
    push_cast
    rw [mul_div_cancel_left₀ _ hN.ne']
  have hrec := recG_sound H hyp (show 0 < n-1 by omega) ht hτ f 0 (by
    have : (n-1)*m + (0+f)*(n-1) = (m+f)*(n-1) := by ring
    rw [this]
    exact Nat.mul_lt_mul_of_pos_right hf (by omega))
  have hfirst := lemma2_first H hyp
  have hr : (((SC*(m*n)/((n-1)*(m+1)) : ℕ)) : ℝ) ≤ SC * rstep (tnode n m) m 1 := by
    refine (Nat.cast_div_le).trans (le_of_eq ?_)
    unfold rstep
    rw [ht]
    push_cast
    field_simp
  refine le_trans ?_ (tsub_real _ _)
  push_cast
  have := mul_le_mul_of_nonneg_left hfirst SC_pos.le
  linarith

/-- `X` is an upper bound of `2^40 |p_j|` for every normalized `g`. -/
def PValid (n m j X : ℕ) : Prop := ∀ g : ℝ → ℝ, Normalized n g → (SC:ℝ) * |pM n m g j| ≤ X

/-- Upper bound of `2^40 |H_{n-m} - H_m|`. -/
def dgN (n m : ℕ) : ℕ := max (Hhi (n-m) - Hlo m) (Hhi m - Hlo (n-m))

theorem dgN_ge (n m : ℕ) : (SC:ℝ) * |harmonicSum (n-m) - harmonicSum m| ≤ dgN n m := by
  have a1 := le_Hhi (n-m)
  have a2 := Hlo_le m
  have a3 := le_Hhi m
  have a4 := Hlo_le (n-m)
  have b1 := tsub_real (Hhi (n-m)) (Hlo m)
  have b2 := tsub_real (Hhi m) (Hlo (n-m))
  unfold dgN
  rw [Nat.cast_max, ← abs_of_pos SC_pos, ← abs_mul, abs_le]
  constructor
  · have := le_max_right ((Hhi (n-m) - Hlo m : ℕ):ℝ) ((Hhi m - Hlo (n-m) : ℕ):ℝ)
    linarith
  · have := le_max_left ((Hhi (n-m) - Hlo m : ℕ):ℝ) ((Hhi m - Hlo (n-m) : ℕ):ℝ)
    linarith

/-- The term with index `j` in integers. -/
def termN (n m j PB : ℕ) : ℕ :=
  if j = m then cd (dgN n m * PB) SC else cd PB (if j < m then m - j else j - m)

theorem termN_valid {m j PB : ℕ} (hP : PValid n m j PB) (H : Normalized n g) :
    (SC:ℝ) * tauJ n m g j ≤ termN n m j PB := by
  have hp := hP g H
  unfold tauJ termN
  by_cases hjm : j = m
  · subst hjm
    simp only [↓reduceIte]
    refine cd_real (by unfold SC; positivity) ?_
    have h1 := dgN_ge n j
    have h2 := mul_le_mul h1 hp (mul_nonneg SC_pos.le (abs_nonneg _)) (Nat.cast_nonneg _)
    push_cast
    linarith
  · simp only [hjm, ↓reduceIte]
    have hk : ((if j < m then m - j else j - m : ℕ) : ℝ) = |(j:ℝ) - m| := by
      split_ifs with h
      · rw [Nat.cast_sub h.le, abs_sub_comm, abs_of_nonneg]
        exact sub_nonneg.mpr (by exact_mod_cast h.le)
      · have h' : m ≤ j := by omega
        rw [Nat.cast_sub h', abs_of_nonneg]
        exact sub_nonneg.mpr (by exact_mod_cast h')
    have hpos : 0 < (if j < m then m - j else j - m : ℕ) := by split_ifs <;> omega
    refine cd_real hpos ?_
    have hne : |(j:ℝ) - m| ≠ 0 := by rw [← hk]; exact_mod_cast hpos.ne'
    rw [hk, mul_assoc, div_mul_cancel₀ _ hne]
    exact hp

/-- `Σ_{j<k} f j`. -/
def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => sumN f k + f k

theorem sumN_ge (f : ℕ → ℕ) (x : ℕ → ℝ) : ∀ k : ℕ, (∀ j : ℕ, j < k → x j ≤ f j) →
    ∑ j ∈ Finset.range k, x j ≤ sumN f k := by
  intro k
  induction k with
  | zero => intro _; simp [sumN]
  | succ k ih =>
    intro h
    rw [Finset.sum_range_succ, sumN]
    push_cast
    exact add_le_add (ih fun j hj => h j (by omega)) (h k (by omega))

/-- The sum in (gm) from bounds of the `|p_j|`. -/
theorem sum_valid {m : ℕ} (PB : ℕ → ℕ) (hP : ∀ j : ℕ, j < n → PValid n m j (PB j))
    (H : Normalized n g) :
    (SC:ℝ) * ∑ j ∈ Finset.range n, tauJ n m g j ≤ sumN (fun j => termN n m j (PB j)) n := by
  rw [Finset.mul_sum]
  exact sumN_ge _ _ n fun j hj => termN_valid (hP j hj) H

end Whitney.Second
