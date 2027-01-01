import SendovSecond.Finite4

/-! # The finite computation, part 5: the checker for the small orders (4 to 25).
As in Section 5 (i): the exact value of `C(n,j)|Q(z_j)|`
(rounded up), multiplied by the bound of `|G(z_j)/Q(z_j)|` from (first) and (rec) with `τ = t = z_j`,
`θ = 1`; every `1 ≤ m ≤ N-1` is treated, and `β_m = min(B_m, B_{N-m})`. -/

open Finset Set Polynomial
open scoped ENNReal
namespace Whitney.Second
open Kryakin

variable {n : ℕ} {g : ℝ → ℝ}

/-- Multiplication by `∏_{l ≤ k} (1 + u/l)`, `u = a/D`, rounded up. -/
def pU (a D : ℕ) : ℕ → ℕ → ℕ
  | 0, X => X
  | k+1, X => cd (pU a D k X * ((k+1)*D + a)) ((k+1)*D)

/-- Multiplication by `∏_{l ≤ k} |1 - u/l|`, `u = a/D`, rounded up. -/
def pD (a D : ℕ) : ℕ → ℕ → ℕ
  | 0, X => X
  | k+1, X => cd (pD a D k X * (((k+1)*D - a) + (a - (k+1)*D))) ((k+1)*D)

theorem pU_ge {a D : ℕ} (hD : 0 < D) {x : ℝ} {X : ℕ} (h : x ≤ X) :
    ∀ k : ℕ, x * block 0 k ((a:ℝ)/D) ≤ pU a D k X := by
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  intro k
  induction k with
  | zero => simpa [block, pU] using h
  | succ k ih =>
    rw [pU, block_succ]
    refine cd_real (Nat.mul_pos (Nat.succ_pos k) hD) ?_
    push_cast
    have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
    have e : x * (block 0 k ((a:ℝ)/D) * (1 + (a:ℝ)/D / (0 + (k:ℝ) + 1))) * (((k:ℝ)+1) * D) =
        x * block 0 k ((a:ℝ)/D) * (((k:ℝ)+1) * D + a) := by
      field_simp
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right ih (by positivity)

theorem abs_tsub (b c : ℕ) : (((b - c) + (c - b) : ℕ) : ℝ) = |(b:ℝ) - c| := by
  rcases le_total c b with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)

theorem pD_ge {a D : ℕ} (hD : 0 < D) {x : ℝ} {X : ℕ} (h : x ≤ X) :
    ∀ k : ℕ, x * |block 0 k (-((a:ℝ)/D))| ≤ pD a D k X := by
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  intro k
  induction k with
  | zero => simpa [block, pD] using h
  | succ k ih =>
    rw [pD, block_succ, abs_mul]
    refine cd_real (Nat.mul_pos (Nat.succ_pos k) hD) ?_
    rw [Nat.cast_mul (pD a D k X), abs_tsub]
    push_cast
    have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
    have e : |1 + -((a:ℝ)/D) / (0 + (k:ℝ) + 1)| * (((k:ℝ)+1) * D) = |((k:ℝ)+1) * D - a| := by
      rw [← abs_of_pos (mul_pos hk hD'), ← abs_mul, abs_of_pos (mul_pos hk hD')]
      congr 1
      field_simp
      ring
    calc x * (|block 0 k (-((a:ℝ)/D))| * |1 + -((a:ℝ)/D) / (0 + (k:ℝ) + 1)|) * (((k:ℝ)+1) * D)
        = x * |block 0 k (-((a:ℝ)/D))| * (|1 + -((a:ℝ)/D) / (0 + (k:ℝ) + 1)| * (((k:ℝ)+1) * D)) := by
          ring
      _ = x * |block 0 k (-((a:ℝ)/D))| * |((k:ℝ)+1) * D - a| := by rw [e]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (abs_nonneg _)

/-- `C(n,j) |G(j+u)| = |u ∏(1+u/l) ∏(1-u/l)| · |∫_0^1 D_r g((1-r)(j+u)) dr|`. -/
theorem prim_exact (H : Normalized n g) {j : ℕ} (hj : j ≤ n) {u : ℝ}
    (hz : (j:ℝ) + u ∈ Set.Icc (0:ℝ) n) :
    (n.choose j : ℝ) * |prim g ((j:ℝ) + u)| =
      |u| * |block 0 j u| * |block 0 (n-j) (-u)| * |avg n g ((j:ℝ) + u) ((j:ℝ) + u) 1| := by
  have hn : 0 < n ∨ n = 0 := by omega
  have hprod := nodal_product j (n - j) u
  rw [show n - j + j = n by omega] at hprod
  rcases hn with hn | hn
  · rw [prim_eq_nodal_mul_avg hn H.toZeroMeans hz, abs_mul, ← mul_assoc,
      ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n.choose j)), ← abs_mul, hprod, abs_mul, abs_mul,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  · subst hn
    have hj0 : j = 0 := by omega
    subst hj0
    have hu : u = 0 := by
      have h1 := hz.1
      have h2 := hz.2
      simp at h1 h2
      linarith
    subst hu
    simp [prim]

/-- The bound of `2^40 |∫_0^1 D_r g((1-r)z) dr|`, `z = zn/D`. -/
def DBn (n zn D : ℕ) : ℕ :=
  min SC (recG n zn zn D 0 ((n*D - zn - 1)/D) + SC - SC*zn/(zn + D))

theorem DBn_valid (H : Normalized n g) {zn D : ℕ} (hD : 0 < D) (hz0 : 0 < zn)
    (hzn : zn < n*D) :
    (SC:ℝ) * |avg n g ((zn:ℝ)/D) ((zn:ℝ)/D) 1| ≤ DBn n zn D := by
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have hz0' : (0:ℝ) < zn := by exact_mod_cast hz0
  have hzn' : (zn:ℝ) < n*D := by exact_mod_cast hzn
  have hyp : Lemma2Hyp n ((zn:ℝ)/D) ((zn:ℝ)/D) 1 :=
    lemma2Hyp_self (div_pos hz0' hD') ((div_lt_iff₀ hD').mpr hzn')
  unfold DBn
  rw [Nat.cast_min]
  refine le_min ?_ ?_
  · have := avg_abs_le H hyp.fits
    nlinarith [SC_pos]
  · have hfuel : zn + (0 + (n*D - zn - 1)/D)*D < n*D := by
      have := Nat.div_mul_le_self (n*D - zn - 1) D
      rw [Nat.zero_add]
      omega
    have hrec := recG_sound H hyp hD rfl rfl _ 0 hfuel
    have hfirst := lemma2_first H hyp
    have hr : (((SC*zn/(zn + D) : ℕ)) : ℝ) ≤ SC * rstep ((zn:ℝ)/D) ((zn:ℝ)/D) 1 := by
      refine (Nat.cast_div_le).trans (le_of_eq ?_)
      unfold rstep
      push_cast
      field_simp
    refine le_trans ?_ (tsub_real _ _)
    push_cast
    have := mul_le_mul_of_nonneg_left hfirst SC_pos.le
    linarith

/-- Upper bound of `2^40 |p_j|` for a small order. -/
def pbS (n m j : ℕ) : ℕ :=
  cd (pD ((n-j)*m) ((n-1)*(n-m)) (n-j) (pU ((n-j)*m) ((n-1)*(n-m)) j
      (cd (SC*((n-j)*m)) ((n-1)*(n-m)))) * DBn n (j*((n-1)*(n-m)) + (n-j)*m) ((n-1)*(n-m))) SC

theorem pbS_valid {m j : ℕ} (hm : 1 ≤ m) (hm' : m + 2 ≤ n) (hj : j < n) :
    PValid n m j (pbS n m j) := by
  intro g H
  obtain ⟨-, hlt⟩ := theta_eq hm hm'
  have hDpos : 0 < (n-1)*(n-m) := by omega
  set a := (n-j)*m with ha
  set D := (n-1)*(n-m) with hDd
  have hD' : (0:ℝ) < (D:ℝ) := by exact_mod_cast hDpos
  have hapos : 0 < a := Nat.mul_pos (by omega) (by omega)
  have haD : a < (n-j)*D := Nat.mul_lt_mul_of_pos_left hlt (by omega)
  have hzn : j*D + a < n*D := by
    have : n*D = j*D + (n-j)*D := by rw [← Nat.add_mul]; congr 1; omega
    omega
  have hz : zM n m j = (j:ℝ) + (a:ℝ)/D := by
    unfold zM alphaM
    rw [ha, hDd]
    push_cast [Nat.cast_sub (show j ≤ n by omega), Nat.cast_sub (show 1 ≤ n by omega),
      Nat.cast_sub (show m ≤ n by omega)]
    ring
  have hz' : (j:ℝ) + (a:ℝ)/D = ((j*D + a : ℕ):ℝ)/D := by
    push_cast
    field_simp
  have hzmem : (j:ℝ) + (a:ℝ)/D ∈ Set.Icc (0:ℝ) n := by
    rw [hz']
    constructor
    · positivity
    · rw [div_le_iff₀ hD']
      exact_mod_cast hzn.le
  have hp : |pM n m g j| = (n.choose j : ℝ) * |prim g ((j:ℝ) + (a:ℝ)/D)| := by
    unfold pM
    rw [abs_mul, coeff_abs, hz]
  have hex := prim_exact H (show j ≤ n by omega) hzmem
  have hdec := DBn_valid H hDpos (show 0 < j*D + a by omega) hzn
  rw [← hz'] at hdec
  have h0 : (SC:ℝ) * |(a:ℝ)/D| ≤ (cd (SC*a) D : ℕ) := by
    refine cd_real hDpos ?_
    rw [abs_of_nonneg (by positivity), mul_assoc, div_mul_cancel₀ _ hD'.ne']
    push_cast
    exact le_rfl
  have h1 := pU_ge (a := a) hDpos h0 j
  have hb : block 0 j ((a:ℝ)/D) = |block 0 j ((a:ℝ)/D)| :=
    (abs_of_nonneg (block_nonneg 0 j (by have : (0:ℝ) ≤ (a:ℝ)/D := by positivity
                                         linarith))).symm
  have h2 := pD_ge (a := a) hDpos h1 (n-j)
  unfold pbS
  refine cd_real (by unfold SC; positivity) ?_
  have hX : (SC:ℝ) * (|(a:ℝ)/D| * |block 0 j ((a:ℝ)/D)| * |block 0 (n-j) (-((a:ℝ)/D))|) ≤
      (pD a D (n-j) (pU a D j (cd (SC*a) D)) : ℕ) := by
    rw [← hb]
    calc (SC:ℝ) * (|(a:ℝ)/D| * block 0 j ((a:ℝ)/D) * |block 0 (n-j) (-((a:ℝ)/D))|)
        = (SC:ℝ) * |(a:ℝ)/D| * block 0 j ((a:ℝ)/D) * |block 0 (n-j) (-((a:ℝ)/D))| := by ring
      _ ≤ _ := h2
  have hmul := mul_le_mul hX hdec (mul_nonneg SC_pos.le (abs_nonneg _)) (Nat.cast_nonneg _)
  rw [Nat.cast_mul]
  refine le_trans (le_of_eq ?_) hmul
  rw [hp, hex]
  ring

/-- The number `B_m` for a small order, `1 ≤ m ≤ N-1`. -/
def BS (n m : ℕ) : ℕ :=
  Bfin n m (if 2*m + 1 ≤ n then ABn n m (n-m-1) else THn n m)
    (sumN (fun j => termN n m j (pbS n m j)) n)

theorem BS_valid {m : ℕ} (hm : 1 ≤ m) (hm' : m + 2 ≤ n) : Valid n m (BS n m) := by
  refine Bfin_valid hm hm' (fun g H => ?_) (fun g H => sum_valid _ (fun j hj => pbS_valid hm hm' hj) H)
  split_ifs with h
  · exact ABn_valid hm h hm' (by omega) H
  · exact (THn_valid hm hm' H).1

def bsS (n : ℕ) : List ℕ := (List.range (n-2)).map fun i => BS n (i+1)

/-- `β_m = min(B_m, B_{N-m})`, `β_N = 1`. -/
def betaS (n m : ℕ) : ℕ :=
  if m = n-1 then SC else min ((bsS n).getD (m-1) 0) ((bsS n).getD (n-1-m-1) 0)

theorem betaS_valid (hn : 4 ≤ n) {m : ℕ} (hm : 1 ≤ m) (hm' : m + 2 ≤ n) :
    Valid n m (betaS n m) := by
  have hne : m ≠ n - 1 := by omega
  have key : ∀ m' : ℕ, 1 ≤ m' → m' + 2 ≤ n → (bsS n).getD (m' - 1) 0 = BS n m' := by
    intro m' h1 h2
    have hlt : m' - 1 < n - 2 := by omega
    unfold bsS
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
    simp only [Option.map_some, Option.getD_some]
    congr 1
    omega
  unfold betaS
  simp only [hne, ↓reduceIte]
  rw [key m hm hm', key (n-1-m) (by omega) (by omega)]
  have hv1 := BS_valid hm hm'
  have hv2 := Valid.reflect (m := n-1-m) (show 2 ≤ n by omega) (by omega)
    (BS_valid (m := n-1-m) (by omega) (by omega))
  have e : n - 1 - (n - 1 - m) = m := by omega
  rw [e] at hv2
  intro g H
  rw [Nat.cast_min]
  exact le_min (hv1 g H) (hv2 g H)

/-- Soundness of the checker for the small orders. -/
theorem cert_small (hn : 4 ≤ n) (hc : checks n (betaS n) = true) :
    BetaCert n (fun m => (betaS n m : ℝ) / SC) :=
  cert_of_valid hn (betaS n) (by simp [betaS]) (fun _ hm hm' => betaS_valid hn hm hm') hc

end Whitney.Second
