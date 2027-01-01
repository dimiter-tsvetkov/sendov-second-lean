import SendovSecond.Bridges

/-! # The finite computation, part 1: integer tools, harmonic numbers, the recursion of Lemma 2.
All bounds are natural numbers in units of `2^-40`;
upper bounds are rounded up (`cd`), lower bounds down (`/`).  Paper: Section 5. -/

open Finset Set Polynomial
open scoped ENNReal
namespace Whitney.Second
open Kryakin

variable {n : ℕ} {g : ℝ → ℝ}

/-- The scale: a natural number `X` stands for the real number `X / 2^40`. -/
def SC : ℕ := 2^40

/-- Division rounded up. -/
def cd (a b : ℕ) : ℕ := (a + b - 1) / b

theorem SC_pos : (0:ℝ) < SC := by unfold SC; positivity

theorem mul_cd_ge (a : ℕ) {b : ℕ} (hb : 0 < b) : a ≤ cd a b * b := by
  unfold cd
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  have h3 : b * ((a + b - 1) / b) = (a + b - 1) / b * b := Nat.mul_comm _ _
  omega

/-- `x b ≤ a` implies `x ≤ ⌈a/b⌉`. -/
theorem cd_real {x : ℝ} {a b : ℕ} (hb : 0 < b) (h : x * b ≤ a) : x ≤ cd a b := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have h1 : (a:ℝ) ≤ (cd a b : ℝ) * b := by exact_mod_cast mul_cd_ge a hb
  exact le_of_mul_le_mul_right (h.trans h1) hb'

/-- Lower and upper bounds of `2^40 H_k`. -/
def Hlo : ℕ → ℕ
  | 0 => 0
  | k+1 => Hlo k + SC/(k+1)

def Hhi : ℕ → ℕ
  | 0 => 0
  | k+1 => Hhi k + cd SC (k+1)

theorem Hlo_le (k : ℕ) : (Hlo k : ℝ) ≤ SC * harmonicSum k := by
  induction k with
  | zero => simp [Hlo, harmonicSum]
  | succ k ih =>
    rw [harmonic_succ, Hlo]
    have h := Nat.cast_div_le (α := ℝ) (m := SC) (n := k+1)
    push_cast at h ⊢
    rw [mul_add, mul_one_div]
    linarith

theorem le_Hhi (k : ℕ) : (SC:ℝ) * harmonicSum k ≤ Hhi k := by
  induction k with
  | zero => simp [Hhi, harmonicSum]
  | succ k ih =>
    rw [harmonic_succ, Hhi]
    have h : (SC:ℝ) * (1/((k:ℝ)+1)) ≤ cd SC (k+1) := by
      refine cd_real (Nat.succ_pos k) ?_
      push_cast
      rw [mul_one_div, div_mul_cancel₀ _ (by positivity)]
    push_cast
    rw [mul_add]
    linarith

/-- `2^40 r_k` rounded up, for `t = Tn/Dd`, `τ = C0/Dd`: `r_k = t/(τ+k) = Tn/(C0+k Dd)`. -/
def RG (Tn C0 Dd k : ℕ) : ℕ := cd (SC*Tn) (C0 + k*Dd)

/-- The recursion (rec) of Lemma 2 in integers: an upper bound of `2^40 P_i`. -/
def recG (n Tn C0 Dd : ℕ) : ℕ → ℕ → ℕ
  | i, 0 => RG Tn C0 Dd (i+1)
  | i, f+1 => min (RG Tn C0 Dd (i+1))
      (cd ((C0+(i+1)*Dd) * recG n Tn C0 Dd (i+1) f + Dd*RG Tn C0 Dd (i+2) + Dd*RG Tn C0 Dd (i+1))
        (n*Dd - C0 - i*Dd))

theorem RG_ge {t τ : ℝ} {Tn C0 Dd : ℕ} (hD : 0 < Dd) (ht : t = (Tn:ℝ)/Dd)
    (hτ : τ = (C0:ℝ)/Dd) (k : ℕ) (hk : 1 ≤ k) :
    (SC:ℝ) * rstep t τ k ≤ RG Tn C0 Dd k := by
  have hD' : (0:ℝ) < Dd := by exact_mod_cast hD
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 < C0 + k*Dd := Nat.add_pos_right _ (Nat.mul_pos (by omega) hD)
  have hpos' : (0:ℝ) < (C0:ℝ) + k*Dd := by exact_mod_cast hpos
  refine cd_real hpos ?_
  have e : rstep t τ k = (Tn:ℝ)/((C0:ℝ) + k*Dd) := by
    unfold rstep
    rw [ht, hτ]
    field_simp
  rw [e]
  push_cast
  rw [mul_assoc, div_mul_cancel₀ _ hpos'.ne']

theorem recG_sound (H : Normalized n g) {t τ θ : ℝ} (h : Lemma2Hyp n t τ θ) {Tn C0 Dd : ℕ}
    (hD : 0 < Dd) (ht : t = (Tn:ℝ)/Dd) (hτ : τ = (C0:ℝ)/Dd) :
    ∀ f i : ℕ, C0 + (i+f)*Dd < n*Dd → (SC:ℝ) * Pstep n g t τ i ≤ recG n Tn C0 Dd i f := by
  have hD' : (0:ℝ) < Dd := by exact_mod_cast hD
  have hτD : τ * Dd = C0 := by rw [hτ, div_mul_cancel₀ _ hD'.ne']
  have hfirst : ∀ i : ℕ, (SC:ℝ) * Pstep n g t τ i ≤ RG Tn C0 Dd (i+1) := fun i =>
    (mul_le_mul_of_nonneg_left (lemma2_rec H h i).1 SC_pos.le).trans
      (RG_ge hD ht hτ (i+1) (by omega))
  intro f
  induction f with
  | zero => intro i _; exact hfirst i
  | succ f ih =>
    intro i hi
    have hi' : C0 + (i+1+f)*Dd < n*Dd := by
      have : i + (f+1) = i + 1 + f := by omega
      rwa [this] at hi
    have hlt : C0 + i*Dd < n*Dd := by
      have : i*Dd ≤ (i+(f+1))*Dd := Nat.mul_le_mul_right _ (by omega)
      omega
    have hlt' : (C0:ℝ) + i*Dd < n*Dd := by exact_mod_cast hlt
    rw [recG, Nat.cast_min]
    refine le_min (hfirst i) ?_
    refine cd_real (by omega) ?_
    have hcast : ((n*Dd - C0 - i*Dd : ℕ) : ℝ) = (n:ℝ)*Dd - C0 - i*Dd := by
      rw [Nat.sub_sub, Nat.cast_sub hlt.le]
      push_cast
      ring
    rw [hcast]
    have hrec := (lemma2_rec H h i).2 (by
      have : τ * Dd + i * Dd ≤ n * Dd := by rw [hτD]; exact hlt'.le
      have h2 : (τ + i) * Dd ≤ n * Dd := by linarith
      have := le_of_mul_le_mul_right h2 hD'
      linarith)
    have h1 := h.tau_nonneg
    have hc1 : (0:ℝ) < τ + i + 1 := by positivity
    have hc2 : (0:ℝ) < τ + i + 2 := by positivity
    have e : (τ + i + 1) * (rstep t τ (i+1) - rstep t τ (i+2)) = rstep t τ (i+2) := by
      unfold rstep
      push_cast
      have a1 : τ + ((i:ℝ) + 1) ≠ 0 := by linarith
      have a2 : τ + ((i:ℝ) + 2) ≠ 0 := by linarith
      field_simp
      ring
    have hIH := ih (i+1) hi'
    have hr1 := RG_ge hD ht hτ (i+1) (by omega)
    have hr2 := RG_ge hD ht hτ (i+2) (by omega)
    have hcoef : ((C0:ℝ) + ((i:ℝ)+1)*Dd) = (τ + i + 1) * Dd := by rw [← hτD]; ring
    have hP := abs_nonneg (avg n g t (τ + (i+1 : ℕ)) (rstep t τ (i+1+1)))
    have hmain : (SC:ℝ) * Pstep n g t τ i * ((n:ℝ)*Dd - C0 - i*Dd) =
        SC * Dd * (((n:ℝ) - τ - i) * Pstep n g t τ i) := by rw [← hτD]; ring
    rw [hmain]
    have hstep := mul_le_mul_of_nonneg_left hrec (mul_pos SC_pos hD').le
    have hIH' := mul_le_mul_of_nonneg_left hIH (mul_nonneg hc1.le hD'.le)
    have hr1' := mul_le_mul_of_nonneg_left hr1 hD'.le
    have hr2' := mul_le_mul_of_nonneg_left hr2 hD'.le
    push_cast
    rw [hcoef]
    have expand : (SC:ℝ) * Dd * ((τ + i + 1) * (Pstep n g t τ (i+1) + rstep t τ (i+1) - rstep t τ (i+2))
        + rstep t τ (i+1)) = (τ + i + 1) * Dd * (SC * Pstep n g t τ (i+1))
        + Dd * (SC * rstep t τ (i+2)) + Dd * (SC * rstep t τ (i+1)) := by
      have : (τ + i + 1) * (Pstep n g t τ (i+1) + rstep t τ (i+1) - rstep t τ (i+2)) =
          (τ + i + 1) * Pstep n g t τ (i+1) + (τ + i + 1) * (rstep t τ (i+1) - rstep t τ (i+2)) := by
        ring
      rw [this, e]
      ring
    rw [expand] at hstep
    linarith

end Whitney.Second
