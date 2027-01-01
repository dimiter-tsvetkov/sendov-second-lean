import Kryakin.Inside
import SendovSecond.OrderTwo

/-! # Lemma 1(c): formula (gm).
Paper: Lemma 1(c). -/

open Finset Set Polynomial
open scoped ENNReal
namespace Whitney.Second
open Kryakin

/-- `∫_0^θ D_r g(t - τ r) dr`: the integral over the step of the `n`th differences in which the
point `t` has the (real) index `τ`.  This is the integral in (first) and (rec) of Lemma 2. -/
noncomputable def avg (n : ℕ) (g : ℝ → ℝ) (t τ θ : ℝ) : ℝ :=
  ∫ r in (0:ℝ)..θ, diff n r g (t - τ * r)

/-- The interpolation points `t_m = m n/(n-1)` of `L` on `[0,n]`. -/
noncomputable def tnode (n m : ℕ) : ℝ := (m:ℝ) * n / ((n:ℝ) - 1)

/-- `α = m/(N(n-m))`, `N = n-1`. -/
noncomputable def alphaM (n m : ℕ) : ℝ := (m:ℝ) / (((n:ℝ) - 1) * ((n:ℝ) - m))

/-- `θ = 1 - α`. -/
noncomputable def thetaM (n m : ℕ) : ℝ := 1 - alphaM n m

/-- `z_j = j + (n-j) α`. -/
noncomputable def zM (n m j : ℕ) : ℝ := (j:ℝ) + ((n:ℝ) - j) * alphaM n m

/-- `p_j = b_j G(z_j)`, `b_j = (-1)^j C(n,j)`, `G` the primitive of `g`. -/
noncomputable def pM (n m : ℕ) (g : ℝ → ℝ) (j : ℕ) : ℝ := coeff n j * prim g (zM n m j)

/-- `A_m = θ⁻¹ ∫_0^θ D_r g(t_m - m r) dr`. -/
noncomputable def AM (n m : ℕ) (g : ℝ → ℝ) : ℝ :=
  (thetaM n m)⁻¹ * avg n g (tnode n m) m (thetaM n m)

variable {n : ℕ} {g : ℝ → ℝ}

/-- The integral `avg` is `θ` times a difference of means over segments from `t`. -/
theorem avg_eq_meanDifference (H : ZeroMeans n g) {t τ θ : ℝ} (hθ : θ ≠ 0)
    (ht : t ∈ Set.Icc (0:ℝ) n) (hb : ∀ j : ℕ, j ≤ n → t - τ*θ + j*θ ∈ Set.Icc (0:ℝ) n) :
    avg n g t τ θ = θ * meanDifference n g t 0 (t - τ*θ) θ := by
  have h := meanDifference_eq H (a := t) (h := 0) (b := t - τ*θ) (k := θ)
    (fun j _ => by simpa using ht) hb
  have e : ∀ r : ℝ, diff n (ray 0 θ r) g (ray t (t - τ*θ) r) =
      (fun s => diff n s g (t - τ*s)) (θ * r) := by
    intro r
    simp only [ray]
    congr 1 <;> ring
  rw [h]
  simp only [e]
  rw [intervalIntegral.integral_comp_mul_left (fun s => diff n s g (t - τ*s)) hθ,
    mul_zero, mul_one, smul_eq_mul, mul_inv_cancel_left₀ hθ]
  rfl

/-- For an integer index the integral is the library's `fixed`, times the step. -/
theorem avg_eq_fixed (H : ZeroMeans n g) {j : ℕ} {p h : ℝ} (G : Fits n j p h) :
    avg n g p j h = h * fixed n g j p h :=
  avg_eq_meanDifference H G.pos.ne' G.mem (progression_mem G.left G.pos.le G.right)

/-- The nodes `z_0,…,z_n` of Lemma 1(c) lie in `[0,n]`: `z_0 = nα ≥ 0`, `z_n = n`. -/
theorem tnode_fits {m : ℕ} (hm : 1 ≤ m) (hm' : m + 2 ≤ n) :
    Fits n m (tnode n m) (thetaM n m) := by
  have hn : (m:ℝ) + 2 ≤ n := by exact_mod_cast hm'
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hN : (0:ℝ) < (n:ℝ) - 1 := by linarith
  have hd : (0:ℝ) < (n:ℝ) - m := by linarith
  have hα : alphaM n m < 1 := by
    unfold alphaM
    rw [div_lt_one (mul_pos hN hd)]
    nlinarith
  have e0 : tnode n m - m * thetaM n m = n * alphaM n m := by
    unfold tnode thetaM alphaM
    field_simp
    ring
  have e1 : tnode n m - m * thetaM n m + n * thetaM n m = n := by
    unfold tnode thetaM alphaM
    field_simp
    ring
  refine ⟨by omega, by unfold thetaM; linarith, ?_, e1.le⟩
  rw [e0]
  exact mul_nonneg (Nat.cast_nonneg n) (div_nonneg (Nat.cast_nonneg m) (mul_pos hN hd).le)

/-- `z_j = t_m + (j-m) θ`. -/
theorem zM_eq {m : ℕ} (hm : 1 ≤ m) (hm' : m + 2 ≤ n) (j : ℕ) :
    tnode n m - m * thetaM n m + j * thetaM n m = zM n m j := by
  have hn : (m:ℝ) + 2 ≤ n := by exact_mod_cast hm'
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hN : (n:ℝ) - 1 ≠ 0 := by linarith
  have hd : (n:ℝ) - m ≠ 0 := by linarith
  unfold tnode thetaM zM alphaM
  field_simp
  ring

/-- Lemma 1(c): `|A_m| ≤ 1` and formula (gm), for `1 ≤ m ≤ N-1`, `N = n-1`. -/
theorem lemma1c {m : ℕ} (H : Normalized n g) (hm : 1 ≤ m) (hm' : m + 2 ≤ n) :
    |AM n m g| ≤ 1 ∧
    ((n-1).choose m : ℝ) * |g (tnode n m)| ≤ (1 - (m:ℝ)/n) * (|AM n m g| + (thetaM n m)⁻¹ *
      ((∑ j ∈ (Finset.range (n+1)).erase m, |pM n m g j| / |(j:ℝ) - m|) +
        |harmonicSum (n-m) - harmonicSum m| * |pM n m g m|)) := by
  have G := tnode_fits hm hm'
  have hθ := G.pos
  have hA : AM n m g = fixed n g m (tnode n m) (thetaM n m) := by
    unfold AM
    rw [avg_eq_fixed H.toZeroMeans G, inv_mul_cancel_left₀ hθ.ne']
  have hz := zM_eq hm hm'
  have hzm : zM n m m = tnode n m := by rw [← hz m]; ring
  have hid := node_identity H.toZeroMeans G
  have hmn : (m:ℝ) + 2 ≤ n := by exact_mod_cast hm'
  have hn0 : (0:ℝ) < n := by linarith [Nat.cast_nonneg (α := ℝ) m]
  set θ := thetaM n m
  set t := tnode n m
  set S := ∑ j ∈ Finset.range (n+1), pM n m g j / ((j:ℝ) - m) with hS
  have hid' : θ * coeff n m * g t =
      θ * fixed n g m t θ - S - (harmonicSum (n-m) - harmonicSum m) * pM n m g m := by
    have e : S = ∑ j ∈ Finset.range (n+1), coeff n j * prim g (t - m*θ + j*θ) / ((j:ℝ) - m) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hz j]
      rfl
    have hp : pM n m g m = coeff n m * prim g t := by unfold pM; rw [hzm]
    rw [e, hp]
    linarith only [hid]
  have hSb : |S| ≤ ∑ j ∈ (Finset.range (n+1)).erase m, |pM n m g j| / |(j:ℝ) - m| := by
    rw [Finset.sum_erase _ (by simp)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun j _ => abs_div _ _
  have hab : θ * ((n.choose m : ℝ) * |g t|) ≤ θ * |fixed n g m t θ| + |S| +
      |harmonicSum (n-m) - harmonicSum m| * |pM n m g m| := by
    have h1 : |θ * coeff n m * g t| = θ * ((n.choose m : ℝ) * |g t|) := by
      rw [abs_mul, abs_mul, abs_of_pos hθ, coeff_abs, mul_assoc]
    rw [← h1, hid']
    have h2 := abs_sub (θ * fixed n g m t θ - S) ((harmonicSum (n-m) - harmonicSum m) * pM n m g m)
    have h3 := abs_sub (θ * fixed n g m t θ) S
    rw [abs_mul] at h2
    rw [abs_mul, abs_of_pos hθ] at h3
    linarith only [h2, h3]
  have hfin : (n.choose m : ℝ) * |g t| ≤ |AM n m g| + θ⁻¹ *
      ((∑ j ∈ (Finset.range (n+1)).erase m, |pM n m g j| / |(j:ℝ) - m|) +
        |harmonicSum (n-m) - harmonicSum m| * |pM n m g m|) := by
    rw [hA]
    apply le_of_mul_le_mul_left _ hθ
    rw [mul_add, mul_inv_cancel_left₀ hθ.ne']
    linarith only [hab, hSb]
  have hchoose : ((n-1).choose m : ℝ) = (1 - (m:ℝ)/n) * (n.choose m : ℝ) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq (n-1) m)
    rw [show n - 1 + 1 = n by omega] at h
    push_cast [Nat.cast_sub (by omega : m ≤ n)] at h
    field_simp
    linarith only [h]
  refine ⟨hA ▸ H.fixed_bound G, ?_⟩
  rw [hchoose, mul_assoc]
  refine mul_le_mul_of_nonneg_left hfin ?_
  rw [sub_nonneg, div_le_one hn0]
  linarith

end Whitney.Second
