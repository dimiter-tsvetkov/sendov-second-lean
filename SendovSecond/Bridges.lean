import SendovSecond.Lemma3

/-! # Bridges between Lemma 1, Lemma 2 and their two uses.
Paper: Lemma 1(a) and the use of Lemma 2. -/

open Finset Set Polynomial
open scoped ENNReal
namespace Whitney.Second
open Kryakin

variable {n : ℕ} {g : ℝ → ℝ}

/-- The first use of Lemma 2: `τ = t`, `θ = 1`. -/
theorem lemma2Hyp_self {t : ℝ} (ht : 0 < t) (ht' : t < n) : Lemma2Hyp n t t 1 := by
  have h1 : (0:ℝ) < (n:ℝ) - t := by linarith
  refine ⟨ht, ht', ht.le, ht', by linarith, ?_, ?_⟩
  · rw [div_le_one (by linarith)]
    linarith
  · rw [div_self h1.ne']

/-- Inequality (cond): `t_m/(m+1) ≤ θ` for `m ≤ N/2`. -/
theorem cond_ineq {m : ℕ} (hm : 1 ≤ m) (hm' : 2*m + 1 ≤ n) :
    tnode n m / ((m:ℝ)+1) ≤ thetaM n m := by
  have hn : (2:ℝ)*m + 1 ≤ n := by exact_mod_cast hm'
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hN : (0:ℝ) < (n:ℝ) - 1 := by linarith
  have hd : (0:ℝ) < (n:ℝ) - m := by linarith
  have hN' := hN.ne'
  have hd' := hd.ne'
  rw [div_le_iff₀ (by linarith)]
  have key : thetaM n m * ((m:ℝ)+1) - tnode n m =
      (((n:ℝ)-1-m)*((n:ℝ)-m) - m*((m:ℝ)+1)) / (((n:ℝ)-1)*((n:ℝ)-m)) := by
    unfold thetaM alphaM tnode
    field_simp
    ring
  have h2 : 0 ≤ thetaM n m * ((m:ℝ)+1) - tnode n m := by
    rw [key]
    refine div_nonneg ?_ (mul_pos hN hd).le
    nlinarith
  linarith

/-- The second use of Lemma 2: `t = t_m`, `τ = m`, `θ = 1-α`, for `1 ≤ m ≤ N/2`, `n ≥ 4`. -/
theorem lemma2Hyp_tnode {m : ℕ} (hm : 1 ≤ m) (hm' : 2*m + 1 ≤ n) (hn4 : m + 2 ≤ n) :
    Lemma2Hyp n (tnode n m) m (thetaM n m) := by
  have G := tnode_fits hm hn4
  have hn : (m:ℝ) + 2 ≤ n := by exact_mod_cast hn4
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hN : (0:ℝ) < (n:ℝ) - 1 := by linarith
  have hd : (0:ℝ) < (n:ℝ) - m := by linarith
  have ht : 0 < tnode n m := by
    unfold tnode
    exact div_pos (mul_pos (by linarith) (by linarith)) hN
  have ht' : tnode n m < n := by
    unfold tnode
    rw [div_lt_iff₀ hN]
    nlinarith
  refine ⟨ht, ht', by positivity, by linarith, by linarith [G.left], cond_ineq hm hm', ?_⟩
  rw [le_div_iff₀ hd]
  linarith [G.right]

/-- Lemma 1(a): `G(t) = Q(t) ∫_0^1 D_r g((1-r)t) dr`. -/
theorem prim_eq_nodal_mul_avg (hn : 0 < n) (H : ZeroMeans n g) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) n) : prim g t = nodal n t * avg n g t t 1 := by
  have h := primitive_identity hn H ht
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have e : ∀ r : ℝ, contracted n (fun s => g (n*s)) (t/n) r = diff n r g (t - t*r) := by
    intro r
    unfold contracted diff
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    field_simp
  simp only [e] at h
  exact h

end Whitney.Second
