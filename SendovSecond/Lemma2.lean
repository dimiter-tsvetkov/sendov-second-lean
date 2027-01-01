import SendovSecond.Lemma1c

/-! # Lemma 2: (first) and (rec) for real `τ`.
Paper: Lemma 2.
The derivative identity for `Ψ` in the paper is used here in integrated form
(`adjacent_identity_real`, the library's `adjacent_identity` with a real index). -/

open Finset Set Polynomial
open scoped ENNReal
namespace Whitney.Second
open Kryakin

variable {n : ℕ} {g : ℝ → ℝ}

/-- All nodes of `D_r g(t - τ r)` lie in `[0,n]` for the step `θ`, hence for `0 ≤ r ≤ θ`. -/
structure FitsR (n : ℕ) (t τ θ : ℝ) : Prop where
  nonneg : 0 ≤ θ
  mem : t ∈ Set.Icc (0:ℝ) n
  left : 0 ≤ t - τ*θ
  right : t - τ*θ + n*θ ≤ n

theorem FitsR.nodes {t τ θ r : ℝ} (G : FitsR n t τ θ) (hr : r ∈ Set.Icc (0:ℝ) θ)
    (j : ℕ) (hj : j ≤ n) : t - τ*r + j*r ∈ Set.Icc (0:ℝ) n := by
  rcases G.nonneg.eq_or_lt with h0 | hpos
  · have hr0 : r = 0 := le_antisymm (h0 ▸ hr.2) hr.1
    subst hr0
    simpa using G.mem
  · have hw := progression_mem G.left G.nonneg G.right j hj
    have key : θ * (t - τ*r + j*r) = (θ - r) * t + r * (t - τ*θ + j*θ) := by ring
    have h1 := mul_nonneg (sub_nonneg.mpr hr.2) G.mem.1
    have h2 := mul_nonneg hr.1 hw.1
    have h3 := mul_le_mul_of_nonneg_left G.mem.2 (sub_nonneg.mpr hr.2)
    have h4 := mul_le_mul_of_nonneg_left hw.2 hr.1
    constructor
    · refine nonneg_of_mul_nonneg_right ?_ hpos
      rw [key]
      linarith only [h1, h2]
    · refine le_of_mul_le_mul_left ?_ hpos
      rw [key]
      linarith only [h3, h4]

theorem FitsR.continuousOn {t τ θ : ℝ} (H : ZeroMeans n g) (G : FitsR n t τ θ) :
    ContinuousOn (fun r => diff n r g (t - τ*r)) (Set.Icc 0 θ) := by
  simp only [diff]
  refine continuousOn_finsetSum _ fun j hj => ?_
  refine continuousOn_const.mul (H.cont.comp (f := fun r => t - τ*r + j*r) (by fun_prop) ?_)
  exact fun r hr => G.nodes hr j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

theorem FitsR.integrable {t τ θ a b : ℝ} (H : ZeroMeans n g) (G : FitsR n t τ θ)
    (ha : a ∈ Set.Icc (0:ℝ) θ) (hb : b ∈ Set.Icc (0:ℝ) θ) :
    IntervalIntegrable (fun r => diff n r g (t - τ*r)) MeasureTheory.volume a b :=
  ((G.continuousOn H).mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

/-- On a range of steps where all nodes stay in `[0,n]` the integrand is at most one. -/
theorem avg_step {t τ θ a b : ℝ} (H : Normalized n g) (G : FitsR n t τ θ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ θ) :
    |avg n g t τ b - avg n g t τ a| ≤ b - a := by
  have ia := G.integrable H.toZeroMeans (a := 0) (b := a) ⟨le_rfl, G.nonneg⟩ ⟨ha, hab.trans hb⟩
  have ib := G.integrable H.toZeroMeans (a := 0) (b := b) ⟨le_rfl, G.nonneg⟩
    ⟨ha.trans hab, hb⟩
  unfold avg
  rw [intervalIntegral.integral_interval_sub_left ib ia]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun r => diff n r g (t - τ*r)) (a := a) (b := b) (C := 1) (by
      intro r hr
      rw [Set.uIoc_of_le hab] at hr
      rw [Real.norm_eq_abs]
      exact H.step (G.nodes ⟨ha.trans hr.1.le, hr.2.trans hb⟩))
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using h

theorem avg_abs_le {t τ θ : ℝ} (H : Normalized n g) (G : FitsR n t τ θ) :
    |avg n g t τ θ| ≤ θ := by
  have h := avg_step H G le_rfl G.nonneg le_rfl
  simpa [avg] using h

/-- The library's `adjacent_identity` with a real index `τ` in place of an integer. -/
theorem adjacent_identity_real (H : ZeroMeans n g) {τ z a : ℝ} (hz : 0 ≤ z) (ha : 0 < a)
    (he : z+(n+1)*a ≤ n) (hp : z+(τ+1)*a ∈ Set.Icc (0:ℝ) n) :
    ((n:ℝ)-τ)*meanDifference n g (z+(τ+1)*a) 0 (z+a) a +
      (τ+1)*meanDifference n g (z+(τ+1)*a) 0 z a = meanDifference n g z a (z+a) a := by
  set p := z+(τ+1)*a with hpdef
  let gg (i : ℕ) := lineMean g p (z+i*a)
  have mem (i : ℕ) (hi : i ≤ n+1) : z+i*a ∈ Set.Icc (0:ℝ) n := by
    have hc : (i:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hi
    exact ⟨by positivity, by nlinarith⟩
  rw [meanDifference_left, meanDifference_left, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← add_zero (meanDifference n g z a (z+a) a),
    ← adjacent_cancel n gg]
  unfold meanDifference
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have h := mean_chord H hp (mem i hi'.le) (mem (i+1) hi')
  have hh : ((i:ℝ)-τ)*gg (i+1) - ((i:ℝ)-τ-1)*gg i =
      lineMean g (z+i*a) (z+a+i*a) := by
    apply mul_left_cancel₀ ha.ne'
    have e : z+a+(i:ℝ)*a = z+((i+1:ℕ):ℝ)*a := by push_cast; ring
    rw [e]
    simp only [gg]
    rw [hpdef] at h ⊢
    push_cast at h ⊢
    linarith only [h]
  rw [← hh]
  have e' : lineMean g p (z+a+i*a) = gg (i+1) := by
    simp only [gg]
    congr 1
    push_cast
    ring
  rw [e']
  simp only [gg]
  ring

/-- The integrated form of the identity for `Ψ'` in the proof of Lemma 2. -/
theorem avg_adjacent {t τ a : ℝ} (H : Normalized n g) (ha : 0 < a) (ht : t ∈ Set.Icc (0:ℝ) n)
    (hz : 0 ≤ t - (τ+1)*a) (he : t - (τ+1)*a + (n+1)*a ≤ n) :
    |((n:ℝ) - τ) * avg n g t τ a + (τ+1) * avg n g t (τ+1) a| ≤ a := by
  set z := t - (τ+1)*a with hzdef
  have hzt : z + (τ+1)*a = t := by rw [hzdef]; ring
  have mem (i : ℕ) (hi : i ≤ n+1) : z+i*a ∈ Set.Icc (0:ℝ) n := by
    have hc : (i:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hi
    exact ⟨by positivity, by nlinarith⟩
  have mem' (j : ℕ) (hj : j ≤ n) : z+a+j*a ∈ Set.Icc (0:ℝ) n := by
    have h := mem (j+1) (by omega)
    push_cast at h
    rwa [show z+a+(j:ℝ)*a = z+((j:ℝ)+1)*a by ring]
  have e1 : avg n g t τ a = a * meanDifference n g t 0 (z+a) a := by
    have h := avg_eq_meanDifference H.toZeroMeans ha.ne' ht (τ := τ) (θ := a) (fun j hj => by
      rw [show t - τ*a = z+a by rw [hzdef]; ring]
      exact mem' j hj)
    rwa [show t - τ*a = z+a by rw [hzdef]; ring] at h
  have e2 : avg n g t (τ+1) a = a * meanDifference n g t 0 z a :=
    avg_eq_meanDifference H.toZeroMeans ha.ne' ht (fun j hj => mem j (by omega))
  have hid := adjacent_identity_real H.toZeroMeans (τ := τ) hz ha he (by rw [hzt]; exact ht)
  rw [hzt] at hid
  have hb := H.meanDifference_bound (a := z) (h := a) (b := z+a) (k := a)
    (fun j hj => mem j (by omega)) mem'
  have e3 : ((n:ℝ) - τ) * avg n g t τ a + (τ+1) * avg n g t (τ+1) a =
      a * meanDifference n g z a (z+a) a := by
    rw [e1, e2, ← hid]
    ring
  rw [e3, abs_mul, abs_of_pos ha]
  exact mul_le_of_le_one_right ha.le hb

/-- `P ≤ r` and the recursion (rec) for one real index `σ` (`σ = τ+i` in Lemma 2). -/
theorem avg_rec {t σ : ℝ} (H : Normalized n g) (ht : 0 < t) (ht' : t ≤ n) (hσ : 0 ≤ σ)
    (hk : ((n:ℝ)+1) * t ≤ n * (σ+1)) :
    |avg n g t σ (t/(σ+1))| ≤ t/(σ+1) ∧
    (σ ≤ n → ((n:ℝ) - σ) * |avg n g t σ (t/(σ+1))| ≤
      (σ+1) * (|avg n g t (σ+1) (t/(σ+1+1))| + t/(σ+1) - t/(σ+1+1)) + t/(σ+1)) := by
  have h1 : (0:ℝ) < σ+1 := by linarith
  have h2 : (0:ℝ) < σ+1+1 := by linarith
  set r := t/(σ+1) with hr
  set r' := t/(σ+1+1) with hr'
  have hrpos : 0 < r := div_pos ht h1
  have hr'pos : 0 < r' := div_pos ht h2
  have hrr : r' ≤ r := div_le_div_of_nonneg_left ht.le h1 (by linarith)
  have hmul : (σ+1) * r = t := mul_div_cancel₀ t h1.ne'
  have hnr : ((n:ℝ)+1) * r ≤ n := by
    rw [hr, ← mul_div_assoc, div_le_iff₀ h1]
    exact hk
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have htm : t ∈ Set.Icc (0:ℝ) n := ⟨ht.le, ht'⟩
  have G0 : FitsR n t σ r := ⟨hrpos.le, htm, by nlinarith, by nlinarith⟩
  have G1 : FitsR n t (σ+1) r := ⟨hrpos.le, htm, by nlinarith, by nlinarith⟩
  refine ⟨avg_abs_le H G0, fun hσn => ?_⟩
  have hadj := avg_adjacent (τ := σ) H hrpos htm (by nlinarith) (by nlinarith)
  have hstep := avg_step H G1 hr'pos.le hrr le_rfl
  set x := avg n g t σ r
  set y := avg n g t (σ+1) r
  set y' := avg n g t (σ+1) r'
  have hx : ((n:ℝ) - σ) * |x| = |((n:ℝ) - σ) * x| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hσn)]
  have hy : |(σ+1) * y| = (σ+1) * |y| := by rw [abs_mul, abs_of_pos h1]
  have h3 := abs_sub (((n:ℝ) - σ) * x + (σ+1) * y) ((σ+1) * y)
  rw [add_sub_cancel_right] at h3
  have h4 := abs_sub_abs_le_abs_sub y y'
  have h5 := mul_le_mul_of_nonneg_left (show |y| ≤ |y'| + r - r' by linarith only [h4, hstep]) h1.le
  rw [hx]
  linarith only [h3, hadj, hy, h5]

/-- The hypotheses of Lemma 2 on `t`, `τ`, `θ`. -/
structure Lemma2Hyp (n : ℕ) (t τ θ : ℝ) : Prop where
  t_pos : 0 < t
  t_lt : t < n
  tau_nonneg : 0 ≤ τ
  tau_lt : τ < n
  left : τ * θ ≤ t
  low : t / (τ+1) ≤ θ
  high : θ ≤ ((n:ℝ) - t) / ((n:ℝ) - τ)

/-- `r_i = t/(τ+i)`; the paper's `r_{i+1} = t/(τ+i+1)` is `rstep t τ (i+1)`. -/
noncomputable def rstep (t τ : ℝ) (i : ℕ) : ℝ := t / (τ + i)

/-- `P_i = |∫_0^{r_{i+1}} D_r g(t - (τ+i) r) dr|`. -/
noncomputable def Pstep (n : ℕ) (g : ℝ → ℝ) (t τ : ℝ) (i : ℕ) : ℝ :=
  |avg n g t (τ + i) (rstep t τ (i+1))|

theorem Lemma2Hyp.key {t τ θ : ℝ} (h : Lemma2Hyp n t τ θ) :
    ((n:ℝ)+1) * t ≤ n * (τ+1) := by
  have h1 : (0:ℝ) < τ+1 := by linarith [h.tau_nonneg]
  have h2 : (0:ℝ) < (n:ℝ) - τ := by linarith [h.tau_lt]
  have h3 := (div_le_div_iff₀ h1 h2).mp (h.low.trans h.high)
  nlinarith

theorem Lemma2Hyp.fits {t τ θ : ℝ} (h : Lemma2Hyp n t τ θ) : FitsR n t τ θ := by
  have h1 : (0:ℝ) < τ+1 := by linarith [h.tau_nonneg]
  have h2 : (0:ℝ) < (n:ℝ) - τ := by linarith [h.tau_lt]
  have hθ : 0 ≤ θ := (div_pos h.t_pos h1).le.trans h.low
  have h3 := (le_div_iff₀ h2).mp h.high
  exact ⟨hθ, ⟨h.t_pos.le, h.t_lt.le⟩, by linarith [h.left], by linarith⟩

/-- (first) of Lemma 2. -/
theorem lemma2_first (H : Normalized n g) {t τ θ : ℝ} (h : Lemma2Hyp n t τ θ) :
    |avg n g t τ θ| ≤ Pstep n g t τ 0 + θ - rstep t τ 1 := by
  have h1 : (0:ℝ) < τ+1 := by linarith [h.tau_nonneg]
  have e : rstep t τ 1 = t/(τ+1) := by simp [rstep]
  have hs := avg_step H h.fits (div_pos h.t_pos h1).le h.low le_rfl
  have h4 := abs_sub_abs_le_abs_sub (avg n g t τ θ) (avg n g t τ (t/(τ+1)))
  unfold Pstep
  rw [e, Nat.cast_zero, add_zero]
  linarith only [hs, h4]

/-- `P_i ≤ r_{i+1}` (for every `i`) and (rec) of Lemma 2 (for `i ≤ n-τ`). -/
theorem lemma2_rec (H : Normalized n g) {t τ θ : ℝ} (h : Lemma2Hyp n t τ θ) (i : ℕ) :
    Pstep n g t τ i ≤ rstep t τ (i+1) ∧
    ((i:ℝ) ≤ n - τ → ((n:ℝ) - τ - i) * Pstep n g t τ i ≤
      (τ + i + 1) * (Pstep n g t τ (i+1) + rstep t τ (i+1) - rstep t τ (i+2)) +
        rstep t τ (i+1)) := by
  have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hk : ((n:ℝ)+1) * t ≤ n * (τ + i + 1) := by nlinarith [h.key]
  have e1 : rstep t τ (i+1) = t/(τ+i+1) := by unfold rstep; rw [Nat.cast_succ, ← add_assoc]
  have e2 : rstep t τ (i+2) = t/(τ+i+1+1) := by
    unfold rstep
    congr 1
    push_cast
    ring
  have e3 : Pstep n g t τ (i+1) = |avg n g t (τ+i+1) (t/(τ+i+1+1))| := by
    unfold Pstep
    rw [e2, Nat.cast_succ, ← add_assoc]
  have e0 : Pstep n g t τ i = |avg n g t (τ+i) (t/(τ+i+1))| := by unfold Pstep; rw [e1]
  have hr := avg_rec (σ := τ+i) H h.t_pos h.t_lt.le (by linarith [h.tau_nonneg]) hk
  rw [e0, e1, e2, e3]
  refine ⟨hr.1, fun hle => ?_⟩
  have := hr.2 (by linarith)
  rwa [show (n:ℝ) - (τ+i) = n - τ - i by ring] at this

/-- Lemma 2. -/
theorem lemma2 (H : Normalized n g) {t τ θ : ℝ} (h : Lemma2Hyp n t τ θ) :
    |avg n g t τ θ| ≤ Pstep n g t τ 0 + θ - rstep t τ 1 ∧
    ∀ i : ℕ, (i:ℝ) < n - τ →
      Pstep n g t τ i ≤ rstep t τ (i+1) ∧
      ((n:ℝ) - τ - i) * Pstep n g t τ i ≤
        (τ + i + 1) * (Pstep n g t τ (i+1) + rstep t τ (i+1) - rstep t τ (i+2)) +
          rstep t τ (i+1) :=
  ⟨lemma2_first H h, fun i hi => ⟨(lemma2_rec H h i).1, (lemma2_rec H h i).2 hi.le⟩⟩

end Whitney.Second
