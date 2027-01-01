import WhitneyLean
import Kryakin.Means
import Kryakin.Reduction

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/-! On two grids shifted by one step, a weighted sum of the two
fixed-node differences is a single difference of adjacent means. -/

theorem adjacent_cancel (n : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.range (n+1), (-1:ℝ)^i * (n.choose i : ℝ) *
      (((n:ℝ)-i)*g (i+1) + i*g i) = 0 := by
  simp only [mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ, Finset.sum_range_succ' (f := fun i =>
    (-1:ℝ)^i * (n.choose i : ℝ) * ((i:ℝ)*g i))]
  simp only [sub_self, zero_mul, mul_zero, Nat.cast_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h : ((n.choose (i+1)):ℝ) * ((i:ℝ)+1) = n.choose i * ((n:ℝ)-i) := by
    have hh := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n i)
    rw [Nat.cast_mul, Nat.cast_succ, Nat.cast_mul,
      Nat.cast_sub (Finset.mem_range.mp hi).le] at hh
    exact hh
  rw [pow_succ, Nat.cast_succ]
  linarith only [congrArg (fun t => (-1:ℝ)^i*t*g (i+1)) h]

theorem mean_chord (H : ZeroMeans n f) {p u v : ℝ}
    (hp : p ∈ Icc (0:ℝ) n) (hu : u ∈ Icc (0:ℝ) n) (hv : v ∈ Icc (0:ℝ) n) :
    (v-p)*lineMean f p v - (u-p)*lineMean f p u = (v-u)*lineMean f u v := by
  rw [H.lineMean_mul hp hv, H.lineMean_mul hp hu, H.lineMean_mul hu hv]
  ring

theorem meanDifference_left (n : ℕ) (f : ℝ → ℝ) (p z a : ℝ) :
    meanDifference n f p 0 z a =
    ∑ i ∈ Finset.range (n+1), (-1:ℝ)^i * (n.choose i : ℝ) *
      lineMean f p (z+i*a) := by
  simp [meanDifference]

theorem adjacent_identity (H : ZeroMeans n f) {j : ℕ} (hj : j ≤ n)
    {z a : ℝ} (hz : 0 ≤ z) (ha : 0 < a) (he : z+(n+1)*a ≤ n) :
    let p := z+(j+1)*a
    ((n:ℝ)-j)*meanDifference n f p 0 (z+a) a +
      ((j:ℝ)+1)*meanDifference n f p 0 z a = meanDifference n f z a (z+a) a := by
  let p := z+((j:ℝ)+1)*a
  let g (i : ℕ) := lineMean f p (z+i*a)
  have mem (i : ℕ) (hi : i ≤ n+1) : z+i*a ∈ Icc (0:ℝ) n := by
    have hc : (i:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hi
    exact ⟨by positivity, (add_le_add_right (mul_le_mul_of_nonneg_right hc ha.le) z).trans he⟩
  have hp : p ∈ Icc (0:ℝ) n := by
    simpa [p] using mem (j+1) (by omega)
  dsimp only
  rw [meanDifference_left, meanDifference_left, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← add_zero (meanDifference n f z a (z+a) a),
    ← adjacent_cancel n g]
  unfold meanDifference
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have h := mean_chord H hp (mem i hi'.le) (mem (i+1) hi')
  have hh : ((i:ℝ)-j)*g (i+1) - ((i:ℝ)-j-1)*g i =
      lineMean f (z+i*a) (z+a+i*a) := by
    apply mul_left_cancel₀ ha.ne'
    unfold g
    rw [show z+a+(i:ℝ)*a = z+↑(i+1:ℕ)*a by push_cast; ring]
    unfold p at h ⊢
    push_cast at h ⊢
    linarith only [h]
  rw [← hh]
  change ((n:ℝ)-j)*(_ * lineMean f p (z+a+i*a)) + ((j:ℝ)+1)*(_ * g i) = _
  rw [show lineMean f p (z+a+i*a) = g (i+1) by unfold g; push_cast; ring_nf]
  ring

/-- The average with node j fixed at p and maximal step h. -/
def fixed (n : ℕ) (f : ℝ → ℝ) (j : ℕ) (p h : ℝ) : ℝ :=
  meanDifference n f p 0 (p-j*h) h

structure Fits (n j : ℕ) (p h : ℝ) : Prop where
  index : j ≤ n
  pos : 0 < h
  left : 0 ≤ p-j*h
  right : p-j*h+n*h ≤ n

variable {j : ℕ} {p a h : ℝ}

theorem Fits.mem (G : Fits n j p h) : p ∈ Icc (0:ℝ) n := by
  simpa using progression_mem G.left G.pos.le G.right j G.index

theorem Fits.shrink (G : Fits n j p h) (ha : 0 < a) (hh : a ≤ h) :
    Fits n j p a := by
  have hj : (j:ℝ) ≤ n := by exact_mod_cast G.index
  exact ⟨G.index,ha,by nlinarith [G.left, Nat.cast_nonneg (α := ℝ) j],
    by nlinarith [G.right]⟩

theorem Normalized.fixed_bound (H : Normalized n f) (G : Fits n j p h) :
    |fixed n f j p h| ≤ 1 :=
  H.meanDifference_bound (fun _ _ => by simpa using G.mem)
    (progression_mem G.left G.pos.le G.right)

/-- Change of the average as the step varies, including the case a = h. -/
theorem fixed_step (H : ZeroMeans n f) (G : Fits n j p h)
    (ha : 0 < a) (hh : a ≤ h) :
    h * fixed n f j p h - a * fixed n f j p a =
      (h-a)*meanDifference n f (p-j*a) a (p-j*h) h := by
  have G' := G.shrink ha hh
  unfold fixed
  rw [meanDifference_left, meanDifference_left, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  unfold meanDifference
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have he : h*lineMean f p (p-j*h+i*h) - a*lineMean f p (p-j*a+i*a) =
      (h-a)*lineMean f (p-j*a+i*a) (p-j*h+i*h) := by
    by_cases hji : i = j
    · subst i
      rw [sub_add_cancel, sub_add_cancel]
      ring
    have Hc := mean_chord H G.mem
      (progression_mem G'.left ha.le G'.right i hi')
      (progression_mem G.left G.pos.le G.right i hi')
    apply mul_left_cancel₀ (sub_ne_zero.mpr (by exact_mod_cast hji : (i:ℝ) ≠ j))
    linarith only [Hc]
  linarith only [congrArg (fun t => (-1:ℝ)^i*(n.choose i : ℝ)*t) he]

theorem Normalized.fixed_step_bound (H : Normalized n f) (G : Fits n j p h)
    (ha : 0 < a) (hh : a ≤ h) :
    h * |fixed n f j p h| ≤ a * |fixed n f j p a| + (h-a) := by
  have G' := G.shrink ha hh
  have hb := H.meanDifference_bound (progression_mem G'.left ha.le G'.right)
    (progression_mem G.left G.pos.le G.right)
  have hu := abs_sub_abs_le_abs_sub (h * fixed n f j p h) (a * fixed n f j p a)
  rw [fixed_step H.toZeroMeans G ha hh, abs_mul, abs_mul, abs_mul,
    abs_of_pos G.pos, abs_of_pos ha, abs_of_nonneg (sub_nonneg.mpr hh)] at hu
  linarith only [hu, mul_le_of_le_one_right (sub_nonneg.mpr hh) hb]

theorem Normalized.adjacent_bound (H : Normalized n f)
    (G : Fits n j p a) (G' : Fits n (j+1) p a) :
    ((n:ℝ)-j)*|fixed n f j p a| ≤ 1+((j:ℝ)+1)*|fixed n f (j+1) p a| := by
  let z := p-(↑(j+1:ℕ):ℝ)*a
  have hz : 0 ≤ z := G'.left
  have he : z+((n:ℝ)+1)*a ≤ n := by
    unfold z
    push_cast
    linarith [G.right]
  have hid := adjacent_identity H.toZeroMeans G.index hz G.pos he
  have hb := H.meanDifference_bound (progression_mem hz G.pos.le G'.right)
    (progression_mem (x := z+a) (h := a) (by linarith [G.pos]) G.pos.le (by linarith))
  dsimp only at hid
  rw [show z+((j:ℝ)+1)*a = p by unfold z; push_cast; ring] at hid
  rw [← hid, show z+a = p-j*a by unfold z; push_cast; ring] at hb
  have h1 := (abs_le.mp hb).1
  have h2 := (abs_le.mp hb).2
  have hn : (0:ℝ) ≤ n-(j:ℝ) := sub_nonneg.mpr (by exact_mod_cast G.index)
  unfold fixed
  rw [← abs_of_nonneg hn, ← abs_mul, abs_le]
  have hl := mul_le_mul_of_nonneg_left (le_abs_self (meanDifference n f p 0 z a))
    (show (0:ℝ) ≤ j+1 by positivity)
  have hr := mul_le_mul_of_nonneg_left (neg_le_abs (meanDifference n f p 0 z a))
    (show (0:ℝ) ≤ j+1 by positivity)
  constructor <;> unfold z at * <;> linarith only [h1,h2,hl,hr]

/-- The factor on the left of the middle index after k downward steps. -/
def leftWeight (n j : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => min 1 (((n:ℝ)/(j+1) + j*leftWeight n (j+1) k)/(n-j))

theorem Normalized.fixed_recurrence (H : Normalized n f)
    (G : Fits n j p h) (hj : j < n) {b : ℝ}
    (hb : ∀ t, Fits n (j+1) p t → |fixed n f (j+1) p t| ≤ b) :
    |fixed n f j p h| ≤ min 1 (((n:ℝ)/(j+1)+j*b)/(n-j)) := by
  refine le_min (H.fixed_bound G) ?_
  have hp := G.pos
  have hn : (0:ℝ) < n-(j:ℝ) := sub_pos.mpr (by exact_mod_cast hj)
  have hc : 0 < (j:ℝ)+1 := by positivity
  by_cases hj0 : j = 0
  · subst j
    have hne : (n:ℝ) ≠ 0 := by positivity
    simpa [hne] using H.fixed_bound G
  have hjp : (0:ℝ) < j := by positivity
  have hpp : 0 < p := by linarith [G.left, mul_pos hjp hp]
  let a := min h (p/((j:ℝ)+1))
  have ha : 0 < a := lt_min hp (div_pos hpp hc)
  have hh : a ≤ h := min_le_left _ _
  have G₀ := G.shrink ha hh
  have G₁ : Fits n (j+1) p a := by
    refine ⟨hj, ha, ?_, ?_⟩
    · rw [Nat.cast_succ, mul_comm, sub_nonneg]
      exact (le_div_iff₀ hc).mp (min_le_right _ _)
    · rw [Nat.cast_succ]
      linarith [G₀.right]
  have hmin : (j:ℝ)*h ≤ ((j:ℝ)+1)*a := by
    rw [mul_comm _ a, ← div_le_iff₀ hc]
    exact le_min ((div_le_iff₀ hc).mpr (by linarith))
      (div_le_div_of_nonneg_right (by linarith [G.left]) hc.le)
  let u := |fixed n f j p h|
  let v := |fixed n f j p a|
  have hstep : ((j:ℝ)+1)*u ≤ 1+j*v := by
    apply le_of_mul_le_mul_left _ hp
    have h1 := mul_le_mul_of_nonneg_left (H.fixed_step_bound G ha hh) hc.le
    have h2 := mul_le_mul_of_nonneg_right hmin (sub_nonneg.mpr (H.fixed_bound G₀))
    unfold u v
    linarith only [h1,h2]
  have hadj : ((n:ℝ)-j)*v ≤ 1+((j:ℝ)+1)*b :=
    (H.adjacent_bound G₀ G₁).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (hb a G₁) hc.le) 1)
  change u ≤ _
  rw [le_div_iff₀ hn]
  apply le_of_mul_le_mul_left _ hc
  rw [mul_add, mul_div_cancel₀ _ hc.ne']
  linarith only [mul_le_mul_of_nonneg_left hstep hn.le, mul_le_mul_of_nonneg_left hadj hjp.le]

theorem Normalized.fixed_left (H : Normalized n f) (G : Fits n j p h)
    {k : ℕ} (hj : j+k ≤ n) : |fixed n f j p h| ≤ leftWeight n j k := by
  induction k generalizing j h with
  | zero => exact H.fixed_bound G
  | succ k ih =>
    rw [leftWeight]
    exact H.fixed_recurrence G (by omega) (fun _ G' => ih G' (by omega))

theorem Fits.reverse (G : Fits n j p h) : Fits n (n-j) (n-p) h := by
  refine ⟨by omega,G.pos,?_,?_⟩ <;> rw [Nat.cast_sub G.index] <;> linarith [G.left,G.right]

theorem fixed_reverse (G : Fits n j p h) (f : ℝ → ℝ) :
    fixed n (fun t => f (n-t)) (n-j) (n-p) h = (-1:ℝ)^n * fixed n f j p h := by
  unfold fixed
  rw [meanDifference_left, meanDifference_left, ← Finset.sum_range_reflect _ (n+1),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.add_sub_cancel, Nat.choose_symm hi']
  have hs : (-1:ℝ)^(n-i) = (-1:ℝ)^n * (-1:ℝ)^i := by
    conv_rhs => lhs; rw [← Nat.sub_add_cancel hi', pow_add]
    rw [mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one]
  rw [hs, Nat.cast_sub G.index, Nat.cast_sub hi']
  have he : lineMean (fun t => f (n-t)) (n-p) (n-p-(n-(j:ℝ))*h+(n-(i:ℝ))*h) =
      lineMean f p (p-j*h+i*h) := by
    unfold lineMean ray
    apply intervalIntegral.integral_congr
    intro t _
    dsimp
    congr 1
    ring
  rw [he]
  ring

def alpha (n j : ℕ) : ℝ :=
  let i := min j (n-j)
  leftWeight n i (n/2-i)

/-- The pointwise assertion of Lemma 4. -/
theorem Normalized.fixed_alpha (H : Normalized n f) (G : Fits n j p h) :
    |fixed n f j p h| ≤ alpha n j := by
  unfold alpha
  rcases le_total j (n-j) with hl | hr
  · rw [min_eq_left hl]
    exact H.fixed_left G (by have := G.index; omega)
  · rw [min_eq_right hr]
    have hb := H.reflect.fixed_left G.reverse (k := n/2-(n-j)) (by omega)
    rw [fixed_reverse G, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hb
    exact hb

end Whitney.Kryakin
