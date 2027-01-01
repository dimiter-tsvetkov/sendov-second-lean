import WhitneyLean
import Kryakin.Saving

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/-! Finite grids. X i is d times the point value and Y i is the primitive
at the i-th grid point. A window may start anywhere in the interval. -/

def gridMean (X Y : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i=j then X i else (Y j-Y i)/((j:ℝ)-i)

def gridDiff (n : ℕ) (X Y : ℕ → ℝ) (a l b r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), (-1:ℝ)^j * (n.choose j : ℝ) *
    gridMean X Y (a+j*l) (b+j*r)

def gridA (n k : ℕ) (Y : ℕ → ℝ) (l : ℕ) : ℝ :=
  -∑ j ∈ Finset.range n, (-1:ℝ)^(j+1) * (n.choose (j+1) : ℝ) /
    ((j:ℝ)+1) * Y (k+(j+1)*l)

structure Window (n k N : ℕ) (d : ℝ) (X Y : ℕ → ℝ) : Prop where
  pos : 0 < d
  peak : X k = d
  point : ∀ i : ℕ, i ≤ N → |X i| ≤ d
  box : ∀ i : ℕ, i ≤ N → |Y i| ≤ 4/25
  inc : ∀ i : ℕ, i+1 ≤ N → |Y (i+1)-Y i| ≤ d
  move : ∀ a l b r : ℕ, a+n*l ≤ N → b+n*r ≤ N → |gridDiff n X Y a l b r| ≤ d

structure Grid (n k N : ℕ) (d : ℝ) (X Y : ℕ → ℝ) : Prop extends Window n k N d X Y where
  zero : Y 0 = 0
  last : ∀ l : ℕ, k+n*l ≤ N → gridA n k Y l ≤ (k:ℝ)*d*(harmonicSum n-1)

variable {x a d : ℝ} {k N : ℕ}

theorem ZeroMeans.gridMean_eq (H : ZeroMeans n f) {i j : ℕ}
    (hi : a+i*d ∈ Icc (0:ℝ) n) (hj : a+j*d ∈ Icc (0:ℝ) n) :
    gridMean (fun t : ℕ => d*f (a+t*d)) (fun t : ℕ => prim f (a+t*d)) i j =
      d*lineMean f (a+i*d) (a+j*d) := by
  unfold gridMean
  split
  · next h => rw [h, lineMean_self]
  · next h =>
      have hne : (j:ℝ) ≠ i := by exact_mod_cast Ne.symm h
      rw [div_eq_iff (sub_ne_zero.mpr hne), ← H.lineMean_mul hi hj]
      ring

theorem Peak.window (H : Peak n f x) (hn : 4 ≤ n) (hd : 0 < d) (ha : 0 ≤ a)
    (hx : a+k*d = x) (he : a+N*d ≤ n) :
    Window n k N d (fun i : ℕ => d*f (a+i*d)) (fun i : ℕ => prim f (a+i*d)) := by
  have mem (i : ℕ) (hi : i ≤ N) : a+i*d ∈ Icc (0:ℝ) n :=
    ⟨by positivity, (add_le_add_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (i:ℝ) ≤ N) hd.le) _).trans he⟩
  refine ⟨hd, by rw [hx, H.value, mul_one], ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [abs_mul, abs_of_pos hd]
    exact mul_le_of_le_one_right hd.le (H.maxAbs _ (mem i hi))
  · exact fun i hi => H.toNormalized.prim_uniform hn (mem i hi)
  · intro i hi
    have hu := (mem (i+1) hi).2
    have hh := H.increment (a := a+i*d) (by positivity)
      (by push_cast; linarith) hu
    exact hh.trans (by push_cast; linarith)
  · intro p l q r hp hq
    have valid {u v : ℕ} (h : u+n*v ≤ N) (j : ℕ) (hj : j ≤ n) :
        a+u*d+j*((v:ℝ)*d) ∈ Icc (0:ℝ) n := by
      convert mem (u+j*v) ((Nat.add_le_add_left (Nat.mul_le_mul_right v hj) u).trans h) using 1
      push_cast
      ring
    have hb := H.toNormalized.meanDifference_bound (valid hp) (valid hq)
    have hh := mul_le_mul_of_nonneg_left hb hd.le
    rw [mul_one, ← abs_of_pos hd, ← abs_mul, abs_of_pos hd] at hh
    refine le_trans (le_of_eq (congrArg (fun z : ℝ => |z|) ?_)) hh
    unfold gridDiff meanDifference
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [H.toZeroMeans.gridMean_eq
      (mem (p+j*l) ((Nat.add_le_add_left (Nat.mul_le_mul_right l hj') p).trans hp))
      (mem (q+j*r) ((Nat.add_le_add_left (Nat.mul_le_mul_right r hj') q).trans hq))]
    push_cast
    ring_nf

theorem Peak.grid (H : Peak n f x) (hn : 4 ≤ n) (hd : 0 < d) (hx : x ≤ 1)
    (hk : (k:ℝ)*d = x) (he : (N:ℝ)*d ≤ n) :
    Grid n k N d (fun i : ℕ => d*f (0+i*d)) (fun i : ℕ => prim f (0+i*d)) := by
  refine ⟨H.window hn hd le_rfl (by simpa using hk) (by simpa using he),
    by simp [prim], ?_⟩
  intro l hl
  have hh : ((k+n*l : ℕ):ℝ)*d ≤ n :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hl : ((k+n*l:ℕ):ℝ) ≤ N) hd.le).trans he
  push_cast at hh
  have hb := H.stepPrimitive_le (by omega) hx (s := (l:ℝ)*d) (by positivity)
    (by rw [← hk]; linarith)
  rw [hk]
  refine le_trans (le_of_eq ?_) hb
  unfold gridA stepPrimitive
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hk]
  push_cast
  ring_nf

/-! Bounds away from the first and last cells. At each step we remove
the first node, shifting v to v-1 and multiplying the bound by v/n. -/

theorem nodal_inner (hn : 4 ≤ n) {v : ℝ} (hv : 1 ≤ v) (hv' : v ≤ (n:ℝ)-1) :
    (n:ℝ)*|nodal n v| ≤ 8/25 := by
  induction hn generalizing v with
  | refl =>
    norm_num at hv' ⊢
    have aux (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) :
        4*|r*(1-r^2)*(4-r^2)/24| ≤ 8/25 := by
      have h1 : 0 ≤ 1-r^2 := by nlinarith
      have h2 : 0 ≤ 4-r^2 := by linarith
      rw [abs_of_nonneg (by positivity)]
      have h3 : r*(1-r^2) ≤ 12/25 := by
        nlinarith [mul_nonneg (sq_nonneg (5*r-3)) (show 0 ≤ 5*r+6 by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hr h1) (sq_nonneg r)]
    rw [nodal_four]
    rcases le_total v 2 with h | h
    · rw [← abs_neg]
      convert aux (2-v) (by linarith) (by linarith) using 3
      ring
    · convert aux (v-2) (by linarith) (by linarith) using 3
      ring
  | @step n hn ih =>
    push_cast at hv' ⊢
    have ht := nodal_shift n (v-1)
    rw [sub_add_cancel] at ht
    have hu : v ≤ n := by linarith
    have hp : 0 ≤ v := by linarith
    rw [ht, abs_mul, neg_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ v/((n:ℝ)+1)),
      ← mul_assoc, mul_div_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0)]
    rcases le_total v 2 with h | h
    · have hh := nodal_uniform hn (v := v-1) (by linarith) (by linarith)
      nlinarith [abs_nonneg (nodal n (v-1))]
    · exact (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans (ih (by linarith) (by linarith))

def Inner (n p q : ℕ) (Y : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, p ≤ i → i ≤ q → |Y i| ≤ 8/(25*(n:ℝ))

theorem Normalized.inner (H : Normalized n f) (hn : 4 ≤ n)
    {p q : ℕ} {a d : ℝ} (hd : 0 ≤ d)
    (hp : 1 ≤ a+p*d) (hq : a+q*d ≤ (n:ℝ)-1) :
    Inner n p q (fun i => prim f (a+i*d)) := by
  intro i hi hi'
  have hu : 1 ≤ a+i*d := hp.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (p:ℝ) ≤ i) hd) _)
  have hv : a+i*d ≤ (n:ℝ)-1 := le_trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hi' : (i:ℝ) ≤ q) hd) _) hq
  have hh := nodal_inner hn hu hv
  refine (H.primitive_bound (by omega) ⟨by linarith, by linarith⟩).trans ?_
  have h : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [le_div_iff₀ (by positivity)]
  linarith only [hh]

end Whitney.Kryakin
