import WhitneyLean
import Kryakin.Saving
import Kryakin.Adjacent

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/-! The sum of the weights in Lemma 4. -/

def middle (n : ℕ) := (n+1)/2
def recip (i : ℕ) : ℝ := 1/(i:ℝ)
def weight (n j : ℕ) : ℝ := alpha n j * |recip j - recip (middle n)|
def correction (n j : ℕ) : ℝ := alpha n j / ((n:ℝ)-j+1)
def partialSum (g : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, g (i+1)

theorem partial_harmonic (n : ℕ) : partialSum recip n = harmonicSum n := by
  simp [partialSum, recip, harmonicSum]

theorem partial_succ (g : ℕ → ℝ) (k : ℕ) :
    partialSum g (k+1) = partialSum g k + g (k+1) :=
  Finset.sum_range_succ _ _

theorem partial_reverse {m k : ℕ} (g : ℕ → ℝ) (he : m+k+1=n) :
    partialSum g n = partialSum g m + partialSum (fun j => g (n-j)) k + g n := by
  subst n
  rw [partial_succ, partialSum, Finset.sum_range_add, partialSum, partialSum]
  congr 2
  rw [← Finset.sum_range_reflect (fun i => g (m+i+1)) k]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  exact congrArg g (by omega)

theorem partial_diff (g : ℕ → ℝ) (k : ℕ) :
    partialSum (fun j => g (j+1)-g j) k = g (k+1)-g 1 := by
  simpa [partialSum] using Finset.sum_range_sub (fun j => g (j+1)) k

theorem partial_shift (g : ℕ → ℝ) (k : ℕ) :
    partialSum (fun j => g (j+1)) k = partialSum g (k+1) - g 1 := by
  unfold partialSum
  rw [Finset.sum_range_succ' (f := fun i => g (i+1))]
  simp

theorem recip_anti {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) : recip j ≤ recip i :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hij)

theorem leftWeight_bounds (n j k : ℕ) (h : j+k ≤ n) :
    0 ≤ leftWeight n j k ∧ leftWeight n j k ≤ 1 := by
  induction k generalizing j with
  | zero => simp [leftWeight]
  | succ k ih =>
    rw [leftWeight]
    have hj : (0:ℝ) < n-(j:ℝ) := sub_pos.mpr (by exact_mod_cast (show j < n by omega))
    have h0 := (ih (j+1) (by omega)).1
    exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

theorem alpha_bounds (n j : ℕ) : 0 ≤ alpha n j ∧ alpha n j ≤ 1 :=
  leftWeight_bounds n (min j (n-j)) (n/2-min j (n-j)) (by omega)

theorem alpha_symm {j : ℕ} (hj : j ≤ n) : alpha n (n-j) = alpha n j := by
  simp only [alpha, Nat.sub_sub_self hj, min_comm]

theorem middle_corr (hn : 0 < n) :
    correction n (middle n) ≤ recip (middle n) := by
  have hp : (0:ℝ) < middle n := by exact_mod_cast (show 0 < middle n by unfold middle; omega)
  have hc : (middle n : ℝ) ≤ n-(middle n:ℝ)+1 := by
    have hh : (middle n : ℝ) + middle n ≤ n+(1:ℝ) := by
      exact_mod_cast (show middle n+middle n ≤ n+1 by unfold middle; omega)
    linarith
  exact (div_le_div_of_nonneg_right (alpha_bounds n (middle n)).2 (hp.le.trans hc)).trans
    (one_div_le_one_div_of_le hp hc)

theorem alpha_step {j : ℕ} (hj : 0 < j) (h : j < middle n) :
    ((n:ℝ)-j)*alpha n j ≤ (n:ℝ)/((j:ℝ)+1) + j*alpha n (j+1) := by
  unfold middle at h
  have hjn : (0:ℝ) < n-(j:ℝ) := sub_pos.mpr (by exact_mod_cast (show j < n by omega))
  by_cases hh : j < n/2
  · rw [mul_comm, ← le_div_iff₀ hjn]
    unfold alpha
    simp only [min_eq_left (show j ≤ n-j by omega), min_eq_left (show j+1 ≤ n-(j+1) by omega),
      show n/2-j = (n/2-(j+1))+1 by omega, leftWeight]
    exact min_le_right _ _
  · have h1 : alpha n j = 1 := by
      unfold alpha
      simp only [min_eq_left (show j ≤ n-j by omega), show n/2-j = 0 by omega, leftWeight]
    have h2 : alpha n (j+1) = 1 := by
      rw [show j+1 = n-j by omega, alpha_symm (by omega), h1]
    have he : (n:ℝ) = j+j+(1:ℝ) := by exact_mod_cast (show n=j+j+1 by omega)
    rw [h1,h2]
    have hu : (1:ℝ) ≤ (n:ℝ)/((j:ℝ)+1) := (le_div_iff₀ (by positivity)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) j])
    linarith

theorem weight_pair {j : ℕ} (hj : 0 < j) (h : j < middle n) :
    weight n j + weight n (n-j) ≤
      -(recip (j+1) - recip j) + (recip (j+1) + recip (n-j))/((n:ℝ)+1) +
        (correction n (j+1) - correction n j) := by
  have hh := h
  unfold middle at hh
  have he : j ≤ n := by omega
  have hjr : (0:ℝ) < j := by positivity
  have hp : (0:ℝ) < n-(j:ℝ) := sub_pos.mpr (by exact_mod_cast (show j < n by omega))
  have hs : weight n j + weight n (n-j) = alpha n j * (recip j - recip (n-j)) := by
    unfold weight
    have hu := recip_anti hj h.le
    have hl := recip_anti (i := middle n) (j := n-j) (by omega) (by unfold middle; omega)
    rw [alpha_symm he, abs_of_nonneg (sub_nonneg.mpr hu), abs_of_nonpos (sub_nonpos.mpr hl)]
    ring
  have hc : correction n j ≤ alpha n j / ((n:ℝ)-j) :=
    div_le_div_of_nonneg_left (alpha_bounds n j).1 hp (by linarith)
  rw [hs]
  refine le_trans ?_ (add_le_add_right (sub_le_sub_left hc (correction n (j+1))) _)
  have ht := alpha_step hj h
  have hb : 0 ≤ ((n:ℝ)/((j:ℝ)+1)+j*alpha n (j+1)-((n:ℝ)-j)*alpha n j) /
      ((j:ℝ)*((n:ℝ)-j)) := div_nonneg (sub_nonneg.mpr ht) (by positivity)
  unfold recip correction
  rw [Nat.cast_sub he, Nat.cast_succ, show (n:ℝ)-(j+1)+1 = n-j by ring]
  apply sub_nonneg.mp
  refine le_trans hb (le_of_eq ?_)
  field_simp
  ring

theorem harmonic_two (hn : 4 ≤ n) : 2 ≤ harmonicSum n := by
  induction hn with
  | refl => norm_num [harmonicSum, Finset.sum_range_succ]
  | @step n hn ih =>
    unfold harmonicSum at *
    rw [Finset.sum_range_succ]
    exact ih.trans (le_add_of_nonneg_right (by positivity))

theorem middle_recip (hn : 0 < n) : recip (middle n) ≤ 2*recip n := by
  have hm : 0 < middle n := by unfold middle; omega
  have he : (n:ℝ) ≤ 2*middle n := by
    exact_mod_cast (show n ≤ 2*middle n by unfold middle; omega)
  unfold recip
  field_simp
  linarith

theorem weight_final (hn : 0 < n) : weight n n ≤ recip n := by
  have hl := recip_anti (i := middle n) (j := n) (by unfold middle; omega)
    (by unfold middle; omega)
  unfold weight
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  refine (mul_le_of_le_one_left (by linarith) (alpha_bounds n n).2).trans ?_
  linarith [middle_recip hn]

theorem harmonic_pair (hn : 4 ≤ n) :
    partialSum (fun j => (recip (j+1)+recip (n-j))/((n:ℝ)+1)) (middle n-1)
      ≤ (harmonicSum n-1)/(n:ℝ) := by
  have hp : 0 < n := by omega
  have hm : 0 < middle n := by unfold middle; omega
  have he := partial_reverse (m := n-middle n) (k := middle n-1) (n := n) recip
    (by unfold middle; omega)
  have hdiff : partialSum recip (middle n) ≤ partialSum recip (n-middle n) + 2*recip n := by
    have hv : middle n = n-middle n ∨ middle n = n-middle n+1 := by unfold middle; omega
    rcases hv with h|h
    · exact le_add_of_le_of_nonneg (le_of_eq (congrArg _ h)) (by unfold recip; positivity)
    · have hq := partial_succ recip (n-middle n)
      rw [← h] at hq
      linarith [middle_recip hp]
  have hs : partialSum (fun j => (recip (j+1)+recip (n-j))/((n:ℝ)+1)) (middle n-1) =
      (partialSum (fun j => recip (j+1)) (middle n-1) +
       partialSum (fun j => recip (n-j)) (middle n-1))/((n:ℝ)+1) := by
    unfold partialSum
    rw [← Finset.sum_div, Finset.sum_add_distrib]
  rw [hs, partial_shift, Nat.sub_add_cancel hm]
  rw [partial_harmonic n] at he
  have hu : partialSum recip (middle n)-recip 1 +
      partialSum (fun j => recip (n-j)) (middle n-1) ≤ harmonicSum n-1 + recip n := by
    have h1 : recip 1 = 1 := by norm_num [recip]
    linarith
  refine (div_le_div_of_nonneg_right hu (by positivity : 0 ≤ (n:ℝ)+1)).trans ?_
  unfold recip
  field_simp
  linarith [harmonic_two hn]

theorem weight_split (hn : 0 < n) :
    partialSum (weight n) n =
      partialSum (fun j => weight n j + weight n (n-j)) (middle n-1) + weight n n := by
  have he := partial_reverse (m := n-middle n) (k := middle n-1) (n := n) (weight n)
    (by unfold middle; omega)
  have hc : partialSum (weight n) (n-middle n) = partialSum (weight n) (middle n-1) := by
    rcases (show n-middle n = middle n-1 ∨ n-middle n = middle n by unfold middle; omega)
        with h|h
    · rw [h]
    · have hq := partial_succ (weight n) (middle n-1)
      have hm : 0 < middle n := by unfold middle; omega
      rw [Nat.sub_add_cancel hm, show weight n (middle n) = 0 by simp [weight], add_zero] at hq
      exact (congrArg (partialSum (weight n)) h).trans hq
  rw [hc] at he
  unfold partialSum at he ⊢
  rw [Finset.sum_add_distrib]
  exact he

theorem paired_total (hn : 4 ≤ n) :
    partialSum (fun j => weight n j + weight n (n-j)) (middle n-1)
      ≤ 1 + (harmonicSum n-1)/(n:ℝ) := by
  have hp : 0 < n := by omega
  have hm : 0 < middle n := by unfold middle; omega
  have hc : 0 ≤ correction n 1 :=
    div_nonneg (alpha_bounds n 1).1 (by simp)
  have he :
      partialSum (fun j => weight n j + weight n (n-j)) (middle n-1) ≤
      -partialSum (fun j => recip (j+1) - recip j) (middle n-1) +
      partialSum (fun j => (recip (j+1) + recip (n-j))/((n:ℝ)+1)) (middle n-1) +
      partialSum (fun j => correction n (j+1) - correction n j) (middle n-1) := by
    unfold partialSum
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    exact weight_pair (Nat.succ_pos i) (by omega)
  rw [partial_diff, partial_diff, Nat.sub_add_cancel hm,
    show recip 1 = 1 by norm_num [recip] ] at he
  linarith only [he, hc, middle_corr hp, harmonic_pair hn]

/-- The sum estimate holds already from order four. -/
theorem weight_sum (hn : 4 ≤ n) :
    ∑ i ∈ Finset.range n, weight n (i+1) ≤ 1 + harmonicSum n / (n:ℝ) := by
  have hp : 0 < n := by omega
  change partialSum (weight n) n ≤ _
  rw [weight_split hp]
  refine (add_le_add (paired_total hn) (weight_final hp)).trans_eq ?_
  unfold recip
  ring

/-- Both estimates of Lemma 4, with the grid written about its fixed node. -/
theorem lemma_four (hn : 4 ≤ n) (H : Normalized n f) :
    (∀ j p h, Fits n j p h → |fixed n f j p h| ≤ alpha n j) ∧
    ∑ i ∈ Finset.range n, weight n (i+1) ≤ 1 + harmonicSum n / (n:ℝ) :=
  ⟨fun _ _ _ G => H.fixed_alpha G, weight_sum hn⟩

end Whitney.Kryakin
