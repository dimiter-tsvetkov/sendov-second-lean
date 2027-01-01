import SendovSecond.Finite3

/-! # The finite computation, part 4: the checker for `m ≤ N/2` and its soundness.
-/

open Finset Set Polynomial
open scoped ENNReal
namespace Whitney.Second
open Kryakin

variable {n : ℕ} {g : ℝ → ℝ}

/-- The sum over `j` with the harmonic numbers `Hhi j`, `Hlo (n-j)` carried along. -/
def loopN (n m D : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | f+1, j, hu, gl, acc =>
    loopN n m D f (j+1) (hu + cd SC (j+1)) (gl - SC/(n-j))
      (acc + termN n m j (pbN n j ((n-j)*m) D hu gl))

theorem loopN_eq (n m D : ℕ) : ∀ f j acc : ℕ, j + f ≤ n →
    loopN n m D f j (Hhi j) (Hlo (n-j))
      (acc + sumN (fun j => termN n m j (pbN n j ((n-j)*m) D (Hhi j) (Hlo (n-j)))) j) =
    acc + sumN (fun j => termN n m j (pbN n j ((n-j)*m) D (Hhi j) (Hlo (n-j)))) (j+f) := by
  intro f
  induction f with
  | zero => intro j acc _; rfl
  | succ f ih =>
    intro j acc hj
    have e1 : Hlo (n-j) - SC/(n-j) = Hlo (n-(j+1)) := by
      obtain ⟨k, hk⟩ : ∃ k, n - j = k + 1 := ⟨n - j - 1, by omega⟩
      have hk' : n - (j+1) = k := by omega
      rw [hk, hk', Hlo]
      omega
    have e2 : Hhi j + cd SC (j+1) = Hhi (j+1) := rfl
    rw [loopN, e1, e2]
    have h := ih (j+1) acc (by omega)
    rw [sumN, ← Nat.add_assoc] at h
    rw [h]
    congr 2
    omega

/-- The number `B_m` for `m ≤ N/2`. -/
def BL (n m : ℕ) : ℕ :=
  Bfin n m (ABn n m (min (n-m-1) 12)) (loopN n m ((n-1)*(n-m)) n 0 0 (Hlo n) 0)

theorem BL_valid {m : ℕ} (hm : 1 ≤ m) (hm2 : 2*m + 1 ≤ n) : Valid n m (BL n m) := by
  have hm' : m + 2 ≤ n := by omega
  refine Bfin_valid hm hm' (fun g H => ABn_valid hm hm2 hm' ?_ H) (fun g H => ?_)
  · have := Nat.min_le_left (n-m-1) 12
    omega
  · have h := loopN_eq n m ((n-1)*(n-m)) n 0 0 (by omega)
    simp only [sumN, Nat.zero_add, Nat.sub_zero] at h
    have e : Hhi 0 = 0 := rfl
    rw [e] at h
    rw [h]
    exact sum_valid _ (fun j hj => pbN_valid hm hm2 hj) H

theorem tnode_reflect {m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n - 1) :
    tnode n (n-1-m) = (n:ℝ) - tnode n m := by
  have h1 : (n:ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold tnode
  rw [Nat.cast_sub hm, Nat.cast_sub (by omega)]
  push_cast
  field_simp

/-- A bound for `m` is a bound for `N-m` (pass to `g(n-t)`). -/
theorem Valid.reflect {m X : ℕ} (hn : 2 ≤ n) (hm : m ≤ n - 1) (h : Valid n m X) :
    Valid n (n-1-m) X := by
  intro g H
  have h1 := h _ H.reflect
  rw [← tnode_reflect hn hm] at h1
  rw [Nat.choose_symm hm]
  exact h1

/-- Condition (c1) in integers: `P - Q` is a lower bound of `2^40 Σ_{m ≤ i} (1-β_m)/m`. -/
def c1N (β : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | f+1, i, P, Q =>
    if β (i+1) ≤ SC then
      decide (Q ≤ P + (SC - β (i+1))/(i+1)) && c1N β f (i+1) (P + (SC - β (i+1))/(i+1)) Q
    else
      decide (Q + cd (β (i+1) - SC) (i+1) ≤ P) && c1N β f (i+1) P (Q + cd (β (i+1) - SC) (i+1))

theorem c1N_sound (β : ℕ → ℕ) : ∀ f i P Q : ℕ, c1N β f i P Q = true →
    (P:ℝ) - Q ≤ ∑ l ∈ Finset.range i, ((SC:ℝ) - β (l+1)) / ((l:ℝ)+1) →
    ∀ M : ℕ, i < M → M ≤ i + f →
      0 ≤ ∑ l ∈ Finset.range M, ((SC:ℝ) - β (l+1)) / ((l:ℝ)+1) := by
  intro f
  induction f with
  | zero => intro i P Q _ _ M h1 h2; omega
  | succ f ih =>
    intro i P Q hc hs M h1 h2
    have hpos : (0:ℝ) < (i:ℝ) + 1 := by positivity
    rw [c1N] at hc
    split_ifs at hc with hle
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hq : (Q:ℝ) ≤ (P:ℝ) + ((SC - β (i+1))/(i+1) : ℕ) := by exact_mod_cast hc.1
      have hd : (((SC - β (i+1))/(i+1) : ℕ):ℝ) ≤ ((SC:ℝ) - β (i+1)) / ((i:ℝ)+1) := by
        refine (Nat.cast_div_le).trans (le_of_eq ?_)
        rw [Nat.cast_sub hle]
        push_cast
        ring
      have hs' : ((P + (SC - β (i+1))/(i+1) : ℕ):ℝ) - Q ≤
          ∑ l ∈ Finset.range (i+1), ((SC:ℝ) - β (l+1)) / ((l:ℝ)+1) := by
        rw [Finset.sum_range_succ]
        push_cast
        linarith
      rcases Nat.lt_or_ge (i+1) M with h | h
      · exact ih (i+1) _ _ hc.2 hs' M h (by omega)
      · have : M = i + 1 := by omega
        subst this
        push_cast at hs'
        linarith
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hlt : SC ≤ β (i+1) := by omega
      have hq : (Q:ℝ) + (cd (β (i+1) - SC) (i+1) : ℕ) ≤ P := by exact_mod_cast hc.1
      have hd : ((β (i+1):ℝ) - SC) / ((i:ℝ)+1) ≤ (cd (β (i+1) - SC) (i+1) : ℕ) := by
        refine cd_real (Nat.succ_pos i) ?_
        rw [Nat.cast_sub hlt]
        push_cast
        rw [div_mul_cancel₀ _ hpos.ne']
      have hneg : ((SC:ℝ) - β (i+1)) / ((i:ℝ)+1) = -(((β (i+1):ℝ) - SC) / ((i:ℝ)+1)) := by ring
      have hs' : (P:ℝ) - ((Q + cd (β (i+1) - SC) (i+1) : ℕ):ℝ) ≤
          ∑ l ∈ Finset.range (i+1), ((SC:ℝ) - β (l+1)) / ((l:ℝ)+1) := by
        rw [Finset.sum_range_succ, hneg]
        push_cast
        linarith
      rcases Nat.lt_or_ge (i+1) M with h | h
      · exact ih (i+1) _ _ hc.2 hs' M h (by omega)
      · have : M = i + 1 := by omega
        subst this
        push_cast at hs'
        linarith

/-- Condition (c2) in integers. -/
def c2N (β : ℕ → ℕ) (c B : ℕ) : ℕ → Bool
  | 0 => true
  | m+1 => decide (β (m+1) * c ≤ B) && c2N β c B m

theorem c2N_sound (β : ℕ → ℕ) (c B : ℕ) : ∀ k : ℕ, c2N β c B k = true →
    ∀ m : ℕ, 1 ≤ m → m ≤ k → β m * c ≤ B := by
  intro k
  induction k with
  | zero => intro _ m h1 h2; omega
  | succ k ih =>
    intro hc m h1 h2
    rw [c2N, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases Nat.lt_or_ge m (k+1) with h | h
    · exact ih hc.2 m h1 (by omega)
    · have : m = k + 1 := by omega
      subst this
      exact hc.1

/-- The two checks for numbers `β'_m` in units of `2^-40`. -/
def checks (n : ℕ) (β : ℕ → ℕ) : Bool :=
  c1N β (n-1) 0 0 0 && c2N β (200*SC + 77 * Hhi ((n-1)/2)) (100*(n-1)*SC*SC) (n-1)

/-- Valid bounds that pass the two checks form a certificate. -/
theorem cert_of_valid (hn : 4 ≤ n) (β : ℕ → ℕ) (hlast : β (n-1) = SC)
    (hv : ∀ m : ℕ, 1 ≤ m → m + 2 ≤ n → Valid n m (β m)) (hc : checks n β = true) :
    BetaCert n (fun m => (β m : ℝ) / SC) := by
  unfold checks at hc
  rw [Bool.and_eq_true] at hc
  have hS := SC_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (β (n-1) : ℝ) / SC = 1
    rw [hlast, div_self hS.ne']
  · intro g H m hm hm'
    show _ ≤ (β m : ℝ) / SC
    rw [le_div_iff₀ hS, mul_comm]
    exact hv m hm hm' g H
  · intro M hM
    have e : ∑ i ∈ Finset.range M, (1 - (β (i+1) : ℝ) / SC) / ((i:ℝ)+1) =
        (∑ l ∈ Finset.range M, ((SC:ℝ) - β (l+1)) / ((l:ℝ)+1)) / SC := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    show 0 ≤ ∑ i ∈ Finset.range M, (1 - (β (i+1) : ℝ) / SC) / ((i:ℝ)+1)
    rw [e]
    refine div_nonneg ?_ hS.le
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · subst h0; simp
    · exact c1N_sound β (n-1) 0 0 0 hc.1 (by simp) M h0 (by omega)
  · intro _ m hm hmN
    have h := c2N_sound β _ _ (n-1) hc.2 m hm hmN
    have h' : (β m : ℝ) * (200*SC + 77 * (Hhi ((n-1)/2) : ℝ)) ≤ 100*((n:ℝ)-1)*SC*SC := by
      have := (Nat.cast_le (α := ℝ)).mpr h
      push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at this
      exact this
    have hH := le_Hhi ((n-1)/2)
    have hn1 : (0:ℝ) < (n:ℝ) - 1 := by
      have : (4:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hb : (0:ℝ) ≤ β m := Nat.cast_nonneg _
    show (β m : ℝ) / SC / ((n:ℝ)-1) * (2 + 0.77 * harmonicSum ((n-1)/2)) ≤ 1
    have h2 : (β m : ℝ) * (200*SC + 77 * (SC * harmonicSum ((n-1)/2))) ≤ 100*((n:ℝ)-1)*SC*SC :=
      (mul_le_mul_of_nonneg_left (by linarith) hb).trans h'
    have e : (β m : ℝ) / SC / ((n:ℝ)-1) * (2 + 0.77 * harmonicSum ((n-1)/2)) =
        (β m : ℝ) * (200*SC + 77 * (SC * harmonicSum ((n-1)/2))) / (100*((n:ℝ)-1)*SC*SC) := by
      field_simp
      ring
    rw [e, div_le_one (by positivity)]
    exact h2

/-- The numbers `B_1,…,B_k`, `k = ⌊N/2⌋`. -/
def bsL (n : ℕ) : List ℕ := (List.range ((n-1)/2)).map fun i => BL n (i+1)

/-- `β_m = β_{N-m} = B_m` for `m ≤ N/2`, `β_N = 1`. -/
def betaL (n m : ℕ) : ℕ := if m = n-1 then SC else (bsL n).getD (min m (n-1-m) - 1) 0

theorem betaL_valid (hn : 4 ≤ n) {m : ℕ} (hm : 1 ≤ m) (hm' : m + 2 ≤ n) :
    Valid n m (betaL n m) := by
  have hne : m ≠ n - 1 := by omega
  have key : ∀ m' : ℕ, 1 ≤ m' → 2*m' + 1 ≤ n → (bsL n).getD (m' - 1) 0 = BL n m' := by
    intro m' h1 h2
    have hlt : m' - 1 < (n-1)/2 := by omega
    unfold bsL
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
    simp only [Option.map_some, Option.getD_some]
    congr 1
    omega
  unfold betaL
  simp only [hne, ↓reduceIte]
  rcases le_total m (n-1-m) with h | h
  · rw [Nat.min_eq_left h, key m hm (by omega)]
    exact BL_valid hm (by omega)
  · rw [Nat.min_eq_right h, key (n-1-m) (by omega) (by omega)]
    have hv := Valid.reflect (m := n-1-m) (show 2 ≤ n by omega) (by omega)
      (BL_valid (m := n-1-m) (by omega) (by omega))
    have e : n - 1 - (n - 1 - m) = m := by omega
    rwa [e] at hv

/-- Soundness of the checker for the large orders. -/
theorem cert_large (hn : 4 ≤ n) (hc : checks n (betaL n) = true) :
    BetaCert n (fun m => (betaL n m : ℝ) / SC) :=
  cert_of_valid hn (betaL n) (by simp [betaL]) (fun _ hm hm' => betaL_valid hn hm hm') hc

end Whitney.Second
