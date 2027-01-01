import SendovSecond.KernelIntegral
import SendovSecond.FixedNode

/-! # Exact evaluation of the kernels.

A polynomial is a list of rational coefficients, lowest first.  For a list `l` of positive integers
the polynomial `V = ∏_{i ∈ l} (1 - u/i)`, its primitive and `K(t) = t V(t) - ∫_t^1 V` are computed
in rational arithmetic, and `IupQ` is the upper bound of `∫_x^1 |2V + uV'|` of Lemma E(a),(b) in the
form with a bracket `σ(a) ≤ 2 ≤ σ(b) ≤ 4`.  Then `BnUpQ n x` is an upper bound of `B_n(x)`.
Note: Lemma E, Proposition 2 and the exact evaluation. -/

open Finset MeasureTheory Set
open scoped Interval
namespace Sendov

/-! ## Polynomials as lists -/

/-- The value at `t` of the polynomial with the coefficients `p`, lowest first. -/
def evalQ : List ℚ → ℚ → ℚ
  | [], _ => 0
  | c :: p, t => c + t * evalQ p t

/-- The same for a real argument. -/
noncomputable def evalR : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: p, t => (c : ℝ) + t * evalR p t

theorem evalR_cast (p : List ℚ) (t : ℚ) : evalR p (t : ℝ) = ((evalQ p t : ℚ) : ℝ) := by
  induction p with
  | nil => simp [evalR, evalQ]
  | cons c p ih => simp [evalR, evalQ, ih]

theorem evalR_continuous (p : List ℚ) : Continuous (evalR p) := by
  induction p with
  | nil => exact continuous_const
  | cons c p ih => exact continuous_const.add (continuous_id.mul ih)

/-- Subtraction of `d` from the lowest coefficient. -/
def subHead (d : ℚ) : List ℚ → List ℚ
  | [] => [-d]
  | e :: q => (e - d) :: q

theorem evalR_subHead (d : ℚ) (q : List ℚ) (t : ℝ) :
    evalR (subHead d q) t = evalR q t - (d : ℝ) := by
  cases q with
  | nil => simp [subHead, evalR]
  | cons e q =>
    simp only [subHead, evalR]
    push_cast
    ring

/-- The coefficients of `p(u) (1 - u/i)`. -/
def mulLin (i : ℚ) : List ℚ → List ℚ
  | [] => []
  | c :: p => c :: subHead (c / i) (mulLin i p)

theorem evalR_mulLin (i : ℚ) (p : List ℚ) (t : ℝ) :
    evalR (mulLin i p) t = evalR p t * (1 - t / (i : ℝ)) := by
  induction p with
  | nil => simp [mulLin, evalR]
  | cons c p ih =>
    simp only [mulLin, evalR, evalR_subHead, ih]
    push_cast
    ring

/-- The coefficients of `∏_{i ∈ l} (1 - u/i)`. -/
def polyOfList (l : List ℕ) : List ℚ := l.foldr (fun i p => mulLin (i : ℚ) p) [1]

theorem evalR_polyOfList (l : List ℕ) (t : ℝ) :
    evalR (polyOfList l) t = (l.map fun i : ℕ => 1 - t / (i : ℝ)).prod := by
  induction l with
  | nil => simp [polyOfList, evalR]
  | cons i l ih =>
    have e : polyOfList (i :: l) = mulLin (i : ℚ) (polyOfList l) := rfl
    rw [e, evalR_mulLin, ih, List.map_cons, List.prod_cons]
    push_cast
    ring

theorem kV_toFinset {l : List ℕ} (hl : l.Nodup) (t : ℝ) :
    kV l.toFinset t = evalR (polyOfList l) t := by
  rw [evalR_polyOfList]
  exact List.prod_toFinset _ hl

def primAux : ℕ → List ℚ → List ℚ
  | _, [] => []
  | k, c :: p => c / ((k : ℚ) + 1) :: primAux (k + 1) p

/-- The coefficients of the primitive that is zero at zero. -/
def primL (p : List ℚ) : List ℚ := 0 :: primAux 0 p

theorem primAux_hasDerivAt (p : List ℚ) : ∀ (k : ℕ) (t : ℝ),
    HasDerivAt (fun t : ℝ => t ^ (k + 1) * evalR (primAux k p) t) (t ^ k * evalR p t) t := by
  induction p with
  | nil =>
    intro k t
    simp only [primAux, evalR, mul_zero]
    exact hasDerivAt_const t 0
  | cons c p ih =>
    intro k t
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => (c : ℝ) / ((k : ℝ) + 1) * t ^ (k + 1))
        ((c : ℝ) / ((k : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) * t ^ k)) t := by
      have := (hasDerivAt_pow (k + 1) t).const_mul ((c : ℝ) / ((k : ℝ) + 1))
      simpa using this
    have h3 := h1.add (ih (k + 1) t)
    have e1 : (fun t : ℝ => t ^ (k + 1) * evalR (primAux k (c :: p)) t) =
        fun t : ℝ => (c : ℝ) / ((k : ℝ) + 1) * t ^ (k + 1) +
          t ^ (k + 1 + 1) * evalR (primAux (k + 1) p) t := by
      funext s
      simp only [primAux, evalR]
      push_cast
      ring
    rw [e1]
    refine h3.congr_deriv ?_
    simp only [evalR]
    push_cast
    field_simp
    ring

theorem primL_hasDerivAt (p : List ℚ) (t : ℝ) : HasDerivAt (evalR (primL p)) (evalR p t) t := by
  have h := primAux_hasDerivAt p 0 t
  have e : evalR (primL p) = fun t : ℝ => t ^ (0 + 1) * evalR (primAux 0 p) t := by
    funext s
    simp [primL, evalR]
  rw [e]
  simpa using h

theorem integral_evalR (p : List ℚ) (a b : ℝ) :
    ∫ u in a..b, evalR p u = evalR (primL p) b - evalR (primL p) a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => primL_hasDerivAt p x)
    ((evalR_continuous p).intervalIntegrable _ _)

/-! ## The kernel for a list of indices -/

/-- `K(t) = t V(t) - ∫_t^1 V` for `V = ∏_{i ∈ l} (1 - u/i)`. -/
def KQ (l : List ℕ) (t : ℚ) : ℚ :=
  t * evalQ (polyOfList l) t - (evalQ (primL (polyOfList l)) 1 - evalQ (primL (polyOfList l)) t)

theorem kK_cast {l : List ℕ} (hl : l.Nodup) (t : ℚ) :
    kK l.toFinset (t : ℝ) = ((KQ l t : ℚ) : ℝ) := by
  have hV : kV l.toFinset = evalR (polyOfList l) := funext fun u => kV_toFinset hl u
  unfold kK KQ
  rw [hV, integral_evalR]
  push_cast
  rw [← evalR_cast, ← evalR_cast, ← evalR_cast, Rat.cast_one]

/-- `σ(t) = Σ_{i ∈ l} t/(i-t)`. -/
def sigQ (l : List ℕ) (t : ℚ) : ℚ := (l.map fun i : ℕ => t / ((i : ℚ) - t)).sum

theorem sigQ_cast (l : List ℕ) (t : ℚ) :
    ((sigQ l t : ℚ) : ℝ) = (l.map fun i : ℕ => (t : ℝ) / ((i : ℝ) - (t : ℝ))).sum := by
  induction l with
  | nil => simp [sigQ]
  | cons i l ih =>
    have e : sigQ (i :: l) t = t / ((i : ℚ) - t) + sigQ l t := rfl
    rw [e, List.map_cons, List.sum_cons, ← ih]
    push_cast
    rfl

theorem kSig_cast {l : List ℕ} (hl : l.Nodup) (t : ℚ) :
    kSig l.toFinset (t : ℝ) = ((sigQ l t : ℚ) : ℝ) := by
  rw [sigQ_cast]
  exact List.sum_toFinset _ hl

/-- An upper bound of `∫_x^1 |2V + uV'|`: without a change of sign (`none`), or with a bracket
`a ≤ b` for the change of sign (`some (a, b)`). -/
def IupQ (l : List ℕ) (x : ℚ) : Option (ℚ × ℚ) → ℚ
  | none => KQ l 1 - KQ l x
  | some (a, b) => (KQ l a - KQ l x) + (KQ l b - KQ l 1) + 2 * evalQ (polyOfList l) a * (b - a)

/-- The conditions under which `IupQ` is an upper bound. -/
def chkQ (l : List ℕ) (x : ℚ) : Option (ℚ × ℚ) → Bool
  | none => decide (0 ≤ x ∧ x ≤ 1 ∧ sigQ l 1 ≤ 2) && l.all fun i => decide (2 ≤ i)
  | some (a, b) =>
    decide (0 ≤ x ∧ x ≤ a ∧ a ≤ b ∧ b < 1 ∧ sigQ l a ≤ 2 ∧ 2 ≤ sigQ l b ∧ sigQ l b ≤ 4) &&
      l.all fun i => decide (1 ≤ i)

theorem IupQ_sound {l : List ℕ} (hl : l.Nodup) {x : ℚ} {c : Option (ℚ × ℚ)}
    (h : chkQ l x c = true) :
    ∫ u in (x : ℝ)..1, |kF l.toFinset u| ≤ ((IupQ l x c : ℚ) : ℝ) := by
  have e1 : kK l.toFinset 1 = ((KQ l 1 : ℚ) : ℝ) := by
    have := kK_cast hl 1
    rwa [Rat.cast_one] at this
  cases c with
  | none =>
    simp only [chkQ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨hx0, hx1, hσ⟩, hall⟩ := h
    have hS : ∀ i ∈ l.toFinset, 2 ≤ i := fun i hi => hall i (List.mem_toFinset.mp hi)
    have hσ' : kSig l.toFinset 1 ≤ 2 := by
      have := kSig_cast hl 1
      rw [Rat.cast_one] at this
      rw [this]
      exact_mod_cast hσ
    have h1 := positive_sigma hS (x := (x : ℝ)) (by exact_mod_cast hx0) (by exact_mod_cast hx1) hσ'
    rw [h1, e1, kK_cast hl x]
    simp only [IupQ]
    push_cast
    exact le_rfl
  | some ab =>
    obtain ⟨a, b⟩ := ab
    simp only [chkQ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨hx0, hxa, hab, hb1, h1, h2, h3⟩, hall⟩ := h
    have hS : ∀ i ∈ l.toFinset, 1 ≤ i := fun i hi => hall i (List.mem_toFinset.mp hi)
    have hbr := bracket_sigma hS (x := (x : ℝ)) (a := (a : ℝ)) (b := (b : ℝ))
      (by exact_mod_cast hx0) (by exact_mod_cast hxa) (by exact_mod_cast hab)
      (by exact_mod_cast hb1)
      (by rw [kSig_cast hl]; exact_mod_cast h1) (by rw [kSig_cast hl]; exact_mod_cast h2)
      (by rw [kSig_cast hl]; exact_mod_cast h3)
    refine hbr.trans (le_of_eq ?_)
    rw [e1, kK_cast hl x, kK_cast hl a, kK_cast hl b, kV_toFinset hl, evalR_cast]
    simp only [IupQ]
    push_cast
    ring

/-! ## The function `B_n(x)` -/

/-- The list `1,…,n` without `j` and `m`. -/
def idxList (n j m : ℕ) : List ℕ :=
  ((List.range n).map (· + 1)).filter fun i => decide (i ≠ j ∧ i ≠ m)

theorem idxList_nodup (n j m : ℕ) : (idxList n j m).Nodup :=
  List.Nodup.filter _ (List.nodup_range.map fun _ _ h => Nat.succ_injective h)

theorem idxList_toFinset (n j m : ℕ) :
    (idxList n j m).toFinset = ((Finset.Icc 1 n).erase m).erase j := by
  ext i
  simp only [idxList, List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_range,
    decide_eq_true_eq, Finset.mem_erase, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, h1, h2⟩
    exact ⟨h1, h2, by omega, by omega⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨i - 1, by omega, by omega⟩, h1, h2⟩

/-- The list of the indices `1 ≤ j ≤ n`, `j ≠ m`, where `m = ⌊n/2⌋ + 1`. -/
def jList (n : ℕ) : List ℕ :=
  ((List.range n).map (· + 1)).filter fun j => decide (j ≠ midIdx n)

theorem jList_nodup (n : ℕ) : (jList n).Nodup :=
  List.Nodup.filter _ (List.nodup_range.map fun _ _ h => Nat.succ_injective h)

theorem jList_toFinset (n : ℕ) : (jList n).toFinset = (Finset.Icc 1 n).erase (midIdx n) := by
  ext i
  simp only [jList, List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_range,
    decide_eq_true_eq, Finset.mem_erase, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, h1⟩
    exact ⟨h1, by omega, by omega⟩
  · rintro ⟨h1, h3, h4⟩
    exact ⟨⟨i - 1, by omega, by omega⟩, h1⟩

theorem wIq_nonneg (n j : ℕ) : 0 ≤ wI n j := mul_nonneg (alphaN_nonneg n j) (abs_nonneg _)

/-- The upper bound of `B_n(x)`; `cert j` is the bracket for the kernel with the index `j`. -/
def BnUpQ (n : ℕ) (x : ℚ) (cert : ℕ → Option (ℚ × ℚ)) : ℚ :=
  alphaN n 1 / n +
    ((jList n).map fun j => wI n j * IupQ (idxList n j (midIdx n)) x (cert j)).sum

/-- The conditions for all kernels. -/
def BnChk (n : ℕ) (x : ℚ) (cert : ℕ → Option (ℚ × ℚ)) : Bool :=
  (jList n).all fun j => chkQ (idxList n j (midIdx n)) x (cert j)

/-- `B_n(x) ≤ BnUpQ n x cert` if the conditions hold. -/
theorem BnFun_le (n : ℕ) (x : ℚ) (cert : ℕ → Option (ℚ × ℚ)) (h : BnChk n x cert = true) :
    BnFun n (x : ℝ) ≤ ((BnUpQ n x cert : ℚ) : ℝ) := by
  have hsum : BnUpQ n x cert = alphaN n 1 / n + ∑ j ∈ (Finset.Icc 1 n).erase (midIdx n),
      wI n j * IupQ (idxList n j (midIdx n)) x (cert j) := by
    rw [← jList_toFinset, List.sum_toFinset _ (jList_nodup n)]
    rfl
  rw [hsum]
  unfold BnFun
  push_cast
  refine add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_)
  have hw : (0 : ℝ) ≤ ((wI n j : ℚ) : ℝ) := by exact_mod_cast wIq_nonneg n j
  refine mul_le_mul_of_nonneg_left ?_ hw
  have hj' : j ∈ jList n := by
    rw [← List.mem_toFinset, jList_toFinset]
    exact hj
  have hc := List.all_eq_true.mp h j hj'
  have hI := IupQ_sound (idxList_nodup n j (midIdx n)) hc
  rw [idxList_toFinset] at hI
  simpa only [fker_eq_kF] using hI

/-- The form for `B_n = B_n(0)`. -/
theorem BnBound_lt_of_check (n : ℕ) (cert : ℕ → Option (ℚ × ℚ)) (h : BnChk n 0 cert = true)
    (h1 : BnUpQ n 0 cert < 1) : BnBound n < 1 := by
  have h2 := BnFun_le n 0 cert h
  rw [Rat.cast_zero] at h2
  have h3 : ((BnUpQ n 0 cert : ℚ) : ℝ) < 1 := by exact_mod_cast h1
  exact lt_of_le_of_lt h2 h3

end Sendov
