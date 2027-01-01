import WhitneyLean.HalfLine
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact

/-!
# Polynomials of best approximation and alternation

* `exists_best_polynomial`: on `[0, 1]` a polynomial of best approximation exists.
* `alternation`: if no polynomial of degree less than `n` improves the bound `a` for
  `f - P` on a compact set, then `f - P` takes the values `a` and `-a` alternately at
  `n + 1` points in increasing order (Chebyshev).
-/

open scoped ENNReal Topology
open Polynomial Filter

namespace Whitney

variable {n : ℕ}

/-- `Alt m A B l`: there are points `l ≤ x₁ ≤ x₂ ≤ … ≤ x_m` lying alternately in `A` and `B`,
the first one in `A`. For disjoint `A` and `B` the points are automatically distinct. -/
def Alt : ℕ → Set ℝ → Set ℝ → ℝ → Prop
  | 0, _, _, _ => True
  | m + 1, A, B, l => ∃ x ∈ A, l ≤ x ∧ Alt m B A x

theorem Alt.mono {m : ℕ} {A B : Set ℝ} {l l' : ℝ} (h : l' ≤ l) (hA : Alt m A B l) :
    Alt m A B l' := by
  cases m with
  | zero => trivial
  | succ m =>
    obtain ⟨x, hx, hlx, hx'⟩ := hA
    exact ⟨x, hx, h.trans hlx, hx'⟩

/-- Two alternations of length `m` with different beginnings give one of length `m + 1`. -/
theorem Alt.extend {m : ℕ} {A B : Set ℝ} {l : ℝ} (hm : m ≠ 0) (h1 : Alt m A B l)
    (h2 : Alt m B A l) : Alt (m + 1) A B l ∨ Alt (m + 1) B A l := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  obtain ⟨x, hx, hlx, hx'⟩ := h1
  obtain ⟨y, hy, hly, hy'⟩ := h2
  rcases le_total x y with hxy | hxy
  · exact Or.inl ⟨x, hx, hlx, y, hy, hxy, hy'⟩
  · exact Or.inr ⟨y, hy, hly, x, hx, hxy, hx'⟩

/-- If there is no alternation of length `m`, a polynomial of degree less than `m`
separates the two sets. -/
theorem exists_separating (m : ℕ) : ∀ (A B : Set ℝ) (l : ℝ), IsClosed A → IsClosed B →
    Disjoint A B → l ∉ A → ¬ Alt m A B l →
    ∃ Q : ℝ[X], Q.degree < m ∧ (∀ x ∈ A, l ≤ x → Q.eval x < 0) ∧
      (∀ x ∈ B, l ≤ x → 0 < Q.eval x) ∧ ∀ x ≤ l, 0 < Q.eval x := by
  induction m with
  | zero => intro A B l _ _ _ _ h; exact absurd trivial h
  | succ m ih =>
    intro A B l hA hB hAB hl hAlt
    rcases (A ∩ Set.Ici l).eq_empty_or_nonempty with hE | hE
    · refine ⟨1, ?_, fun x hx hlx => ?_, by simp, by simp⟩
      · rw [degree_one]
        exact_mod_cast Nat.succ_pos m
      · exact absurd (show x ∈ A ∩ Set.Ici l from ⟨hx, hlx⟩) (by simp [hE])
    · have hbdd : BddBelow (A ∩ Set.Ici l) := ⟨l, fun x hx => hx.2⟩
      obtain ⟨haA, hla⟩ := (hA.inter isClosed_Ici).csInf_mem hE hbdd
      set a := sInf (A ∩ Set.Ici l) with ha
      have hmin : ∀ x ∈ A, l ≤ x → a ≤ x := fun x hx hlx => csInf_le hbdd ⟨hx, hlx⟩
      have hla' : l < a := lt_of_le_of_ne hla fun h => hl (h ▸ haA)
      have haB : a ∉ B := fun h => Set.disjoint_left.mp hAB haA h
      obtain ⟨Q, hQd, hQB, hQA, hQl⟩ := ih B A a hB hA hAB.symm haB
        fun h => hAlt ⟨a, haA, hla, h⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hB.isOpen_compl a haB
      obtain ⟨ξ, hξ1, hξ2⟩ : ∃ ξ, max l (a - ε) < ξ ∧ ξ < a :=
        exists_between (max_lt hla' (by linarith))
      have hlξ : l < ξ := (le_max_left _ _).trans_lt hξ1
      have hBξ : ∀ x ∈ B, x < a → x < ξ := by
        intro x hx hxa
        by_contra hcon
        refine hball ?_ hx
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have := (le_max_right l (a - ε)).trans_lt hξ1
        constructor <;> linarith [not_lt.mp hcon]
      have hev : ∀ x, ((C ξ - X) * Q).eval x = (ξ - x) * Q.eval x := fun x => by simp
      refine ⟨(C ξ - X) * Q, ?_, fun x hx hlx => ?_, fun x hx _ => ?_, fun x hx => ?_⟩
      · have h1 : (C ξ - X : ℝ[X]).degree = 1 := by
          rw [← neg_sub, degree_neg, degree_X_sub_C]
        rcases eq_or_ne Q 0 with rfl | hQ0
        · simp
        rw [degree_mul, h1, degree_eq_natDegree hQ0]
        have := (natDegree_lt_iff_degree_lt hQ0).mpr hQd
        exact_mod_cast (by omega : 1 + Q.natDegree < m + 1)
      · rw [hev]
        have := hmin x hx hlx
        exact mul_neg_of_neg_of_pos (by linarith) (hQA x hx this)
      · rw [hev]
        rcases lt_or_ge x a with hxa | hxa
        · exact mul_pos (by linarith [hBξ x hx hxa]) (hQl x hxa.le)
        · exact mul_pos_of_neg_of_neg (by linarith) (hQB x hx hxa)
      · rw [hev]
        exact mul_pos (by linarith) (hQl x (by linarith))

/-- If `q` has the sign of `g` wherever `|g| = a`, a small multiple of `q` lowers the norm. -/
theorem exists_improvement {I : Set ℝ} (hI : IsCompact I) {g q : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hg : ContinuousOn g I) (hq : ContinuousOn q I) (hga : ∀ x ∈ I, |g x| ≤ a)
    (h1 : ∀ x ∈ I, g x = a → 0 < q x) (h2 : ∀ x ∈ I, g x = -a → q x < 0) :
    ∃ t : ℝ, ∀ x ∈ I, |g x - t * q x| < a := by
  obtain ⟨M, hM'⟩ := hI.bddAbove_image hq.abs
  have hM : ∀ y ∈ I, |q y| ≤ M := fun y hy => hM' ⟨y, hy, rfl⟩
  have hloc : ∀ x ∈ I, ∃ U ∈ 𝓝[I] x, ∃ t₀ > 0, ∀ y ∈ U, ∀ t, 0 < t → t < t₀ →
      y ∈ I → |g y - t * q y| < a := by
    intro x hx
    have hM0 : 0 < |M| + 1 := by positivity
    have hqM : ∀ y ∈ I, |q y| < |M| + 1 := fun y hy => by
      have := hM y hy
      linarith [le_abs_self M]
    rcases lt_trichotomy (q x) 0 with hneg | hzero | hpos
    · have hgx : g x < a := lt_of_le_of_ne (abs_le.mp (hga x hx)).2
        fun h => absurd (h1 x hx h) (by linarith)
      set d := (a - g x) / 2 with hd
      have hd0 : 0 < d := by linarith
      refine ⟨{y | g y < a - d ∧ q y < 0}, ?_, min (d / (|M| + 1)) (a / (|M| + 1)),
        lt_min (by positivity) (by positivity), ?_⟩
      · exact ((hg x hx).eventually (gt_mem_nhds (by linarith))).and
          ((hq x hx).eventually (gt_mem_nhds hneg))
      · rintro y ⟨hy1, hy2⟩ t ht0 ht hy
        have e1 : t * (|M| + 1) < d := by
          rw [← lt_div_iff₀ hM0]; exact ht.trans_le (min_le_left _ _)
        have b1 := (abs_lt.mp (hqM y hy)).1
        have b2 := (abs_le.mp (hga y hy)).1
        have b3 : t * q y < 0 := mul_neg_of_pos_of_neg ht0 hy2
        have b4 : -(t * (|M| + 1)) < t * q y := by nlinarith
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · have hgx : |g x| < a := by
        refine lt_of_le_of_ne (hga x hx) fun h => ?_
        rcases (abs_eq ha.le).mp h with h | h
        · exact absurd (h1 x hx h) (by linarith)
        · exact absurd (h2 x hx h) (by linarith)
      set d := (a - |g x|) / 2 with hd
      have hd0 : 0 < d := by linarith
      refine ⟨{y | |g y| < a - d}, ?_, d / (|M| + 1), by positivity, ?_⟩
      · exact (hg x hx).abs.eventually (gt_mem_nhds (by linarith))
      · intro y hy1 t ht0 ht hy
        have e1 : t * (|M| + 1) < d := by rwa [← lt_div_iff₀ hM0]
        have b1 : |t * q y| ≤ t * (|M| + 1) := by
          rw [abs_mul, abs_of_pos ht0]
          exact mul_le_mul_of_nonneg_left (hqM y hy).le ht0.le
        have hy1' : |g y| < a - d := hy1
        calc |g y - t * q y| ≤ |g y| + |t * q y| := abs_sub _ _
          _ < a := by linarith
    · have hgx : -a < g x := lt_of_le_of_ne (abs_le.mp (hga x hx)).1
        fun h => absurd (h2 x hx h.symm) (by linarith)
      set d := (a + g x) / 2 with hd
      have hd0 : 0 < d := by linarith
      refine ⟨{y | -a + d < g y ∧ 0 < q y}, ?_, d / (|M| + 1), by positivity, ?_⟩
      · exact ((hg x hx).eventually (lt_mem_nhds (by linarith))).and
          ((hq x hx).eventually (lt_mem_nhds hpos))
      · rintro y ⟨hy1, hy2⟩ t ht0 ht hy
        have e1 : t * (|M| + 1) < d := by rwa [← lt_div_iff₀ hM0]
        have b1 := (abs_lt.mp (hqM y hy)).2
        have b2 := (abs_le.mp (hga y hy)).2
        have b3 : 0 < t * q y := mul_pos ht0 hy2
        have b4 : t * q y < t * (|M| + 1) := by nlinarith
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have huni : ∃ t₀ > 0, ∀ y ∈ I, ∀ t, 0 < t → t < t₀ → y ∈ I → |g y - t * q y| < a := by
    refine hI.induction_on (p := fun S => ∃ t₀ > 0, ∀ y ∈ S, ∀ t, 0 < t → t < t₀ →
      y ∈ I → |g y - t * q y| < a) ⟨1, one_pos, by simp⟩ ?_ ?_ hloc
    · rintro S T hST ⟨t₀, ht₀, h⟩
      exact ⟨t₀, ht₀, fun y hy => h y (hST hy)⟩
    · rintro S T ⟨s, hs, h⟩ ⟨t, ht, h'⟩
      refine ⟨min s t, lt_min hs ht, ?_⟩
      rintro y (hy | hy) τ hτ0 hτ hyI
      · exact h y hy τ hτ0 (hτ.trans_le (min_le_left _ _)) hyI
      · exact h' y hy τ hτ0 (hτ.trans_le (min_le_right _ _)) hyI
  obtain ⟨t₀, ht₀, h⟩ := huni
  exact ⟨t₀ / 2, fun x hx => h x hx _ (by linarith) (by linarith) hx⟩

/-- **Chebyshev's alternation.** If `|f - P| ≤ a` on the compact set `I` and no polynomial of
degree less than `n` stays strictly within `a` of `f`, then `f - P` takes the values `a` and
`-a` alternately at `n + 1` points of `I`. -/
theorem alternation {I : Set ℝ} (hI : IsCompact I) (hn : n ≠ 0) {f : ℝ → ℝ}
    (hf : ContinuousOn f I) {P : ℝ[X]} (hP : P.degree < n) {a l : ℝ} (ha : 0 < a)
    (hl : ∀ x ∈ I, l < x) (hPa : ∀ x ∈ I, |f x - P.eval x| ≤ a)
    (hbest : ∀ R : ℝ[X], R.degree < n → ∃ x ∈ I, a ≤ |f x - R.eval x|) :
    Alt (n + 1) {x ∈ I | f x - P.eval x = a} {x ∈ I | f x - P.eval x = -a} l ∨
    Alt (n + 1) {x ∈ I | f x - P.eval x = -a} {x ∈ I | f x - P.eval x = a} l := by
  set A := {x ∈ I | f x - P.eval x = a} with hA
  set B := {x ∈ I | f x - P.eval x = -a} with hB
  have hg : ContinuousOn (fun x => f x - P.eval x) I := hf.sub P.continuous.continuousOn
  have hAc : IsClosed A := hg.preimage_isClosed_of_isClosed hI.isClosed isClosed_singleton
  have hBc : IsClosed B := hg.preimage_isClosed_of_isClosed hI.isClosed isClosed_singleton
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun x h1 h2 => by
    have e1 := h1.2
    have e2 := h2.2
    linarith
  have finish : ∀ Q : ℝ[X], Q.degree < n → (∀ x ∈ A, 0 < Q.eval x) →
      (∀ x ∈ B, Q.eval x < 0) → False := by
    intro Q hQ h1 h2
    obtain ⟨t, ht⟩ := exists_improvement hI ha hg Q.continuous.continuousOn hPa
      (fun x hx h => h1 x ⟨hx, h⟩) (fun x hx h => h2 x ⟨hx, h⟩)
    have hd : (P + C t * Q).degree < n :=
      (degree_add_le _ _).trans_lt (max_lt hP (((degree_mul_le _ _).trans
        (add_le_of_nonpos_left degree_C_le)).trans_lt hQ))
    obtain ⟨x, hx, hax⟩ := hbest _ hd
    have h3 := ht x hx
    have e : f x - (P + C t * Q).eval x = f x - P.eval x - t * Q.eval x := by
      simp only [eval_add, eval_mul, eval_C]; ring
    rw [e] at hax
    exact absurd h3 (not_lt.mpr hax)
  by_cases h1 : Alt n A B l
  · by_cases h2 : Alt n B A l
    · exact h1.extend hn h2
    · obtain ⟨Q, hQ, hQB, hQA, _⟩ := exists_separating n B A l hBc hAc hAB.symm
        (fun h => lt_irrefl l (hl l h.1)) h2
      exact (finish Q hQ (fun x hx => hQA x hx (hl x hx.1).le)
        (fun x hx => hQB x hx (hl x hx.1).le)).elim
  · obtain ⟨Q, hQ, hQA, hQB, _⟩ := exists_separating n A B l hAc hBc hAB
      (fun h => lt_irrefl l (hl l h.1)) h1
    refine (finish (-Q) (by rwa [degree_neg]) (fun x hx => ?_) (fun x hx => ?_)).elim
    · rw [eval_neg]; linarith [hQA x hx (hl x hx.1).le]
    · rw [eval_neg]; linarith [hQB x hx (hl x hx.1).le]

/-- On `[0, 1]` a continuous function has a polynomial of best approximation. The number
`a` below is `E_{n-1}(f)`. -/
theorem exists_best_polynomial (n : ℕ) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∃ P : ℝ[X], P.degree < n ∧ bestApprox n f (Set.Icc 0 1) ≠ ∞ ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - P.eval x| ≤ (bestApprox n f (Set.Icc 0 1)).toReal) ∧
      ∀ R : ℝ[X], R.degree < n → ∃ x ∈ Set.Icc (0 : ℝ) 1,
        (bestApprox n f (Set.Icc 0 1)).toReal ≤ |f x - R.eval x| := by
  have hbound : ∀ R : ℝ[X], ∃ x ∈ Set.Icc (0 : ℝ) 1,
      supDist f (fun x => R.eval x) (Set.Icc 0 1) ≤ ENNReal.ofReal |f x - R.eval x| := by
    intro R
    obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
      (hf.sub R.continuous.continuousOn).abs
    refine ⟨x, hx, supDist_le_iff.mpr fun y hy => ?_⟩
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hmax hy)
  have htop : bestApprox n f (Set.Icc 0 1) ≠ ∞ := by
    obtain ⟨x, _, hx⟩ := hbound 0
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((bestApprox_le (P := 0) (by simp)).trans hx)
  set E := bestApprox n f (Set.Icc 0 1) with hE
  obtain ⟨P, hP, hPx⟩ := exists_polynomial_of_antitone (I := fun _ => Set.Icc (0 : ℝ) 1)
    (f := f) (r := fun N => E.toReal + 1 / ((N : ℝ) + 1)) monotone_const
    (fun M N hMN => by
      have : (M : ℝ) ≤ N := by exact_mod_cast hMN
      simp only
      gcongr) (nodes_injective (n := n)) (fun i => nodes_mem i) (fun N => by
      have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
      have hlt : E < E + ENNReal.ofReal (1 / ((N : ℝ) + 1)) :=
        ENNReal.lt_add_right htop (ENNReal.ofReal_pos.mpr hpos).ne'
      conv_lhs at hlt => rw [hE]
      simp only [bestApprox, iInf_lt_iff] at hlt
      obtain ⟨P, hP, hPR⟩ := hlt
      refine ⟨P, hP, fun x hx => ?_⟩
      have h3 := (le_supDist (f := f) (g := fun x => P.eval x) hx).trans hPR.le
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_iff_le_toReal
        (ENNReal.add_ne_top.mpr ⟨htop, ENNReal.ofReal_ne_top⟩),
        ENNReal.toReal_add htop ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hpos.le] at h3
      exact h3)
  refine ⟨P, hP, htop, fun x hx => ?_, fun R hR => ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact (hPx N x hx).trans (by linarith)
  · obtain ⟨x, hx, h⟩ := hbound R
    exact ⟨x, hx, ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) ((bestApprox_le hR).trans h)⟩

end Whitney
