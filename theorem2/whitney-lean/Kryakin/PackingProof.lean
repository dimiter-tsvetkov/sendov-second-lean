import WhitneyLean
import Kryakin.Basic
import Kryakin.Bernstein
import Kryakin.BernsteinOps
import Kryakin.Numeric
import Kryakin.Pair
import Kryakin.Packed

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

def coeffNat (a b : ℕ) : List ℕ → ℕ → ℕ
  | [], i => if i = 0 then 1 else 0
  | j::l, i =>
   (2*j-a) * coeffNat a b l i +
   if i = 0 then 0 else (2*j-b)*coeffNat a b l (i-1)


def boundedIndices (l : List ℕ) := ∀ j ∈ l, 1 ≤ j ∧ j ≤ 256

theorem coeffNat_zero (a b : ℕ) (l : List ℕ) (i : ℕ) (hi : l.length < i) :
    coeffNat a b l i = 0 := by
  induction l generalizing i with
  | nil => simp [coeffNat,show i ≠ 0 by omega]
  | cons j l ih =>
    rw [List.length_cons] at hi
    simp [coeffNat,ih i (by omega),ih (i-1) (by omega)]

theorem packed_eval (a b X : ℕ) (l : List ℕ) :
    packedProd a b X l = ∑ i ∈ Finset.range (l.length+1), coeffNat a b l i * X^i := by
  induction l with
  | nil => simp [packedProd,coeffNat]
  | cons j l ih =>
    rw [packedProd,ih,add_mul,Finset.mul_sum,Finset.mul_sum,List.length_cons]
    simp only [coeffNat,add_mul,Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_range_succ _ (l.length+1)]
      simp [coeffNat_zero a b l (l.length+1) (by omega),mul_assoc]
    · rw [Finset.sum_range_succ' _ (l.length+1)]
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, ite_true, zero_mul,
        add_zero,pow_succ]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem packed_limit (a b : ℕ) {l : List ℕ} (hl : boundedIndices l) :
    packedProd a b 1 l ≤ (2^10)^l.length := by
  induction l with
  | nil => simp [packedProd]
  | cons j l ih =>
    have hj := (hl j List.mem_cons_self).2
    rw [packedProd,List.length_cons,pow_succ',mul_one]
    exact Nat.mul_le_mul (by omega) (ih (fun u hu => hl u (List.mem_cons_of_mem _ hu)))

theorem coeffNat_lt (a b : ℕ) {l : List ℕ} (hl : boundedIndices l)
    (i : ℕ) (hi : i ≤ l.length) : coeffNat a b l i < radixP l := by
  have he := packed_limit a b hl
  rw [packed_eval] at he
  simp only [one_pow,mul_one] at he
  have hu := Finset.single_le_sum (f := coeffNat a b l) (s := Finset.range (l.length+1))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  refine lt_of_le_of_lt (hu.trans he) ?_
  unfold radixP
  rw [← pow_mul,pow_succ]
  have : 0 < (2:ℕ)^(10*l.length) := by positivity
  omega

theorem digit_sum {X d : ℕ} (hX : 0 < X) (p : ℕ → ℕ) (hp : ∀ i ≤ d, p i < X)
    (i : ℕ) (hi : i ≤ d) :
    digitAt X (∑ k ∈ Finset.range (d+1), p k*X^k) i = p i := by
  have hs (d : ℕ) (p : ℕ → ℕ) : (∑ k ∈ Finset.range (d+1), p k*X^k) =
      p 0 + X*(∑ k ∈ Finset.range d, p (k+1)*X^k) := by
    rw [Finset.sum_range_succ',Finset.mul_sum,pow_zero,mul_one,add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_succ]
    ring
  induction i generalizing d p with
  | zero =>
    rw [digitAt,hs,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hp 0 (Nat.zero_le _))]
  | succ i ih =>
    rw [digitAt,hs,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hX,
      Nat.div_eq_of_lt (hp 0 (Nat.zero_le _)),zero_add]
    cases d with
    | zero => omega
    | succ d => exact ih (d := d) (fun k => p (k+1)) (fun k hk => hp _ (by omega)) (by omega)

theorem scaleProd_pos {l : List ℕ} (hl : boundedIndices l) : 0 < scaleProd l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons j l ih =>
    have hj := (hl j List.mem_cons_self).1
    have hh := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
    rw [scaleProd]
    exact Nat.mul_pos (Nat.mul_pos (by decide) hj) hh

theorem coeffNat_eq {l : List ℕ} (hl : boundedIndices l) {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 2)
    {i : ℕ} (hi : i ≤ l.length) :
    (coeffNat a b l i : ℚ) / scaleProd l = qProduct ((a:ℚ)/2) (((b:ℚ)-a)/2) l i := by
  induction l generalizing i with
  | nil =>
    have he : i = 0 := by simpa using hi
    subst i
    simp [qProduct,qRows,tabulateRow_eq,scaleProd,coeffNat]
  | cons j l ih =>
    have hj := (hl j List.mem_cons_self).1
    have ht : boundedIndices l := fun u hu => hl u (List.mem_cons_of_mem _ hu)
    have hd : (scaleProd l:ℚ) ≠ 0 := by exact_mod_cast (scaleProd_pos ht).ne'
    have hpos : (j:ℚ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
    rw [List.length_cons] at hi
    have hx : qProduct ((a:ℚ)/2) (((b:ℚ)-a)/2) (j::l) =
        qLinear l.length (qProduct ((a:ℚ)/2) (((b:ℚ)-a)/2) l)
          (1-(a:ℚ)/2/j) (1-((a:ℚ)/2+((b:ℚ)-a)/2)/j) := by
      unfold qProduct
      rw [qRows,tabulateRow_eq]
    rw [hx,scaleProd,coeffNat,qLinear]
    cases i with
    | zero =>
      simp only [Nat.zero_le,ite_true,lt_self_iff_false,ite_false,add_zero]
      rw [← ih ht (Nat.zero_le _),Nat.cast_mul,Nat.cast_sub (by omega)]
      push_cast
      field_simp
    | succ k =>
      simp only [Nat.succ_ne_zero,ite_false,Nat.succ_pos,ite_true,Nat.add_sub_cancel]
      rw [← ih ht (show k ≤ l.length by omega)]
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
      push_cast
      split
      · next h =>
        rw [← ih ht h]
        field_simp
        ring
      · next h =>
        rw [coeffNat_zero a b l _ (by omega)]
        push_cast
        field_simp
        ring

theorem fastCoeff_eq {l : List ℕ} (hl : boundedIndices l) {a b : ℕ}
    (ha : a ≤ 2) (hb : b ≤ 2) :
    fastCoeff a b l = qProduct ((a:ℚ)/2) (((b:ℚ)-a)/2) l := by
  funext i
  simp only [fastCoeff]
  split
  · next hi =>
    have hX : 0 < radixP l := by unfold radixP; positivity
    have he := digit_sum hX (coeffNat a b l) (coeffNat_lt a b hl) i hi
    rw [← packed_eval,digitAt] at he
    rw [Nat.shiftRight_eq_div_pow,pow_mul,show 2^(10*l.length+1) = radixP l from rfl,he]
    exact coeffNat_eq hl ha hb hi
  · rfl

theorem fast_full {l : List ℕ} (hl : boundedIndices l) :
    fastCoeff 0 2 l = qProduct 0 1 l := by
  rw [fastCoeff_eq hl (by decide) (by decide)]
  norm_num

theorem fast_left {l : List ℕ} (hl : boundedIndices l) :
    fastCoeff 0 1 l = qProduct 0 (1/2) l := by
  rw [fastCoeff_eq hl (by decide) (by decide)]
  norm_num

theorem fast_right {l : List ℕ} (hl : boundedIndices l) :
    fastCoeff 1 2 l = qProduct (1/2) (1/2) l := by
  rw [fastCoeff_eq hl (by decide) (by decide)]
  norm_num

theorem fastArea_eq {l : List ℕ} (hl : boundedIndices l) : fastArea l = qArea l := by
  rw [fastArea,fast_full hl,qArea]

theorem fastMain_eq {l : List ℕ} (hl : boundedIndices l) (d : ℕ) :
    fastLeft d l + fastRight d l (fastArea l) = qMain d l 1 := by
  rw [fastLeft,fastRight,fast_full hl,fast_left hl,fast_right hl,fastArea_eq hl]
  norm_num [qMain,qLeft,qRight,qDensity,show Finset.Ico 1 2 = ({1}:Finset ℕ) by decide]
  ring

theorem fastCost_eq {l : List ℕ} (hl : boundedIndices l) :
    fastCost l = qArea l / 2 + 2*qGap l 1 := by
  rw [fastCost,fast_full hl,fast_left hl,fast_right hl,fastArea_eq hl]
  norm_num [qGap,qGapCell,show Finset.Ico 1 2 = ({1}:Finset ℕ) by decide,
    show Finset.Ico 0 1 = ({0}:Finset ℕ) by decide]
  ring

theorem main_bounded (hu : n ≤ 256) : boundedIndices (mainIndices n) := by
  intro j hj
  simp only [mainIndices,(List.nodup_range.erase 0).mem_erase_iff,
    List.nodup_range.mem_erase_iff,List.mem_range] at hj
  omega

theorem gap_bounded (hu : n ≤ 256) (k : ℕ) : boundedIndices (gapIndices n k) :=
  fun j hj => main_bounded hu j (List.mem_of_mem_erase hj)

theorem fastPair_eq (hu : n ≤ 256) : fastPair n = qPair n := by
  have hl := main_bounded hu
  unfold fastPair qPair
  dsimp only
  rw [fastMain_eq hl,fastCost_eq (gap_bounded hu 1),fastCost_eq (gap_bounded hu 2),
    fastArea_eq (gap_bounded hu 2),fastArea_eq hl]

end Whitney.Kryakin
