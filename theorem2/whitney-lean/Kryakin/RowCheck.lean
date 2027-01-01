import WhitneyLean
import Kryakin.Pair

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/- Evaluate each coefficient row once. The identities with the original
rational expressions are definitional. -/
@[noinline] def savedArea (d : ℕ) (u : CoeffRow) := qSum d u.atIndex

@[noinline] def savedLeft (d : ℕ) (u v : CoeffRow) :=
  (1/2:ℚ) * qPositive d (fun i =>
    (-1/(1/2))*qDiff d u.atIndex i -
      qAverage d (fun k => (-1/1)*qDiff d v.atIndex k) i)

@[noinline] def savedRight (d : ℕ) (J : ℚ) (u : CoeffRow) (k B : ℕ) :=
  let a := (k:ℚ)/B
  let h := 1/(B:ℚ)
  let p := qLinear d (fun i => (-1/h) * qDiff d u.atIndex i) a (a+h)
  let q := qLinear (d+1) p a (a+h)
  h * (1/(2*a^2) * qPositive (d+2) (fun i => 2*q i - J*(qChoose (d+2) i : ℚ)))

@[noinline] def savedCell (d : ℕ) (u v : CoeffRow) (k B : ℕ) (left : Bool) :=
  let a := (k:ℚ)/B
  let h := 1/(B:ℚ)
  let p := u.atIndex
  let q := if left then v.atIndex else (fun _ => 0)
  let r := qLinear (d-1) (qDiff (d-1) p) (a/h) ((a+h)/h)
  h * qPositive d (fun i => 2*(p i-q i) + r i)

def savedGap (l : List ℕ) (m : ℕ) :=
  let B := 2*m
  let row := fun k : ℕ => qRows ((k:ℚ)/B) (1/(B:ℚ)) l
  let twice := fun k : ℕ => qRows (2*((k:ℚ)/B)) (2*(1/(B:ℚ))) l
  (∑ k ∈ Finset.Ico 0 m, savedCell l.length (row k) (twice k) k B true) +
    ∑ k ∈ Finset.Ico m B, savedCell l.length (row k) (twice k) k B false

def savedMain (d : ℕ) (l : List ℕ) (m : ℕ) (J : ℚ) :=
  let B := 2*m
  2 * (savedLeft d (qRows 0 (1/2) l) (qRows 0 1 l) +
    ∑ k ∈ Finset.Ico m B, savedRight d J (qRows ((k:ℚ)/B) (1/(B:ℚ)) l) k B)

theorem savedGap_eq (l : List ℕ) (m : ℕ) : savedGap l m = qGap l m := by rfl

theorem savedMain_eq (d : ℕ) (l : List ℕ) (m : ℕ) :
    savedMain d l m (qArea l) = qMain d l m := by rfl

def savedPair (n : ℕ) :=
  let l := mainIndices n
  let a := savedArea l.length (qRows 0 1 l)
  let b := gapIndices n 1
  let c := gapIndices n 2
  let u := savedArea b.length (qRows 0 1 b)
  let v := savedArea c.length (qRows 0 1 c)
  let A := u / 2 + 2*savedGap b 1
  let B := v / 2 + 2*savedGap c 1 + 2*(v - a)
  (1-a)/2 + savedMain (n-2) l 1 a + (7/6:ℚ)*max A B

theorem savedPair_eq (n : ℕ) : savedPair n = qPair n := by rfl

end Whitney.Kryakin
