import WhitneyLean
import Kryakin.Pair

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/-! Encode the coefficients in the unnormalised Bernstein basis as digits.
On a cell [a/2,b/2] the j-th linear factor has numerator
(2j-a)(1-z)+(2j-b)z and denominator 2j. -/


def scaleProd : List ℕ → ℕ
  | [] => 1
  | j::l => (2*j)*scaleProd l

def packedProd (a b X : ℕ) : List ℕ → ℕ
  | [] => 1
  | j::l => ((2*j-a)+(2*j-b)*X)*packedProd a b X l

def digitAt (X P i : ℕ) := (P / X^i) % X

def radixP (l : List ℕ) := 2^(10*l.length+1)

def fastCoeff (a b : ℕ) (l : List ℕ) (i : ℕ) : ℚ :=
  let X := radixP l
  if i ≤ l.length then
    let u := packedProd a b X l >>> ((10*l.length+1)*i)
    ((u % X : ℕ) : ℚ) / scaleProd l
  else qProduct ((a:ℚ)/2) (((b:ℚ)-a)/2) l i

def fastArea (l : List ℕ) := qSum l.length (fastCoeff 0 2 l)

def fastLeft (d : ℕ) (l : List ℕ) :=
  qPositive d (fun i => (-1/(1/2))*qDiff d (fastCoeff 0 1 l) i -
    qAverage d (fun k => (-1/1)*qDiff d (fastCoeff 0 2 l) k) i)

def fastRight (d : ℕ) (l : List ℕ) (J : ℚ) :=
  let p := qLinear d (fun i => (-1/(1/2))*qDiff d (fastCoeff 1 2 l) i) (1/2) 1
  let q := qLinear (d+1) p (1/2) 1
  2 * qPositive (d+2) (fun i => 2*q i - J*(qChoose (d+2) i : ℚ))

def fastCost (l : List ℕ) :=
  let d := l.length
  let u := fastCoeff 0 2 l
  let v := fastCoeff 0 1 l
  let w := fastCoeff 1 2 l
  fastArea l/2 +
  (qPositive d (fun i => 2*(v i-u i) + qLinear (d-1) (qDiff (d-1) v) 0 1 i) +
   qPositive d (fun i => 2*w i + qLinear (d-1) (qDiff (d-1) w) 1 2 i))

def fastPair (n : ℕ) :=
  let a := fastArea (mainIndices n)
  let b := gapIndices n 1
  let c := gapIndices n 2
  (1-a)/2 + (fastLeft (n-2) (mainIndices n) + fastRight (n-2) (mainIndices n) a) +
    (7/6:ℚ)*max (fastCost b) (fastCost c + 2*(fastArea c - a))

end Whitney.Kryakin
