# whitney-lean

A Lean 4 formalization of the basic notions around Whitney's inequality

    E_{n-1}(f; I) ≤ K ω_n(f; I),

where `f` is a real continuous function on `I`, `E_{n-1}(f; I)` is the error of
its best uniform approximation by polynomials of degree at most `n - 1`, and
`ω_n(f; I)` is its `n`th modulus of continuity on the whole set `I`.

The main results are the following.

* **Kryakin's conjecture.** Let `Q_{n-1} f` be the polynomial of degree at most `n - 1`
  with the same means as `f` over the `n` equal parts of `[0, 1]`. Then for every
  positive order `n` and every continuous `f` on `[0, 1]`

      ‖f - Q_{n-1} f‖ ≤ ω_n(f).

  The inequality is strict unless `f = Q_{n-1} f`, and the constant one cannot be
  decreased (`Kryakin.theorem_one_v5` in `Kryakin/AllOrders.lean`).
* **Sendov's first conjecture.** Consequently

      W n ≤ 1    for every positive order n,

  that is, `E_{n-1}(f) ≤ ω_n(f)` for every continuous `f` on `[0, 1]`
  (`Kryakin.sendov_first` in `Kryakin/Sendov.lean`). The same bound holds on the
  half-line and on the whole line (`Kryakin/Whitney.lean`). In particular the
  Whitney constants are finite.
* **The third constant of the interval.**

      W 3 ≤ 2 / 3    and    W 3 ≤ 239 / 360 = 2/3 - 1/360,

  that is, `E_2(f) ≤ (239/360) ω_3(f)` for every continuous function `f` on `[0, 1]`
  (`W_three_le` in `WhitneyLean/Third.lean` and `Chord.W_three_le` in
  `WhitneyLean/Chord.lean`).

The repository has two libraries. `WhitneyLean` contains the definitions and the
results that do not use interpolation in the mean. `Kryakin` contains the proof of
Kryakin's conjecture and of Sendov's first conjecture, and imports `WhitneyLean`.

## Definitions

| Lean | Meaning |
| --- | --- |
| `diff n h f x` | the `n`th difference `∑ (-1)^j (n choose j) f(x + jh)` |
| `modulus n f I` | `ω_n(f; I)`, the supremum over all progressions in `I` |
| `bestApprox n f I` | `E_{n-1}(f; I)`; note the shift: degree less than `n` |
| `whitneyConst n I` | the smallest constant `K` for the set `I` |
| `W n`, `WStar n`, `WLine n` | the constants of `[0, 1]`, `[0, ∞)` and the line; Whitney's `K_n`, `K_n^*`, `K_n^{**}` |

The last four take values in `[0, ∞]`, so they are defined without knowing that
they are finite.

## What is proved

* `diff_eq_fwdDiff`: comparison with the iterated forward difference of Mathlib.
* `diff_polynomial`: `n`th differences of polynomials of degree less than `n` vanish.
* `modulus_sub_polynomial`, `bestApprox_sub_polynomial`: such polynomials change neither side.
* `modulus_le_of_abs_le`: `ω_n(f) ≤ 2^n sup |f|`.
* `modulus_comp_affine`, `bestApprox_comp_affine`: affine invariance.
* `isWhitneyBound_whitneyConst`: if the smallest constant is finite, it is attained.
* `whitneyConst_Icc`, `whitneyConst_Ici`, `whitneyConst_Iic`: the constant is the same
  for all bounded intervals, and the same for all half-lines.
* `whitneyConst_one`: the first constant is `1/2` on every set with at least two
  points. In particular `W 1 = WStar 1 = WLine 1 = 1/2`.
* `WStar_le_W`, `WLine_le_WStar`: Whitney's Theorem 2, `WLine n ≤ WStar n ≤ W n` for
  every `n`. The proof is by compactness and does not use the finiteness of the constants.
* `exists_best_polynomial`: a polynomial of best approximation exists on `[0, 1]`.
* `alternation`: Chebyshev's theorem. The error of best approximation by polynomials of
  degree less than `n` on a compact set takes the values `a` and `-a` alternately at
  `n + 1` points.
* `W_three_le`: `W 3 ≤ 2/3`. Hence also `WStar_three_le`: `WStar 3 ≤ 2/3`.
* `Contacts.bound_iff`: a number bounds `W 3` if and only if it bounds the deviation of all
  normalized functions with four alternating contacts.
* `Chord.dyadic_chord`: the convexity estimate for the values at `p, 2p, 4p, …`.
* `Chord.W_three_le`: `W 3 ≤ 239/360`.

## Kryakin's conjecture and Sendov's first conjecture

The library `Kryakin` formalizes the main theorem of the paper

* A. Solyanik, *A proof of Kryakin's conjecture W̃_n = 1 for all n ≥ 1 with formal
  verification in Lean 4* (2026, in preparation).

Yu. V. Kryakin stated his conjecture in 1993. Bl. Sendov conjectured `W n ≤ 1` in 1982.

| Lean (namespace `Whitney.Kryakin`) | Meaning |
| --- | --- |
| `node n i` | the point `i / n` |
| `meanPoly n f` | `Q_{n-1} f`, defined as the derivative of the Lagrange interpolant of the primitive of `f` at the points `i / n` |
| `IsMeanBound n K` | `‖f - Q_{n-1} f‖ ≤ K ω_n(f)` for every continuous `f` on `[0, 1]` |

The norm and the modulus are `supDist` and `modulus` from `WhitneyLean`. The main
declaration is

```lean
theorem Whitney.Kryakin.theorem_one_v5 {n : ℕ} (hn : 0 < n) :
    IsLeast {K : ℝ≥0∞ | IsMeanBound n K} 1 ∧
    (∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) →
      ¬ EqOn g (fun t => (meanPoly n g).eval t) (Icc 0 1) →
      supDist g (fun t => (meanPoly n g).eval t) (Icc 0 1) < modulus n g (Icc 0 1)) ∧
    Tendsto (fun ε : ℝ =>
      let g := fun t : ℝ => exp (-t/ε)
      supDist g (fun t => (meanPoly n g).eval t) (Icc 0 1) / modulus n g (Icc 0 1))
      (𝓝[>] 0) (𝓝 1)
```

Its three parts are the value of the constant, the strict inequality, and the limit
of the ratio for `exp(-t/ε)` as `ε` decreases to zero. The only hypothesis is
`0 < n`. The suffix `v5` records the version of the manuscript in which the proof
was completed; the statement has not changed since.

`meanPoly n f` is the polynomial of the paper: its degree is less than `n`
(`meanPoly_degree`), it has the means of `f` over the `n` cells
(`residual_cell_zero`), and these two properties determine it (`meanPoly_unique`).
The file `Kryakin/Statement.lean` restates the theorem for an arbitrary polynomial
given only by its degree and its means (`theorem_one_same_means`), and gives the
upper bound without any special definitions (`abs_sub_le_of_abs_diff_le`).

Sendov's first conjecture follows at once. The polynomial `Q_{n-1} f` is one of the
polynomials of degree less than `n`, so every admissible `K` satisfies `W n ≤ K`
(`W_le_of_meanBound`). With `K = 1` this is

```lean
theorem Whitney.Kryakin.sendov_first {n : ℕ} (hn : 0 < n) : W n ≤ 1
```

How the proof is organized.

* Orders 1 to 14: `theorem_one_through_fourteen` in `Kryakin/Results.lean`.
* Orders 15 to 249: `kernelBound_lt_one_15_249` in `Kryakin/Through249.lean`. The
  rational bounds for the three kernel integrals are evaluated by the Lean kernel.
  From order 61 the integer coefficients are packed into one number before the
  evaluation (`fastPair_eq` justifies this).
* Orders from 250: `kernelBound_large` in `Kryakin/AllOrders.lean`. This part is
  analytic.
* The limit: `spike_ratio` in `Kryakin/AllOrders.lean`.

All arithmetic is done inside Lean. No output of an external program is used, and
neither is `native_decide`. Some intermediate estimates differ from those of the
paper. In particular `kernelBound_large` proves the bound `249/250` for the sum of
the three kernel integrals.

## Checking

Install [elan](https://github.com/leanprover/elan) and run

    lake exe cache get
    lake build
    lake env lean Audit.lean
    lake env lean AuditKryakin.lean

The last two commands list the axioms used. They are the standard ones: `propext`,
`Classical.choice` and `Quot.sound`. `AuditKryakin.lean` also follows the dependencies
of every declaration of the library `Kryakin` down to the axioms. The versions of Lean
and Mathlib are fixed in `lean-toolchain` and `lakefile.toml` (4.37.1). The checks
made before publication are listed in [VERIFICATION.md](VERIFICATION.md).

The library `Kryakin` takes about seven minutes on a laptop with six threads and needs
about 11 GB of memory for the largest file. With less memory run
`LEAN_NUM_THREADS=2 lake build`. To build only the definitions and the results on the
third constant, run `lake build WhitneyLean`.

## Citation

Version 0.1.0 is archived on Zenodo: A. Solyanik, *A Lean 4 formalization of the bound
2/3 for the third Whitney constant*, 2026,
[doi:10.5281/zenodo.25697945](https://doi.org/10.5281/zenodo.25697945). It does not
contain the library `Kryakin`.

## References

* Yu. V. Kryakin, *On exact constants in the Whitney theorem*, Mat. Zametki 54 (1993), no. 1, 34–51;
  English translation in Math. Notes 54 (1993), 688–700.
* Bl. Sendov, *On the constants of H. Whitney*, C. R. Acad. Bulgare Sci. 35 (1982), no. 4, 431–434.
* H. Whitney, *On functions with bounded nth differences*, J. Math. Pures Appl. (9) 36 (1957), 67–95.
* A. Solyanik, *On the third Whitney constant*, Zenodo (2026),
  [doi:10.5281/zenodo.25446132](https://doi.org/10.5281/zenodo.25446132).
* A. Solyanik, *An Improved Upper Bound for the Third Whitney Constant*, Zenodo (2026),
  [doi:10.5281/zenodo.25699634](https://doi.org/10.5281/zenodo.25699634). The bound `239/360`.
* A. Solyanik, *All Whitney constants W_n are bounded by W_3, and W_3 < 2/3*,
  Zenodo (2026), [doi:10.5281/zenodo.25567195](https://doi.org/10.5281/zenodo.25567195).

The Lean code of the library `WhitneyLean` was written with the help of Claude (Anthropic).
