# Sendov's second conjecture on the Whitney constants in Lean 4

[![Lean check](https://github.com/dimiter-tsvetkov/sendov-second-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/dimiter-tsvetkov/sendov-second-lean/actions/workflows/lean.yml)

This project contains a formal proof in Lean 4 of the two main theorems of the paper

D. P. Tsvetkov, *Sendov's second conjecture on the Whitney constants*,
Zenodo, 2026, [doi:10.5281/zenodo.25723570](https://doi.org/10.5281/zenodo.25723570).

## What is proved

Let `n ≥ 2` and let `f` be continuous on `[0,1]`. Here `ω_n(f)` is the supremum of the absolute
values of the `n`th differences of `f`, `L_n[f]` is the polynomial of degree at most `n-1` with the
values of `f` at the points `m/(n-1)`, and `M_n[f]` is the polynomial of degree at most `n-1` with
the integrals of `f` over the intervals `[(j-1)/n, j/n]`.

| Name in Lean | Statement |
|---|---|
| `theorem1` | `‖L_n[f] - M_n[f]‖ ≤ ω_n(f)` for every `n ≥ 2`, and `1` is the best constant |
| `theorem2` | `W'_n ≤ 2` for every `n ≥ 2`, where `W'_n` is Whitney's interpolation constant |
| `sendov_second` | `‖f - L_n[f]‖ ≤ 2 ω_n(f)` for every `n ≥ 2` |

Both theorems rest on Mathlib only. In the paper Theorem 2 follows from Theorem 1 and the inequality
`‖f - M_n[f]‖ ≤ ω_n(f)`, number (1.1) there. The formal proof does not use (1.1). It derives Theorem 2
directly from Theorem 1 and its proof. This argument and its sources are in the note
[`notes/theorem2.pdf`](notes/theorem2.pdf).

Theorem 3 of the paper, the asymptotics of `W'_n - 1`, is not formalized.

## The definitions

They are in [`Differences`](SendovSecond/Differences.lean),
[`MeanInterpolation`](SendovSecond/MeanInterpolation.lean) and
[`Statement`](SendovSecond/Statement.lean). Some theorems show that they are the notions of the paper.

- `modulus_eq_paper`: the modulus is the supremum over `h > 0` and `0 ≤ x < x + nh ≤ 1`
- `interp_degree` and `interp_eval`: the degree and the values of `L_n[f]`
- `meanPoly_degree`, `meanPoly_cell` and `meanPoly_unique`: `M_n[f]` has the right degree and
  integrals and is the only such polynomial

## How to check

### The full check with all kernels

The notebook [`check_in_colab.ipynb`](check_in_colab.ipynb) makes the strictest check in Google Colab. Nothing
has to be installed.

[![Open In Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/dimiter-tsvetkov/sendov-second-lean/blob/main/check_in_colab.ipynb)

Choose **Runtime → Run all** and leave the page open. The tool Comparator, a part of Lean, compares the proved
theorems with the short file [`Challenge.lean`](Challenge.lean), which contains only the statements, written with the
notions of Mathlib. Then the proofs are checked by six kernels, the standard and the paranoid kernel of Lean,
*lean4lean*, *nanoda*, *con-leche* and *con-ron*.

### On GitHub

Fork this repository, open the tab **Actions** of your copy, enable the workflows, choose **Lean check** and press
**Run workflow**. A green mark means that Lean has accepted the proofs and that the statements and the axioms are
exactly those in the file `audit-output.txt`.

### On your computer

With [elan](https://github.com/leanprover/elan) installed, run in this folder

```
lake exe cache get
lake build
lake env lean Audit.lean
```

This checks both theorems and takes about half an hour on two cores. The proofs use only the three standard axioms
`propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`.

## Structure

| Files | Content |
|---|---|
| `Differences` | differences, the modulus, the uniform distance |
| `Products` | products, binomial coefficients, harmonic numbers |
| `Means` | functions with zero means, averages of differences |
| `MeanInterpolation` | the polynomial `M_n[f]`, passage from `[0,1]` to `[0,n]` |
| `Statement` | the polynomial `L_n[f]`, the two theorems as statements |
| `OrderTwo`, `OrderThree` | the orders 2 and 3 |
| `Lemma1c`, `Lemma2`, `Lemma3`, `Lemma4`, `Bridges` | the lemmas of Sections 2 and 3 |
| `Sharp` | the constant `1` in Theorem 1 cannot be replaced by a smaller one |
| `Finite1` to `Finite5`, `FiniteRun` | the orders 4 to 299 |
| `Large1` to `Large9` | the orders `n ≥ 300` |
| `Theorem1` | Theorem 1 |
| `FirstCellDefs`, `FixedNode` | the numbers `α_j`, `w_j`, `B_n`, averages of differences with a fixed node |
| `KernelAlgebra`, `Reconstruction` | the reconstruction formula along the scales |
| `FirstCellPhi`, `FirstCell`, `InnerCells` | the estimates near the ends and inside the interval |
| `KernelIntegral`, `KernelCert`, `KernelRun1`, `KernelRun2`, `KernelLarge`, `KernelNumbers` | `B_n < 1` for `n ≥ 5` |
| `SmallOrders` | Theorem 2 for the orders 2, 3 and near the ends for the order 4 |
| `Assembly`, `Theorem2` | Theorem 2 |
| `Explicit`, `Challenge`, `Solution`, `comparator.json` | the theorems in the notions of Mathlib, for Comparator |

The proof of Theorem 1 follows the paper. For `n ≥ 4` some numerical estimates of Sections 4 and 5 are replaced
by simpler ones, and the comments in the files say where.

The formal proof was written with the system Claude (Anthropic).

## License

Apache License 2.0, see [`LICENSE`](LICENSE).
