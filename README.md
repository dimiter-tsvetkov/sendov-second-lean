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

The definitions and the statements are in [`SendovSecond/Statement.lean`](SendovSecond/Statement.lean),
the final theorems in [`SendovSecond/Main.lean`](SendovSecond/Main.lean).
Theorem 3 of the paper, the asymptotics of `W'_n - 1`, is not formalized.

## How to check

With [elan](https://github.com/leanprover/elan) installed, run in this folder

```
lake exe cache get
lake build
lake env lean Audit.lean
```

The first command downloads the compiled Mathlib. The second one also builds the library
`whitney-lean` and takes an hour or more on two cores. The last one prints the definitions, the
statements and the axioms, as in [`audit-output.txt`](audit-output.txt). The proof uses only the three standard axioms `propext`,
`Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`.

### Without installing anything

GitHub can run the same check on its own servers. Fork this repository, open the tab **Actions** of
your copy, enable the workflows, choose **Lean check** and press **Run workflow**. A green mark means
that Lean has accepted the whole proof and that the statements and the axioms are exactly those in
`audit-output.txt`. The results for this repository are in its own tab **Actions**.

The notebook [`check_in_colab.ipynb`](check_in_colab.ipynb) does the same in Google Colab.

[![Open In Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/dimiter-tsvetkov/sendov-second-lean/blob/main/check_in_colab.ipynb)

Choose **Runtime → Run all** and leave the page open.

## Structure

| Files | Content |
|---|---|
| `Statement` | definitions, statements, Theorem 1 and (1.1) give Theorem 2 |
| `OrderTwo`, `OrderThree` | the orders 2 and 3 |
| `Lemma1c`, `Lemma2`, `Lemma3`, `Lemma4`, `Bridges` | the lemmas of Sections 2 and 3 |
| `Sharp` | the constant `1` in Theorem 1 cannot be replaced by a smaller one |
| `Finite1` to `Finite5`, `FiniteRun` | the orders 4 to 299 |
| `Large1` to `Large9` | the orders `n ≥ 300` |
| `Main` | the final theorems |

The proof follows the paper. For `n ≥ 4` some numerical estimates of Sections 4 and 5 are replaced
by simpler ones, and the comments in the files say where.

## What is used

The project uses [Mathlib](https://github.com/leanprover-community/mathlib4) and the library
[whitney-lean](https://github.com/alexeysolyanik/whitney-lean) by A. Solyanik, version 0.2.0
(Apache License 2.0). The definitions of the modulus and of `M_n[f]` and the inequality
`‖f - M_n[f]‖ ≤ ω_n(f)`, conjectured by Yu. V. Kryakin and proved by A. Solyanik
([doi:10.5281/zenodo.25723588](https://doi.org/10.5281/zenodo.25723588)), are taken from that library.

The formal proof was written with the system Claude (Anthropic).

## License

Apache License 2.0, see [`LICENSE`](LICENSE).
