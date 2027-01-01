# Verification record for the library `Kryakin`

28 December 2026. Lean 4.37.1, Mathlib v4.37.1.

## What is verified

| Declaration | Statement |
| --- | --- |
| `Whitney.Kryakin.theorem_one_v5` | Kryakin's conjecture for every order `n ≥ 1`: the best constant is one, the inequality is strict unless `f = Q_{n-1} f`, and the ratio for `exp(-t/ε)` tends to one |
| `Whitney.Kryakin.sendov_first` | Sendov's first conjecture: `W n ≤ 1` for every `n ≥ 1` |
| `Whitney.Kryakin.theorem_one_same_means` | the first theorem for a polynomial given only by its degree and its means |
| `Whitney.WStar_le_one`, `Whitney.WLine_le_one` | the bound one for the half-line and for the line |

The only hypothesis on the order is `0 < n`.

## Checks

* **Build.** Commit `26357ba` was built from its sources in a separate clone:
  `Build completed successfully (5967 jobs)`. The commits after it do not change the Lean files.
* **Axioms.** `AuditKryakin.lean` follows the dependencies of all 1946 declarations of the
  library, 48718 constants together with Mathlib. It reaches only `propext`,
  `Classical.choice` and `Quot.sound`. The library declares no axioms.
* **Sources.** There is no `sorry`, `admit` or `native_decide`.
* **Kernel replay.** `leanchecker` accepted the modules `Kryakin.Through249`,
  `Kryakin.AllOrders`, `Kryakin.Sendov`, `Kryakin.Statement` and `Kryakin.Whitney`.
* **Independent checker.** `theorem_one_v5` and `theorem_one_same_means` were exported
  with all their dependencies and checked by nanoda, a type checker written in Rust.
  Result: `Checked 49087 declarations with no errors`, with the three axioms above
  as the only ones permitted. The export was made before the file `Kryakin/Sendov.lean`
  was added, so nanoda has not checked `sendov_first`.

## What is not covered

The remark of the paper that the three bounds fail for `n = 14` is checked there by
rational arithmetic. It is not used in the proof and is not formalized.
