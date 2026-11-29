# Erdős Problem #170 — Improved Strict Upper Bound (`73/25 = 2.920`) in Lean 4

[![Lean 4 CI](https://github.com/lluiseriksson/erdos-170-sparse-rulers/actions/workflows/lean-build.yml/badge.svg)](https://github.com/lluiseriksson/erdos-170-sparse-rulers/actions/workflows/lean-build.yml)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)

## Main Result

We formally prove in **Lean 4 (`v4.31.0`) + Mathlib** with **zero `sorry`**, **zero `native_decide`**, and **only standard foundational axioms** (`propext`, `Classical.choice`, `Quot.sound`) that infinitely many complete restricted sparse rulers satisfy:

$$25\,|A|^2 \le 73\,N \qquad\Longleftrightarrow\qquad \frac{|A|^2}{N} \le \frac{73}{25} = 2.920 < 3.$$

Concretely, the top-level theorem in [`SparseRulers/Main.lean`](SparseRulers/Main.lean) is:

```lean
theorem SparseRulers.restricted_rulers_73_25 :
    ∀ L : ℕ, ∃ N > L, ∃ A : Finset ℕ,
      CarryFolding.IsCompleteRestrictedRuler N A ∧ 25 * A.card ^ 2 ≤ 73 * N
```

where `IsCompleteRestrictedRuler N A` asserts `∀ a ∈ A, a ≤ N` and `∀ d, 1 ≤ d → d ≤ N → ∃ x ∈ A, ∃ y ∈ A, y + d = x`.

## Progression of Bounds on Erdős Problem #170

| Reference | Upper bound on $\liminf_{N\to\infty} |A|^2 / N$ | Fixed-margin theorem | Public Lean 4 proof |
| :--- | :---: | :---: | :---: |
| Wichmann (1963) | $3.000000$ | — | — |
| Anonymous (`ARR-2026-0M01J8552W9GAR5R`, Nov 2026) | $2.991322\ldots$ | $125\,|A|^2 \le 374\,N$ ($2.992$) | Not released |
| **Lluis Eriksson (2026, this repository)** | **$2.919568\ldots$** ($M=120$ exact cert; $2.918163\ldots$ at $M=240$) | **$25\,|A|^2 \le 73\,N$ ($2.920$)** | **Complete (`0 sorry`)** |

## Attribution & Mathematical Contribution

This work builds on the hyperplane-cover + parabolic-baseline framework introduced by **Anonymous (2026)** (*"A strict upper bound for restricted sparse rulers"*, AIRR.SCIENCE `ARR-2026-0M01J8552W9GAR5R`, DOI `10.5281/zenodo.24646267`), which broke Wichmann's $c^2 = 3$ barrier at $374/125 = 2.992$ using aspect ratio $R = 3, a = 1$ and $M = 4$ coarse bins.

Here we:
1. Optimize the continuous geometry of the baseline/partner allocation to the sharp aspect ratio **$R = 7/2,\; a = 5/4$** ($R - 2a = 1$ exact) with an exact $M = 120$ ($420$-bin) integer linear-programming certificate, improving the margin below $3$ by **10×** (from $0.008$ to $0.080$, i.e. $73/25 = 2.920$, and $3269916340681 / 1120000000000 \approx 2.91956816$ asymptotically).
2. Provide the **first public, independently compilable, end-to-end Lean 4 + Mathlib formalization** of the entire proof (LP certificate, finite-field simultaneous hyperplane cover, finite-space probabilistic sampling without `MeasureTheory`, Ruzsa carry-free coordinate folding, and Erdős–Gál exceptional-band patching).

## Repository Structure

- `SparseRulers/Weights.lean` — Exact 420-bin integer LP certificate (`R = 7/2, a = 5/4, M = 120`) verified by kernel reduction (`decide`, no `native_decide`).
- `SparseRulers/HyperplaneCover.lean` — Finite-field simultaneous hyperplane cover over `ZMod q` via `GaloisField q r` and dual annihilators.
- `SparseRulers/CarryFolding.lean` — Ruzsa cyclic basis on `ZMod (u * (u - 1))` and carry-free consecutive translates.
- `SparseRulers/FoldingAndPatching.lean` — Base-`b` word carry-basis construction (`lemma3_carry_basis`).
- `SparseRulers/Patching.lean` — Single cyclic coordinate folding (`fold_cyclic_coord`) and Erdős–Gál exceptional-band patching (`patch_exceptional_distances`).
- `SparseRulers/FiniteProb.lean` — Pure finite-sum concentration inequalities on `Fin k → Fin T` (Chebyshev variance & collision bounds).
- `SparseRulers/ParabolaSampling.lean` — Baseline + weighted partner-ticket geometry and discrete LP-to-count lower bound (`H_D_lower_bound`).
- `SparseRulers/SamplingMain.lean` — Deterministic sample extraction, edge-disjoint `(q + 1)`-matchings, and labeled mark set (`σ ≤ 1.70875, δ ≤ 10⁻²⁰`).
- `SparseRulers/Main.lean` — Iterated folding of `Fin (2*h) → ZMod q`, `ZMod 2`, `ZMod p`, patching, and `SparseRulers.restricted_rulers_73_25`.
- `CheckAxioms.lean` — Prints the exact axiom dependencies of `SparseRulers.restricted_rulers_73_25`.
- `paper/main.tex` — Self-contained LaTeX research note documenting the optimal `(R = 7/2, a = 5/4, M = 120)` construction and Lean 4 architecture.

## Local Verification

```bash
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

## AI Disclosure

This repository and its Lean 4 formalization were developed by Lluis Eriksson with assistance from Google Antigravity for LP certificate search, Lean 4 proof engineering, and verification automation. All theorem statements, mathematical claims, and final compiled outputs were verified mechanically by the Lean 4 kernel.

## License

Code and Lean 4 formalization are released under the [MIT License](LICENSE).
