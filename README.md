# Asymptotic Lower Bound for the Turán Number of the 3-Cube (`Erdos576.erdos_576.variants.lower_bound`)

## 1. Overview

This repository provides a complete, self-contained Lean 4 formalization of the **Erdős–Simonovits (1970) / Erdős–Rényi–Sós (1966) / Brown (1966) asymptotic lower bound** for Erdős Problem 576:

$$\forall \varepsilon > 0,\quad \left(\frac{1}{2} - \varepsilon\right) n^{3/2} \le \mathrm{ex}(n; Q_3) \qquad \text{for all sufficiently large } n,$$

where $Q_3$ (`SimpleGraph.hypercube 3`) is the 3-dimensional hypercube graph and $\mathrm{ex}(n; Q_3)$ (`SimpleGraph.extremalNumber n (hypercube 3)`) is the maximum number of edges in a $Q_3$-free simple graph on $n$ vertices.

The target theorem statement is adapted verbatim from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/576.lean`, commit `384a0d0e79b08027ae992a3feda8fa75c794806a`), using pure Mathlib without external `formal-conjectures` dependencies.

## 2. Target Statement

| Theorem | Upstream File | Upstream Commit | Alignment Status |
| --- | --- | --- | --- |
| `Erdos576.erdos_576.variants.lower_bound` | `FormalConjectures/ErdosProblems/576.lean` | `384a0d0e79b08027ae992a3feda8fa75c794806a` | **EXACT** |

```lean
theorem Erdos576.erdos_576.variants.lower_bound :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 / 2 - ε) * (n : ℝ) ^ (3 / 2 : ℝ) ≤
        (extremalNumber n (hypercube 3) : ℝ)
```

Here `SimpleGraph.extremalNumber` is Mathlib's native Turán extremal number, and `SimpleGraph.hypercube` is restated definitionally identically to `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Hypercube.lean` (with pure term-mode `symm`/`loopless` proofs for Lean 4.36 module comparator compatibility).

## 3. Mathematical Proof Outline

The proof combines the polarity graph of the finite projective plane $\mathrm{PG}(2, p)$ with the Prime Number Theorem in short intervals:

1. **Polarity graph of $\mathrm{PG}(2, p)$ (`PG2Point`, `polarityGraph`)**:
   For any prime $p$, we represent the $p^2 + p + 1$ points of $\mathrm{PG}(2, p)$ explicitly by normalized homogeneous vectors $[1 : a : b]$, $[0 : 1 : b]$, $[0 : 0 : 1]$ in $\mathbb{F}_p^3$. Two distinct points are adjacent iff their dot product vanishes.
2. **At most one common neighbor (`polarityGraph_common_neighbor_unique`) and $Q_3$-freeness (`hypercube3_free_of_common_neighbor_unique`)**:
   Using the vector triple-product identity $(x \times y) \times z = (x \cdot z) y - (y \cdot z) x$ in $\mathbb{F}_p^3$, any two distinct points have at most one common neighbor (the graph is $C_4$-free). Since $Q_3$ contains two distinct vertices (`000` and `110`) with two distinct common neighbors (`100` and `010`), the polarity graph and its embedding into `Fin n` (with isolated remaining vertices) are $Q_3$-free.
3. **Edge count lower bound (`card_ortho_ge`, `polarityGraph_twice_edges_ge`)**:
   Every point of $\mathrm{PG}(2, p)$ is orthogonal to at least $p + 1$ points of $\mathrm{PG}(2, p)$, hence has degree at least $p$ in `polarityGraph p`. By the handshaking lemma,
   $$2 |E| = \sum_{u} \deg(u) \ge (p^2 + p + 1) p \ge p^3.$$
   Embedding into `Fin n` whenever $p^2 + p + 1 \le n$ gives $p^3 \le 2\,\mathrm{ex}(n; Q_3)$ (`prime_cube_le_two_mul_extremalNumber`).
4. **Self-contained Prime Number Theorem (`Solution/ZetaLaplace.lean`, `Solution/NewmanTauberian.lean`, `Solution/PNT.lean`) and short-interval primes (`exists_prime_in_interval`)**:
   From $\lim_{x \to \infty} \vartheta(x)/x = 1$, for every $\delta \in (0, 1)$ and all sufficiently large $x$, there exists a prime $p \in ((1 - \delta)x, x]$.
5. **Asymptotic assembly (`erdos_576.variants.lower_bound`)**:
   For $0 < \varepsilon < 1/2$, choosing $\delta = \varepsilon / 4$ and $x = \sqrt{n} - 1$ yields a prime $p$ with $p^2 + p + 1 \le n$ and $p \ge (1 - \delta)^2 \sqrt{n}$, whence
   $$\mathrm{ex}(n; Q_3) \ge \frac{1}{2} p^3 \ge \frac{1}{2} (1 - \delta)^6 n^{3/2} \ge \left(\frac{1}{2} - \varepsilon\right) n^{3/2}.$$

## 4. Repository Structure

- `Challenge.lean` — Pure-Mathlib statement of `Erdos576.erdos_576.variants.lower_bound` (with `sorry` placeholder for comparator verification).
- `Solution.lean` — Complete 0-`sorry` proof of `Erdos576.erdos_576.variants.lower_bound` (does not import `Challenge`).
- `Solution/ZetaLaplace.lean` — Analytic continuation and Laplace-transform representation of $-\zeta'(s)/\zeta(s)$ on $\operatorname{Re}(s) \ge 1$.
- `Solution/NewmanTauberian.lean` — Newman's Tauberian theorem via contour integration.
- `Solution/PNT.lean` — Prime Number Theorem in Chebyshev $\psi$ and $\vartheta$ forms (`tendsto_psi_div_self`, `tendsto_theta_div_self`).
- `comparator.json` — Palomar / Comparator configuration (`definition_names: []`, standard 3 axioms).
- `formalization.yaml` — Palomar v0.4 metadata manifest.
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` — Pinned Lean 4.36.0 / Mathlib build specification.
- `.github/workflows/palomar-preflight.yml` — Official Palomar Preflight verification workflow.

## 5. Build & Verification Instructions

```bash
lake build Challenge Solution
```

Toolchain: `leanprover/lean4:v4.36.0`, Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## 6. Axiom & Trust Verification

`Erdos576.erdos_576.variants.lower_bound` in `Solution.lean` depends only on the three standard Lean 4 axioms:
- `propext`
- `Classical.choice`
- `Quot.sound`

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.

## 7. Upstream Alignment & Comparator Compliance

- `Challenge.lean` and `Solution.lean` share byte-for-byte identical definitions of `SimpleGraph.hypercube`.
- `Solution.lean` does not import `Challenge`.
- `comparator.json` sets `"definition_names": []` and `"theorem_names": ["Erdos576.erdos_576.variants.lower_bound"]`.

## 8. Literature & Sources

- **P. Erdős, M. Simonovits (1970)**, *Some extremal problems in graph theory*, Combinatorial theory and its applications, I-III (1970), 377–390.
- **P. Erdős, A. Rényi, V. T. Sós (1966)**, *On a problem of graph theory*, Studia Sci. Math. Hungar. 1 (1966), 215–235.
- **W. G. Brown (1966)**, *On graphs that do not contain a Thomsen graph*, Canad. Math. Bull. 9 (1966), 281–285.
- **Erdős Problems #576**: [erdosproblems.com/576](https://www.erdosproblems.com/576).
- **google-deepmind/formal-conjectures**: `FormalConjectures/ErdosProblems/576.lean` and `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Hypercube.lean`.

## 9. Related Formalizations

- `PALOMAR-2026-12-22-000123` — Formalization of `erdos_576.variants.missing_edge` ($\mathrm{ex}(n; Q_3 - e) = \Theta(n^{3/2})$), a distinct variant with unspecified big-$\Theta$ constants.
- `PALOMAR-2026-12-23-000055` — Formalization of `erdos_576.variants.janzer_sudakov` (asymptotic upper bound for $\mathrm{ex}(n; Q_k)$, $k \ge 3$).

## 10. Authorship & AI Disclosure

**Author & Maintainer**: 洪浩淼 (Hong Haomiao) (`dumbjack`).

**AI Assistance Disclosure**: Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction. All mathematical claims are mechanically checked by Lean 4 (`v4.36.0`) and Mathlib; no independent human peer review of the formal proof is claimed.

## 11. License

Licensed under the Apache License, Version 2.0. See [`LICENSE`](LICENSE) for details.
