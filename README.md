# Gerver's Asymptotic Lower Bound for Erdős Problem 169 (`Erdos169.erdos_169.lower_bound`)

## 1. Overview

This repository provides a complete, self-contained Lean 4 formalization of **Gerver's (1977) asymptotic lower bound** for Erdős Problem 169:

$$\forall \varepsilon > 0,\quad f(k) \ge (1 - \varepsilon)\, k \log k \qquad \text{for all sufficiently large } k,$$

where $f(k)$ denotes the supremum of $\sum_{n \in A} \frac{1}{n}$ over all sets $A \subseteq \mathbb{N} \setminus \{0\}$ containing no nontrivial $k$-term arithmetic progression.

The target theorem statement is adapted verbatim from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/169.lean`, commit `384a0d0e79b08027ae992a3feda8fa75c794806a`), using pure Mathlib without external `formal-conjectures` dependencies.

## 2. Target Statement

| Theorem | Upstream File | Upstream Commit | Alignment Status |
| --- | --- | --- | --- |
| `Erdos169.erdos_169.lower_bound` | `FormalConjectures/ErdosProblems/169.lean` | `384a0d0e79b08027ae992a3feda8fa75c794806a` | **EXACT** |

```lean
theorem Erdos169.erdos_169.lower_bound :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal ((1 - ε) * (k : ℝ) * Real.log k) ≤ f k
```

Here `Set.IsAPOfLengthWith`, `Set.IsAPOfLength`, `Set.IsAPOfLengthFree`, `Erdos169.reciprocalSum`, and `Erdos169.f` are restated verbatim from `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean` and `FormalConjectures/ErdosProblems/169.lean`.

## 3. Mathematical Proof Outline

The proof combines the Prime Number Theorem in Chebyshev $\vartheta$-function form with an elementary base-$p$ Kempner-set construction:

1. **Self-contained Prime Number Theorem (`Solution/ZetaLaplace.lean`, `Solution/NewmanTauberian.lean`, `Solution/PNT.lean`)**:
   Establishes $\lim_{x \to \infty} \psi(x)/x = 1$ and $\lim_{x \to \infty} \vartheta(x)/x = 1$ via Newman's contour-integration Tauberian theorem applied to $-\zeta'(s)/\zeta(s)$ and Zagier's monotonicity argument.
2. **Prime in a short interval (`exists_prime_in_interval`)**:
   From $\vartheta(x)/x \to 1$, for every $0 < \delta < 1$ and all sufficiently large $k$, we have $\vartheta((1 - \delta)k) < \vartheta(k)$, so there exists a prime $p$ with $(1 - \delta)k < p \le k$.
3. **Base-$p$ Kempner set and $k$-AP-freeness (`kempnerSet`, `kempnerSet_isAPOfLengthFree`)**:
   For any prime $p \le k$, define
   $$A_p = \{ n \in \mathbb{N} \mid n > 0 \text{ and every base-}p \text{ digit of } n \text{ is } < p - 1 \}.$$
   If $A_p$ contained a nontrivial $k$-term arithmetic progression $\{a + n d : 0 \le n < k\}$ ($d > 0$), writing $d = p^j d'$ with $p \nmid d'$ makes the $j$-th base-$p$ digit of $a + n d$ equal $(a / p^j + n d') \bmod p$, which covers all residues modulo $p$ as $n$ ranges over $\{0, \dots, p - 1\}$, hitting $p - 1$ — contradiction.
4. **Reciprocal sum lower bound (`reciprocalSum_kempnerSet_ge`)**:
   For $p \ge 3$, partitioning the $(m+1)$-digit elements of $A_p$ by leading digit $c \in \{1, \dots, p - 2\}$ produces pairwise disjoint blocks `blockFinset p m c` of cardinality $(p - 1)^m$, each contained in $[c p^m, (c + 1) p^m)$. Summing over $0 \le m < M$ and letting $M \to \infty$ gives
   $$\sum_{n \in A_p} \frac{1}{n} \ge \left(\sum_{m=0}^{\infty} \left(1 - \frac{1}{p}\right)^m\right) \sum_{c=1}^{p-2} \frac{1}{c + 1} = p \sum_{j=2}^{p-1} \frac{1}{j} \ge p (\log p - 1),$$
   using the telescoping estimate $\log(j + 1) - \log j = \log(1 + 1/j) \le 1/j$ and $\log 2 \le 1$.
5. **Asymptotic conclusion (`erdos_169.lower_bound`)**:
   Choosing $\delta = \min(\varepsilon / 2, 1 / 2)$ and a prime $p \in ((1 - \delta)k, k]$ yields $f(k) \ge p(\log p - 1) \ge (1 - \varepsilon) k \log k$ for all sufficiently large $k$.

## 4. Repository Structure

- `Challenge.lean` — Pure-Mathlib statement of `Erdos169.erdos_169.lower_bound` (with `sorry` placeholder for comparator verification).
- `Solution.lean` — Complete 0-`sorry` proof of `Erdos169.erdos_169.lower_bound` (does not import `Challenge`).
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

`Erdos169.erdos_169.lower_bound` in `Solution.lean` depends only on the three standard Lean 4 axioms:
- `propext`
- `Classical.choice`
- `Quot.sound`

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.

## 7. Upstream Alignment & Comparator Compliance

- `Challenge.lean` and `Solution.lean` share byte-for-byte identical definitions of `Set.IsAPOfLengthWith`, `Set.IsAPOfLength`, `Set.IsAPOfLengthFree`, `Erdos169.reciprocalSum`, and `Erdos169.f`.
- `Solution.lean` does not import `Challenge`.
- `comparator.json` sets `"definition_names": []` and `"theorem_names": ["Erdos169.erdos_169.lower_bound"]`.

## 8. Literature & Sources

- **J. L. Gerver (1977)**, *The sum of the reciprocals of a set of integers with no arithmetic progression of $k$ terms*, Proc. Amer. Math. Soc. 62 (1977), 211–214.
- **P. Erdős (1980)**, *A survey of problems in combinatorial number theory*, Ann. Discrete Math. 6 (1980), 89–115, p. 92.
- **Erdős Problems #169**: [erdosproblems.com/169](https://www.erdosproblems.com/169).
- **google-deepmind/formal-conjectures**: `FormalConjectures/ErdosProblems/169.lean` and `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`.

## 9. Related Formalizations

- `PALOMAR-2026-12-14-000016` — Conditional Lean 4 formalizations of finiteness (`erdos_169.variants.finite_extremal_sums`) and uniform tail bounds (`erdos_169.variants.uniform_tail`) assuming Erdős Problem 3 (does not address `erdos_169.lower_bound`).
- `PALOMAR-2026-12-21-000026` — Computational lower bound $f(4) > 4.441121944348$ for fixed $k = 4$ (does not address the asymptotic lower bound `erdos_169.lower_bound`).

## 10. Authorship & AI Disclosure

**Author & Maintainer**: 洪浩淼 (Hong Haomiao) (`dumbjack`).

**AI Assistance Disclosure**: Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction. All mathematical claims are mechanically checked by Lean 4 (`v4.36.0`) and Mathlib; no independent human peer review of the formal proof is claimed.

## 11. License

Licensed under the Apache License, Version 2.0. See [`LICENSE`](LICENSE) for details.
