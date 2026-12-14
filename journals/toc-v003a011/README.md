# Formalization of Håstad–Wigderson (2007): *The Randomized Communication Complexity of Set Disjointness*

> This formalization is of the published version of the paper — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Paper:** Johan Håstad and Avi Wigderson, *"The Randomized Communication Complexity of Set Disjointness"*, *Theory of Computing*, Vol. 3 (2007), pp. 211–219.
- **DOI / URL:** `10.4086/toc.2007.v003a011` · <https://theoryofcomputing.org/articles/v003a011/>
- **License:** Source paper licensed under `CC-BY-ND-2.0` (<https://creativecommons.org/licenses/by-nd/2.0/>). This Lean 4 formalization is licensed under Apache-2.0.

## Main Results

| Source Result | Lean Declaration | Module |
| :--- | :--- | :--- |
| Theorem 1.1(1) (Full disjointness upper bound) | `Papers.toc_v003a011.thm_1_1_full_upper` | [`IntroBounds.lean`](Papers/toc_v003a011/IntroBounds.lean) |
| Theorem 1.1(1) (Full disjointness lower bound) | `Papers.toc_v003a011.thm_1_1_full_lower` | [`IntroBounds.lean`](Papers/toc_v003a011/IntroBounds.lean) |
| Theorem 1.1(2) ($k$-subset deterministic upper bound) | `Papers.toc_v003a011.thm_1_1_k_upper` | [`IntroBounds.lean`](Papers/toc_v003a011/IntroBounds.lean) |
| Theorem 1.1(2) ($k$-subset deterministic lower bound) | `Papers.toc_v003a011.thm_1_1_k_lower` | [`IntroBounds.lean`](Papers/toc_v003a011/IntroBounds.lean) |
| Theorem 1.2 (Padding self-reduction from $\mathrm{DISJ}^{n_0}$ to $\mathrm{DISJ}^n_k$) | `Papers.toc_v003a011.thm_1_2_reduction` | [`IntroBounds.lean`](Papers/toc_v003a011/IntroBounds.lean) |
| Theorem 1.3 (Public-coin $O(k)$ upper bound) | `Papers.toc_v003a011.thm_1_3` | [`DownwardReduction.lean`](Papers/toc_v003a011/DownwardReduction.lean) |
| Theorem 1.4 (Private-coin $O(k + \log \log n)$ upper bound) | `Papers.toc_v003a011.thm_1_4` | [`NewmanAndPrivate.lean`](Papers/toc_v003a011/NewmanAndPrivate.lean) |
| Theorem 1.5 (Zero-error / Las Vegas $O(k)$ disjoint, $O(k + \log n)$ non-disjoint) | `Papers.toc_v003a011.thm_1_5` | [`LasVegasNotDisjoint.lean`](Papers/toc_v003a011/LasVegasNotDisjoint.lean) |
| Theorem 3.1 (Simultaneous / one-round $O(2^{2k})$ protocol) | `Papers.toc_v003a011.thm_3_1` | [`Simultaneous.lean`](Papers/toc_v003a011/Simultaneous.lean) |
| Lemma 5.1 (Las Vegas $\Omega(\log n)$ expected-communication lower bound for $\mathrm{DISJ}^n_1$) | `Papers.toc_v003a011.lemma_5_1` | [`LasVegas.lean`](Papers/toc_v003a011/LasVegas.lean) |
| Theorem 6.1 (Yao's private-coin $\Omega(\log \log n)$ lower bound) | `Papers.toc_v003a011.thm_6_1` | [`YaoPrivateLB.lean`](Papers/toc_v003a011/YaoPrivateLB.lean) |

## Module Structure

- [`Model.lean`](Papers/toc_v003a011/Model.lean): `KSubset`, `disjK`, `PublicCoinProtocol`, `SimultaneousProtocol`, `PrivateCoinProtocol`, and `LasVegasProtocol`.
- [`IntroBounds.lean`](Papers/toc_v003a011/IntroBounds.lean): Fooling-set bound, full-rank disjointness matrix proof of Theorem 1.1, and padding self-reduction for Theorem 1.2.
- [`Simultaneous.lean`](Papers/toc_v003a011/Simultaneous.lean): Simultaneous randomized protocol and proof of Theorem 3.1.
- [`ChernoffAndPhase.lean`](Papers/toc_v003a011/ChernoffAndPhase.lean): Chernoff bound and single-phase halving tree (`phaseTree`) with miss and heavy-event probability bounds.
- [`DownwardReduction.lean`](Papers/toc_v003a011/DownwardReduction.lean): Multi-phase downward reduction (`downwardTree`) and proof of Theorem 1.3.
- [`NewmanAndPrivate.lean`](Papers/toc_v003a011/NewmanAndPrivate.lean): Newman's theorem (`newman_public_to_private`) and proof of Theorem 1.4.
- [`YaoPrivateLB.lean`](Papers/toc_v003a011/YaoPrivateLB.lean): Non-redundant Boolean function private-coin lower bound (Theorem 6.1).
- [`LasVegas.lean`](Papers/toc_v003a011/LasVegas.lean): Las Vegas $\Omega(\log n)$ lower bound (`lemma_5_1`), Las Vegas protocol tree (`lvTree`), and Markov/intersection lemmas.
- [`LasVegasBounds.lean`](Papers/toc_v003a011/LasVegasBounds.lean): Expected communication bound for disjoint instances (`lvTree_expectedCost_disjoint`).
- [`LasVegasNotDisjoint.lean`](Papers/toc_v003a011/LasVegasNotDisjoint.lean): Expected communication bound for non-disjoint instances and Theorem 1.5 (`thm_1_5`).

## Formalization Notes

1. **Theorem 1.2 (Self-Reduction):** The paper obtains the $\Omega(k)$ randomized lower bound for $\mathrm{DISJ}^n_k$ ($k \le c n$, $c < 1/2$) by padding/reducing from full-universe $\mathrm{DISJ}^{n_0}$ (citing Kalyanasundaram–Schnitger / Razborov for the $\Omega(n_0)$ lower bound on $\mathrm{DISJ}^{n_0}$). We formalize this exact padding reduction (`thm_1_2_reduction`) without axiomatizing the external $\Omega(n_0)$ theorem.
2. **Wording Note (p. 212):** On p. 212, the paper informally refers to "coin-tosses" when discussing private-coin communication cost; our formalization (`PrivateCoinProtocol.worstCost`) measures worst-case communicated bits (`P.tree.depth`), matching the standard model used throughout Sections 4 and 6.
