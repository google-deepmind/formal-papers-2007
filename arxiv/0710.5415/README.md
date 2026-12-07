# Formalization of `arXiv:0710.5415`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Generating functions for borders** by Jan Snellman.

## Formalization Notes

The notes below record six typographical and indexing discrepancies identified in the compiled LaTeX
source `borderv3.tex` (`arXiv:0710.5415v2`),
together with their formal counterexamples on the paper's canonical monomial and power-series
carriers and the corresponding amended statements proved in `Papers/arxiv_0710_5415/`.

---

### 1. Omitted `\partial` in the Border-Divisibility Characterization (Section 2, Lemma 3(c))

- **Source location**: `borderv3.tex` (`arXiv:0710.5415v2`), Section 2, Lemma 3(c), citing Kehrein
  and Kreuzer, *Characterizations of border bases*, J. Pure Appl. Algebra 196 (2005), Proposition
  4.2.
- **Note**: Lemma 3(c) is printed as *"A term $t \in T([n])$ is divisible by a term in
  $\mathcal{O}$ iff $t \in T([n]) \setminus \mathcal{O}$"*, omitting $\partial$ before the first
  $\mathcal{O}$. Because every nonempty order ideal $\mathcal{O}$ contains $1 = x^0$, every term in
  $T([n])$ — including $1 \in \mathcal{O}$ itself — is divisible by $1 \in \mathcal{O}$. The cited
  result of Kehrein and Kreuzer characterizes $T([n]) \setminus \mathcal{O}$ as the set of terms
  divisible by a term in the border $\partial \mathcal{O}$.
- **Formal counterexample**:
  `Papers.arxiv_0710_5415.not_forall_exists_mem_le_iff_notMem_ex311`
  (`Papers/arxiv_0710_5415/BorderProperties.lean`), evaluated on the paper's five-element order
  ideal `Papers.arxiv_0710_5415.ex311OrderIdeal`
  ($\mathcal{O} = \{1, x_1, x_1^2, x_2, x_2^2\}$) at $t = 1$ (`0`).
- **Formalized statement**:
  `Papers.arxiv_0710_5415.mem_compl_iff_exists_border_le`
  (`Papers/arxiv_0710_5415/BorderProperties.lean`) and `LowerSet.notMem_iff_exists_border_le`
  (`PaperLib/RingTheory/Groebner/BorderOrderIdeal.lean`).

---

### 2. Redundant Bound $c \le a + 2$ in the $2 \times 2$ Grid Summary (Subsection 3.1, Remark 10)

- **Source location**: `borderv3.tex` (`arXiv:0710.5415v2`), Subsection 3.1, Remark 10 (also
  invoked at Lemma 21).
- **Note**: Summarizing the $2 \times 2$ index square $\binom{b \;\; c}{a \;\; a+1}$ from the
  inductive step of Lemma 9, Remark 10 states: *"We know that
  $c = 1 + \min(b, a + 1)$ and that $c \le a + 2$. It follows that $c = b + 1$."* Because
  $1 + \min(b, a + 1) \le 1 + (a + 1) = a + 2$ holds automatically for all $a, b \in \mathbb{N}$,
  those two hypotheses do not force $c = b + 1$ when $b > a + 1$ (e.g. $(a, b, c) = (0, 2, 2)$). In
  the proof of Lemma 9, subadditivity (Lemma 5(b)) actually bounds
  the left column by $b = \mathrm{ind}_{\mathcal{O}}(i, j) \le 1 + \mathrm{ind}_{\mathcal{O}}(i, j-1)
  = a + 1$, which implies $\min(b, a + 1) = b$ and hence $c = b + 1$.
- **Formal counterexample**:
  `Papers.arxiv_0710_5415.exists_counterexample_eq_one_add_min_le_add_two` and
  `Papers.arxiv_0710_5415.not_forall_eq_add_one_of_eq_one_add_min_of_le_add_two`
  (`Papers/arxiv_0710_5415/YoungEncoding.lean`).
- **Formalized statement**:
  `Papers.arxiv_0710_5415.eq_add_one_of_eq_one_add_min_of_le`
  (`Papers/arxiv_0710_5415/YoungEncoding.lean`).

---

### 3. Coefficient Sum in Eq. (7) and Third-Sum Indices in Eq. (8) (Subsection 3.1, Theorem 11)

- **Source location**: `borderv3.tex` (`arXiv:0710.5415v2`), Subsection 3.1, Theorem 11, Eq. (7)
  and Eq. (8).
- **Note**:
  1. In Eq. (7), $P_2(y_1, y_2; 1, 1; b)$ is printed as
     $\sum_{i_1=0}^\infty \sum_{i_2=0}^\infty (i_1 + i_2 b) y_1^{i_1} y_2^{i_2}$, omitting the `$+$`
     sign in $i_1 + i_2 + b$ (whereas Definition 12 and Theorem 13
     at $a_1 = a_2 = 1$ define the coefficient as $i_1 + i_2 + b$, matching the rational closed form
     in Eq. (7); compare also the proof of Theorem 13 where $a_1 \alpha_1 + b$ is
     similarly printed as $a_1 \alpha_1 b$). At $b = 1$, the series with coefficient $i_1 + i_2 b$
     has constant term $0$, whereas $\frac{1 - y_1 y_2}{(1 - y_1)^2 (1 - y_2)^2}$ has constant term
     $1$.
  2. In Eq. (8), the third summand (representing points $(m + k, i)$ to
     the right of, and not above, the bounding rectangle $B = [0, m-1] \times [0, \lambda_1 - 1]$) is
     printed as $\sum_{i=0}^{\lambda_1 - 1} y_1^m y_2^j P_1(y_1; 1; \mathrm{ind}_{\mathcal{O}}(i,
     \lambda_1 - 1))$, with unbound variable $y_2^j$ in place of $y_2^i$ and index argument
     $(i, \lambda_1 - 1)$ in place of $(m, i)$. Even after replacing $y_2^j$ by $y_2^i$, for the
     partition $\lambda = (3, 1)$ ($\mathcal{O} = \{1, x_2, x_2^2, x_1\}$, $m = 2$, $\lambda_1 = 3$),
     using $\mathrm{ind}_{\mathcal{O}}(i, \lambda_1 - 1)$ at $i = 0$ evaluates
     $\mathrm{ind}_{\mathcal{O}}(0, 2) = 0$ (since $x_2^2 \in \mathcal{O}$), giving coefficient $0$
     at $y_1^2$ whereas $\mathrm{ind}_{\mathcal{O}}(2, 0) = 1$.
- **Formal counterexamples**:
  - `Papers.arxiv_0710_5415.printedP2Series_ne_affineSeries_fin_two` and
    `Papers.arxiv_0710_5415.printedP2Series_ne_affineSeries`
    (`Papers/arxiv_0710_5415/AffineDerivative.lean`).
  - `Papers.arxiv_0710_5415.printedIndDim2ThirdSum_counterexample_partition31` on
    `Papers.arxiv_0710_5415.partition31YoungDiagram` (`Papers/arxiv_0710_5415/DimensionTwo.lean`).
- **Amended statements**:
  `Papers.arxiv_0710_5415.affineSeries_fin_two` (`Papers/arxiv_0710_5415/AffineDerivative.lean`),
  `Papers.arxiv_0710_5415.indSeries_orderIdealOfYoungDiagram_eq`,
  `Papers.arxiv_0710_5415.indSeries_orderIdealOfYoungDiagram_eq_rename`,
  `Papers.arxiv_0710_5415.indSeries_orderIdealOfYoungDiagram_eq_inv`, and
  `Papers.arxiv_0710_5415.indSeries_eq_of_finite_fin_two`
  (`Papers/arxiv_0710_5415/DimensionTwo.lean`).

---

### 4. Reversed Set Difference $I = \mathcal{O} \setminus T([n])$ in Theorem 14(i) (Subsection 3.2)

- **Source location**: `borderv3.tex` (`arXiv:0710.5415v2`), Subsection 3.2, Theorem 14(i).
- **Note**: Theorem 14(i) defines the complement of $\mathcal{O} \subset T([n])$ as
  $I = \mathcal{O} \setminus T([n])$ rather than $I = T([n]) \setminus \mathcal{O}$ (compare the
  proof of Lemma 21, which writes $I = T([n]) \setminus \mathcal{O}$). Since $\mathcal{O} \subseteq
  T([n])$, the literal difference $\mathcal{O} \setminus T([n])$ is always empty, so for every
  proper order ideal $\mathcal{O} \subsetneq T([n])$ it omits all exterior monomials and admits no
  cone partition with $S_j = [n]$ in Theorem 14(ii).
- **Formal counterexample**:
  `Papers.arxiv_0710_5415.sdiff_univ_ex311OrderIdeal_counterexample`
  (`Papers/arxiv_0710_5415/AdmissibleCones.lean`).
- **Amended statements**:
  `Papers.arxiv_0710_5415.termSet_univ_add_compl_subset`,
  `Papers.arxiv_0710_5415.finite_minimalExponents_compl`,
  `Papers.arxiv_0710_5415.eq_minimalExponents_compl_iff`, and
  `Papers.arxiv_0710_5415.exists_riquier_conePartition_compl`
  (`Papers/arxiv_0710_5415/AdmissibleCones.lean`), backed by
  `UpperSet.finite_minimalExponents` and `UpperSet.exists_riquier_conePartition`
  (`PaperLib/RingTheory/Groebner/RiquierCone.lean`).

---

### 5. Omitted Interior Singletons in the Theorem 11 Decomposition of Example 19 (Subsection 3.2)

- **Source location**: `borderv3.tex` (`arXiv:0710.5415v2`), Subsection 3.2, Example 19.
- **Note**: Illustrating Theorem 11 on $\mathcal{O} = \{1, x_1, x_1^2, x_2, x_2^2\}$, Example 19
  displays
  $I = x_2^3 T(\{2\}) \cup x_1 x_2^3 T(\{2\}) \cup x_1^2 x_2^3 T(\{2\}) \cup x_1^3 x_2^3 T(\{1, 2\})
  \cup x_1^3 x_2^2 T(\{1\}) \cup x_1^3 x_2 T(\{1\}) \cup x_1^3 T(\{1\})$, listing the $7$ cones from
  the first three regions of Theorem 11 while omitting the $4$ singleton cones
  $x_1 x_2 T(\emptyset)$, $x_1^2 x_2 T(\emptyset)$, $x_1 x_2^2 T(\emptyset)$, and
  $x_1^2 x_2^2 T(\emptyset)$ inside $B \setminus \mathcal{O}$ (the fourth sum of Eq. (8);
  note also the opening paragraph of Example 19, which observes that any admissible decomposition
  must include $x_1 x_2$ as a singleton).
- **Formal counterexample**:
  `Papers.arxiv_0710_5415.not_isExponentConePartition_ex311PrintedSevenCone`
  (`Papers/arxiv_0710_5415/AdmissibleCones.lean`), showing `pairExp 1 1 ∉ ex311OrderIdeal` is
  missed by all $7$ listed cones.
- **Amended statements**:
  `Papers.arxiv_0710_5415.indSeries_expandedBoundingBox_fin_two_eq`
  (`Papers/arxiv_0710_5415/HigherDimensions.lean`, recovering the four-region decomposition
  including all $4$ interior singletons on `ex311YoungDiagram`) and the economic $5$-cone
  decomposition `Papers.arxiv_0710_5415.isAdmissibleConeFamily_ex311FiveCone` /
  `Papers.arxiv_0710_5415.indSeries_ex311OrderIdeal_eq_fiveConeSum`
  (`Papers/arxiv_0710_5415/AdmissibleCones.lean`).

---

### 6. Omitted $\boldsymbol{y}^{\boldsymbol{u}}$ Shift and $\overline{\partial B}$ vs. Expanded Bounding Box in Theorem 23 (Subsection 3.2, Eq. (19))

- **Source location**: `borderv3.tex` (`arXiv:0710.5415v2`), Subsection 3.2, Theorem 23, Eq. (19).
- **Note**: Theorem 23 sets $f(\boldsymbol{u}) = \mathrm{free}_{\overline{\partial
  B}}(\boldsymbol{u})$ for $\boldsymbol{u} \in \overline{\partial B}$ and writes
  $\mathrm{Ind}_{\mathcal{O}}(y_1, \dots, y_n) = \sum_{\boldsymbol{u} \in \overline{\partial B}}
  P_{\# f(\boldsymbol{u})}(\{y_i: i \in f(\boldsymbol{u})\}; 1, \dots, 1;
  \mathrm{ind}_{\mathcal{O}}(\boldsymbol{u}))$:
  1. Comparing with Lemma 18 (Eq. (15)), the summand omits the monomial
     shift $\boldsymbol{y}^{\boldsymbol{u}}$ (`MvPowerSeries.monomial u 1`). Without
     $\boldsymbol{y}^{\boldsymbol{u}}$, every summand with $\boldsymbol{u} \notin \mathcal{O}$
     contributes $\mathrm{ind}_{\mathcal{O}}(\boldsymbol{u}) \ge 1$ to the constant term, whereas
     $\mathrm{Ind}_{\mathcal{O}}(0, \dots, 0) = \mathrm{ind}_{\mathcal{O}}(1) = 0$.
  2. For $n \ge 2$, the closed border $\overline{\partial B} = B \cup \partial B$ of the bounding
     box $B = \prod_{i=1}^n [0, m_i]$ consists only of points with *at most one* coordinate equal to
     $m_i + 1$, omitting the outer corner $(m_1 + 1, \dots, m_n + 1)$ (as well as all faces where two
     or more coordinates equal $m_i + 1$) and giving $\mathrm{free}_{\overline{\partial B}}(m + e_k)
     = [n]$ at all $n$ distinct border points $m + e_1, \dots, m + e_n \in \partial B$. Thus even
     after restoring $\boldsymbol{y}^{\boldsymbol{u}}$, summing over $\overline{\partial B}$ on
     `ex311OrderIdeal` ($n = 2$, $m = (2, 2)$) double-counts $y_1^3 y_2^3$ from both $(3, 2)$ and
     $(2, 3)$, producing coefficient $8$ instead of $\mathrm{ind}_{\mathcal{O}}(3, 3) = 4$. Replacing
     $\overline{\partial B}$ by the unit-expanded bounding box
     $\widehat{B} = \prod_{i=1}^n [0, m_i + 1]$ (`O.expandedBoundingBox`, which coincides with
     $\overline{\partial B}$ when $n \le 1$) yields a disjoint admissible cone partition of
     $T([n])$ with unique full-dimensional apex $(m_1 + 1, \dots, m_n + 1)$, specializing at $n = 2$
     to Theorem 11 (as stated in Remark 24(1)) and leaving the second assertion of Theorem
     23 — polynomiality of $\mathrm{Ind}_{\mathcal{O}}(y_1, \dots, y_n) \prod_{i=1}^n (1 - y_i)^2$ —
     unchanged.
- **Formal counterexamples**:
  - `Papers.arxiv_0710_5415.printedUnshiftedClosedBorderSum_ne_indSeries_ex311`
    (`Papers/arxiv_0710_5415/HigherDimensions.lean`) for the unshifted sum.
  - `Papers.arxiv_0710_5415.notMem_closedBorder_boundingBox_outerCorner_of_two_le` and
    `Papers.arxiv_0710_5415.freeDirections_closedBorder_boundingBox_eq_univ`
    (`Papers/arxiv_0710_5415/BoundingBox.lean`), together with
    `Papers.arxiv_0710_5415.shiftedClosedBorderSum_ne_indSeries_ex311`
    (`Papers/arxiv_0710_5415/HigherDimensions.lean`), for the $\boldsymbol{y}^{\boldsymbol{u}}$-shifted
    sum over $\overline{\partial B}$ in dimension $n \ge 2$.
- **Amended statements**:
  `Papers.arxiv_0710_5415.indSeries_eq_sum_expandedBoundingBox`,
  `Papers.arxiv_0710_5415.indSeries_eq_sum_expandedBoundingBox_sdiff`, and
  `Papers.arxiv_0710_5415.exists_mvPolynomial_indSeries_mul_prod_one_sub_sq`
  (`Papers/arxiv_0710_5415/HigherDimensions.lean`), alongside
  `Papers.arxiv_0710_5415.closedBorder_boundingBox_eq_expandedBoundingBox_of_le_one`
  (`Papers/arxiv_0710_5415/BoundingBox.lean`).

## Source & Attribution

- **Title**: Generating functions for borders
- **Author**: Jan Snellman (Department of Mathematics, Linköping University)
- **Source**: [arXiv:0710.5415](https://arxiv.org/abs/0710.5415) (`v3`, `borderv3.tex`, as recorded in `SOURCE_LICENSE.txt`)
- **Journal Reference & DOI**: *Journal of Difference Equations and Applications*, vol. 32, issue 8 (2026), [https://doi.org/10.1080/10236198.2026.2677520](https://doi.org/10.1080/10236198.2026.2677520)
- **Copyright**: Copyright © 2007–2026 Jan Snellman (retained under the source license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [License Deed](https://creativecommons.org/licenses/by/4.0/) | [Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: In accordance with Section 5 of the CC BY 4.0 legal code, the source work and this adapted formalization are provided as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_0710_5415.lean` and `Papers/arxiv_0710_5415/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source paper.
- **Non-Endorsement**: Neither the original author nor the licensors endorse this adapted work or its maintainers.

## Scope

This formalization covers all definitions, lemmas, theorems, remarks, equations, and worked examples in Sections 2 and 3 of `borderv3.tex` (`arXiv:0710.5415v2`):

1. **Borders and border indices of order ideals** (Section 2): power-product monoids `T([n]) ≅ (Fin n →₀ ℕ)` and variable-restricted slices `T(S)`, `T(S)_a`, `T(S)_{< a}`; order ideals `LowerSet (Fin n →₀ ℕ)`, borders `∂O`, closed borders, and higher borders `∂^k O`; Kehrein–Kreuzer degree-slice difference, disjoint-union, and border-divisibility characterizations; the border index `O.borderIndex`, minimal-degree factorization, subadditivity, finite-variable `Finset.inf'` step recursion, and the complete `8 × 8` border-index table for `O = {1, x_1, x_1^2, x_2, x_2^2}`.
2. **Affine-weight power series and formal binomial derivative** (Subsection 3.1, Eq. (7); Subsection 3.2, Definition 12, Theorem 13, Eq. (12)): affine-weight formal power series `affineSeries` (`P_n(x; a; b)`), subset restrictions `affineSubseries`, polynomial numerator after clearing `∏_{i=1}^n (1 - x_i)^2` (`affineNumeratorPoly`, `affineSubseriesNumeratorPoly`), rational closed forms, formal binomial partial-derivative identity `(∂/∂t)(t^b ∏ (1 - t^{a_i} x_i)^{-1})|_{t=1}` via `evalAuxZero`, and explicit low-dimensional formulas for `n = 0, 1, 2`.
3. **Two-dimensional Young-diagram encoding and generating series** (Section 3, Definition 8, Eq. (5); Subsection 3.1, Eq. (6)–Theorem 11): multivariate formal power series `indSeries O` in `MvPowerSeries (Fin n) ℚ`; order isomorphism between `YoungDiagram` (and integer partitions `Nat.Partition`) and finite order ideals in `Fin 2 →₀ ℕ`; minimal bounding rectangle `[0, m - 1] × [0, r_0 - 1]`; linear border-index growth outside the bounding rectangle; four-region closed-form generating series; and polynomiality after multiplying by `(1 - y_1)^2 (1 - y_2)^2`.
4. **Riquier–Janet cone partitions, bounding boxes, and higher dimensions** (Subsection 3.2, Eq. (13)–Theorem 23, Remark 24): Dickson minimal monomial generating sets (`UpperSet.minimalExponents`) and Riquier–Janet disjoint variable-cone decompositions with a unique full-dimensional cone (`UpperSet.exists_riquier_conePartition`); admissible cone families (`IsAdmissibleConeFamily`), generating-series summation, concrete `4`-, `5`-, `7`-cone analyses and singleton necessity of `x_1 x_2` on `ex311OrderIdeal`; minimal bounding boxes and extreme corners (`LowerSet.extremeCorner`, `LowerSet.boundingBox`), linear growth of `O.borderIndex` past `O.extremeCorner`; canonical generating-function identities over the unit-expanded bounding box `O.expandedBoundingBox` with `O.expandedBoundingBox.freeDirections`; and unconditional polynomiality of `indSeries O * ∏_{i=1}^n (1 - y_i)^2` in `MvPolynomial (Fin n) ℚ`.

Every declaration in `Papers.arxiv_0710_5415` and its supporting order-ideal and Riquier–Janet cone infrastructure in `PaperLib.RingTheory.Groebner.BorderOrderIdeal` and `PaperLib.RingTheory.Groebner.RiquierCone` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem`s, and zero open-conjecture hypotheses. Routine standing conventions of border-basis theory (such as nonemptiness `1 ∈ O` when taking minimum-degree decompositions or non-empty partition encodings `μ ≠ ⊥`) are made explicit in theorem signatures, while typographical and indexing discrepancies in `borderv3.tex` are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module and Source Map

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 Definitions 1, 2, 4 & Lemmas 3, 5, 6 (Eq. (3)) | `Papers/arxiv_0710_5415/BorderProperties.lean`, `PaperLib/RingTheory/Groebner/BorderOrderIdeal.lean` | `termSet`, `termSlice`, `termSublevel`, `pairExp`, `LowerSet.border`, `LowerSet.closedBorder`, `LowerSet.iteratedBorder`, `LowerSet.iteratedClosedBorder`, `iteratedBorder_eq_termSlice_sdiff`, `iteratedClosedBorder_disjoint_biUnion`, `univ_disjoint_iUnion_iteratedBorder`, `mem_compl_iff_exists_border_le`, `LowerSet.borderIndex`, `kehrein_isLeast_borderIndex`, `kehrein_borderIndex_add_le`, `borderIndex_eq_inf'_of_notMem`, `borderIndex_rec_ite` |
| Section 2 Example 7 | `Papers/arxiv_0710_5415/BorderProperties.lean` | `ex311Finset`, `ex311OrderIdeal`, `borderIndex_ex311OrderIdeal_pairExp`, `ex311Matrix`, `ex311Matrix_eq_printed`, `not_forall_exists_mem_le_iff_notMem_ex311`, `ex311_x1Cube_not_dvd_x1` |
| Subsection 3.2 Definition 12 & Theorem 13 (Eqs. (9)–(11)) | `Papers/arxiv_0710_5415/AffineSeries.lean` | `affineSeries`, `affineSeries_zero`, `affineSubseries`, `affineNumeratorPoly`, `affineSeries_mul_prod_one_sub_sq`, `affineSeries_eq_prod_inv_sq_mul`, `affineSeries_ones_eq`, `affineSubseriesNumeratorPoly`, `affineSubseries_mul_prod_one_sub_sq`, `monomial_mul_affineSubseries_mul_prod_one_sub_sq` |
| Subsection 3.2 Eq. (12) & Subsection 3.1 Eq. (7) | `Papers/arxiv_0710_5415/AffineDerivative.lean` | `evalAuxZero`, `evalAuxZero_pderiv_formalBinom_mul_prod_inv`, `affineSeries_fin_one_weight`, `affineSeries_fin_one`, `affineSubseries_singleton_eq_inv`, `affineSeries_fin_two`, `printedP2Series`, `printedP2Series_ne_affineSeries_fin_two`, `printedP2Series_ne_affineSeries` |
| Section 3 Definition 8 (Eq. (5)), Subsection 3.1 (Eq. (6), Lemma 9, Remark 10) | `Papers/arxiv_0710_5415/YoungEncoding.lean` | `indSeries`, `pairExpOrderIso`, `orderIdealOfYoungDiagram`, `orderIdealOfPartition`, `youngDiagramOrderIsoFiniteOrderIdeal`, `isLeast_boundingRectangle_orderIdealOfYoungDiagram`, `ex311YoungDiagram`, `borderIndex_pairExp_add_left_of_gt`, `borderIndex_pairExp_add_right_of_gt`, `borderIndex_pairExp_add_add_of_gt`, `eq_add_one_of_eq_one_add_min_of_le`, `exists_counterexample_eq_one_add_min_le_add_two`, `not_forall_eq_add_one_of_eq_one_add_min_of_le_add_two` |
| Subsection 3.1 Theorem 11 (Eq. (8)) | `Papers/arxiv_0710_5415/DimensionTwo.lean` | `indSeries_orderIdealOfYoungDiagram_eq`, `indSeries_orderIdealOfYoungDiagram_eq_rename`, `indSeries_orderIdealOfYoungDiagram_eq_inv`, `indSeries_eq_of_finite_fin_two`, `partition31YoungDiagram`, `printedIndDim2Series`, `printedIndDim2ThirdSum_counterexample_partition31`, `exists_mvPolynomial_indSeries_mul_one_sub_sq_fin_two`, `indSeries_eq_mvPolynomial_mul_one_sub_inv_sq_fin_two` |
| Subsection 3.2 Theorem 14, Remark 15, Definition 17, Lemma 18, Example 19, & Remark 24(3) (Eqs. (13)–(15)) | `Papers/arxiv_0710_5415/AdmissibleCones.lean`, `PaperLib/RingTheory/Groebner/RiquierCone.lean` | `UpperSet.minimalExponents`, `UpperSet.exists_riquier_conePartition`, `finite_minimalExponents_compl`, `eq_minimalExponents_compl_iff`, `exists_riquier_conePartition_compl`, `sdiff_univ_ex311OrderIdeal_counterexample`, `IsAdmissibleConeFamily`, `indSeries_eq_sum_of_isAdmissibleConeFamily_univ`, `indSeries_eq_sum_of_isAdmissibleConeFamily_compl`, `not_isAdmissibleConeFamily_ex311FourCone`, `indSeries_ex311OrderIdeal_ne_fourConeSum`, `not_isExponentConePartition_ex311PrintedSevenCone`, `isAdmissibleConeFamily_ex311FiveCone`, `indSeries_ex311OrderIdeal_eq_fiveConeSum`, `exists_singleton_one_one_of_isAdmissibleConeFamily_ex311` |
| Subsection 3.2 Definitions 20 & 22, & Lemma 21 (Eqs. (16)–(18)) | `Papers/arxiv_0710_5415/BoundingBox.lean`, `PaperLib/RingTheory/Groebner/RiquierCone.lean` | `LowerSet.extremeCorner`, `LowerSet.boundingBox`, `LowerSet.expandedBoundingBox`, `LowerSet.freeDirections`, `isLeast_boundingBox_orderIdeal`, `extremeCorner_orderIdealOfYoungDiagram`, `borderIndex_add_eq_of_extremeCorner_le`, `borderIndex_add_eq_of_extremeCorner_lt`, `borderIndex_add_nsmul_single_of_extremeCorner_lt`, `borderIndex_add_eq_of_mem_expandedBoundingBox`, `closedBorder_boundingBox_eq_expandedBoundingBox_of_le_one`, `notMem_closedBorder_boundingBox_outerCorner_of_two_le`, `freeDirections_closedBorder_boundingBox_eq_univ`, `freeDirections_ex311_border_eq_univ`, `freeDirections_closedBorder_ex311_eq_univ` |
| Subsection 3.2 Theorem 23 & Remark 24(1)–(2) (Eq. (19)) | `Papers/arxiv_0710_5415/HigherDimensions.lean` | `isAdmissibleConeFamily_of_conePartition_expandedBoundingBox`, `exists_admissibleConeFamily_expandedBoundingBox_univ`, `exists_admissibleConeFamily_expandedBoundingBox_compl`, `indSeries_eq_sum_expandedBoundingBox`, `indSeries_eq_sum_expandedBoundingBox_sdiff`, `exists_mvPolynomial_indSeries_mul_prod_one_sub_sq`, `indSeries_eq_mvPolynomial_mul_prod_inv_sq`, `printedUnshiftedClosedBorderSum_ne_indSeries_ex311`, `shiftedClosedBorderSum_ne_indSeries_ex311`, `monomial_mul_affineSubseries_expandedBoundingBox_of_mem_boundingBox`, `indSeries_expandedBoundingBox_fin_two_eq` |

## Verification

- Build: `lake build PaperLib.RingTheory.Groebner.BorderOrderIdeal PaperLib.RingTheory.Groebner.RiquierCone`
- Lint: `lake exe runLinter --no-build PaperLib.RingTheory.Groebner.BorderOrderIdeal PaperLib.RingTheory.Groebner.RiquierCone`
- Module system: `lake exe module-system Papers.arxiv_0710_5415 PaperLib.RingTheory.Groebner.BorderOrderIdeal PaperLib.RingTheory.Groebner.RiquierCone`
- Axiom audit:
  - `lake exe axioms --module Papers.arxiv_0710_5415`
  - `lake exe axioms --module PaperLib.RingTheory.Groebner.BorderOrderIdeal`
  - `lake exe axioms --module PaperLib.RingTheory.Groebner.RiquierCone`
