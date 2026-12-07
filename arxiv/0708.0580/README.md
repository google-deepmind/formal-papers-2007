# Efficient Divide-and-Conquer Implementations Of Symmetric FSAs (`arXiv:0708.0580`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes all definitions, lemmas, claims, propositions, and theorems of David
Pritchard, *Efficient Divide-and-Conquer Implementations Of Symmetric FSAs* (`arXiv:0708.0580`),
in Lean 4 (`v4.36.0`) unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Efficient Divide-and-Conquer Implementations Of Symmetric FSAs*
- **Author(s)**: David Pritchard
- **Copyright**: Copyright © 2007 David Pritchard (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0708.0580 (`arXiv:0708.0580v3`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

A deterministic finite-state automaton with output (FSA) reads input symbols sequentially from a
string $w \in \Sigma^+$ and outputs $\nu_{\mathcal{A}}(w) = \beta(f_w(q_0))$. A divide-and-conquer
automaton (DCA) maps each symbol via $\alpha : \Sigma \to Q$, repeatedly combines adjacent states
via $c : Q \times Q \to Q$ along any binary parenthesization of $w$, and applies $\beta : Q \to O$,
requiring the resulting output to be uniquely determined across all parenthesizations.

While any $n$-state FSA can be simulated by a DCA on $Q^Q$ (Theorem 5) and this $n^n$ blowup is
sharp in general (Proposition 14), Pritchard proves that every *symmetric* (permutation-invariant)
FSA admits an equivalent DCA with at most $|Q|$ states (Theorem 7).

The formalization directly reuses `TauCeti.DFAO` from `TauCeti.Computability.DFAO` as the
canonical carrier for FSAs with multi-valued output, and includes a complete, self-contained proof
of Dénes's 1966 three-generator theorem for the full transformation semigroup on `Fin n`.

## Modules

- `Papers/arxiv_0708_0580/Defs.lean`: Core definitions of nonempty strings $\Sigma^+$, FSAs
  (`TauCeti.DFAO`), DCAs, reachable-state sets $\chi_{\mathcal{A}'}$, singleton unwrapping
  `theMember`, computed functions $\nu_{\mathcal{A}}$ and $\nu_{\mathcal{A}'}$, symmetry,
  accessibility, distinguishability, equivalence, and minimality (Definitions 1–4, 6, 8–9, 11).
- `Papers/arxiv_0708_0580/Compose.lean`: Functional-composition DCA construction
  (`FSA.toComposeDCA`, Theorem 5 / `thm:compose`) and the sequential FSA converse
  (`DCA.toSequentialFSA`, `main.tex:271-273`).
- `Papers/arxiv_0708_0580/Symmetric.lean`: FSA minimization (`FSA.exists_minimal_equiv`,
  `FSA.IsMinimal.isAccessible`, `FSA.IsMinimal.isDistinguishable`), Commutativity Lemma
  (Lemma 10 / `lemma:ma`), representative-string interchangeability (Claim 12 / `claim:key`),
  singleton correctness of the constructed DCA (Claim 13 / `claim:final`), the main theorem
  for symmetric FSAs (Theorem 7 / `thm:main`), and the Footnote 1 counterexample and repair.
- `Papers/arxiv_0708_0580/LowerBound.lean`: Self-contained proof of Dénes's three-generator
  theorem (`exists_nonemptyWord_evalWord_denesFSA`) and the $n^n$ DCA state-space lower bound
  (Proposition 14).
- `Papers/arxiv_0708_0580/Witnesses.lean`: Non-degenerate intended-domain non-vacuity and
  sharpness witnesses (`mod3CountFSA_joint_witness`, `denesFSA_two_witness`).
- `Papers/arxiv_0708_0580.lean`: Root export module.

## Result Correspondence (`main.tex`)

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_0708_0580.*`) |
| :--- | :--- |
| Definition 1 (FSA, `L123-124`) | `FSA` (`TauCeti.DFAO`), `FSA.transition`, `FSA.evalWord` |
| Definition 2 (FSA computation, `L141-143`) | `FSA.computes` |
| Definition 3 (DCA, `L176-192`, `eq:dca`, `eq:kobe`) | `PreDCA`, `PreDCA.chi`, `PreDCA.chi_of_two_le_length`, `PreDCA.IsDCA`, `PreDCA.isDCA_iff_encard_eq_one`, `DCA` |
| Definition 4 (DCA computation, `L200-205`, `eq:qe`) | `theMember`, `DCA.computes` |
| Theorem 5 (`thm:compose`, `L262-269`) | `FSA.toComposeDCA`, `exists_dca_equiv_fsa`, `exists_dca_equiv_fsa_card` |
| Converse remark (`L271-273`) | `DCA.toSequentialFSA`, `exists_fsa_equiv_dca` |
| Definition 6 (Symmetric, `L278-281`) | `FSA.IsSymmetric`, `DCA.IsSymmetric` |
| Theorem 7 (`thm:main`, `L286-290`, `L430-442`) | `exists_dca_equiv_symmetric_fsa` |
| Definition 8 (Accessible, `L307-311`) | `FSA.IsAccessibleState`, `FSA.IsAccessible` |
| Definition 9 (Distinguishable, `L313-318`) | `FSA.AreDistinguishable`, `FSA.IsDistinguishable` |
| Lemma 10 (`lemma:ma`, Commutativity Lemma, `L323-326`) | `commutativity_lemma`, `commutativity_lemma_transition` |
| Definition 11 (Equivalence & Minimality, `L331-334`) | `FSA.Equiv`, `FSA.EquivDCA`, `DCA.Equiv`, `FSA.IsMinimal` |
| Minimization properties (`L336-346`) | `FSA.IsMinimal.isAccessible`, `FSA.IsMinimal.isDistinguishable`, `FSA.exists_minimal_equiv` |
| Claim 12 (`claim:key`, `L390-398`) | `evalWord_eq_evalWord_rep` |
| Construction (`L400-407`) | `symmetricPreDCA`, `symmetricDCA`, `symmetricDCA_computes` |
| Claim 13 (`claim:final`, `L409-427`) | `chi_symmetricPreDCA`, `claim_final` |
| Dénes's theorem (`Denes66`, `L456-458`) | `denesGen`, `denesFSA`, `exists_nonemptyWord_evalWord_denesFSA` |
| Proposition 14 (`L449-491`) | `denesFSA_dca_state_lower_bound`, `exists_fsa_dca_state_lower_bound` |

## Formalization Notes

- **Footnote 1 (`main.tex:337-341`, `arXiv:0708.0580`) — converse of accessibility and
  distinguishability under $\Sigma^+$ vs. $\Sigma^*$ equivalence**: Footnote 1 remarks that
  "any accessible, distinguishable FSA is minimal," citing Hopcroft–Ullman `[HU79]`. Under
  Definitions 2 and 11, where $\nu_{\mathcal{A}}$ is defined only on nonempty strings
  $\Sigma^+$, this converse does not hold in general: an accessible, distinguishable two-state
  FSA whose initial state has a different output from its unique post-transition state (and is
  never re-entered on nonempty words) computes the same function on $\Sigma^+$ as a one-state
  FSA (`Papers.arxiv_0708_0580.not_isMinimal_of_isAccessible_isDistinguishable`). The converse
  does hold under $\Sigma^*$-equivalence (comparing outputs on all strings including the empty
  string, matching `[HU79]`), formalized unconditionally in
  `Papers.arxiv_0708_0580.FSA.isMinimalAllWords_of_isAccessible_isDistinguishable`. None of the
  numbered results in `arXiv:0708.0580` depend on Footnote 1: Theorem 7 uses only the forward
  direction (every minimal FSA is accessible and distinguishable), which holds under
  $\Sigma^+$-equivalence and is proved unconditionally.
