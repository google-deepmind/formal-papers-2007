# Entanglement in Neutrino Oscillations (`arXiv:0707.4476v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Massimo Blasone, Fabio Dell'Anno, Silvio De Siena, and Fabrizio Illuminati,
*Entanglement in neutrino oscillations* (`arXiv:0707.4476v5`, Europhys. Lett. 85, 50002, 2009),
proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
two minor source-expression discrepancies disproved and sharply repaired in
[Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_0707_4476/Errata.lean).

## Source & Attribution

- **Title**: *Entanglement in neutrino oscillations*
- **Author(s)**: Massimo Blasone, Fabio Dell'Anno, Silvio De Siena, Fabrizio Illuminati
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/0707.4476 (`arXiv:0707.4476v5`); DOI: https://doi.org/10.1209/0295-5075/85/50002; Europhys. Lett. 85, 50002 (2009)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage**: Covers every compiled mathematical definition, identity,
  asymptotic limit, entanglement measure, CP imbalance formula, charged-current entanglement
  transfer scheme, sterile-neutrino non-unitarity extension, and figure-associated claim in
  `EntangOscillations.tex` (up to `\end{document}` at line 876).
  The numerical curves in Figures 1–4 are represented via their exact analytical expressions and
  proved extrema/zeros; note additionally that Figure 1 (`TwoFlavMixEnt.eps.png`) plots a peak
  probability near `0.80` (`S_L(π) ≈ 0.64`) whereas its caption states `sin² θ = 0.314` (which
  gives `sin²(2θ) = 0.861616` and `S_L(π) ≈ 0.4769`).
- **Source discrepancies**: Two compiled mathematical expressions in `EntangOscillations.tex`—the
  scaled dimensionless time definition `T = 2 E t / Δm₁₂²` (repaired to `Δm₁₂² t / (2 E)`) and
  the unqualified "minimum at `T = π`" characterization in Figure 1 (shown to be a strict local
  minimum rather than the global minimum `0` at `T = 0, 2π`, and a global maximum when
  `sin²(2θ) ≤ 1/2`)—are disproved and sharply repaired in [`Errata.lean`](Papers/arxiv_0707_4476/Errata.lean) and
  documented in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_0707_4476.lean`](Papers/arxiv_0707_4476/) — root export module importing all
  submodules below.
- [`Mixing.lean`](Papers/arxiv_0707_4476/Mixing.lean) — PMNS mixing matrix factorization into elementary rotations
  (Eq. 1), `SU(3)` / `SU(2)` membership, unitary flavor evolution `Ũ(t)` (Eq. 3), group law,
  time reversal, Majorana phase invariance, and global energy-shift covariance.
- [`Oscillation.lean`](Papers/arxiv_0707_4476/Oscillation.lean) — orthonormal mass and flavor kets (Eq. 2), transition
  probabilities `P_{ν_α → ν_β}(t)` (Eq. 4), row/column unitarity sum rules, ultra-relativistic
  dispersion bound and `p → ∞` limit, two-flavor oscillation formulas, and CP/T asymmetries with
  the three-flavor Jarlskog invariant (Eq. 14).
- [`MultipartiteEntropy.lean`](Papers/arxiv_0707_4476/MultipartiteEntropy.lean) — subsystem reduced density matrices via
  `TauCeti.QuantumSpin.partialTrace` (Eq. 8), normalized bipartite linear entropy (Eq. 9),
  average linear entropy (Eq. 10), Schmidt purity symmetry, `[0, 1]` bounds, and two-level
  spectral/determinant identities.
- [`SingleModeStates.lean`](Papers/arxiv_0707_4476/SingleModeStates.lean) — single-excitation mode-occupation kets and
  superpositions in `QuantumInformation.QubitSpace`, reduced density matrices, singleton
  eigenvalues, purity, and bipartite/average linear entropies for `N`-mode states.
- [`NeutrinoEntanglement.lean`](Papers/arxiv_0707_4476/NeutrinoEntanglement.lean) — two-flavor Bell-like states (Eq. 7)
  and linear entropy (Eq. 11), three-flavor W-like states (Eq. 5) with tensor CP rank `3` via
  `Matrix.wState`, three-flavor linear entropies (Eqs. 12–13), the sharp `≤ 8 / 9` global
  entanglement bound, and linear-entropy CP imbalances (Eqs. 15–16) with non-vanishing PMNS
  witnesses.
- [`ChargedCurrentTransfer.lean`](Papers/arxiv_0707_4476/ChargedCurrentTransfer.lean) — charged-current weak-interaction
  filter operator and normalized two-mode lepton state (Eqs. 17–18), equal cross-section
  entanglement transfer, unbalanced beam-splitter maximal entanglement condition, and `(3 + k)`
  sterile-neutrino non-unitarity with a `k = 1` witness.
- [`Errata.lean`](Papers/arxiv_0707_4476/Errata.lean) — counterexamples, scale-invariance/extremal disproofs,
  non-vacuity witnesses, and sharp repairs for the two compiled source discrepancies.

## Formalization Notes

All statements below refer to the compiled source `EntangOscillations.tex`
of Massimo Blasone, Fabio Dell'Anno, Silvio De Siena, and Fabrizio Illuminati, *Entanglement in
neutrino oscillations* (`arXiv:0707.4476v5`, Europhys. Lett. 85, 50002, 2009), formalized under
standard Lean axioms in [`Errata.lean`](Papers/arxiv_0707_4476/Errata.lean).

### 1. Scaled Dimensionless Time Definition (`EntangOscillations.tex:415-416, 424, 470`)

- **Compiled statement**: Lines 415–416, the caption of Figure 1 (line 424),
  and line 470 define the scaled, dimensionless time as $T = \frac{2 E t}{\Delta m_{12}^2}$.
- **Discrepancy**: In natural units ($\hbar = c = 1$), $\frac{2 E t}{\Delta m_{12}^2}$ has
  dimensions of $\mathrm{Energy}^{-2}$ rather than being dimensionless, and under natural-unit
  rescaling $(E, m_1, m_2, t) \mapsto (\lambda E, \lambda m_1, \lambda m_2, t / \lambda)$ it
  transforms by $\lambda^{-2} \neq 1$ (`Papers.arxiv_0707_4476.printedScaledTime_scale`,
  `Papers.arxiv_0707_4476.printedScaledTime_not_scaleInvariant`). Moreover, substituting
  $t = \frac{\Delta m_{12}^2}{2E} T$ at $(E, \Delta m_{12}^2) = (1, 1)$ gives ultra-relativistic
  oscillation phase $\frac{\Delta m_{12}^2 t}{4E} = \frac{T}{8}$ (period $8\pi$, with
  $\sin^2(\pi/8) < 1$ at $T = \pi$ and $\sin^2(\pi/4) = 1/2 \neq 0$ at $T = 2\pi$, proved in
  `Papers.arxiv_0707_4476.printedScaledTime_pi_phase_ne`), contradicting the $2\pi$-periodic
  curves in Figures 1–4.
- **Sharp repair**: The dimensionless scaled time is the reciprocal
  $T = \frac{\Delta m_{12}^2 t}{2 E}$ (`Papers.arxiv_0707_4476.repairedScaledTime`), which is
  scale-invariant (`Papers.arxiv_0707_4476.repairedScaledTime_scaleInvariant`), relates directly
  to the ultra-relativistic oscillation phase $\frac{\Delta m_{12}^2 t}{4E} = \frac{T}{2}$
  (`Papers.arxiv_0707_4476.ultraRelApproxPhase_eq_repairedScaledTime_div_two`), yields
  $P_{\nu_e \to \nu_\mu}(T) = \sin^2(2\theta)\sin^2(T/2)$ with period $2\pi$ and extrema at
  $T = 0, \pi, 2\pi$, and is uniformly approximated by exact relativistic oscillation
  probabilities as $p \to \infty$
  (`Papers.arxiv_0707_4476.abs_twoFlavor_transitionProb_sub_scaledTwoFlavorProb_le`,
  `Papers.arxiv_0707_4476.tendsto_twoFlavor_transitionProb_sub_scaledTwoFlavorProb`).

### 2. Local versus Global Minimum at $T = \pi$ (`EntangOscillations.tex:425-426, 435-438`)

- **Compiled statement**: Discussing Figure 1 with $\sin^2\theta = 0.314$,
  lines 435–438 state that entanglement is maximal at $P_{\nu_e \to \nu_e} = P_{\nu_e \to \nu_\mu}
  = 0.5$ "and minimum at $T = \pi$."
- **Discrepancy**: For $\sin^2\theta = 0.314$ (`314 / 1000`), one has
  $\sin^2(2\theta) = 53851 / 62500 = 0.861616 > 1/2$, so at $T = \pi$ the linear entropy equals
  $S_{L e}^{(e;\mu)}(\pi) = 465757299 / 976562500 \approx 0.4769 > 0$
  (`Papers.arxiv_0707_4476.scaledTwoFlavorEntropy_pi_of_sin_sq_0314`), strictly larger than the
  global minimum $0$ attained at $T = 0$ and $T = 2\pi$
  (`Papers.arxiv_0707_4476.not_isMinOn_scaledTwoFlavorEntropy_pi_of_sin_sq_0314`). Furthermore, in
  the small-mixing regime $0 < \sin^2(2\theta) \le 1/2$, $T = \pi$ is a global maximum on
  $[0, 2\pi]$ rather than a local minimum
  (`Papers.arxiv_0707_4476.exists_max_scaledTwoFlavorEntropy_of_small_mixing`).
- **Sharp repair**: Whenever $1/2 < \sin^2(2\theta)$ (in particular for $\sin^2\theta = 0.314$),
  there exists a maximal-mixing time $T_m \in (0, \pi)$ where $P_{\nu_e \to \nu_\mu}(T_m) = 1/2$
  and $S_L(T_m) = 1$, and $T = \pi$ is a strict **local minimum** on $(T_m, 2\pi - T_m)$
  (`Papers.arxiv_0707_4476.isLocalMin_scaledTwoFlavorEntropy_at_pi`,
  `Papers.arxiv_0707_4476.isLocalMin_scaledTwoFlavorEntropy_at_pi_of_sin_sq_0314`), while the
  global minimum $0$ on $[0, 2\pi]$ occurs at $T = 0$ and $T = 2\pi$
  (`Papers.arxiv_0707_4476.isMinOn_scaledTwoFlavorEntropy_zero_and_two_pi`).
