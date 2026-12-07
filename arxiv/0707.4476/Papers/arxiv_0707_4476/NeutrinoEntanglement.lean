module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Blasone, Fabio Dell'Anno, Silvio De
   Siena, Fabrizio Illuminati, "Entanglement in neutrino oscillations", arXiv:0707.4476 (v5),
   https://arxiv.org/abs/0707.4476v5, DOI: https://doi.org/10.1209/0295-5075/85/50002. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0707_4476.Oscillation
public import Papers.arxiv_0707_4476.SingleModeStates
public import PaperLib.LinearAlgebra.TensorProduct.WStateRank

/-!
# Entanglement in Two-Flavor and Three-Flavor Neutrino Oscillations

This module formalizes the two-flavor Bell-like and three-flavor W-like mode-entangled neutrino
states, their bipartite and average linear entropies, W-state tensor CP rank characterization,
and linear-entropy CP violation imbalances from Blasone, Dell'Anno, De Siena, and Illuminati,
*Entanglement in neutrino oscillations* (`arXiv:0707.4476v5`, Europhys. Lett. 85, 50002, 2009),
under standard Lean axioms:

* **Two-flavor Bell-like states**: `twoFlavorState`, explicit expansion, normalization, exact
  linear entropy `4 * P_{α→0} * P_{α→1}`, trigonometric formula, reduced density matrix
  eigenvalues and determinant identity, zero-time factorization, bounds `[0, 1]`, maximal
  entanglement condition `P₀ = P₁ = 1 / 2`, and Majorana phase invariance.
* **Three-flavor W-like states**: `threeFlavorState`, explicit expansion, normalization,
  three-qubit tensor embedding `qubit3ToTensor` and sharp CP rank `3` characterization,
  bipartite linear entropies across all `(2 : 1)` splits, average linear entropy `(8 / 3) * ∑ P P`,
  sharp `8 / 9` upper bound at equiprobability `1 / 3`, and Majorana phase invariance.
* **Linear-entropy CP imbalances**: `entropyImbalance`, complement symmetry, general `α, γ`
  formula, explicit `{0, 1}`, `{0, 2}`, and vanishing `{1, 2}` channels, time-reversal and
  CP-conjugation invariance of the prefactor, vanishing when `Real.sin δ = 0`, and an explicit
  non-vanishing PMNS witness at `δ = π / 2`.

## Source correspondence

- `EntangOscillations.tex`:
  - Eq. (7), Eq. (11), and Figure 1 (lines 295–313, 372–413, 433–438): `twoFlavorState`,
    `twoFlavorState_expansion`, `isNormalizedState_twoFlavorState`,
    `twoFlavor_bipartiteLinearEntropy_zero`, `twoFlavor_bipartiteLinearEntropy_zero_eq_self`,
    `twoFlavor_bipartiteLinearEntropy_zero_eq_other`, `twoFlavor_bipartiteLinearEntropy_symm`,
    `twoFlavor_avgLinearEntropy_eq`, `twoFlavor_bipartiteLinearEntropy_eq_sin`,
    `twoFlavor_reducedDensityMatrix_eigenvalues`,
    `twoFlavor_bipartiteLinearEntropy_eq_four_mul_det`,
    `twoFlavor_bipartiteLinearEntropy_zero_time`, `twoFlavor_bipartiteLinearEntropy_nonneg`,
    `twoFlavor_bipartiteLinearEntropy_le_one`, `twoFlavor_bipartiteLinearEntropy_eq_one_iff`,
    `twoFlavor_bipartiteLinearEntropy_mul_diagPhaseUnitary`.
  - Eq. (5) and Eqs. (12)–(13) (lines 247–290, 440–464):
    `threeFlavorState`, `threeFlavorState_expansion`, `isNormalizedState_threeFlavorState`,
    `qubit3ToTensor`, `cpRank_qubit3ToTensor_singleModeState_eq_three`,
    `cpRank_qubit3ToTensor_threeFlavorState_eq_three`, `exists_pmns_threeFlavorState_cpRank_three`,
    `threeFlavor_bipartiteLinearEntropy_compl_singleton`,
    `threeFlavor_bipartiteLinearEntropy_zero_one`,
    `threeFlavor_bipartiteLinearEntropy_zero_one_eq_mul_add`,
    `threeFlavor_bipartiteLinearEntropy_zero_two`, `threeFlavor_bipartiteLinearEntropy_one_two`,
    `threeFlavor_avgLinearEntropy_two_one`, `threeFlavor_avgLinearEntropy_one_eq_two_one`,
    `threeFlavor_avgLinearEntropy_two_one_le`,
    `threeFlavor_avgLinearEntropy_two_one_eq_eight_ninths_iff`,
    `threeFlavor_avgLinearEntropy_mul_diagPhaseUnitary`.
  - Eqs. (15)–(16) and Figure 4 (lines 537–570):
    `entropyImbalance`, `entropyImbalance_compl`, `entropyImbalance_compl_singleton`,
    `entropyImbalance_zero_one`, `entropyImbalance_zero_two`, `entropyImbalance_one_two`,
    `entropyImbalance_factor_time_even`, `entropyImbalance_factor_cp_even`,
    `entropyImbalance_eq_zero_of_sin_eq_zero`, `exists_pmns_entropyImbalance_ne_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_0707_4476

open Matrix QuantumInformation
open scoped InnerProductSpace Matrix

/-! ### 1. Two-Flavor Bell-Like States and Linear Entropy -/

/-- The time-evolved two-flavor mode-entangled neutrino state
`|ν_α(t)⟩ = Ũ_{α 0}(t) |1, 0⟩ + Ũ_{α 1}(t) |0, 1⟩` in `QubitSpace 2`. -/
def twoFlavorState (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) (α : Fin 2) : QubitSpace 2 :=
  singleModeState fun β : Fin 2 ↦
    (flavorEvolution (twoFlavorUnitary θ) E t : Matrix (Fin 2) (Fin 2) ℂ) α β

/-- Definitional expansion of `twoFlavorState`. -/
theorem twoFlavorState_def (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) (α : Fin 2) :
    twoFlavorState θ E t α =
      singleModeState fun β : Fin 2 ↦
        (flavorEvolution (twoFlavorUnitary θ) E t : Matrix (Fin 2) (Fin 2) ℂ) α β := by
  rfl

/-- Single-excitation coordinate of `twoFlavorState`. -/
@[simp]
theorem twoFlavorState_ofLp_singleModeBitstring (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ)
    (α β : Fin 2) :
    (twoFlavorState θ E t α).ofLp (singleModeBitstring β) =
      (flavorEvolution (twoFlavorUnitary θ) E t : Matrix (Fin 2) (Fin 2) ℂ) α β := by
  rw [twoFlavorState_def, singleModeState_ofLp_singleModeBitstring]

/-- Explicit Bell-like superposition expansion of `twoFlavorState`. -/
theorem twoFlavorState_expansion (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) (α : Fin 2) :
    twoFlavorState θ E t α =
      (flavorEvolution (twoFlavorUnitary θ) E t : Matrix (Fin 2) (Fin 2) ℂ) α 0 •
          singleModeKet 0 +
        (flavorEvolution (twoFlavorUnitary θ) E t : Matrix (Fin 2) (Fin 2) ℂ) α 1 •
          singleModeKet 1 := by
  rw [twoFlavorState_def, singleModeState_def, Fin.sum_univ_two]

private lemma sum_norm_sq_flavorEvolution_row {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) (α : Fin N) :
    ∑ β : Fin N, ‖(flavorEvolution U E t : Matrix (Fin N) (Fin N) ℂ) α β‖ ^ 2 = 1 := by
  simpa [← transitionProb_eq_normSq_flavorEvolution] using sum_transitionProb_row U E t α

private lemma twoFlavor_sum_transitionProb (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) (α : Fin 2) :
    transitionProb (twoFlavorUnitary θ) E t α 0 +
      transitionProb (twoFlavorUnitary θ) E t α 1 = 1 := by
  simpa [Fin.sum_univ_two] using sum_transitionProb_row (twoFlavorUnitary θ) E t α

/-- The time-evolved two-flavor neutrino state is normalized. -/
theorem isNormalizedState_twoFlavorState (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) (α : Fin 2) :
    IsNormalizedState (twoFlavorState θ E t α) := by
  rw [twoFlavorState_def]
  exact isNormalizedState_singleModeState (sum_norm_sq_flavorEvolution_row _ E t α)

/-- Bipartite linear entropy of `twoFlavorState` across `({0}; {1})` equals `4 * P_{α→0} * P_{α→1}`.
-/
theorem twoFlavor_bipartiteLinearEntropy_zero (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) (α : Fin 2) :
    bipartiteLinearEntropy ({0} : Finset (Fin 2)) (pureStateDensity (twoFlavorState θ E t α)) =
      4 * transitionProb (twoFlavorUnitary θ) E t α 0 *
        transitionProb (twoFlavorUnitary θ) E t α 1 := by
  have hc := sum_norm_sq_flavorEvolution_row (twoFlavorUnitary θ) E t α
  have hsum := twoFlavor_sum_transitionProb θ E t α
  rw [twoFlavorState_def,
    bipartiteLinearEntropy_singleModeState_of_card_eq_one_or_pred (by omega)
      (Or.inl (Finset.card_singleton 0)) hc,
    Finset.sum_singleton, ← transitionProb_eq_normSq_flavorEvolution,
    show 1 - transitionProb (twoFlavorUnitary θ) E t α 0 =
      transitionProb (twoFlavorUnitary θ) E t α 1 by linarith]

/-- Bipartite linear entropy of `twoFlavorState` in terms of `P_{α→0}`. -/
theorem twoFlavor_bipartiteLinearEntropy_zero_eq_self (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ)
    (α : Fin 2) :
    bipartiteLinearEntropy ({0} : Finset (Fin 2)) (pureStateDensity (twoFlavorState θ E t α)) =
      4 * transitionProb (twoFlavorUnitary θ) E t α 0 *
        (1 - transitionProb (twoFlavorUnitary θ) E t α 0) := by
  have hsum := twoFlavor_sum_transitionProb θ E t α
  rw [twoFlavor_bipartiteLinearEntropy_zero,
    show transitionProb (twoFlavorUnitary θ) E t α 1 =
      1 - transitionProb (twoFlavorUnitary θ) E t α 0 by linarith]

/-- Bipartite linear entropy of `twoFlavorState` in terms of `P_{α→1}`. -/
theorem twoFlavor_bipartiteLinearEntropy_zero_eq_other (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ)
    (α : Fin 2) :
    bipartiteLinearEntropy ({0} : Finset (Fin 2)) (pureStateDensity (twoFlavorState θ E t α)) =
      4 * transitionProb (twoFlavorUnitary θ) E t α 1 *
        (1 - transitionProb (twoFlavorUnitary θ) E t α 1) := by
  have hsum := twoFlavor_sum_transitionProb θ E t α
  rw [twoFlavor_bipartiteLinearEntropy_zero,
    show transitionProb (twoFlavorUnitary θ) E t α 0 =
      1 - transitionProb (twoFlavorUnitary θ) E t α 1 by linarith]
  ring

/-- Symmetry of the two-flavor bipartite linear entropy under swapping the two flavor modes. -/
theorem twoFlavor_bipartiteLinearEntropy_symm (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) (α : Fin 2) :
    bipartiteLinearEntropy ({1} : Finset (Fin 2)) (pureStateDensity (twoFlavorState θ E t α)) =
      bipartiteLinearEntropy ({0} : Finset (Fin 2))
        (pureStateDensity (twoFlavorState θ E t α)) := by
  rw [show ({1} : Finset (Fin 2)) = ({0} : Finset (Fin 2))ᶜ by decide,
    ← bipartiteLinearEntropy_compl]

/-- The `(1 : 1)` average linear entropy of `twoFlavorState` equals the `{0}` bipartite linear
entropy. -/
theorem twoFlavor_avgLinearEntropy_eq (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) (α : Fin 2) :
    avgLinearEntropy 2 1 (pureStateDensity (twoFlavorState θ E t α)) =
      bipartiteLinearEntropy ({0} : Finset (Fin 2))
        (pureStateDensity (twoFlavorState θ E t α)) :=
  avgLinearEntropy_two_one (twoFlavorState θ E t α)

/-- Explicit trigonometric expression for the two-flavor bipartite linear entropy. -/
theorem twoFlavor_bipartiteLinearEntropy_eq_sin (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) (α : Fin 2) :
    bipartiteLinearEntropy ({0} : Finset (Fin 2)) (pureStateDensity (twoFlavorState θ E t α)) =
      4 * (Real.sin (2 * θ) ^ 2 * Real.sin ((E 1 - E 0) * t / 2) ^ 2) *
        (1 - Real.sin (2 * θ) ^ 2 * Real.sin ((E 1 - E 0) * t / 2) ^ 2) := by
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl
  · rw [twoFlavor_bipartiteLinearEntropy_zero_eq_other, twoFlavor_transitionProb_zero_one]
  · rw [twoFlavor_bipartiteLinearEntropy_zero_eq_self, twoFlavor_transitionProb_one_zero]

/-- Eigenvalues of the single-mode reduced density matrix of `twoFlavorState` coincide with the
transition probabilities `P_{α→0}` and `P_{α→1}`. -/
theorem twoFlavor_reducedDensityMatrix_eigenvalues (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) (α : Fin 2)
    (hρ : (reducedDensityMatrix ({0} : Finset (Fin 2))
      (pureStateDensity (twoFlavorState θ E t α))).IsHermitian) :
    ∃ b₀ b₁ : ({0} : Finset (Fin 2)) → Bool, b₀ ≠ b₁ ∧
      hρ.eigenvalues b₀ = transitionProb (twoFlavorUnitary θ) E t α 0 ∧
      hρ.eigenvalues b₁ = transitionProb (twoFlavorUnitary θ) E t α 1 := by
  have hρ' : (reducedDensityMatrix ({0} : Finset (Fin 2))
      (pureStateDensity (singleModeState fun β : Fin 2 ↦
        (flavorEvolution (twoFlavorUnitary θ) E t : Matrix (Fin 2) (Fin 2) ℂ) α β))).IsHermitian :=
    by simpa [twoFlavorState_def] using hρ
  obtain ⟨b₀, b₁, hne, hb₀, hb₁⟩ :=
    reducedDensityMatrix_singleModeState_singleton_eigenvalues (0 : Fin 2) _ hρ'
  have hc : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  refine ⟨b₀, b₁, hne, ?_, ?_⟩
  · simpa [twoFlavorState_def, transitionProb_eq_normSq_flavorEvolution] using hb₀
  · simpa [twoFlavorState_def, hc, transitionProb_eq_normSq_flavorEvolution] using hb₁

/-- Determinant identity `S_L^{({0};{1})} = 4 * Re(det ρ_{0})` for the two-flavor reduced
density matrix. -/
theorem twoFlavor_bipartiteLinearEntropy_eq_four_mul_det (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ)
    (α : Fin 2) :
    bipartiteLinearEntropy ({0} : Finset (Fin 2)) (pureStateDensity (twoFlavorState θ E t α)) =
      4 * RCLike.re (reducedDensityMatrix ({0} : Finset (Fin 2))
        (pureStateDensity (twoFlavorState θ E t α))).det := by
  have hnorm : ‖twoFlavorState θ E t α‖ = 1 :=
    (isNormalizedState_iff _).mp (isNormalizedState_twoFlavorState θ E t α)
  have hdm : (pureStateDensity (twoFlavorState θ E t α)).IsDensityMatrix :=
    Matrix.isDensityMatrix_pureStateDensity hnorm
  have hρ : (reducedDensityMatrix ({0} : Finset (Fin 2))
      (pureStateDensity (twoFlavorState θ E t α))).IsHermitian :=
    reducedDensityMatrix_isHermitian _ (Matrix.pureStateDensity_isHermitian _)
  have htr : (reducedDensityMatrix ({0} : Finset (Fin 2))
      (pureStateDensity (twoFlavorState θ E t α))).trace = 1 := by
    rw [trace_reducedDensityMatrix, hdm.trace]
  have hm : Fintype.card (({0} : Finset (Fin 2)) → Bool) = 2 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_singleton, pow_one]
  have hd : bipartitionDim 2 ({0} : Finset (Fin 2)).card = 2 :=
    bipartitionDim_eq_two_of_one_or_pred (by omega) (Or.inl (Finset.card_singleton 0))
  rw [bipartiteLinearEntropy_def, hd, show ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 by norm_num]
  exact two_mul_linearEntropy_eq_four_mul_det hm hρ htr

/-- At `t = 0`, the two-flavor state is unentangled (`S_L = 0`). -/
theorem twoFlavor_bipartiteLinearEntropy_zero_time (θ : ℝ) (E : Fin 2 → ℝ) (α : Fin 2) :
    bipartiteLinearEntropy ({0} : Finset (Fin 2)) (pureStateDensity (twoFlavorState θ E 0 α)) =
      0 := by
  rw [twoFlavor_bipartiteLinearEntropy_zero, transitionProb_zero, transitionProb_zero]
  fin_cases α <;> norm_num

/-- The two-flavor bipartite linear entropy is nonnegative. -/
theorem twoFlavor_bipartiteLinearEntropy_nonneg (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) (α : Fin 2) :
    0 ≤ bipartiteLinearEntropy ({0} : Finset (Fin 2))
      (pureStateDensity (twoFlavorState θ E t α)) :=
  bipartiteLinearEntropy_nonneg _ (Matrix.isDensityMatrix_pureStateDensity
    ((isNormalizedState_iff _).mp (isNormalizedState_twoFlavorState θ E t α)))

/-- The two-flavor bipartite linear entropy is at most `1`. -/
theorem twoFlavor_bipartiteLinearEntropy_le_one (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) (α : Fin 2) :
    bipartiteLinearEntropy ({0} : Finset (Fin 2)) (pureStateDensity (twoFlavorState θ E t α)) ≤
      1 :=
  bipartiteLinearEntropy_le_one _ (isNormalizedState_twoFlavorState θ E t α)

/-- Maximal entanglement characterization: `S_L = 1` if and only if both transition probabilities
equal `1 / 2`. -/
theorem twoFlavor_bipartiteLinearEntropy_eq_one_iff (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ)
    (α : Fin 2) :
    bipartiteLinearEntropy ({0} : Finset (Fin 2)) (pureStateDensity (twoFlavorState θ E t α)) =
        1 ↔
      transitionProb (twoFlavorUnitary θ) E t α 0 = 1 / 2 ∧
        transitionProb (twoFlavorUnitary θ) E t α 1 = 1 / 2 := by
  have hsum := twoFlavor_sum_transitionProb θ E t α
  rw [twoFlavor_bipartiteLinearEntropy_zero]
  constructor
  · intro h
    have hsq : (2 * transitionProb (twoFlavorUnitary θ) E t α 0 - 1) ^ 2 = 0 := by
      linear_combination 4 * transitionProb (twoFlavorUnitary θ) E t α 0 * hsum - h
    have h0 : 2 * transitionProb (twoFlavorUnitary θ) E t α 0 - 1 = 0 := sq_eq_zero_iff.mp hsq
    refine ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩; rw [h0, h1]; norm_num

/-- Invariance of the two-flavor bipartite linear entropy under diagonal Majorana phases on any
`2 × 2` unitary mixing matrix. -/
theorem twoFlavor_bipartiteLinearEntropy_mul_diagPhaseUnitary
    (U : Matrix.unitaryGroup (Fin 2) ℂ) (φ E : Fin 2 → ℝ) (t : ℝ) (α : Fin 2) :
    bipartiteLinearEntropy ({0} : Finset (Fin 2))
        (pureStateDensity (singleModeState fun β : Fin 2 ↦
          (flavorEvolution (U * diagPhaseUnitary φ) E t : Matrix (Fin 2) (Fin 2) ℂ) α β)) =
      bipartiteLinearEntropy ({0} : Finset (Fin 2))
        (pureStateDensity (singleModeState fun β : Fin 2 ↦
          (flavorEvolution U E t : Matrix (Fin 2) (Fin 2) ℂ) α β)) := by
  rw [flavorEvolution_mul_diagPhaseUnitary]

/-! ### 2. Three-Flavor W-Like States, Tensor CP Rank, and Multipartite Entropies -/

/-- The time-evolved three-flavor mode-entangled neutrino state
`|ν_α(t)⟩ = Ũ_{α 0}(t) |1, 0, 0⟩ + Ũ_{α 1}(t) |0, 1, 0⟩ + Ũ_{α 2}(t) |0, 0, 1⟩`
in `QubitSpace 3`. -/
def threeFlavorState (U : Matrix.unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ)
    (α : Fin 3) : QubitSpace 3 :=
  singleModeState fun β : Fin 3 ↦ (flavorEvolution U E t : Matrix (Fin 3) (Fin 3) ℂ) α β

/-- Definitional expansion of `threeFlavorState`. -/
theorem threeFlavorState_def (U : Matrix.unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ)
    (α : Fin 3) :
    threeFlavorState U E t α =
      singleModeState fun β : Fin 3 ↦ (flavorEvolution U E t : Matrix (Fin 3) (Fin 3) ℂ) α β := by
  rfl

/-- Single-excitation coordinate of `threeFlavorState`. -/
@[simp]
theorem threeFlavorState_ofLp_singleModeBitstring (U : Matrix.unitaryGroup (Fin 3) ℂ)
    (E : Fin 3 → ℝ) (t : ℝ) (α β : Fin 3) :
    (threeFlavorState U E t α).ofLp (singleModeBitstring β) =
      (flavorEvolution U E t : Matrix (Fin 3) (Fin 3) ℂ) α β := by
  rw [threeFlavorState_def, singleModeState_ofLp_singleModeBitstring]

/-- Explicit W-like superposition expansion of `threeFlavorState`. -/
theorem threeFlavorState_expansion (U : Matrix.unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ)
    (α : Fin 3) :
    threeFlavorState U E t α =
      (flavorEvolution U E t : Matrix (Fin 3) (Fin 3) ℂ) α 0 • singleModeKet 0 +
        (flavorEvolution U E t : Matrix (Fin 3) (Fin 3) ℂ) α 1 • singleModeKet 1 +
        (flavorEvolution U E t : Matrix (Fin 3) (Fin 3) ℂ) α 2 • singleModeKet 2 := by
  rw [threeFlavorState_def, singleModeState_def, Fin.sum_univ_three]

/-- The time-evolved three-flavor neutrino state is normalized. -/
theorem isNormalizedState_threeFlavorState (U : Matrix.unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ)
    (t : ℝ) (α : Fin 3) :
    IsNormalizedState (threeFlavorState U E t α) := by
  rw [threeFlavorState_def]
  exact isNormalizedState_singleModeState (sum_norm_sq_flavorEvolution_row U E t α)

/-- Coordinate tensor embedding of a three-qubit state `ψ : QubitSpace 3` onto
`(Fin 3 → Fin 2) → ℂ`, identifying `0` with `false` and `1` with `true`. -/
def qubit3ToTensor (ψ : QubitSpace 3) : (Fin 3 → Fin 2) → ℂ :=
  fun idx ↦ ψ.ofLp fun k ↦ decide (idx k = 1)

/-- Definitional expansion of `qubit3ToTensor`. -/
theorem qubit3ToTensor_def (ψ : QubitSpace 3) :
    qubit3ToTensor ψ = fun idx ↦ ψ.ofLp fun k ↦ decide (idx k = 1) := by rfl

/-- Coordinate evaluation of `qubit3ToTensor`. -/
@[simp, grind =]
theorem qubit3ToTensor_apply (ψ : QubitSpace 3) (idx : Fin 3 → Fin 2) :
    qubit3ToTensor ψ idx = ψ.ofLp fun k ↦ decide (idx k = 1) := by rfl

private lemma multilinearContract_diagonal {d : ℕ} (f : Fin d → Fin 2 → ℂ)
    (G : (Fin d → Fin 2) → ℂ) (ω : Fin d → Fin 2) :
    Matrix.multilinearContract (fun k ↦ Matrix.diagonal (f k)) G ω =
      (∏ k : Fin d, f k (ω k)) * G ω := by
  rw [Matrix.multilinearContract_apply, Finset.sum_eq_single ω]
  · simp
  · intro θ _ hθ
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hθ
    have hzero : (∏ j : Fin d, Matrix.diagonal (f j) (ω j) (θ j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.diagonal_apply_ne _ (Ne.symm hk))
    rw [hzero, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ ω) hnot

private lemma decide_eq_one_eq_singleModeBitstring_iff (ω : Fin 3 → Fin 2) (i : Fin 3) :
    (fun k ↦ decide (ω k = 1)) = singleModeBitstring i ↔ ω = Pi.single i 1 := by
  constructor
  · intro h; ext k
    have hk := congrFun h k
    rw [singleModeBitstring_apply] at hk
    rcases Fin.exists_fin_two.mp ⟨ω k, rfl⟩ with hk0 | hk1
    · rw [hk0] at hk ⊢
      by_cases hki : k = i
      · simp [hki] at hk
      · rw [Pi.single_eq_of_ne hki]
    · rw [hk1] at hk ⊢
      by_cases hki : k = i
      · subst hki; simp
      · simp [hki] at hk
  · rintro rfl; ext k; by_cases hki : k = i <;> simp [hki, Pi.single_eq_of_ne]

private lemma wState_fin_three_eq_zero_of_ne_single {ω : Fin 3 → Fin 2}
    (hω : ∀ i : Fin 3, ω ≠ Pi.single i 1) :
    Matrix.wState (R := ℂ) 3 ω = 0 := by
  rw [Matrix.wState_apply, Matrix.wStateShift_apply]
  have hnot1 : ∑ s : Fin 3, (ω s).val ≠ 1 := by
    intro h1
    rw [Fin.sum_univ_three] at h1
    rcases Fin.exists_fin_two.mp ⟨ω 0, rfl⟩ with h0 | h0 <;>
      rcases Fin.exists_fin_two.mp ⟨ω 1, rfl⟩ with h1' | h1' <;>
      rcases Fin.exists_fin_two.mp ⟨ω 2, rfl⟩ with h2 | h2 <;>
      simp only [h0, h1', h2, Fin.val_zero, Fin.val_one] at h1 <;>
      try norm_num at h1
    · exact absurd (by ext k; fin_cases k <;> simp [h0, h1', h2]) (hω 2)
    · exact absurd (by ext k; fin_cases k <;> simp [h0, h1', h2]) (hω 1)
    · exact absurd (by ext k; fin_cases k <;> simp [h0, h1', h2]) (hω 0)
  split_ifs <;> rfl

/-- Any three-mode single-particle superposition with three nonzero amplitudes has tensor CP rank
`3`, placing it in the `W`-state entanglement class. -/
theorem cpRank_qubit3ToTensor_singleModeState_eq_three {c : Fin 3 → ℂ}
    (hc0 : c 0 ≠ 0) (hc1 : c 1 ≠ 0) (hc2 : c 2 ≠ 0) :
    Matrix.cpRank (qubit3ToTensor (singleModeState c)) = 3 := by
  let f : Fin 3 → Fin 2 → ℂ := fun k b ↦ if b = 0 then 1 else c k
  let g : Fin 3 → Fin 2 → ℂ := fun k b ↦ if b = 0 then 1 else (c k)⁻¹
  have hup : Matrix.multilinearContract (fun k ↦ Matrix.diagonal (f k))
      (Matrix.wState (R := ℂ) 3) = qubit3ToTensor (singleModeState c) := by
    ext ω; rw [multilinearContract_diagonal, qubit3ToTensor_apply]
    by_cases hω : ∃ i : Fin 3, ω = Pi.single i 1
    · obtain ⟨i, hωi⟩ := hω
      have hbit := (decide_eq_one_eq_singleModeBitstring_iff ω i).mpr hωi
      subst hωi
      rw [hbit, singleModeState_ofLp_singleModeBitstring, Matrix.wState_apply,
        Matrix.wStateShift_single, mul_one, Fin.prod_univ_three]
      fin_cases i <;> simp [f]
    · push Not at hω
      rw [wState_fin_three_eq_zero_of_ne_single hω, mul_zero,
        singleModeState_ofLp_eq_zero c fun i h ↦
          hω i ((decide_eq_one_eq_singleModeBitstring_iff ω i).mp h)]
  have hdn : Matrix.multilinearContract (fun k ↦ Matrix.diagonal (g k))
      (qubit3ToTensor (singleModeState c)) = Matrix.wStateShift (R := ℂ) 3 0 := by
    ext ω; rw [multilinearContract_diagonal, qubit3ToTensor_apply]
    by_cases hω : ∃ i : Fin 3, ω = Pi.single i 1
    · obtain ⟨i, hωi⟩ := hω
      have hbit := (decide_eq_one_eq_singleModeBitstring_iff ω i).mpr hωi
      subst hωi
      rw [hbit, singleModeState_ofLp_singleModeBitstring, Matrix.wStateShift_single,
        Fin.prod_univ_three]
      fin_cases i <;> simp [g, inv_mul_cancel₀, hc0, hc1, hc2]
    · push Not at hω
      rw [singleModeState_ofLp_eq_zero c fun i h ↦
          hω i ((decide_eq_one_eq_singleModeBitstring_iff ω i).mp h),
        mul_zero, ← Matrix.wState_apply, wState_fin_three_eq_zero_of_ne_single hω]
  have hle : Matrix.cpRank (qubit3ToTensor (singleModeState c)) ≤ 3 := by
    rw [← hup]
    exact (Matrix.cpRank_multilinearContract_le _ _).trans (by rw [Matrix.cpRank_wState])
  exact le_antisymm hle
    (Matrix.le_cpRank_of_multilinearContract_eq_wStateShift (fun k ↦ Matrix.diagonal (g k)) hdn)

/-- Whenever all three evolved flavor amplitudes of `threeFlavorState` are nonzero, its tensor CP
rank equals `3` (the `W`-state class). -/
theorem cpRank_qubit3ToTensor_threeFlavorState_eq_three
    (U : Matrix.unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ) (α : Fin 3)
    (h0 : (flavorEvolution U E t : Matrix (Fin 3) (Fin 3) ℂ) α 0 ≠ 0)
    (h1 : (flavorEvolution U E t : Matrix (Fin 3) (Fin 3) ℂ) α 1 ≠ 0)
    (h2 : (flavorEvolution U E t : Matrix (Fin 3) (Fin 3) ℂ) α 2 ≠ 0) :
    Matrix.cpRank (qubit3ToTensor (threeFlavorState U E t α)) = 3 := by
  rw [threeFlavorState_def]
  exact cpRank_qubit3ToTensor_singleModeState_eq_three h0 h1 h2

/-- Concrete PMNS non-vacuity witness demonstrating a `W`-class evolved three-flavor neutrino
state of tensor CP rank `3`. -/
theorem exists_pmns_threeFlavorState_cpRank_three :
    ∃ (θ₁₂ θ₁₃ θ₂₃ δ : ℝ) (E : Fin 3 → ℝ) (t : ℝ) (α : Fin 3),
      Matrix.cpRank (qubit3ToTensor (threeFlavorState (pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ) E t α)) = 3 := by
  let E : Fin 3 → ℝ := ![0, 0, Real.pi]
  have hE0 : E 0 = 0 := rfl
  have hE1 : E 1 = 0 := rfl
  have hE2 : E 2 = Real.pi := rfl
  have hexp : Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
    rw [show -(Complex.I * (Real.pi : ℂ)) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hr3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨0, Real.pi / 6, Real.pi / 4, 0, E, 1, 0, ?_⟩
  apply cpRank_qubit3ToTensor_threeFlavorState_eq_three <;>
    · intro h
      have hre := congrArg Complex.re h
      rw [flavorEvolution_apply, Fin.sum_univ_three, hE0, hE1, hE2] at hre
      simp only [pmnsUnitary_coe, pmnsMatrix_def, Matrix.of_apply, Complex.ofReal_one, mul_one,
        neg_mul, hexp, Real.sin_pi_div_six, Real.cos_pi_div_six, Real.sin_pi_div_four,
        Real.cos_pi_div_four] at hre
      simp at hre
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), mul_pos hr3 hr2]

private lemma threeFlavor_sum_transitionProb (U : Matrix.unitaryGroup (Fin 3) ℂ)
    (E : Fin 3 → ℝ) (t : ℝ) (α : Fin 3) :
    transitionProb U E t α 0 + transitionProb U E t α 1 + transitionProb U E t α 2 = 1 := by
  simpa [Fin.sum_univ_three] using sum_transitionProb_row U E t α

/-- Bipartite linear entropy of `threeFlavorState` across the split `({γ}ᶜ; {γ})`. -/
theorem threeFlavor_bipartiteLinearEntropy_compl_singleton
    (U : Matrix.unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ) (α γ : Fin 3) :
    bipartiteLinearEntropy ({γ} : Finset (Fin 3))ᶜ
        (pureStateDensity (threeFlavorState U E t α)) =
      4 * transitionProb U E t α γ * (1 - transitionProb U E t α γ) := by
  have hc := sum_norm_sq_flavorEvolution_row U E t α
  rw [← bipartiteLinearEntropy_compl ({γ} : Finset (Fin 3)) (threeFlavorState U E t α),
    threeFlavorState_def,
    bipartiteLinearEntropy_singleModeState_of_card_eq_one_or_pred (by omega)
      (Or.inl (Finset.card_singleton γ)) hc,
    Finset.sum_singleton, ← transitionProb_eq_normSq_flavorEvolution]

/-- Bipartite linear entropy of `threeFlavorState` across `({0, 1}; {2})` in terms of `1 - P_{α→2}`.
-/
theorem threeFlavor_bipartiteLinearEntropy_zero_one
    (U : Matrix.unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ) (α : Fin 3) :
    bipartiteLinearEntropy ({0, 1} : Finset (Fin 3))
        (pureStateDensity (threeFlavorState U E t α)) =
      4 * transitionProb U E t α 2 * (1 - transitionProb U E t α 2) := by
  rw [show ({0, 1} : Finset (Fin 3)) = ({2} : Finset (Fin 3))ᶜ by decide]
  exact threeFlavor_bipartiteLinearEntropy_compl_singleton U E t α 2

/-- Bipartite linear entropy of `threeFlavorState` across `({0, 1}; {2})` in terms of
`P_{α→0} + P_{α→1}`. -/
theorem threeFlavor_bipartiteLinearEntropy_zero_one_eq_mul_add
    (U : Matrix.unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ) (α : Fin 3) :
    bipartiteLinearEntropy ({0, 1} : Finset (Fin 3))
        (pureStateDensity (threeFlavorState U E t α)) =
      4 * transitionProb U E t α 2 *
        (transitionProb U E t α 0 + transitionProb U E t α 1) := by
  have hsum := threeFlavor_sum_transitionProb U E t α
  rw [threeFlavor_bipartiteLinearEntropy_zero_one,
    show 1 - transitionProb U E t α 2 =
      transitionProb U E t α 0 + transitionProb U E t α 1 by linarith]

/-- Bipartite linear entropy of `threeFlavorState` across `({0, 2}; {1})`. -/
theorem threeFlavor_bipartiteLinearEntropy_zero_two
    (U : Matrix.unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ) (α : Fin 3) :
    bipartiteLinearEntropy ({0, 2} : Finset (Fin 3))
        (pureStateDensity (threeFlavorState U E t α)) =
      4 * transitionProb U E t α 1 * (1 - transitionProb U E t α 1) := by
  rw [show ({0, 2} : Finset (Fin 3)) = ({1} : Finset (Fin 3))ᶜ by decide]
  exact threeFlavor_bipartiteLinearEntropy_compl_singleton U E t α 1

/-- Bipartite linear entropy of `threeFlavorState` across `({1, 2}; {0})`. -/
theorem threeFlavor_bipartiteLinearEntropy_one_two
    (U : Matrix.unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ) (α : Fin 3) :
    bipartiteLinearEntropy ({1, 2} : Finset (Fin 3))
        (pureStateDensity (threeFlavorState U E t α)) =
      4 * transitionProb U E t α 0 * (1 - transitionProb U E t α 0) := by
  rw [show ({1, 2} : Finset (Fin 3)) = ({0} : Finset (Fin 3))ᶜ by decide]
  exact threeFlavor_bipartiteLinearEntropy_compl_singleton U E t α 0

/-- Equality of `(1 : 2)` and `(2 : 1)` average linear entropies for `threeFlavorState`. -/
theorem threeFlavor_avgLinearEntropy_one_eq_two_one
    (U : Matrix.unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ) (α : Fin 3) :
    avgLinearEntropy 3 1 (pureStateDensity (threeFlavorState U E t α)) =
      avgLinearEntropy 3 2 (pureStateDensity (threeFlavorState U E t α)) :=
  avgLinearEntropy_symm (by decide : 1 ≤ 3) (threeFlavorState U E t α)

/-- Exact average linear entropy `⟨S_L^{(2:1)}⟩` for the three-flavor neutrino state. -/
theorem threeFlavor_avgLinearEntropy_two_one
    (U : Matrix.unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ) (α : Fin 3) :
    avgLinearEntropy 3 2 (pureStateDensity (threeFlavorState U E t α)) =
      (8 / 3 : ℝ) *
        (transitionProb U E t α 0 * transitionProb U E t α 1 +
          transitionProb U E t α 0 * transitionProb U E t α 2 +
          transitionProb U E t α 1 * transitionProb U E t α 2) := by
  have hc := sum_norm_sq_flavorEvolution_row U E t α
  have hsum := threeFlavor_sum_transitionProb U E t α
  rw [← threeFlavor_avgLinearEntropy_one_eq_two_one, threeFlavorState_def,
    avgLinearEntropy_one_singleModeState (by omega) hc]
  simp only [← transitionProb_eq_normSq_flavorEvolution, Fin.sum_univ_three]
  norm_num; nlinarith

/-- Sharp upper bound `⟨S_L^{(2:1)}⟩ ≤ 8 / 9` on the average linear entropy of `threeFlavorState`.
-/
theorem threeFlavor_avgLinearEntropy_two_one_le
    (U : Matrix.unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ) (α : Fin 3) :
    avgLinearEntropy 3 2 (pureStateDensity (threeFlavorState U E t α)) ≤ 8 / 9 := by
  have hsum := threeFlavor_sum_transitionProb U E t α
  rw [threeFlavor_avgLinearEntropy_two_one]
  nlinarith [sq_nonneg (transitionProb U E t α 0 - transitionProb U E t α 1),
    sq_nonneg (transitionProb U E t α 0 - transitionProb U E t α 2),
    sq_nonneg (transitionProb U E t α 1 - transitionProb U E t α 2)]

/-- Equality `⟨S_L^{(2:1)}⟩ = 8 / 9` holds if and only if all three transition probabilities equal
`1 / 3`. -/
theorem threeFlavor_avgLinearEntropy_two_one_eq_eight_ninths_iff
    (U : Matrix.unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ) (α : Fin 3) :
    avgLinearEntropy 3 2 (pureStateDensity (threeFlavorState U E t α)) = 8 / 9 ↔
      transitionProb U E t α 0 = 1 / 3 ∧
        transitionProb U E t α 1 = 1 / 3 ∧
        transitionProb U E t α 2 = 1 / 3 := by
  have hsum := threeFlavor_sum_transitionProb U E t α
  rw [threeFlavor_avgLinearEntropy_two_one]
  set p0 := transitionProb U E t α 0
  set p1 := transitionProb U E t α 1
  set p2 := transitionProb U E t α 2
  have hid : 8 / 9 - (8 / 3 : ℝ) * (p0 * p1 + p0 * p2 + p1 * p2) =
      (4 / 9 : ℝ) * ((p0 - p1) ^ 2 + (p0 - p2) ^ 2 + (p1 - p2) ^ 2) := by
    rw [show (8 / 9 : ℝ) = (8 / 9 : ℝ) * (p0 + p1 + p2) ^ 2 by rw [hsum]; ring]; ring
  constructor
  · intro h
    have hsq : (p0 - p1) ^ 2 + (p0 - p2) ^ 2 + (p1 - p2) ^ 2 = 0 := by linarith
    have h01 : p0 - p1 = 0 := sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg (p0 - p1), sq_nonneg (p0 - p2), sq_nonneg (p1 - p2)])
    have h02 : p0 - p2 = 0 := sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg (p0 - p1), sq_nonneg (p0 - p2), sq_nonneg (p1 - p2)])
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩; rw [h0, h1, h2]; norm_num

/-- Invariance of the three-flavor average linear entropy under diagonal Majorana phases. -/
theorem threeFlavor_avgLinearEntropy_mul_diagPhaseUnitary
    (U : Matrix.unitaryGroup (Fin 3) ℂ) (φ E : Fin 3 → ℝ) (t : ℝ) (α : Fin 3) :
    avgLinearEntropy 3 2
        (pureStateDensity (threeFlavorState (U * diagPhaseUnitary φ) E t α)) =
      avgLinearEntropy 3 2 (pureStateDensity (threeFlavorState U E t α)) := by
  rw [threeFlavorState_def, threeFlavorState_def, flavorEvolution_mul_diagPhaseUnitary]

/-! ### 3. Linear-Entropy CP Imbalances -/

/-- The linear-entropy CP imbalance
`Δ S_{L α}^{(A; Aᶜ)} = S_L^{(A; Aᶜ)}(t) - S_L^{(A; Aᶜ)}(-t)` comparing forward and time-reversed
three-flavor evolution. -/
def entropyImbalance (U : Matrix.unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ)
    (α : Fin 3) (A : Finset (Fin 3)) : ℝ :=
  bipartiteLinearEntropy A (pureStateDensity (threeFlavorState U E t α)) -
    bipartiteLinearEntropy A (pureStateDensity (threeFlavorState U E (-t) α))

/-- Definitional expansion of `entropyImbalance`. -/
theorem entropyImbalance_def (U : Matrix.unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ)
    (α : Fin 3) (A : Finset (Fin 3)) :
    entropyImbalance U E t α A =
      bipartiteLinearEntropy A (pureStateDensity (threeFlavorState U E t α)) -
        bipartiteLinearEntropy A (pureStateDensity (threeFlavorState U E (-t) α)) := by
  rfl

/-- At `t = 0`, all linear-entropy imbalances vanish. -/
@[simp]
theorem entropyImbalance_zero_time (U : Matrix.unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ)
    (α : Fin 3) (A : Finset (Fin 3)) :
    entropyImbalance U E 0 α A = 0 := by
  rw [entropyImbalance_def, neg_zero, sub_self]

/-- Complement symmetry of `entropyImbalance`. -/
theorem entropyImbalance_compl (U : Matrix.unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ)
    (α : Fin 3) (A : Finset (Fin 3)) :
    entropyImbalance U E t α Aᶜ = entropyImbalance U E t α A := by
  rw [entropyImbalance_def, entropyImbalance_def,
    ← bipartiteLinearEntropy_compl A (threeFlavorState U E t α),
    ← bipartiteLinearEntropy_compl A (threeFlavorState U E (-t) α)]

/-- General formula for the imbalance across a `(2 : 1)` split `({γ}ᶜ; {γ})`:
`Δ S_{L α}^{({γ}ᶜ; {γ})} = 4 * Δ_{CP}^{α, γ} * (1 - P_{α→γ}(t) - P_{γ→α}(t))`. -/
theorem entropyImbalance_compl_singleton (U : Matrix.unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ)
    (t : ℝ) (α γ : Fin 3) :
    entropyImbalance U E t α ({γ} : Finset (Fin 3))ᶜ =
      4 * cpAsymmetry U E t α γ *
        (1 - transitionProb U E t α γ - transitionProb U E t γ α) := by
  rw [entropyImbalance_def, threeFlavor_bipartiteLinearEntropy_compl_singleton,
    threeFlavor_bipartiteLinearEntropy_compl_singleton, transitionProb_neg,
    cpAsymmetry_eq_sub_swap]
  ring

/-- Linear-entropy imbalance for the `({0, 1}; {2})` partition of an initial `ν_e` state:
`Δ S_{L 0}^{({0, 1}; {2})} = 4 * Δ_{CP}^{0, 1} * (P_{0→2}(t) + P_{2→0}(t) - 1)`. -/
theorem entropyImbalance_zero_one (U : Matrix.unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ) :
    entropyImbalance U E t 0 ({0, 1} : Finset (Fin 3)) =
      4 * cpAsymmetry U E t 0 1 *
        (transitionProb U E t 0 2 + transitionProb U E t 2 0 - 1) := by
  have hsum := sum_cpAsymmetry_eq_zero U E t 0
  rw [Fin.sum_univ_three, cpAsymmetry_self, zero_add] at hsum
  have h02 : cpAsymmetry U E t 0 2 = -cpAsymmetry U E t 0 1 := by linarith
  rw [show ({0, 1} : Finset (Fin 3)) = ({2} : Finset (Fin 3))ᶜ by decide,
    entropyImbalance_compl_singleton, h02]
  ring

/-- Linear-entropy imbalance for the `({0, 2}; {1})` partition of an initial `ν_e` state. -/
theorem entropyImbalance_zero_two (U : Matrix.unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ) :
    entropyImbalance U E t 0 ({0, 2} : Finset (Fin 3)) =
      4 * cpAsymmetry U E t 0 1 *
        (1 - transitionProb U E t 0 1 - transitionProb U E t 1 0) := by
  rw [show ({0, 2} : Finset (Fin 3)) = ({1} : Finset (Fin 3))ᶜ by decide,
    entropyImbalance_compl_singleton]

/-- Vanishing of the `({1, 2}; {0})` imbalance for an initial `ν_e` state. -/
@[simp]
theorem entropyImbalance_one_two (U : Matrix.unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ) :
    entropyImbalance U E t 0 ({1, 2} : Finset (Fin 3)) = 0 := by
  rw [show ({1, 2} : Finset (Fin 3)) = ({0} : Finset (Fin 3))ᶜ by decide,
    entropyImbalance_compl_singleton, cpAsymmetry_self, mul_zero, zero_mul]

/-- The prefactor `P_{0→2}(t) + P_{2→0}(t) - 1` is invariant under time reversal `t ↦ -t`. -/
theorem entropyImbalance_factor_time_even (U : Matrix.unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ)
    (t : ℝ) :
    transitionProb U E (-t) 0 2 + transitionProb U E (-t) 2 0 - 1 =
      transitionProb U E t 0 2 + transitionProb U E t 2 0 - 1 := by
  rw [transitionProb_neg, transitionProb_neg, add_comm (transitionProb U E t 2 0)]

/-- The prefactor `P_{0→2}(t) + P_{2→0}(t) - 1` is invariant under CP conjugation
`U ↦ conjUnitary U`. -/
theorem entropyImbalance_factor_cp_even (U : Matrix.unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ)
    (t : ℝ) :
    transitionProb (conjUnitary U) E t 0 2 + transitionProb (conjUnitary U) E t 2 0 - 1 =
      transitionProb U E t 0 2 + transitionProb U E t 2 0 - 1 := by
  rw [transitionProb_conjUnitary, transitionProb_conjUnitary,
    add_comm (transitionProb U E t 2 0)]

/-- When `Real.sin δ = 0`, all PMNS linear-entropy imbalances vanish identically. -/
theorem entropyImbalance_eq_zero_of_sin_eq_zero {θ₁₂ θ₁₃ θ₂₃ δ : ℝ} (hδ : Real.sin δ = 0)
    (E : Fin 3 → ℝ) (t : ℝ) (α : Fin 3) (A : Finset (Fin 3)) :
    entropyImbalance (pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ) E t α A = 0 := by
  have hreal : (pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ : Matrix (Fin 3) (Fin 3) ℂ).map (starRingEnd ℂ) =
      pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ := by
    rw [pmnsUnitary_coe, pmnsMatrix_conj_eq_self_of_sin_eq_zero hδ]
  have hconj : conjUnitary (pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ) = pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ := by
    ext i j; rw [conjUnitary_coe, Matrix.map_apply]; exact congr_fun (congr_fun hreal i) j
  have hprob (β : Fin 3) :
      transitionProb (pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ) E (-t) α β =
        transitionProb (pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ) E t α β := by
    rw [transitionProb_neg, ← transitionProb_conjUnitary, hconj]
  have hnorm_t := sum_norm_sq_flavorEvolution_row (pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ) E t α
  have hnorm_neg := sum_norm_sq_flavorEvolution_row (pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ) E (-t) α
  rw [entropyImbalance_def, threeFlavorState_def, threeFlavorState_def,
    bipartiteLinearEntropy_singleModeState A hnorm_t,
    bipartiteLinearEntropy_singleModeState A hnorm_neg]
  simp only [← transitionProb_eq_normSq_flavorEvolution, hprob, sub_self]

/-- Non-vanishing PMNS witness at `δ = π / 2` showing strictly nonzero linear-entropy CP
imbalance. -/
theorem exists_pmns_entropyImbalance_ne_zero :
    ∃ (θ₁₂ θ₁₃ θ₂₃ : ℝ) (E : Fin 3 → ℝ) (t : ℝ),
      entropyImbalance (pmnsUnitary θ₁₂ θ₁₃ θ₂₃ (Real.pi / 2)) E t 0
        ({0, 1} : Finset (Fin 3)) ≠ 0 := by
  let U := pmnsUnitary (Real.pi / 4) (Real.pi / 4) (Real.pi / 4) (Real.pi / 2)
  let E : Fin 3 → ℝ := ![0, 1, 2]
  have hE0 : E 0 = 0 := rfl
  have hE1 : E 1 = 1 := rfl
  have hE2 : E 2 = 2 := rfl
  refine ⟨Real.pi / 4, Real.pi / 4, Real.pi / 4, E, Real.pi / 2, ?_⟩
  rw [entropyImbalance_zero_one]
  have hcp : cpAsymmetry U E (Real.pi / 2) 0 1 ≠ 0 := by
    rw [threeFlavor_cpAsymmetry_zero_one, jarlskogInvariant_def, hE0, hE1, hE2,
      show (0 - 1 : ℝ) * (Real.pi / 2) / 2 = -(Real.pi / 4) by ring,
      show (1 - 2 : ℝ) * (Real.pi / 2) / 2 = -(Real.pi / 4) by ring,
      show (2 - 0 : ℝ) * (Real.pi / 2) / 2 = Real.pi / 2 by ring]
    simp only [Real.sin_neg, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.sin_pi_div_two,
      neg_mul, mul_neg, neg_neg]
    exact neg_ne_zero.mpr (by positivity)
  have hfac : transitionProb U E (Real.pi / 2) 0 2 + transitionProb U E (Real.pi / 2) 2 0 - 1 ≠
      0 := by
    let r : ℝ := Real.sqrt 2 / 2
    have hr2 : r ^ 2 = 1 / 2 := by dsimp [r]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
      rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring, hs2]
    have hs4 : Real.sqrt 2 ^ 4 = 4 := by
      rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hs2]; norm_num
    have hs5 : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by
      rw [show Real.sqrt 2 ^ 5 = Real.sqrt 2 ^ 4 * Real.sqrt 2 by ring, hs4]
    have hexpI : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    have hexpNegI : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
      rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    have hexpNegPi :
        Complex.exp (-Complex.I * ((2 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) = -1 := by
      rw [show -Complex.I * ((2 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) =
        -((Real.pi : ℂ) * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    have hev02 : (flavorEvolution U E (Real.pi / 2) : Matrix (Fin 3) (Fin 3) ℂ) 0 2 =
        ((1 / 4 + r / 4 : ℝ) : ℂ) + ((1 / 4 + 3 * r / 4 : ℝ) : ℂ) * Complex.I := by
      rw [flavorEvolution_apply, Fin.sum_univ_three, hE0, hE1, hE2]
      simp only [U, pmnsUnitary_coe, pmnsMatrix_def, Matrix.of_apply, Complex.ofReal_zero,
        mul_zero, zero_mul, Complex.exp_zero, Complex.ofReal_one, mul_one, hexpI, hexpNegI,
        hexpNegPi, Complex.star_def, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I,
        Real.sin_pi_div_four, Real.cos_pi_div_four]
      apply Complex.ext <;>
        · simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
            Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          dsimp [r]; ring_nf; rw [hs4, hs5]; (try rw [hs3]); ring
    have hev20 : (flavorEvolution U E (Real.pi / 2) : Matrix (Fin 3) (Fin 3) ℂ) 2 0 =
        ((1 / 4 - r / 4 : ℝ) : ℂ) + ((1 / 4 - 3 * r / 4 : ℝ) : ℂ) * Complex.I := by
      rw [flavorEvolution_apply, Fin.sum_univ_three, hE0, hE1, hE2]
      simp only [U, pmnsUnitary_coe, pmnsMatrix_def, Matrix.of_apply, Complex.ofReal_zero,
        mul_zero, zero_mul, Complex.exp_zero, Complex.ofReal_one, mul_one, hexpI, hexpNegI,
        hexpNegPi, Complex.star_def, map_mul, Complex.conj_ofReal,
        Real.sin_pi_div_four, Real.cos_pi_div_four]
      apply Complex.ext <;>
        · simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
            Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          dsimp [r]; ring_nf; rw [hs4, hs5]; (try rw [hs3]); ring
    have hp02 : transitionProb U E (Real.pi / 2) 0 2 =
        (1 / 4 + r / 4) ^ 2 + (1 / 4 + 3 * r / 4) ^ 2 := by
      rw [transitionProb_eq_normSq_flavorEvolution, hev02, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]; simp [sq]
    have hp20 : transitionProb U E (Real.pi / 2) 2 0 =
        (1 / 4 - r / 4) ^ 2 + (1 / 4 - 3 * r / 4) ^ 2 := by
      rw [transitionProb_eq_normSq_flavorEvolution, hev20, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]; simp [sq]
    rw [hp02, hp20, show (1 / 4 + r / 4) ^ 2 + (1 / 4 + 3 * r / 4) ^ 2 +
        ((1 / 4 - r / 4) ^ 2 + (1 / 4 - 3 * r / 4) ^ 2) - 1 = -(1 / 8 : ℝ) by
      linear_combination (5 / 4 : ℝ) * hr2]
    norm_num
  exact mul_ne_zero (mul_ne_zero (by norm_num) hcp) hfac

end Papers.arxiv_0707_4476
