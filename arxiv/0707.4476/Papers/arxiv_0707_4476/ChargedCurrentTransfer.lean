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

/-!
# Charged-Current Entanglement Transfer and Sterile Neutrino Extensions

This module formalizes the charged-current entanglement-transfer scheme and the extended
sterile-neutrino model from Blasone, Dell'Anno, De Siena, and Illuminati, *Entanglement in
neutrino oscillations* (`arXiv:0707.4476v5`, Europhys. Lett. 85, 50002, 2009), under standard
Lean axioms:

* Charged-current entanglement transfer from a two-flavor time-evolved neutrino state to a
  spatially separated two-mode lepton state `chargedCurrentLeptonState`, mediated by the
  cross-section-weighted filter operator `chargedCurrentOperator` and normalized amplitudes
  `chargedCurrentAmplitude`, together with exact linear entropy formulas, equal-cross-section
  entanglement transfer, positivity equivalence, and the unbalanced beam-splitter maximal
  entanglement condition.
* Extended `(3 + k)`-mode models with `k` sterile neutrinos: the active-sterile mode state
  `activeSterileNeutrinoState`, the `3 × 3` observed active mixing submatrix
  `activeMixingSubmatrix`, the observed active evolution submatrix `activeFlavorEvolution`,
  probability conservation across active and sterile sectors, active-sterile bipartition linear
  entropy, non-unitarity of the observed active submatrix under nonzero sterile mixing or leakage,
  and an explicit `k = 1` four-mode non-unitarity witness.

## Source correspondence

- `EntangOscillations.tex`:
  - Eqs. (17)–(18) and Figure 5 (lines 573–645):
    `chargedCurrentNormSq`, `chargedCurrentAmplitude`, `chargedCurrentOperator`,
    `chargedCurrentLeptonState`, `chargedCurrentLeptonState_eq_smul_operator`,
    `sum_norm_sq_chargedCurrentAmplitude`, `isNormalizedState_chargedCurrentLeptonState`,
    `leptonState_linearEntropy_eq`, `leptonState_linearEntropy_eq_neutrino_of_equal_crossSections`,
    `leptonState_linearEntropy_pos_iff`, `leptonState_linearEntropy_eq_one_iff`.
  - Sterile neutrino extension (lines 632–639):
    `activeMixingSubmatrix`, `activeFlavorEvolution`, `activeSterileNeutrinoState`,
    `isNormalizedState_activeSterileNeutrinoState`, `sum_active_transitionProb_add_sterile`,
    `sum_active_transitionProb_le_one`, `sum_active_transitionProb_lt_one_of_sterile_pos`,
    `activeMixingSubmatrix_not_unitary_of_sterile_mixing`,
    `activeFlavorEvolution_not_unitary_of_sterile_leakage`,
    `exists_sterile_nonUnitary_activeEvolution`.
-/

public section

namespace Papers.arxiv_0707_4476

open Matrix QuantumInformation
open scoped InnerProductSpace Matrix

/-! ### 1. Charged-Current Entanglement Transfer -/

/-- The cross-section-weighted normalization denominator
`σ₀ P_{ν_α → ν_e}(t) + σ₁ P_{ν_α → ν_μ}(t)` for two-flavor charged-current lepton production. -/
noncomputable def chargedCurrentNormSq (σ : Fin 2 → ℝ) (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ)
    (α : Fin 2) : ℝ :=
  σ 0 * transitionProb (twoFlavorUnitary θ) E t α 0 +
    σ 1 * transitionProb (twoFlavorUnitary θ) E t α 1

/-- Definitional expansion of `chargedCurrentNormSq`. -/
theorem chargedCurrentNormSq_def (σ : Fin 2 → ℝ) (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ)
    (α : Fin 2) :
    chargedCurrentNormSq σ θ E t α =
      σ 0 * transitionProb (twoFlavorUnitary θ) E t α 0 +
        σ 1 * transitionProb (twoFlavorUnitary θ) E t α 1 := by
  rfl

/-- Nonnegativity of `chargedCurrentNormSq` when both cross sections are nonnegative. -/
theorem chargedCurrentNormSq_nonneg {σ : Fin 2 → ℝ} (h0 : 0 ≤ σ 0) (h1 : 0 ≤ σ 1)
    (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) (α : Fin 2) :
    0 ≤ chargedCurrentNormSq σ θ E t α := by
  rw [chargedCurrentNormSq_def]
  exact add_nonneg
    (mul_nonneg h0 (transitionProb_nonneg (twoFlavorUnitary θ) E t α 0))
    (mul_nonneg h1 (transitionProb_nonneg (twoFlavorUnitary θ) E t α 1))

/-- Strict positivity of `chargedCurrentNormSq` whenever both reaction channels have strictly
positive cross sections. -/
theorem chargedCurrentNormSq_pos {σ : Fin 2 → ℝ} (h0 : 0 < σ 0) (h1 : 0 < σ 1)
    (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) (α : Fin 2) :
    0 < chargedCurrentNormSq σ θ E t α := by
  rw [chargedCurrentNormSq_def]
  have hsum : transitionProb (twoFlavorUnitary θ) E t α 0 +
      transitionProb (twoFlavorUnitary θ) E t α 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_transitionProb_row (twoFlavorUnitary θ) E t α
  have hp0 : 0 ≤ transitionProb (twoFlavorUnitary θ) E t α 0 :=
    transitionProb_nonneg (twoFlavorUnitary θ) E t α 0
  have hp1 : 0 ≤ transitionProb (twoFlavorUnitary θ) E t α 1 :=
    transitionProb_nonneg (twoFlavorUnitary θ) E t α 1
  by_cases hp0_pos : 0 < transitionProb (twoFlavorUnitary θ) E t α 0
  · exact add_pos_of_pos_of_nonneg (mul_pos h0 hp0_pos) (mul_nonneg h1.le hp1)
  · have hp0_zero : transitionProb (twoFlavorUnitary θ) E t α 0 = 0 :=
      le_antisymm (not_lt.mp hp0_pos) hp0
    have hp1_pos : 0 < transitionProb (twoFlavorUnitary θ) E t α 1 := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg h0.le hp0) (mul_pos h1 hp1_pos)

/-- When the two cross sections are equal (`σ 0 = σ 1`), `chargedCurrentNormSq` reduces to `σ 0`. -/
theorem chargedCurrentNormSq_eq_const_of_eq {σ : Fin 2 → ℝ} (heq : σ 0 = σ 1)
    (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) (α : Fin 2) :
    chargedCurrentNormSq σ θ E t α = σ 0 := by
  have hsum : transitionProb (twoFlavorUnitary θ) E t α 0 +
      transitionProb (twoFlavorUnitary θ) E t α 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_transitionProb_row (twoFlavorUnitary θ) E t α
  rw [chargedCurrentNormSq_def, ← heq, ← mul_add, hsum, mul_one]

/-- Normalized charged-current lepton production amplitudes `Λ_β` for `β ∈ {e, μ}`. -/
noncomputable def chargedCurrentAmplitude (a : Fin 2 → ℂ) (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ)
    (α : Fin 2) : Fin 2 → ℂ :=
  fun β ↦
    a β * (flavorEvolution (twoFlavorUnitary θ) E t : Matrix (Fin 2) (Fin 2) ℂ) α β /
      (Real.sqrt (chargedCurrentNormSq (fun j ↦ ‖a j‖ ^ 2) θ E t α) : ℂ)

/-- Definitional expansion of `chargedCurrentAmplitude`. -/
theorem chargedCurrentAmplitude_def (a : Fin 2 → ℂ) (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ)
    (α : Fin 2) :
    chargedCurrentAmplitude a θ E t α = fun β ↦
      a β * (flavorEvolution (twoFlavorUnitary θ) E t : Matrix (Fin 2) (Fin 2) ℂ) α β /
        (Real.sqrt (chargedCurrentNormSq (fun j ↦ ‖a j‖ ^ 2) θ E t α) : ℂ) := by
  rfl

/-- Evaluation of `chargedCurrentAmplitude` at flavor index `β`. -/
@[simp]
theorem chargedCurrentAmplitude_apply (a : Fin 2 → ℂ) (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ)
    (α β : Fin 2) :
    chargedCurrentAmplitude a θ E t α β =
      a β * (flavorEvolution (twoFlavorUnitary θ) E t : Matrix (Fin 2) (Fin 2) ℂ) α β /
        (Real.sqrt (chargedCurrentNormSq (fun j ↦ ‖a j‖ ^ 2) θ E t α) : ℂ) := by
  rfl

/-- Squared modulus of the charged-current amplitude `Λ_β` when both cross sections are
nonzero. -/
theorem norm_sq_chargedCurrentAmplitude {a : Fin 2 → ℂ} (ha0 : a 0 ≠ 0) (ha1 : a 1 ≠ 0)
    (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) (α β : Fin 2) :
    ‖chargedCurrentAmplitude a θ E t α β‖ ^ 2 =
      ‖a β‖ ^ 2 * transitionProb (twoFlavorUnitary θ) E t α β /
        chargedCurrentNormSq (fun j ↦ ‖a j‖ ^ 2) θ E t α := by
  have hden_pos : 0 < chargedCurrentNormSq (fun j ↦ ‖a j‖ ^ 2) θ E t α :=
    chargedCurrentNormSq_pos (sq_pos_of_pos (norm_pos_iff.mpr ha0))
      (sq_pos_of_pos (norm_pos_iff.mpr ha1)) θ E t α
  rw [chargedCurrentAmplitude_apply, norm_div, div_pow, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hden_pos.le,
    ← transitionProb_eq_normSq_flavorEvolution]

/-- Normalization identity `|Λ_e|² + |Λ_μ|² = 1` when both cross-section amplitudes are
nonzero. -/
theorem sum_norm_sq_chargedCurrentAmplitude {a : Fin 2 → ℂ} (ha0 : a 0 ≠ 0) (ha1 : a 1 ≠ 0)
    (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) (α : Fin 2) :
    ∑ β : Fin 2, ‖chargedCurrentAmplitude a θ E t α β‖ ^ 2 = 1 := by
  have hden_pos : 0 < chargedCurrentNormSq (fun j ↦ ‖a j‖ ^ 2) θ E t α :=
    chargedCurrentNormSq_pos (sq_pos_of_pos (norm_pos_iff.mpr ha0))
      (sq_pos_of_pos (norm_pos_iff.mpr ha1)) θ E t α
  rw [Fin.sum_univ_two, norm_sq_chargedCurrentAmplitude ha0 ha1 θ E t α 0,
    norm_sq_chargedCurrentAmplitude ha0 ha1 θ E t α 1, ← add_div,
    ← chargedCurrentNormSq_def (fun j ↦ ‖a j‖ ^ 2)]
  exact div_self hden_pos.ne'

/-- Linear charged-current transfer operator on `QubitSpace 2` acting on the single-excitation
sector by scaling `singleModeKet 0 ↦ a 0 • singleModeKet 0` and
`singleModeKet 1 ↦ a 1 • singleModeKet 1` while projecting out vacuum and double-occupancy
basis states. -/
def chargedCurrentOperator (a : Fin 2 → ℂ) : QubitSpace 2 →ₗ[ℂ] QubitSpace 2 where
  toFun ψ := WithLp.toLp 2 fun x ↦
    (if x = singleModeBitstring 0 then a 0
      else if x = singleModeBitstring 1 then a 1 else 0) * ψ.ofLp x
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]

/-- Definitional action of `chargedCurrentOperator` on a two-qubit vector. -/
theorem chargedCurrentOperator_def (a : Fin 2 → ℂ) (ψ : QubitSpace 2) :
    chargedCurrentOperator a ψ =
      WithLp.toLp 2 fun x ↦
        (if x = singleModeBitstring 0 then a 0
          else if x = singleModeBitstring 1 then a 1 else 0) * ψ.ofLp x := by
  rfl

/-- Coordinate evaluation of `chargedCurrentOperator`. -/
@[simp]
theorem chargedCurrentOperator_apply_ofLp (a : Fin 2 → ℂ) (ψ : QubitSpace 2)
    (x : Fin 2 → Bool) :
    (chargedCurrentOperator a ψ).ofLp x =
      (if x = singleModeBitstring 0 then a 0
        else if x = singleModeBitstring 1 then a 1 else 0) * ψ.ofLp x := by
  rfl

/-- Action of `chargedCurrentOperator` on single-excitation basis kets. -/
@[simp]
theorem chargedCurrentOperator_singleModeKet (a : Fin 2 → ℂ) (β : Fin 2) :
    chargedCurrentOperator a (singleModeKet β) = a β • singleModeKet β := by
  ext x
  rw [chargedCurrentOperator_apply_ofLp, PiLp.smul_apply, smul_eq_mul, singleModeKet_ofLp]
  have hne : singleModeBitstring (1 : Fin 2) ≠ singleModeBitstring (0 : Fin 2) := by
    simp [singleModeBitstring_eq_iff]
  fin_cases β
  · by_cases hx : x = singleModeBitstring 0 <;> simp [hx]
  · by_cases hx : x = singleModeBitstring 1 <;> simp [hx, hne]

/-- Action of `chargedCurrentOperator` on an arbitrary two-mode single-particle state. -/
theorem chargedCurrentOperator_singleModeState (a c : Fin 2 → ℂ) :
    chargedCurrentOperator a (singleModeState c) = singleModeState (fun β ↦ a β * c β) := by
  rw [singleModeState_def, singleModeState_def, map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [LinearMap.map_smul, chargedCurrentOperator_singleModeKet, smul_smul, mul_comm]

/-- The spatially separated two-mode charged-lepton superposition produced by charged-current
weak interaction of a time-evolved two-flavor neutrino state. -/
noncomputable def chargedCurrentLeptonState (a : Fin 2 → ℂ) (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ)
    (α : Fin 2) : QubitSpace 2 :=
  singleModeState (chargedCurrentAmplitude a θ E t α)

/-- Definitional expansion of `chargedCurrentLeptonState`. -/
theorem chargedCurrentLeptonState_def (a : Fin 2 → ℂ) (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ)
    (α : Fin 2) :
    chargedCurrentLeptonState a θ E t α = singleModeState (chargedCurrentAmplitude a θ E t α) := by
  rfl

/-- Norm of the unnormalized charged-current output when acting on the time-evolved two-flavor
neutrino mode state. -/
theorem norm_chargedCurrentOperator_neutrinoState (a : Fin 2 → ℂ) (θ : ℝ) (E : Fin 2 → ℝ)
    (t : ℝ) (α : Fin 2) :
    ‖chargedCurrentOperator a
        (singleModeState fun β : Fin 2 ↦
          (flavorEvolution (twoFlavorUnitary θ) E t : Matrix (Fin 2) (Fin 2) ℂ) α β)‖ =
      Real.sqrt (chargedCurrentNormSq (fun j ↦ ‖a j‖ ^ 2) θ E t α) := by
  have hsq :
      ‖chargedCurrentOperator a
          (singleModeState fun β : Fin 2 ↦
            (flavorEvolution (twoFlavorUnitary θ) E t : Matrix (Fin 2) (Fin 2) ℂ) α β)‖ ^ 2 =
        chargedCurrentNormSq (fun j ↦ ‖a j‖ ^ 2) θ E t α := by
    rw [chargedCurrentOperator_singleModeState, norm_sq_singleModeState, Fin.sum_univ_two,
      chargedCurrentNormSq_def]
    simp only [norm_mul, mul_pow, ← transitionProb_eq_normSq_flavorEvolution]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- `chargedCurrentLeptonState` equals the normalized image of the time-evolved two-flavor
neutrino state under `chargedCurrentOperator`. -/
theorem chargedCurrentLeptonState_eq_smul_operator (a : Fin 2 → ℂ) (θ : ℝ) (E : Fin 2 → ℝ)
    (t : ℝ) (α : Fin 2) :
    chargedCurrentLeptonState a θ E t α =
      (‖chargedCurrentOperator a
          (singleModeState fun β : Fin 2 ↦
            (flavorEvolution (twoFlavorUnitary θ) E t : Matrix (Fin 2) (Fin 2) ℂ) α β)‖ : ℂ)⁻¹ •
        chargedCurrentOperator a
          (singleModeState fun β : Fin 2 ↦
            (flavorEvolution (twoFlavorUnitary θ) E t : Matrix (Fin 2) (Fin 2) ℂ) α β) := by
  rw [chargedCurrentLeptonState_def, norm_chargedCurrentOperator_neutrinoState,
    chargedCurrentOperator_singleModeState, singleModeState_def, singleModeState_def,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [smul_smul, chargedCurrentAmplitude_apply]
  congr 1
  ring

/-- The charged-current lepton output state is normalized whenever both cross-section
amplitudes are nonzero. -/
theorem isNormalizedState_chargedCurrentLeptonState {a : Fin 2 → ℂ} (ha0 : a 0 ≠ 0)
    (ha1 : a 1 ≠ 0) (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) (α : Fin 2) :
    IsNormalizedState (chargedCurrentLeptonState a θ E t α) := by
  rw [chargedCurrentLeptonState_def]
  exact isNormalizedState_singleModeState (sum_norm_sq_chargedCurrentAmplitude ha0 ha1 θ E t α)

/-- Exact bipartite linear entropy of the spatially separated charged-lepton state. -/
theorem leptonState_linearEntropy_eq {a : Fin 2 → ℂ} (ha0 : a 0 ≠ 0) (ha1 : a 1 ≠ 0)
    (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) (α : Fin 2) :
    bipartiteLinearEntropy ({0} : Finset (Fin 2))
        (Matrix.pureStateDensity (chargedCurrentLeptonState a θ E t α)) =
      4 * (‖a 0‖ ^ 2 * ‖a 1‖ ^ 2 *
          transitionProb (twoFlavorUnitary θ) E t α 0 *
          transitionProb (twoFlavorUnitary θ) E t α 1) /
        (‖a 0‖ ^ 2 * transitionProb (twoFlavorUnitary θ) E t α 0 +
          ‖a 1‖ ^ 2 * transitionProb (twoFlavorUnitary θ) E t α 1) ^ 2 := by
  have hc := sum_norm_sq_chargedCurrentAmplitude ha0 ha1 θ E t α
  have hsum : ‖chargedCurrentAmplitude a θ E t α 0‖ ^ 2 +
      ‖chargedCurrentAmplitude a θ E t α 1‖ ^ 2 = 1 := by
    simpa [Fin.sum_univ_two] using hc
  have h1 : 1 - ∑ i ∈ ({0} : Finset (Fin 2)), ‖chargedCurrentAmplitude a θ E t α i‖ ^ 2 =
      ‖chargedCurrentAmplitude a θ E t α 1‖ ^ 2 := by
    rw [Finset.sum_singleton]
    linarith
  have hden_pos : 0 < chargedCurrentNormSq (fun j ↦ ‖a j‖ ^ 2) θ E t α :=
    chargedCurrentNormSq_pos (sq_pos_of_pos (norm_pos_iff.mpr ha0))
      (sq_pos_of_pos (norm_pos_iff.mpr ha1)) θ E t α
  rw [chargedCurrentNormSq_def] at hden_pos
  rw [chargedCurrentLeptonState_def,
    bipartiteLinearEntropy_singleModeState_of_card_eq_one_or_pred (by omega)
      (Or.inl (Finset.card_singleton 0)) hc,
    h1, Finset.sum_singleton,
    norm_sq_chargedCurrentAmplitude ha0 ha1 θ E t α 0,
    norm_sq_chargedCurrentAmplitude ha0 ha1 θ E t α 1,
    chargedCurrentNormSq_def]
  field_simp [hden_pos.ne']

/-- For equal electron and muon cross sections (`‖a 0‖ = ‖a 1‖`), the lepton linear entropy
matches `4 * P_{α → e}(t) * P_{α → μ}(t)`, achieving exact entanglement transfer. -/
theorem leptonState_linearEntropy_eq_neutrino_of_equal_crossSections {a : Fin 2 → ℂ}
    (ha0 : a 0 ≠ 0) (heq : ‖a 0‖ = ‖a 1‖) (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) (α : Fin 2) :
    bipartiteLinearEntropy ({0} : Finset (Fin 2))
        (Matrix.pureStateDensity (chargedCurrentLeptonState a θ E t α)) =
      4 * transitionProb (twoFlavorUnitary θ) E t α 0 *
        transitionProb (twoFlavorUnitary θ) E t α 1 := by
  have ha1 : a 1 ≠ 0 := norm_ne_zero_iff.mp (heq ▸ norm_ne_zero_iff.mpr ha0)
  have hsum : transitionProb (twoFlavorUnitary θ) E t α 0 +
      transitionProb (twoFlavorUnitary θ) E t α 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_transitionProb_row (twoFlavorUnitary θ) E t α
  have hnorm_ne : ‖a 0‖ ≠ 0 := norm_ne_zero_iff.mpr ha0
  rw [leptonState_linearEntropy_eq ha0 ha1 θ E t α, ← heq]
  have hden : ‖a 0‖ ^ 2 * transitionProb (twoFlavorUnitary θ) E t α 0 +
      ‖a 0‖ ^ 2 * transitionProb (twoFlavorUnitary θ) E t α 1 = ‖a 0‖ ^ 2 := by
    rw [← mul_add, hsum, mul_one]
  rw [hden]
  field_simp [hnorm_ne]

/-- For equal cross sections (`‖a 0‖ = ‖a 1‖`), the bipartite linear entropy of the output
lepton state equals the bipartite linear entropy of the incoming two-flavor neutrino state. -/
theorem leptonState_linearEntropy_eq_neutrinoState_of_equal_crossSections {a : Fin 2 → ℂ}
    (ha0 : a 0 ≠ 0) (heq : ‖a 0‖ = ‖a 1‖) (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) (α : Fin 2) :
    bipartiteLinearEntropy ({0} : Finset (Fin 2))
        (Matrix.pureStateDensity (chargedCurrentLeptonState a θ E t α)) =
      bipartiteLinearEntropy ({0} : Finset (Fin 2))
        (Matrix.pureStateDensity
          (singleModeState fun β : Fin 2 ↦
            (flavorEvolution (twoFlavorUnitary θ) E t : Matrix (Fin 2) (Fin 2) ℂ) α β)) := by
  have hc : ∑ β : Fin 2,
      ‖(flavorEvolution (twoFlavorUnitary θ) E t : Matrix (Fin 2) (Fin 2) ℂ) α β‖ ^ 2 = 1 := by
    simpa [← transitionProb_eq_normSq_flavorEvolution] using
      sum_transitionProb_row (twoFlavorUnitary θ) E t α
  have hsum : transitionProb (twoFlavorUnitary θ) E t α 0 +
      transitionProb (twoFlavorUnitary θ) E t α 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_transitionProb_row (twoFlavorUnitary θ) E t α
  rw [leptonState_linearEntropy_eq_neutrino_of_equal_crossSections ha0 heq θ E t α,
    bipartiteLinearEntropy_singleModeState_of_card_eq_one_or_pred (by omega)
      (Or.inl (Finset.card_singleton 0)) hc,
    Finset.sum_singleton, ← transitionProb_eq_normSq_flavorEvolution]
  have h1 : 1 - transitionProb (twoFlavorUnitary θ) E t α 0 =
      transitionProb (twoFlavorUnitary θ) E t α 1 := by linarith
  rw [h1]

/-- For any nonzero cross sections, the output lepton state is entangled (`S_L > 0`) if and only
if the two-flavor neutrino oscillation probabilities satisfy `4 * P₀ * P₁ > 0`. -/
theorem leptonState_linearEntropy_pos_iff {a : Fin 2 → ℂ} (ha0 : a 0 ≠ 0) (ha1 : a 1 ≠ 0)
    (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) (α : Fin 2) :
    0 < bipartiteLinearEntropy ({0} : Finset (Fin 2))
        (Matrix.pureStateDensity (chargedCurrentLeptonState a θ E t α)) ↔
      0 < 4 * transitionProb (twoFlavorUnitary θ) E t α 0 *
        transitionProb (twoFlavorUnitary θ) E t α 1 := by
  have hden_pos : 0 < chargedCurrentNormSq (fun j ↦ ‖a j‖ ^ 2) θ E t α :=
    chargedCurrentNormSq_pos (sq_pos_of_pos (norm_pos_iff.mpr ha0))
      (sq_pos_of_pos (norm_pos_iff.mpr ha1)) θ E t α
  have ha0_sq : 0 < ‖a 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha0)
  have ha1_sq : 0 < ‖a 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha1)
  have hfac_pos :
      0 < ‖a 0‖ ^ 2 * ‖a 1‖ ^ 2 /
        (‖a 0‖ ^ 2 * transitionProb (twoFlavorUnitary θ) E t α 0 +
          ‖a 1‖ ^ 2 * transitionProb (twoFlavorUnitary θ) E t α 1) ^ 2 := by
    rw [← chargedCurrentNormSq_def (fun j ↦ ‖a j‖ ^ 2)]
    exact div_pos (mul_pos ha0_sq ha1_sq) (sq_pos_of_pos hden_pos)
  rw [leptonState_linearEntropy_eq ha0 ha1 θ E t α]
  have hrew :
      4 * (‖a 0‖ ^ 2 * ‖a 1‖ ^ 2 * transitionProb (twoFlavorUnitary θ) E t α 0 *
          transitionProb (twoFlavorUnitary θ) E t α 1) /
        (‖a 0‖ ^ 2 * transitionProb (twoFlavorUnitary θ) E t α 0 +
          ‖a 1‖ ^ 2 * transitionProb (twoFlavorUnitary θ) E t α 1) ^ 2 =
        (‖a 0‖ ^ 2 * ‖a 1‖ ^ 2 /
          (‖a 0‖ ^ 2 * transitionProb (twoFlavorUnitary θ) E t α 0 +
            ‖a 1‖ ^ 2 * transitionProb (twoFlavorUnitary θ) E t α 1) ^ 2) *
          (4 * transitionProb (twoFlavorUnitary θ) E t α 0 *
            transitionProb (twoFlavorUnitary θ) E t α 1) := by
    ring
  rw [hrew, mul_pos_iff_of_pos_left hfac_pos]

/-- Unbalanced beam-splitter condition: the output lepton state reaches maximal entanglement
(`S_L = 1`) if and only if the cross-section-weighted probabilities balance:
`‖a 0‖² P_{α → e}(t) = ‖a 1‖² P_{α → μ}(t)`. -/
theorem leptonState_linearEntropy_eq_one_iff {a : Fin 2 → ℂ} (ha0 : a 0 ≠ 0) (ha1 : a 1 ≠ 0)
    (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) (α : Fin 2) :
    bipartiteLinearEntropy ({0} : Finset (Fin 2))
        (Matrix.pureStateDensity (chargedCurrentLeptonState a θ E t α)) = 1 ↔
      ‖a 0‖ ^ 2 * transitionProb (twoFlavorUnitary θ) E t α 0 =
        ‖a 1‖ ^ 2 * transitionProb (twoFlavorUnitary θ) E t α 1 := by
  have hden_pos : 0 < chargedCurrentNormSq (fun j ↦ ‖a j‖ ^ 2) θ E t α :=
    chargedCurrentNormSq_pos (sq_pos_of_pos (norm_pos_iff.mpr ha0))
      (sq_pos_of_pos (norm_pos_iff.mpr ha1)) θ E t α
  rw [chargedCurrentNormSq_def] at hden_pos
  set x : ℝ := ‖a 0‖ ^ 2 * transitionProb (twoFlavorUnitary θ) E t α 0
  set y : ℝ := ‖a 1‖ ^ 2 * transitionProb (twoFlavorUnitary θ) E t α 1
  have hden_ne : (x + y) ^ 2 ≠ 0 := pow_ne_zero 2 hden_pos.ne'
  rw [leptonState_linearEntropy_eq ha0 ha1 θ E t α]
  have hrew :
      4 * (‖a 0‖ ^ 2 * ‖a 1‖ ^ 2 * transitionProb (twoFlavorUnitary θ) E t α 0 *
          transitionProb (twoFlavorUnitary θ) E t α 1) /
        (x + y) ^ 2 = (4 * x * y) / (x + y) ^ 2 := by
    simp only [x, y]
    ring
  rw [hrew, div_eq_one_iff_eq hden_ne]
  constructor
  · intro h
    have hsq : (x - y) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h
    rw [h]
    ring

/-! ### 2. Extended Models with Sterile Neutrinos -/

/-- The `3 × 3` active-flavor submatrix of the `(3 + k) × (3 + k)` unitary mixing matrix `U`. -/
noncomputable def activeMixingSubmatrix {k : ℕ} (U : Matrix.unitaryGroup (Fin (3 + k)) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun α β ↦
    (U : Matrix (Fin (3 + k)) (Fin (3 + k)) ℂ) (Fin.castAdd k α) (Fin.castAdd k β)

/-- Definitional expansion of `activeMixingSubmatrix`. -/
theorem activeMixingSubmatrix_def {k : ℕ} (U : Matrix.unitaryGroup (Fin (3 + k)) ℂ) :
    activeMixingSubmatrix U =
      Matrix.of fun α β ↦
        (U : Matrix (Fin (3 + k)) (Fin (3 + k)) ℂ) (Fin.castAdd k α) (Fin.castAdd k β) := by
  rfl

/-- Entry evaluation of `activeMixingSubmatrix`. -/
@[simp]
theorem activeMixingSubmatrix_apply {k : ℕ} (U : Matrix.unitaryGroup (Fin (3 + k)) ℂ)
    (α β : Fin 3) :
    activeMixingSubmatrix U α β =
      (U : Matrix (Fin (3 + k)) (Fin (3 + k)) ℂ) (Fin.castAdd k α) (Fin.castAdd k β) := by
  rfl

/-- The `3 × 3` observed active-flavor submatrix of the `(3 + k)`-mode flavor evolution
operator `Ũ(t)`. -/
noncomputable def activeFlavorEvolution {k : ℕ} (U : Matrix.unitaryGroup (Fin (3 + k)) ℂ)
    (E : Fin (3 + k) → ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun α β ↦
    (flavorEvolution U E t : Matrix (Fin (3 + k)) (Fin (3 + k)) ℂ)
      (Fin.castAdd k α) (Fin.castAdd k β)

/-- Definitional expansion of `activeFlavorEvolution`. -/
theorem activeFlavorEvolution_def {k : ℕ} (U : Matrix.unitaryGroup (Fin (3 + k)) ℂ)
    (E : Fin (3 + k) → ℝ) (t : ℝ) :
    activeFlavorEvolution U E t =
      Matrix.of fun α β ↦
        (flavorEvolution U E t : Matrix (Fin (3 + k)) (Fin (3 + k)) ℂ)
          (Fin.castAdd k α) (Fin.castAdd k β) := by
  rfl

/-- Entry evaluation of `activeFlavorEvolution`. -/
@[simp]
theorem activeFlavorEvolution_apply {k : ℕ} (U : Matrix.unitaryGroup (Fin (3 + k)) ℂ)
    (E : Fin (3 + k) → ℝ) (t : ℝ) (α β : Fin 3) :
    activeFlavorEvolution U E t α β =
      (flavorEvolution U E t : Matrix (Fin (3 + k)) (Fin (3 + k)) ℂ)
        (Fin.castAdd k α) (Fin.castAdd k β) := by
  rfl

/-- The `(3 + k)`-mode single-particle flavor-occupation state for `3` active and `k` sterile
neutrinos. -/
noncomputable def activeSterileNeutrinoState {k : ℕ} (U : Matrix.unitaryGroup (Fin (3 + k)) ℂ)
    (E : Fin (3 + k) → ℝ) (t : ℝ) (α : Fin (3 + k)) : QubitSpace (3 + k) :=
  singleModeState fun β : Fin (3 + k) ↦
    (flavorEvolution U E t : Matrix (Fin (3 + k)) (Fin (3 + k)) ℂ) α β

/-- Definitional expansion of `activeSterileNeutrinoState`. -/
theorem activeSterileNeutrinoState_def {k : ℕ} (U : Matrix.unitaryGroup (Fin (3 + k)) ℂ)
    (E : Fin (3 + k) → ℝ) (t : ℝ) (α : Fin (3 + k)) :
    activeSterileNeutrinoState U E t α =
      singleModeState fun β : Fin (3 + k) ↦
        (flavorEvolution U E t : Matrix (Fin (3 + k)) (Fin (3 + k)) ℂ) α β := by
  rfl

/-- Normalization of the `(3 + k)`-mode active-sterile neutrino state. -/
theorem isNormalizedState_activeSterileNeutrinoState {k : ℕ}
    (U : Matrix.unitaryGroup (Fin (3 + k)) ℂ) (E : Fin (3 + k) → ℝ) (t : ℝ)
    (α : Fin (3 + k)) :
    IsNormalizedState (activeSterileNeutrinoState U E t α) := by
  rw [activeSterileNeutrinoState_def]
  apply isNormalizedState_singleModeState
  simpa [← transitionProb_eq_normSq_flavorEvolution] using sum_transitionProb_row U E t α

/-- Single-mode average linear entropy `⟨S_L^{(1 : 2+k)}⟩` of the `(3 + k)`-mode active-sterile
neutrino state in terms of all transition probabilities. -/
theorem avgLinearEntropy_one_activeSterileNeutrinoState {k : ℕ}
    (U : Matrix.unitaryGroup (Fin (3 + k)) ℂ) (E : Fin (3 + k) → ℝ) (t : ℝ)
    (α : Fin (3 + k)) :
    avgLinearEntropy (3 + k) 1 (Matrix.pureStateDensity (activeSterileNeutrinoState U E t α)) =
      ((3 + k : ℕ) : ℝ)⁻¹ *
        ∑ β : Fin (3 + k), 4 * transitionProb U E t α β * (1 - transitionProb U E t α β) := by
  have hc : ∑ β : Fin (3 + k),
      ‖(flavorEvolution U E t : Matrix (Fin (3 + k)) (Fin (3 + k)) ℂ) α β‖ ^ 2 = 1 := by
    simpa [← transitionProb_eq_normSq_flavorEvolution] using sum_transitionProb_row U E t α
  rw [activeSterileNeutrinoState_def, avgLinearEntropy_one_singleModeState (by omega) hc]
  simp only [← transitionProb_eq_normSq_flavorEvolution]

/-- Probability conservation across the `3` active modes and `k` sterile modes. -/
theorem sum_active_transitionProb_add_sterile {k : ℕ}
    (U : Matrix.unitaryGroup (Fin (3 + k)) ℂ) (E : Fin (3 + k) → ℝ) (t : ℝ) (α : Fin 3) :
    ∑ β : Fin 3, transitionProb U E t (Fin.castAdd k α) (Fin.castAdd k β) +
      ∑ s : Fin k, transitionProb U E t (Fin.castAdd k α) (Fin.natAdd 3 s) = 1 := by
  rw [← Fin.sum_univ_add (fun γ : Fin (3 + k) ↦ transitionProb U E t (Fin.castAdd k α) γ)]
  exact sum_transitionProb_row U E t (Fin.castAdd k α)

/-- The total active-sector transition probability is at most `1`. -/
theorem sum_active_transitionProb_le_one {k : ℕ}
    (U : Matrix.unitaryGroup (Fin (3 + k)) ℂ) (E : Fin (3 + k) → ℝ) (t : ℝ) (α : Fin 3) :
    ∑ β : Fin 3, transitionProb U E t (Fin.castAdd k α) (Fin.castAdd k β) ≤ 1 := by
  have hsum := sum_active_transitionProb_add_sterile U E t α
  have hsterile : 0 ≤ ∑ s : Fin k, transitionProb U E t (Fin.castAdd k α) (Fin.natAdd 3 s) :=
    Finset.sum_nonneg fun s _ ↦ transitionProb_nonneg U E t (Fin.castAdd k α) (Fin.natAdd 3 s)
  linarith

/-- Nonzero leakage to a sterile mode forces the total active transition probability strictly
below `1`. -/
theorem sum_active_transitionProb_lt_one_of_sterile_pos {k : ℕ}
    (U : Matrix.unitaryGroup (Fin (3 + k)) ℂ) (E : Fin (3 + k) → ℝ) (t : ℝ)
    {α : Fin 3} {s : Fin k}
    (hs : 0 < transitionProb U E t (Fin.castAdd k α) (Fin.natAdd 3 s)) :
    ∑ β : Fin 3, transitionProb U E t (Fin.castAdd k α) (Fin.castAdd k β) < 1 := by
  have hsum := sum_active_transitionProb_add_sterile U E t α
  have hsterile : 0 < ∑ s' : Fin k, transitionProb U E t (Fin.castAdd k α) (Fin.natAdd 3 s') :=
    lt_of_lt_of_le hs (Finset.single_le_sum
      (fun s' _ ↦ transitionProb_nonneg U E t (Fin.castAdd k α) (Fin.natAdd 3 s'))
      (Finset.mem_univ s))
  linarith

private lemma unitary_row_norm_sq_sum {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (Fin N) ℂ) (α : Fin N) :
    ∑ β : Fin N, ‖M α β‖ ^ 2 = 1 := by
  have hentry : ∑ β : Fin N, M α β * star (M α β) = 1 := by
    have h := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp hM) α) α
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using h
  have hcast : ((∑ β : Fin N, ‖M α β‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum]
    refine (Finset.sum_congr rfl fun β _ ↦ ?_).trans hentry
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact_mod_cast hcast

/-- Any nonzero active-to-sterile mixing entry makes the `3 × 3` observed active mixing
submatrix non-unitary. -/
theorem activeMixingSubmatrix_not_unitary_of_sterile_mixing {k : ℕ}
    (U : Matrix.unitaryGroup (Fin (3 + k)) ℂ)
    (h : ∃ (α : Fin 3) (s : Fin k),
      (U : Matrix (Fin (3 + k)) (Fin (3 + k)) ℂ) (Fin.castAdd k α) (Fin.natAdd 3 s) ≠ 0) :
    activeMixingSubmatrix U ∉ Matrix.unitaryGroup (Fin 3) ℂ := by
  intro hunit
  obtain ⟨α, s, hs⟩ := h
  have hrow_act := unitary_row_norm_sq_sum (activeMixingSubmatrix U) hunit α
  have hrow_full := unitary_row_norm_sq_sum (U : Matrix (Fin (3 + k)) (Fin (3 + k)) ℂ) U.prop
    (Fin.castAdd k α)
  rw [Fin.sum_univ_add] at hrow_full
  simp only [activeMixingSubmatrix_apply] at hrow_act
  have hpos : 0 <
      ‖(U : Matrix (Fin (3 + k)) (Fin (3 + k)) ℂ) (Fin.castAdd k α) (Fin.natAdd 3 s)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hs)
  have hsterile : 0 < ∑ s' : Fin k,
      ‖(U : Matrix (Fin (3 + k)) (Fin (3 + k)) ℂ) (Fin.castAdd k α) (Fin.natAdd 3 s')‖ ^ 2 :=
    lt_of_lt_of_le hpos (Finset.single_le_sum
      (fun s' _ ↦ sq_nonneg
        ‖(U : Matrix (Fin (3 + k)) (Fin (3 + k)) ℂ) (Fin.castAdd k α) (Fin.natAdd 3 s')‖)
      (Finset.mem_univ s))
  linarith

/-- Any nonzero transition probability into a sterile neutrino mode makes the `3 × 3` observed
active flavor evolution submatrix non-unitary. -/
theorem activeFlavorEvolution_not_unitary_of_sterile_leakage {k : ℕ}
    (U : Matrix.unitaryGroup (Fin (3 + k)) ℂ) (E : Fin (3 + k) → ℝ) (t : ℝ)
    (h : ∃ (α : Fin 3) (s : Fin k),
      0 < transitionProb U E t (Fin.castAdd k α) (Fin.natAdd 3 s)) :
    activeFlavorEvolution U E t ∉ Matrix.unitaryGroup (Fin 3) ℂ := by
  intro hunit
  obtain ⟨α, s, hs⟩ := h
  have hrow := unitary_row_norm_sq_sum (activeFlavorEvolution U E t) hunit α
  have hact_eq :
      ∑ β : Fin 3, transitionProb U E t (Fin.castAdd k α) (Fin.castAdd k β) = 1 := by
    simpa [activeFlavorEvolution_apply, transitionProb_eq_normSq_flavorEvolution] using hrow
  have hlt := sum_active_transitionProb_lt_one_of_sterile_pos U E t hs
  linarith

private noncomputable def sterileWitnessUnitary : Matrix.unitaryGroup (Fin (3 + 1)) ℂ :=
  ⟨(1 / 2 : ℂ) •
      Matrix.of ![![1, 1, 1, 1], ![1, -1, 1, -1], ![1, 1, -1, -1], ![1, -1, -1, 1]], by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_four, map_inv₀, map_ofNat] <;>
      norm_num⟩

/-- Non-vacuity witness for `k = 1` (`4` modes): there exists a unitary `4 × 4` mixing matrix,
energy spectrum, and time whose observed `3 × 3` active evolution submatrix fails to be
unitary. -/
theorem exists_sterile_nonUnitary_activeEvolution :
    ∃ (U : Matrix.unitaryGroup (Fin (3 + 1)) ℂ) (E : Fin (3 + 1) → ℝ) (t : ℝ),
      activeFlavorEvolution U E t ∉ Matrix.unitaryGroup (Fin 3) ℂ := by
  refine ⟨sterileWitnessUnitary, ![0, 0, 0, Real.pi], 1, ?_⟩
  apply activeFlavorEvolution_not_unitary_of_sterile_leakage
  refine ⟨0, 0, ?_⟩
  have hexp : Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
    rw [show -(Complex.I * (Real.pi : ℂ)) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hentry :
      (flavorEvolution sterileWitnessUnitary ![0, 0, 0, Real.pi] 1 :
          Matrix (Fin 4) (Fin 4) ℂ) (Fin.castAdd 1 0) (Fin.natAdd 3 0) = (-1 / 2 : ℂ) := by
    change (flavorEvolution sterileWitnessUnitary ![0, 0, 0, Real.pi] 1 :
        Matrix (Fin 4) (Fin 4) ℂ) 0 3 = (-1 / 2 : ℂ)
    rw [flavorEvolution_apply, Fin.sum_univ_four]
    simp only [Nat.reduceAdd, sterileWitnessUnitary, Nat.succ_eq_add_one, one_div, smul_of,
      smul_cons, smul_eq_mul, mul_one, smul_empty, mul_neg, Fin.isValue, of_apply, cons_val',
      cons_val_zero, cons_val_fin_one, Complex.ofReal_zero, mul_zero, Complex.ofReal_one,
      Complex.exp_zero, cons_val, cons_val_one, star_inv₀, star_ofNat, star_neg, add_neg_cancel,
      zero_add, neg_mul, hexp]
    norm_num
  rw [transitionProb_eq_normSq_flavorEvolution, hentry]
  norm_num

end Papers.arxiv_0707_4476
