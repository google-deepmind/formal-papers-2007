module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Blasone, Fabio Dell'Anno, Silvio De
   Siena, Fabrizio Illuminati, "Entanglement in neutrino oscillations", arXiv:0707.4476 (v1),
   https://arxiv.org/abs/0707.4476v1, DOI: https://doi.org/10.1209/0295-5075/85/50002. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_0707_4476.Mixing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Neutrino Kets, Transition Probabilities, and CP/T Asymmetry

This module formalizes flavor/mass eigenstates, neutrino oscillation probabilities, the
ultra-relativistic energy-difference approximation, two-flavor oscillation formulas, and CP/T
asymmetries from Blasone, Dell'Anno, De Siena, and Illuminati, *Entanglement in neutrino
oscillations* (`arXiv:0707.4476v1`), under standard Lean axioms:

* Mass and flavor eigenstates `massKet`, `flavorKet` (Eq. 2), `evolvedMassKet`,
  `evolvedFlavorKet`, orthonormality, and transition probabilities `transitionProb` (Eq. 4)
  with unitarity sum rules and symmetry properties.
* Relativistic energy `relEnergy`, exact algebraic difference `relEnergy_sub_relEnergy`, error
  bound `abs_relEnergy_diff_sub_approx_le`, and high-momentum limit `tendsto_relEnergy_diff_div`.
* Explicit two-flavor oscillation probabilities (`twoFlavor_transitionProb_*`).
* CP and T asymmetries (`cpAsymmetry`, `tAsymmetry`, Eq. 14), CPT equality
  `cpAsymmetry_eq_tAsymmetry`, the 3-flavor Jarlskog invariant identity
  `threeFlavor_cpAsymmetry_zero_one`, and an explicit non-vanishing witness.
-/

public section

namespace Papers.arxiv_0707_4476

open scoped ComplexConjugate InnerProductSpace Matrix

/-! ### 1. Mass and Flavor Kets and Transition Probabilities -/

/-- The definite-mass orthonormal ket `|ν_j⟩` in `EuclideanSpace ℂ (Fin N)`. -/
noncomputable def massKet {N : ℕ} (j : Fin N) : EuclideanSpace ℂ (Fin N) :=
  EuclideanSpace.single j 1

/-- Definitional expansion of `massKet`. -/
theorem massKet_def {N : ℕ} (j : Fin N) : massKet j = EuclideanSpace.single j 1 := by rfl

/-- The definite-flavor ket `|ν_α⟩ = ∑ j, U_{α j} |ν_j⟩`. -/
noncomputable def flavorKet {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (α : Fin N) :
    EuclideanSpace ℂ (Fin N) :=
  ∑ j, (U : Matrix (Fin N) (Fin N) ℂ) α j • massKet j

/-- Definitional expansion of `flavorKet`. -/
theorem flavorKet_def {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (α : Fin N) :
    flavorKet U α = ∑ j, (U : Matrix (Fin N) (Fin N) ℂ) α j • massKet j := by rfl

/-- The time-evolved mass ket `|ν_j(t)⟩ = e^{-i E_j t} |ν_j⟩`. -/
noncomputable def evolvedMassKet {N : ℕ} (E : Fin N → ℝ) (t : ℝ) (j : Fin N) :
    EuclideanSpace ℂ (Fin N) :=
  Complex.exp (-Complex.I * (E j : ℂ) * (t : ℂ)) • massKet j

/-- Definitional expansion of `evolvedMassKet`. -/
theorem evolvedMassKet_def {N : ℕ} (E : Fin N → ℝ) (t : ℝ) (j : Fin N) :
    evolvedMassKet E t j = Complex.exp (-Complex.I * (E j : ℂ) * (t : ℂ)) • massKet j := by rfl

/-- The time-evolved flavor ket `|ν_α(t)⟩ = ∑ j, U_{α j} |ν_j(t)⟩`. -/
noncomputable def evolvedFlavorKet {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) (α : Fin N) : EuclideanSpace ℂ (Fin N) :=
  ∑ j, (U : Matrix (Fin N) (Fin N) ℂ) α j • evolvedMassKet E t j

/-- Definitional expansion of `evolvedFlavorKet`. -/
theorem evolvedFlavorKet_def {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) (α : Fin N) :
    evolvedFlavorKet U E t α =
      ∑ j, (U : Matrix (Fin N) (Fin N) ℂ) α j • evolvedMassKet E t j := by rfl

/-- Orthonormality of the mass eigenstates: `⟨ν_j | ν_k⟩ = δ_{j k}`. -/
@[simp]
theorem inner_massKet {N : ℕ} (j k : Fin N) :
    ⟪massKet j, massKet k⟫_ℂ = if j = k then 1 else 0 := by
  classical
  rw [massKet_def, massKet_def, EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul, PiLp.single_apply]

private lemma unitary_mul_conjTranspose_entry {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (α β : Fin N) :
    ∑ j, (U : Matrix (Fin N) (Fin N) ℂ) α j *
        star ((U : Matrix (Fin N) (Fin N) ℂ) β j) =
      if α = β then 1 else 0 := by
  have h := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp U.prop) α) β
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, mul_comm] using h

private lemma unitary_conjTranspose_mul_entry {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (j k : Fin N) :
    ∑ α, star ((U : Matrix (Fin N) (Fin N) ℂ) α j) *
        (U : Matrix (Fin N) (Fin N) ℂ) α k =
      if j = k then 1 else 0 := by
  have h := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp U.prop) j) k
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using h

/-- Orthonormality of the flavor eigenstates: `⟨ν_α | ν_β⟩ = δ_{α β}`. -/
@[simp]
theorem inner_flavorKet {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (α β : Fin N) :
    ⟪flavorKet U α, flavorKet U β⟫_ℂ = if α = β then 1 else 0 := by
  simp only [flavorKet_def, sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_massKet,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← RCLike.star_def, unitary_mul_conjTranspose_entry U β α, eq_comm]

/-- Expansion of the evolved flavor state in the flavor basis:
`|ν_α(t)⟩ = ∑ β, Ũ_{α β}(t) |ν_β⟩`. -/
theorem evolvedFlavorKet_eq_sum_flavorEvolution {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) (α : Fin N) :
    evolvedFlavorKet U E t α =
      ∑ β, (flavorEvolution U E t : Matrix (Fin N) (Fin N) ℂ) α β • flavorKet U β := by
  have hmul : flavorEvolution U E t * U = U * massEvolutionUnitary E t := by
    rw [flavorEvolution_def]
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  simp only [evolvedFlavorKet_def, evolvedMassKet_def, flavorKet_def, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 :
      (∑ β, (flavorEvolution U E t : Matrix (Fin N) (Fin N) ℂ) α β *
          (U : Matrix (Fin N) (Fin N) ℂ) β j) =
        ((flavorEvolution U E t * U : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) α j := by
    simp [Matrix.mul_apply]
  rw [← Finset.sum_smul, h1, hmul, Matrix.UnitaryGroup.mul_apply, massEvolutionUnitary_coe,
    Matrix.mul_diagonal]

/-- Inner product identity `⟨ν_β | ν_α(t)⟩ = Ũ_{α β}(t)`. -/
@[simp]
theorem inner_flavorKet_evolvedFlavorKet {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) (α β : Fin N) :
    ⟪flavorKet U β, evolvedFlavorKet U E t α⟫_ℂ =
      (flavorEvolution U E t : Matrix (Fin N) (Fin N) ℂ) α β := by
  rw [evolvedFlavorKet_eq_sum_flavorEvolution, inner_sum, Finset.sum_eq_single β]
  · rw [inner_smul_right, inner_flavorKet]; simp
  · intro γ _ hγβ; simp [inner_smul_right, Ne.symm hγβ]
  · intro hnot; exact absurd (Finset.mem_univ β) hnot

/-- The flavor transition probability `P_{ν_α → ν_β}(t) = |⟨ν_β | ν_α(t)⟩|²`. -/
noncomputable def transitionProb {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) (α β : Fin N) : ℝ :=
  ‖⟪flavorKet U β, evolvedFlavorKet U E t α⟫_ℂ‖ ^ 2

/-- Definitional expansion of `transitionProb`. -/
theorem transitionProb_def {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) (α β : Fin N) :
    transitionProb U E t α β = ‖⟪flavorKet U β, evolvedFlavorKet U E t α⟫_ℂ‖ ^ 2 := by rfl

/-- Matrix-entry identity `P_{ν_α → ν_β}(t) = |Ũ_{α β}(t)|²`. -/
theorem transitionProb_eq_normSq_flavorEvolution {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) (α β : Fin N) :
    transitionProb U E t α β =
      ‖(flavorEvolution U E t : Matrix (Fin N) (Fin N) ℂ) α β‖ ^ 2 := by
  rw [transitionProb_def, inner_flavorKet_evolvedFlavorKet]

/-- Transition probabilities are nonnegative. -/
theorem transitionProb_nonneg {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) (α β : Fin N) :
    0 ≤ transitionProb U E t α β :=
  sq_nonneg _

/-- Row unitarity sum rule: `∑ β, P_{ν_α → ν_β}(t) = 1`. -/
theorem sum_transitionProb_row {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) (α : Fin N) :
    ∑ β, transitionProb U E t α β = 1 := by
  simp only [transitionProb_eq_normSq_flavorEvolution]
  have hrow :
      ((∑ β, ‖(flavorEvolution U E t : Matrix (Fin N) (Fin N) ℂ) α β‖ ^ 2 : ℝ) : ℂ) = 1 := by
    have hmul := unitary_mul_conjTranspose_entry (flavorEvolution U E t) α α
    simp only [ite_true] at hmul
    rw [Complex.ofReal_sum]
    refine (Finset.sum_congr rfl fun β _ ↦ ?_).trans hmul
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact_mod_cast hrow

/-- Column unitarity sum rule: `∑ α, P_{ν_α → ν_β}(t) = 1`. -/
theorem sum_transitionProb_col {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) (β : Fin N) :
    ∑ α, transitionProb U E t α β = 1 := by
  simp only [transitionProb_eq_normSq_flavorEvolution]
  have hcol :
      ((∑ α, ‖(flavorEvolution U E t : Matrix (Fin N) (Fin N) ℂ) α β‖ ^ 2 : ℝ) : ℂ) = 1 := by
    have hmul := unitary_conjTranspose_mul_entry (flavorEvolution U E t) β β
    simp only [ite_true] at hmul
    rw [Complex.ofReal_sum]
    refine (Finset.sum_congr rfl fun α _ ↦ ?_).trans hmul
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact_mod_cast hcol

/-- Every transition probability is at most `1`. -/
theorem transitionProb_le_one {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) (α β : Fin N) :
    transitionProb U E t α β ≤ 1 := by
  calc transitionProb U E t α β
      ≤ ∑ γ, transitionProb U E t α γ :=
        Finset.single_le_sum (fun γ _ ↦ transitionProb_nonneg U E t α γ) (Finset.mem_univ β)
    _ = 1 := sum_transitionProb_row U E t α

/-- At `t = 0`, `P_{ν_α → ν_β}(0) = δ_{α β}`. -/
@[simp]
theorem transitionProb_zero {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (α β : Fin N) :
    transitionProb U E 0 α β = if α = β then 1 else 0 := by
  rw [transitionProb_eq_normSq_flavorEvolution, flavorEvolution_zero]
  by_cases h : α = β <;> simp [h]

/-- Time reversal swaps initial and final flavors in transition probabilities:
`P_{ν_α → ν_β}(-t) = P_{ν_β → ν_α}(t)`. -/
theorem transitionProb_neg {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) (α β : Fin N) :
    transitionProb U E (-t) α β = transitionProb U E t β α := by
  rw [transitionProb_eq_normSq_flavorEvolution, transitionProb_eq_normSq_flavorEvolution,
    flavorEvolution_neg, Matrix.conjTranspose_apply, norm_star]

/-- Complex conjugation of `U` swaps initial and final flavors in transition probabilities:
`P^{(U*)}_{ν_α → ν_β}(t) = P^{(U)}_{ν_β → ν_α}(t)`. -/
theorem transitionProb_conjUnitary {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) (α β : Fin N) :
    transitionProb (conjUnitary U) E t α β = transitionProb U E t β α := by
  rw [transitionProb_eq_normSq_flavorEvolution, transitionProb_eq_normSq_flavorEvolution,
    flavorEvolution_conjUnitary, Matrix.transpose_apply]

/-- Majorana phases on `U` leave all transition probabilities unchanged. -/
theorem transitionProb_mul_diagPhaseUnitary {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (φ E : Fin N → ℝ) (t : ℝ) (α β : Fin N) :
    transitionProb (U * diagPhaseUnitary φ) E t α β = transitionProb U E t α β := by
  simp only [transitionProb_eq_normSq_flavorEvolution, flavorEvolution_mul_diagPhaseUnitary]

/-- Transition probabilities depend only on energy differences `E j - E k`, hence are invariant
under global energy shifts `E j ↦ E j + E₀`. -/
theorem transitionProb_shift {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (E₀ t : ℝ) (α β : Fin N) :
    transitionProb U (fun j ↦ E j + E₀) t α β = transitionProb U E t α β := by
  rw [transitionProb_eq_normSq_flavorEvolution, transitionProb_eq_normSq_flavorEvolution,
    flavorEvolution_shift, Matrix.smul_apply, smul_eq_mul, norm_mul]
  have hnorm : ‖Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ))‖ = 1 := by
    rw [show -Complex.I * (E₀ : ℂ) * (t : ℂ) = (((-(E₀ * t) : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm, one_mul]

private lemma norm_sq_sum_fin {N : ℕ} (w : Fin N → ℂ) :
    ‖∑ j : Fin N, w j‖ ^ 2 = ∑ j : Fin N, ∑ k : Fin N, (w j * star (w k)).re := by
  have hmul : (∑ j, w j) * star (∑ k, w k) = ((‖∑ j, w j‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre := congrArg Complex.re hmul
  rw [Complex.ofReal_re, star_sum, Finset.sum_mul] at hre
  simp only [Finset.mul_sum] at hre
  simp_rw [Complex.re_sum] at hre
  exact hre.symm

private lemma star_exp_neg_I_mul_real (x : ℝ) :
    star (Complex.exp (-Complex.I * (x : ℂ))) = Complex.exp (Complex.I * (x : ℂ)) := by
  change starRingEnd ℂ (Complex.exp (-Complex.I * (x : ℂ))) = _
  rw [← Complex.exp_conj]
  simp [Complex.conj_ofReal]

/-- Explicit interference expansion of `P_{ν_α → ν_β}(t)` showing dependence solely on the energy
differences `ΔE_{jk} = E j - E k`. -/
theorem transitionProb_eq_sum_energyDiff {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) (α β : Fin N) :
    transitionProb U E t α β =
      ∑ j : Fin N, ∑ k : Fin N,
        (((U : Matrix (Fin N) (Fin N) ℂ) α j * star ((U : Matrix (Fin N) (Fin N) ℂ) β j)) *
          star ((U : Matrix (Fin N) (Fin N) ℂ) α k * star ((U : Matrix (Fin N) (Fin N) ℂ) β k)) *
          Complex.exp (-Complex.I * ((E j - E k : ℝ) : ℂ) * (t : ℂ))).re := by
  rw [transitionProb_eq_normSq_flavorEvolution, flavorEvolution_apply, norm_sq_sum_fin]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  simp only [star_mul, star_star, show -Complex.I * (E k : ℂ) * (t : ℂ) =
    -Complex.I * ((E k * t : ℝ) : ℂ) by push_cast; ring, star_exp_neg_I_mul_real]
  have hexp : Complex.exp (-Complex.I * (E j : ℂ) * (t : ℂ)) *
      Complex.exp (Complex.I * ((E k * t : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((E j - E k : ℝ) : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc _ = ((U : Matrix (Fin N) (Fin N) ℂ) α j * star ((U : Matrix (Fin N) (Fin N) ℂ) β j)) *
          ((U : Matrix (Fin N) (Fin N) ℂ) β k * star ((U : Matrix (Fin N) (Fin N) ℂ) α k)) *
          (Complex.exp (-Complex.I * (E j : ℂ) * (t : ℂ)) *
            Complex.exp (Complex.I * ((E k * t : ℝ) : ℂ))) := by ring
    _ = _ := by rw [hexp]

/-! ### 2. Relativistic Energy Differences and Two-Flavor Oscillation Formulas -/

/-- Relativistic energy `√(p² + m²)` of a neutrino of mass `m` and momentum magnitude `p`. -/
noncomputable def relEnergy (m p : ℝ) : ℝ := Real.sqrt (p ^ 2 + m ^ 2)

/-- Definitional expansion of `relEnergy`. -/
theorem relEnergy_def (m p : ℝ) : relEnergy m p = Real.sqrt (p ^ 2 + m ^ 2) := by rfl

private lemma le_relEnergy (m : ℝ) {p : ℝ} (hp : 0 < p) : p ≤ relEnergy m p := by
  rw [relEnergy_def]
  calc p = Real.sqrt (p ^ 2) := (Real.sqrt_sq hp.le).symm
    _ ≤ Real.sqrt (p ^ 2 + m ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg m))

private lemma relEnergy_sub_le (m : ℝ) {p : ℝ} (hp : 0 < p) :
    relEnergy m p - p ≤ m ^ 2 / (2 * p) := by
  have hle := le_relEnergy m hp
  have hs : (relEnergy m p - p) * (relEnergy m p + p) = m ^ 2 := by
    have := Real.sq_sqrt (add_nonneg (sq_nonneg p) (sq_nonneg m))
    rw [← relEnergy_def] at this; nlinarith
  rw [le_div_iff₀ (by linarith)]; nlinarith

/-- Exact algebraic energy difference `E_j - E_k = (m_j² - m_k²) / (E_j + E_k)`. -/
theorem relEnergy_sub_relEnergy {m₁ m₂ p : ℝ} (hp : 0 < p) :
    relEnergy m₁ p - relEnergy m₂ p = (m₁ ^ 2 - m₂ ^ 2) / (relEnergy m₁ p + relEnergy m₂ p) := by
  have hpos : 0 < relEnergy m₁ p + relEnergy m₂ p := by
    linarith [le_relEnergy m₁ hp, le_relEnergy m₂ hp]
  rw [eq_div_iff hpos.ne']
  have hs1 : relEnergy m₁ p ^ 2 = p ^ 2 + m₁ ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg p) (sq_nonneg m₁))
  have hs2 : relEnergy m₂ p ^ 2 = p ^ 2 + m₂ ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg p) (sq_nonneg m₂))
  nlinarith

/-- Ultra-relativistic error bound comparing `ΔE₁₂` with `Δm₁₂² / (2p)` for `p > 0`. -/
theorem abs_relEnergy_diff_sub_approx_le {m₁ m₂ p : ℝ} (hp : 0 < p) :
    |relEnergy m₁ p - relEnergy m₂ p - (m₁ ^ 2 - m₂ ^ 2) / (2 * p)| ≤
      |m₁ ^ 2 - m₂ ^ 2| * (m₁ ^ 2 + m₂ ^ 2) / (8 * p ^ 3) := by
  have hsum : 2 * p ≤ relEnergy m₁ p + relEnergy m₂ p := by
    linarith [le_relEnergy m₁ hp, le_relEnergy m₂ hp]
  have hpos : 0 < relEnergy m₁ p + relEnergy m₂ p := by linarith
  have hdiff : relEnergy m₁ p + relEnergy m₂ p - 2 * p ≤ (m₁ ^ 2 + m₂ ^ 2) / (2 * p) := by
    linarith [relEnergy_sub_le m₁ hp, relEnergy_sub_le m₂ hp, add_div (m₁ ^ 2) (m₂ ^ 2) (2 * p)]
  rw [relEnergy_sub_relEnergy hp]
  have hid :
      (m₁ ^ 2 - m₂ ^ 2) / (relEnergy m₁ p + relEnergy m₂ p) - (m₁ ^ 2 - m₂ ^ 2) / (2 * p) =
        -(m₁ ^ 2 - m₂ ^ 2) * (relEnergy m₁ p + relEnergy m₂ p - 2 * p) /
          ((relEnergy m₁ p + relEnergy m₂ p) * (2 * p)) := by
    field_simp [hpos.ne', hp.ne']; ring
  rw [hid, abs_div, abs_mul, abs_neg, abs_of_pos (mul_pos hpos (by linarith)),
    abs_of_nonneg (by linarith : 0 ≤ relEnergy m₁ p + relEnergy m₂ p - 2 * p)]
  calc _ ≤ |m₁ ^ 2 - m₂ ^ 2| * ((m₁ ^ 2 + m₂ ^ 2) / (2 * p)) / (4 * p ^ 2) :=
        div_le_div₀ (mul_nonneg (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)) (by positivity)
          (calc 4 * p ^ 2 = (2 * p) * (2 * p) := by ring
            _ ≤ (relEnergy m₁ p + relEnergy m₂ p) * (2 * p) :=
              mul_le_mul_of_nonneg_right hsum (by linarith))
    _ = |m₁ ^ 2 - m₂ ^ 2| * (m₁ ^ 2 + m₂ ^ 2) / (8 * p ^ 3) := by field_simp [hp.ne']; ring

/-- High-momentum asymptotic limit `2 p (E₁(p) - E₂(p)) → m₁² - m₂²` as `p → ∞`. -/
theorem tendsto_two_mul_relEnergy_diff (m₁ m₂ : ℝ) :
    Filter.Tendsto (fun p : ℝ ↦ 2 * p * (relEnergy m₁ p - relEnergy m₂ p))
      Filter.atTop (nhds (m₁ ^ 2 - m₂ ^ 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hg :
      Filter.Tendsto (fun p : ℝ ↦ |m₁ ^ 2 - m₂ ^ 2| * (m₁ ^ 2 + m₂ ^ 2) / 4 * (p ^ 2)⁻¹)
        Filter.atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := |m₁ ^ 2 - m₂ ^ 2| * (m₁ ^ 2 + m₂ ^ 2) / 4)).mul
      (tendsto_inv_atTop_zero.pow 2)
    simp only [inv_pow, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at h
    exact h
  refine squeeze_zero'
    (f := fun p : ℝ ↦ ‖2 * p * (relEnergy m₁ p - relEnergy m₂ p) - (m₁ ^ 2 - m₂ ^ 2)‖)
    (g := fun p : ℝ ↦ |m₁ ^ 2 - m₂ ^ 2| * (m₁ ^ 2 + m₂ ^ 2) / 4 * (p ^ 2)⁻¹)
    (Filter.eventually_atTop.mpr ⟨1, fun p _ ↦ norm_nonneg _⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩) hg
  have hp0 : 0 < p := by linarith
  have hbd := abs_relEnergy_diff_sub_approx_le (m₁ := m₁) (m₂ := m₂) hp0
  have hid : 2 * p * (relEnergy m₁ p - relEnergy m₂ p) - (m₁ ^ 2 - m₂ ^ 2) =
      2 * p * (relEnergy m₁ p - relEnergy m₂ p - (m₁ ^ 2 - m₂ ^ 2) / (2 * p)) := by
    field_simp [hp0.ne']
  rw [Real.norm_eq_abs, hid, abs_mul, abs_of_pos (by linarith : 0 < 2 * p)]
  calc 2 * p * |relEnergy m₁ p - relEnergy m₂ p - (m₁ ^ 2 - m₂ ^ 2) / (2 * p)|
      ≤ 2 * p * (|m₁ ^ 2 - m₂ ^ 2| * (m₁ ^ 2 + m₂ ^ 2) / (8 * p ^ 3)) :=
        mul_le_mul_of_nonneg_left hbd (by linarith)
    _ = |m₁ ^ 2 - m₂ ^ 2| * (m₁ ^ 2 + m₂ ^ 2) / 4 * (p ^ 2)⁻¹ := by field_simp [hp0.ne']; ring

/-- Ratio limit `(E₁(p) - E₂(p)) / ((m₁² - m₂²) / (2p)) → 1` as `p → ∞` when `m₁² ≠ m₂²`. -/
theorem tendsto_relEnergy_diff_div {m₁ m₂ : ℝ} (hm : m₁ ^ 2 ≠ m₂ ^ 2) :
    Filter.Tendsto
      (fun p : ℝ ↦ (relEnergy m₁ p - relEnergy m₂ p) / ((m₁ ^ 2 - m₂ ^ 2) / (2 * p)))
      Filter.atTop (nhds 1) := by
  have hsub : m₁ ^ 2 - m₂ ^ 2 ≠ 0 := sub_ne_zero.mpr hm
  have hdiv :
      Filter.Tendsto (fun p : ℝ ↦ 2 * p * (relEnergy m₁ p - relEnergy m₂ p) / (m₁ ^ 2 - m₂ ^ 2))
        Filter.atTop (nhds ((m₁ ^ 2 - m₂ ^ 2) / (m₁ ^ 2 - m₂ ^ 2))) :=
    (tendsto_two_mul_relEnergy_diff m₁ m₂).div_const (m₁ ^ 2 - m₂ ^ 2)
  rw [div_self hsub] at hdiv
  refine hdiv.congr' (Filter.eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩)
  have hp0 : p ≠ 0 := by linarith
  field_simp [hp0, hsub]

/-- Explicit two-flavor off-diagonal transition probability:
`P_{ν_e → ν_μ}(t) = sin²(2θ) sin²((E₁ - E₀)t / 2)`. -/
theorem twoFlavor_transitionProb_zero_one (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) :
    transitionProb (twoFlavorUnitary θ) E t 0 1 =
      Real.sin (2 * θ) ^ 2 * Real.sin ((E 1 - E 0) * t / 2) ^ 2 := by
  rw [transitionProb_eq_normSq_flavorEvolution, flavorEvolution_apply, Fin.sum_univ_two]
  simp only [twoFlavorUnitary_apply_zero_zero, twoFlavorUnitary_apply_zero_one,
    twoFlavorUnitary_apply_one_zero, twoFlavorUnitary_apply_one_one, Complex.star_def,
    Complex.conj_ofReal, map_neg]
  let α : ℝ := (E 1 + E 0) * t / 2
  let β : ℝ := (E 1 - E 0) * t / 2
  have hE1 : -Complex.I * (E 1 : ℂ) * (t : ℂ) = -((α : ℂ) * Complex.I) + -((β : ℂ) * Complex.I) :=
    by simp only [α, β]; push_cast; ring
  have hE0 : -Complex.I * (E 0 : ℂ) * (t : ℂ) = -((α : ℂ) * Complex.I) + (β : ℂ) * Complex.I :=
    by simp only [α, β]; push_cast; ring
  have hfactor :
      (Real.cos θ : ℂ) * Complex.exp (-Complex.I * (E 0 : ℂ) * (t : ℂ)) * -(Real.sin θ : ℂ) +
        (Real.sin θ : ℂ) * Complex.exp (-Complex.I * (E 1 : ℂ) * (t : ℂ)) * (Real.cos θ : ℂ) =
      ((Real.cos θ * Real.sin θ : ℝ) : ℂ) * Complex.exp (-((α : ℂ) * Complex.I)) *
        (Complex.exp (-((β : ℂ) * Complex.I)) - Complex.exp ((β : ℂ) * Complex.I)) := by
    rw [hE1, hE0, Complex.exp_add, Complex.exp_add]; push_cast; ring
  have hdiff :
      Complex.exp (-((β : ℂ) * Complex.I)) - Complex.exp ((β : ℂ) * Complex.I) =
        -(((2 * Real.sin β : ℝ) : ℂ) * Complex.I) := by
    rw [show -((β : ℂ) * Complex.I) = ((-β : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hexp_norm : ‖Complex.exp (-((α : ℂ) * Complex.I))‖ = 1 := by
    rw [show -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hfactor, hdiff, norm_mul, norm_mul, mul_pow, mul_pow, norm_neg, norm_mul, hexp_norm, one_pow,
    mul_one, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, Real.sin_two_mul]
  ring

/-- Explicit two-flavor off-diagonal transition probability `P_{ν_μ → ν_e}(t)`. -/
theorem twoFlavor_transitionProb_one_zero (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) :
    transitionProb (twoFlavorUnitary θ) E t 1 0 =
      Real.sin (2 * θ) ^ 2 * Real.sin ((E 1 - E 0) * t / 2) ^ 2 := by
  rw [← transitionProb_neg, twoFlavor_transitionProb_zero_one]
  congr 1
  rw [show (E 1 - E 0) * (-t) / 2 = -((E 1 - E 0) * t / 2) by ring, Real.sin_neg, neg_sq]

/-- Explicit two-flavor survival probability `P_{ν_e → ν_e}(t)`. -/
theorem twoFlavor_transitionProb_zero_zero (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) :
    transitionProb (twoFlavorUnitary θ) E t 0 0 =
      1 - Real.sin (2 * θ) ^ 2 * Real.sin ((E 1 - E 0) * t / 2) ^ 2 := by
  have h := sum_transitionProb_row (twoFlavorUnitary θ) E t 0
  rw [Fin.sum_univ_two, twoFlavor_transitionProb_zero_one] at h
  linarith

/-- Explicit two-flavor survival probability `P_{ν_μ → ν_μ}(t)`. -/
theorem twoFlavor_transitionProb_one_one (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) :
    transitionProb (twoFlavorUnitary θ) E t 1 1 =
      1 - Real.sin (2 * θ) ^ 2 * Real.sin ((E 1 - E 0) * t / 2) ^ 2 := by
  have h := sum_transitionProb_row (twoFlavorUnitary θ) E t 1
  rw [Fin.sum_univ_two, twoFlavor_transitionProb_one_zero] at h
  linarith

/-! ### 3. CP and T Asymmetries and the Three-Flavor Jarlskog Invariant -/

/-- The $CP$-violation asymmetry
`Δ_{CP}^{α, β} = P(ν_α → ν_β; t) - P(ν̄_α → ν̄_β; t)`, where CP conjugation replaces
the mixing matrix `U` by its entrywise complex conjugate `conjUnitary U`. -/
noncomputable def cpAsymmetry {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) (α β : Fin N) : ℝ :=
  transitionProb U E t α β - transitionProb (conjUnitary U) E t α β

/-- Definitional expansion of `cpAsymmetry`. -/
theorem cpAsymmetry_def {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) (α β : Fin N) :
    cpAsymmetry U E t α β =
      transitionProb U E t α β - transitionProb (conjUnitary U) E t α β := by rfl

/-- The time-reversal asymmetry `Δ_T^{α, β} = P_{ν_α → ν_β}(t) - P_{ν_α → ν_β}(-t)`. -/
noncomputable def tAsymmetry {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) (α β : Fin N) : ℝ :=
  transitionProb U E t α β - transitionProb U E (-t) α β

/-- Definitional expansion of `tAsymmetry`. -/
theorem tAsymmetry_def {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) (α β : Fin N) :
    tAsymmetry U E t α β = transitionProb U E t α β - transitionProb U E (-t) α β := by rfl

/-- Equivalence `Δ_{CP}^{α, β} = P_{ν_α → ν_β}(t) - P_{ν_β → ν_α}(t)`. -/
theorem cpAsymmetry_eq_sub_swap {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) (α β : Fin N) :
    cpAsymmetry U E t α β = transitionProb U E t α β - transitionProb U E t β α := by
  rw [cpAsymmetry_def, transitionProb_conjUnitary]

/-- Equivalence `Δ_T^{α, β} = P_{ν_α → ν_β}(t) - P_{ν_β → ν_α}(t)`. -/
theorem tAsymmetry_eq_sub_swap {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) (α β : Fin N) :
    tAsymmetry U E t α β = transitionProb U E t α β - transitionProb U E t β α := by
  rw [tAsymmetry_def, transitionProb_neg]

/-- $CPT$ equality `Δ_{CP}^{α, β} = Δ_T^{α, β}`. -/
theorem cpAsymmetry_eq_tAsymmetry {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) (α β : Fin N) :
    cpAsymmetry U E t α β = tAsymmetry U E t α β := by
  rw [cpAsymmetry_eq_sub_swap, tAsymmetry_eq_sub_swap]

/-- Diagonal CP asymmetries vanish: `Δ_{CP}^{α, α} = 0`. -/
@[simp]
theorem cpAsymmetry_self {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) (α : Fin N) :
    cpAsymmetry U E t α α = 0 := by
  rw [cpAsymmetry_eq_sub_swap, sub_self]

/-- Antisymmetry of `cpAsymmetry` in its flavor indices. -/
theorem cpAsymmetry_antisymm {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) (α β : Fin N) :
    cpAsymmetry U E t α β = -cpAsymmetry U E t β α := by
  rw [cpAsymmetry_eq_sub_swap, cpAsymmetry_eq_sub_swap, neg_sub]

/-- Unitarity sum rule `∑ β, Δ_{CP}^{α, β} = 0`. -/
theorem sum_cpAsymmetry_eq_zero {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) (α : Fin N) :
    ∑ β, cpAsymmetry U E t α β = 0 := by
  simp only [cpAsymmetry_eq_sub_swap, Finset.sum_sub_distrib, sum_transitionProb_row,
    sum_transitionProb_col, sub_self]

/-- Any real mixing matrix has zero CP asymmetry. -/
theorem cpAsymmetry_eq_zero_of_conj {N : ℕ} {U : Matrix.unitaryGroup (Fin N) ℂ}
    (hU : (U : Matrix (Fin N) (Fin N) ℂ).map (starRingEnd ℂ) = U)
    (E : Fin N → ℝ) (t : ℝ) (α β : Fin N) :
    cpAsymmetry U E t α β = 0 := by
  have hconj : conjUnitary U = U := by
    ext i j; rw [conjUnitary_coe, Matrix.map_apply]; exact congr_fun (congr_fun hU i) j
  rw [cpAsymmetry_def, hconj, sub_self]

/-- The two-flavor CP asymmetry always vanishes. -/
theorem twoFlavor_cpAsymmetry_eq_zero (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) (α β : Fin 2) :
    cpAsymmetry (twoFlavorUnitary θ) E t α β = 0 :=
  cpAsymmetry_eq_zero_of_conj (by rw [twoFlavorUnitary_coe, twoFlavorMatrix_conj]) E t α β

/-- When `Real.sin δ = 0`, all three-flavor PMNS CP asymmetries vanish. -/
theorem pmns_cpAsymmetry_eq_zero_of_sin_eq_zero {θ₁₂ θ₁₃ θ₂₃ δ : ℝ} (hδ : Real.sin δ = 0)
    (E : Fin 3 → ℝ) (t : ℝ) (α β : Fin 3) :
    cpAsymmetry (pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ) E t α β = 0 :=
  cpAsymmetry_eq_zero_of_conj
    (by rw [pmnsUnitary_coe, pmnsMatrix_conj_eq_self_of_sin_eq_zero hδ]) E t α β

/-- The Jarlskog invariant `J = c₁₂ s₁₂ c₂₃ s₂₃ c₁₃² s₁₃ sin δ` of the PMNS matrix. -/
noncomputable def jarlskogInvariant (θ₁₂ θ₁₃ θ₂₃ δ : ℝ) : ℝ :=
  Real.cos θ₁₂ * Real.sin θ₁₂ * Real.cos θ₂₃ * Real.sin θ₂₃ *
    Real.cos θ₁₃ ^ 2 * Real.sin θ₁₃ * Real.sin δ

/-- Definitional expansion of `jarlskogInvariant`. -/
theorem jarlskogInvariant_def (θ₁₂ θ₁₃ θ₂₃ δ : ℝ) :
    jarlskogInvariant θ₁₂ θ₁₃ θ₂₃ δ =
      Real.cos θ₁₂ * Real.sin θ₁₂ * Real.cos θ₂₃ * Real.sin θ₂₃ *
        Real.cos θ₁₃ ^ 2 * Real.sin θ₁₃ * Real.sin δ := by rfl

private lemma re_mul_exp_neg_sub_pos (A : ℂ) (θ : ℝ) :
    (A * Complex.exp (-Complex.I * (θ : ℂ))).re -
        (A * Complex.exp (Complex.I * (θ : ℂ))).re =
      2 * A.im * Real.sin θ := by
  rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im]
  ring

private lemma sin_add_sin_add_sin_of_sum_eq_zero {a b c : ℝ} (h : a + b + c = 0) :
    Real.sin a + Real.sin b + Real.sin c =
      -4 * Real.sin (a / 2) * Real.sin (b / 2) * Real.sin (c / 2) := by
  have hc : c = -(a + b) := by linarith
  rw [hc, Real.sin_neg, show -(a + b) / 2 = -(a / 2 + b / 2) by ring, Real.sin_neg]
  have ha : Real.sin a = 2 * Real.sin (a / 2) * Real.cos (a / 2) := by
    simpa [two_mul] using Real.sin_two_mul (a / 2)
  have hb : Real.sin b = 2 * Real.sin (b / 2) * Real.cos (b / 2) := by
    simpa [two_mul] using Real.sin_two_mul (b / 2)
  have hab : Real.sin (a + b) =
      2 * (Real.sin (a / 2) * Real.cos (b / 2) + Real.cos (a / 2) * Real.sin (b / 2)) *
        (Real.cos (a / 2) * Real.cos (b / 2) - Real.sin (a / 2) * Real.sin (b / 2)) := by
    rw [show a + b = 2 * (a / 2 + b / 2) by ring, Real.sin_two_mul, Real.sin_add, Real.cos_add]
  rw [ha, hb, hab, Real.sin_add (a / 2) (b / 2)]
  linear_combination
    -2 * Real.sin (a / 2) * Real.cos (a / 2) * Real.cos_sq_add_sin_sq (b / 2) -
    2 * Real.sin (b / 2) * Real.cos (b / 2) * Real.cos_sq_add_sin_sq (a / 2)

private lemma im_conj_mul_swap (u v : ℂ) : (u * star v).im = -(v * star u).im := by
  have h := Complex.conj_im (v * star u)
  change (star (v * star u)).im = -(v * star u).im at h
  rw [star_mul, star_star] at h
  exact h

private lemma threeFlavor_cpAsymmetry_unitary (U : Matrix.unitaryGroup (Fin 3) ℂ)
    (E : Fin 3 → ℝ) (t : ℝ) {α β : Fin 3} (hαβ : α ≠ β) :
    cpAsymmetry U E t α β =
      -16 * (((U : Matrix (Fin 3) (Fin 3) ℂ) α 0 *
          star ((U : Matrix (Fin 3) (Fin 3) ℂ) β 0)) *
        star ((U : Matrix (Fin 3) (Fin 3) ℂ) α 1 *
          star ((U : Matrix (Fin 3) (Fin 3) ℂ) β 1))).im *
        Real.sin ((E 0 - E 1) * t / 2) *
        Real.sin ((E 1 - E 2) * t / 2) *
        Real.sin ((E 2 - E 0) * t / 2) := by
  let z : Fin 3 → ℂ := fun j ↦
    (U : Matrix (Fin 3) (Fin 3) ℂ) α j * star ((U : Matrix (Fin 3) (Fin 3) ℂ) β j)
  have hz2 : z 2 = -(z 0 + z 1) := by
    apply eq_neg_of_add_eq_zero_right
    have h := unitary_mul_conjTranspose_entry U α β
    simp only [hαβ, ite_false, Fin.sum_univ_three] at h
    simpa [z, add_assoc] using h
  have him10 : (z 1 * star (z 0)).im = -(z 0 * star (z 1)).im := im_conj_mul_swap _ _
  have him11 : (z 1 * star (z 1)).im = 0 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_im]
  have him00 : (z 0 * star (z 0)).im = 0 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_im]
  have him12 : (z 1 * star (z 2)).im = (z 0 * star (z 1)).im := by
    rw [hz2, star_neg, mul_neg, Complex.neg_im, star_add, mul_add, Complex.add_im]; linarith
  have him20 : (z 2 * star (z 0)).im = (z 0 * star (z 1)).im := by
    rw [hz2, neg_mul, Complex.neg_im, add_mul, Complex.add_im]; linarith
  have hpt (j k : Fin 3) :
      (z j * star (z k) * Complex.exp (-Complex.I * ((E j - E k : ℝ) : ℂ) * (t : ℂ))).re -
        (((U : Matrix (Fin 3) (Fin 3) ℂ) β j * star ((U : Matrix (Fin 3) (Fin 3) ℂ) α j)) *
          star ((U : Matrix (Fin 3) (Fin 3) ℂ) β k *
            star ((U : Matrix (Fin 3) (Fin 3) ℂ) α k)) *
          Complex.exp (-Complex.I * ((E j - E k : ℝ) : ℂ) * (t : ℂ))).re =
        2 * (z j * star (z k)).im * Real.sin ((E j - E k) * t) := by
    have hswap :
        ((U : Matrix (Fin 3) (Fin 3) ℂ) β j * star ((U : Matrix (Fin 3) (Fin 3) ℂ) α j)) *
          star ((U : Matrix (Fin 3) (Fin 3) ℂ) β k *
            star ((U : Matrix (Fin 3) (Fin 3) ℂ) α k)) = star (z j * star (z k)) := by
      simp only [z, star_mul, star_star]; ring
    have hs :
        star (star (z j * star (z k)) *
            Complex.exp (-Complex.I * ((E j - E k : ℝ) : ℂ) * (t : ℂ))) =
          z j * star (z k) * Complex.exp (Complex.I * (((E j - E k) * t : ℝ) : ℂ)) := by
      rw [star_mul, star_star, mul_comm, show -Complex.I * ((E j - E k : ℝ) : ℂ) * (t : ℂ) =
        -Complex.I * (((E j - E k) * t : ℝ) : ℂ) by push_cast; ring, star_exp_neg_I_mul_real]
    have hre :
        (star (z j * star (z k)) *
            Complex.exp (-Complex.I * ((E j - E k : ℝ) : ℂ) * (t : ℂ))).re =
          (z j * star (z k) * Complex.exp (Complex.I * (((E j - E k) * t : ℝ) : ℂ))).re := by
      rw [← Complex.conj_re, ← RCLike.star_def, hs]
    rw [hswap, hre, show -Complex.I * ((E j - E k : ℝ) : ℂ) * (t : ℂ) =
      -Complex.I * (((E j - E k) * t : ℝ) : ℂ) by push_cast; ring]
    exact re_mul_exp_neg_sub_pos (z j * star (z k)) ((E j - E k) * t)
  rw [cpAsymmetry_eq_sub_swap, transitionProb_eq_sum_energyDiff,
    transitionProb_eq_sum_energyDiff, ← Finset.sum_sub_distrib]
  trans ∑ j : Fin 3, ∑ k : Fin 3, 2 * (z j * star (z k)).im * Real.sin ((E j - E k) * t)
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hpt j k
  simp only [Fin.sum_univ_three, sub_self, zero_mul, Real.sin_zero, mul_zero, add_zero, zero_add]
  have h21 : (z 2 * star (z 1)).im = -((z 1 * star (z 2)).im) := im_conj_mul_swap _ _
  have h02 : (z 0 * star (z 2)).im = -((z 2 * star (z 0)).im) := im_conj_mul_swap _ _
  have hs01 : Real.sin ((E 1 - E 0) * t) = -Real.sin ((E 0 - E 1) * t) := by
    rw [show (E 1 - E 0) * t = -((E 0 - E 1) * t) by ring, Real.sin_neg]
  have hs12 : Real.sin ((E 2 - E 1) * t) = -Real.sin ((E 1 - E 2) * t) := by
    rw [show (E 2 - E 1) * t = -((E 1 - E 2) * t) by ring, Real.sin_neg]
  have hs20 : Real.sin ((E 0 - E 2) * t) = -Real.sin ((E 2 - E 0) * t) := by
    rw [show (E 0 - E 2) * t = -((E 2 - E 0) * t) by ring, Real.sin_neg]
  have htrig := sin_add_sin_add_sin_of_sum_eq_zero
    (show (E 0 - E 1) * t + (E 1 - E 2) * t + (E 2 - E 0) * t = 0 by ring)
  rw [him10, h21, h02, him12, him20, hs01, hs12, hs20]
  calc _ = 4 * (z 0 * star (z 1)).im *
          (Real.sin ((E 0 - E 1) * t) + Real.sin ((E 1 - E 2) * t) +
            Real.sin ((E 2 - E 0) * t)) := by ring
    _ = _ := by rw [htrig]; ring

/-- Three-flavor PMNS $CP$ asymmetry in terms of the Jarlskog invariant:
`Δ_{CP}^{e, μ} = -16 J sin(ΔE₀₁ t / 2) sin(ΔE₁₂ t / 2) sin(ΔE₂₀ t / 2)`. -/
theorem threeFlavor_cpAsymmetry_zero_one (θ₁₂ θ₁₃ θ₂₃ δ : ℝ) (E : Fin 3 → ℝ) (t : ℝ) :
    cpAsymmetry (pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ) E t 0 1 =
      -16 * jarlskogInvariant θ₁₂ θ₁₃ θ₂₃ δ *
        Real.sin ((E 0 - E 1) * t / 2) *
        Real.sin ((E 1 - E 2) * t / 2) *
        Real.sin ((E 2 - E 0) * t / 2) := by
  rw [threeFlavor_cpAsymmetry_unitary _ _ _ (by decide : (0 : Fin 3) ≠ 1)]
  let c₁₂ := Real.cos θ₁₂; let s₁₂ := Real.sin θ₁₂
  let c₂₃ := Real.cos θ₂₃; let s₂₃ := Real.sin θ₂₃
  let c₁₃ := Real.cos θ₁₃; let s₁₃ := Real.sin θ₁₃
  have h00 : (pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ : Matrix (Fin 3) (Fin 3) ℂ) 0 0 =
      (c₁₂ : ℂ) * (c₁₃ : ℂ) := by rw [pmnsUnitary_coe, pmnsMatrix_def]; rfl
  have h01 : (pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ : Matrix (Fin 3) (Fin 3) ℂ) 0 1 =
      (s₁₂ : ℂ) * (c₁₃ : ℂ) := by rw [pmnsUnitary_coe, pmnsMatrix_def]; rfl
  have h10 : (pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ : Matrix (Fin 3) (Fin 3) ℂ) 1 0 =
      -(s₁₂ : ℂ) * (c₂₃ : ℂ) -
        (c₁₂ : ℂ) * (s₂₃ : ℂ) * (s₁₃ : ℂ) * Complex.exp (Complex.I * (δ : ℂ)) := by
    rw [pmnsUnitary_coe, pmnsMatrix_def]; rfl
  have h11 : (pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ : Matrix (Fin 3) (Fin 3) ℂ) 1 1 =
      (c₁₂ : ℂ) * (c₂₃ : ℂ) -
        (s₁₂ : ℂ) * (s₂₃ : ℂ) * (s₁₃ : ℂ) * Complex.exp (Complex.I * (δ : ℂ)) := by
    rw [pmnsUnitary_coe, pmnsMatrix_def]; rfl
  have hexp :
      Complex.exp (Complex.I * (δ : ℂ)) = (Real.cos δ : ℂ) + (Real.sin δ : ℂ) * Complex.I := by
    rw [show Complex.I * (δ : ℂ) = (δ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hstar :
      star (Complex.exp (Complex.I * (δ : ℂ))) =
        (Real.cos δ : ℂ) - (Real.sin δ : ℂ) * Complex.I := by
    rw [hexp, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I]; ring
  have him :
      (((pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ : Matrix (Fin 3) (Fin 3) ℂ) 0 0 *
          star ((pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ : Matrix (Fin 3) (Fin 3) ℂ) 1 0)) *
        star ((pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ : Matrix (Fin 3) (Fin 3) ℂ) 0 1 *
          star ((pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ : Matrix (Fin 3) (Fin 3) ℂ) 1 1))).im =
        jarlskogInvariant θ₁₂ θ₁₃ θ₂₃ δ := by
    rw [h00, h01, h10, h11]
    simp only [star_mul, star_star]
    simp only [star_sub, star_neg, star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [show (starRingEnd ℂ) (Complex.exp (Complex.I * (δ : ℂ))) =
        star (Complex.exp (Complex.I * (δ : ℂ))) from rfl, hstar, hexp]
    trans (((c₁₂ * s₁₂ * c₁₃ ^ 2 * (-s₁₂ * c₁₂ * c₂₃ ^ 2 +
          (s₁₂ ^ 2 - c₁₂ ^ 2) * c₂₃ * s₂₃ * s₁₃ * Real.cos δ +
          c₁₂ * s₁₂ * s₂₃ ^ 2 * s₁₃ ^ 2 * (Real.cos δ ^ 2 + Real.sin δ ^ 2)) : ℝ) : ℂ) +
        ((c₁₂ * s₁₂ * c₁₃ ^ 2 * ((c₁₂ ^ 2 + s₁₂ ^ 2) * c₂₃ * s₂₃ * s₁₃ * Real.sin δ) : ℝ) : ℂ) *
          Complex.I).im
    · congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
    · rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, show c₁₂ ^ 2 + s₁₂ ^ 2 = 1 from
          Real.cos_sq_add_sin_sq θ₁₂, jarlskogInvariant_def]
      dsimp [c₁₂, s₁₂, c₂₃, s₂₃, c₁₃, s₁₃]; ring
  rw [him]

/-- Three-flavor PMNS $CP$ asymmetry for the `(e, τ)` channel: `Δ_{CP}^{e, τ} = -Δ_{CP}^{e, μ}`. -/
theorem threeFlavor_cpAsymmetry_zero_two (θ₁₂ θ₁₃ θ₂₃ δ : ℝ) (E : Fin 3 → ℝ) (t : ℝ) :
    cpAsymmetry (pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ) E t 0 2 =
      -cpAsymmetry (pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ) E t 0 1 := by
  have hsum := sum_cpAsymmetry_eq_zero (pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ) E t 0
  rw [Fin.sum_univ_three, cpAsymmetry_self, zero_add] at hsum; linarith

/-- Three-flavor PMNS $CP$ asymmetry for the `(μ, τ)` channel: `Δ_{CP}^{μ, τ} = Δ_{CP}^{e, μ}`. -/
theorem threeFlavor_cpAsymmetry_one_two (θ₁₂ θ₁₃ θ₂₃ δ : ℝ) (E : Fin 3 → ℝ) (t : ℝ) :
    cpAsymmetry (pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ) E t 1 2 =
      cpAsymmetry (pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ) E t 0 1 := by
  have hsum := sum_cpAsymmetry_eq_zero (pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ) E t 1
  rw [Fin.sum_univ_three, cpAsymmetry_self, add_zero, cpAsymmetry_antisymm _ E t 1 0] at hsum
  linarith

/-- Non-vanishing witness for three-flavor CP violation when `sin δ ≠ 0`. -/
theorem exists_pmns_cpAsymmetry_ne_zero :
    ∃ (θ₁₂ θ₁₃ θ₂₃ δ : ℝ) (E : Fin 3 → ℝ) (t : ℝ),
      cpAsymmetry (pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ) E t 0 1 ≠ 0 := by
  refine ⟨Real.pi / 4, Real.pi / 4, Real.pi / 4, Real.pi / 2, ![0, 1, 2], Real.pi / 2, ?_⟩
  rw [threeFlavor_cpAsymmetry_zero_one, jarlskogInvariant_def]
  have hpi4 : Real.sin (Real.pi / 4) ≠ 0 := by rw [Real.sin_pi_div_four]; positivity
  have hpi4c : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hpi2 : Real.sin (Real.pi / 2) ≠ 0 := by rw [Real.sin_pi_div_two]; norm_num
  have h01 : Real.sin (((![(0 : ℝ), 1, 2] 0 - ![0, 1, 2] 1) * (Real.pi / 2) / 2)) ≠ 0 := by
    change Real.sin ((0 - 1 : ℝ) * (Real.pi / 2) / 2) ≠ 0
    rw [show (0 - 1 : ℝ) * (Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.sin_neg]
    exact neg_ne_zero.mpr hpi4
  have h12 : Real.sin (((![(0 : ℝ), 1, 2] 1 - ![0, 1, 2] 2) * (Real.pi / 2) / 2)) ≠ 0 := by
    change Real.sin ((1 - 2 : ℝ) * (Real.pi / 2) / 2) ≠ 0
    rw [show (1 - 2 : ℝ) * (Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.sin_neg]
    exact neg_ne_zero.mpr hpi4
  have h20 : Real.sin (((![(0 : ℝ), 1, 2] 2 - ![0, 1, 2] 0) * (Real.pi / 2) / 2)) ≠ 0 := by
    change Real.sin ((2 - 0 : ℝ) * (Real.pi / 2) / 2) ≠ 0
    rw [show (2 - 0 : ℝ) * (Real.pi / 2) / 2 = Real.pi / 2 by ring]; exact hpi2
  have hJ := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    hpi4c hpi4) hpi4c) hpi4) (pow_ne_zero 2 hpi4c)) hpi4) hpi2
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hJ) h01) h12) h20

end Papers.arxiv_0707_4476
