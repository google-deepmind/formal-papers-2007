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

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Flavor Mixing Matrices and Unitary Time Evolution

This module formalizes the flavor mixing matrices and unitary evolution operators from Section 2
of Blasone, Dell'Anno, De Siena, and Illuminati, *Entanglement in neutrino oscillations*
(`arXiv:0707.4476v5`), under standard Lean axioms:

* The 3-flavor Pontecorvo–Maki–Nakagawa–Sakata (PMNS) mixing matrix `pmnsMatrix` (Eq. 1), its
  factorization into elementary rotations `rot23`, `phaseRot13`, and `rot12`, membership in
  `Matrix.specialUnitaryGroup (Fin 3) ℂ` and `Matrix.unitaryGroup (Fin 3) ℂ`, and phase
  conjugation (`pmnsMatrix_neg_phase`, `pmnsMatrix_conj_eq_self_of_sin_eq_zero`).
* The 2-flavor mixing matrix `twoFlavorMatrix` and its membership in
  `Matrix.specialUnitaryGroup (Fin 2) ℂ` and `Matrix.unitaryGroup (Fin 2) ℂ`.
* General $N$-flavor unitary time evolution `massEvolutionUnitary`, `conjUnitary`, and
  `flavorEvolution` (Eq. 3), group laws, invariance under diagonal Majorana phases
  `diagPhaseUnitary`, and global energy shifts.
-/

public section

namespace Papers.arxiv_0707_4476

open scoped ComplexConjugate Matrix

/-! ### 1. Three-Flavor PMNS Mixing Matrix -/

/-- The 12-sector real rotation matrix `R₁₂(θ₁₂)` in `M₃(ℂ)`. -/
noncomputable def rot12 (θ₁₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => (Real.cos θ₁₂ : ℂ)
    | 0, 1 => (Real.sin θ₁₂ : ℂ)
    | 1, 0 => -(Real.sin θ₁₂ : ℂ)
    | 1, 1 => (Real.cos θ₁₂ : ℂ)
    | 2, 2 => 1
    | _, _ => 0

/-- Definitional expansion of `rot12`. -/
theorem rot12_def (θ₁₂ : ℝ) :
    rot12 θ₁₂ =
      Matrix.of fun i j =>
        match i, j with
        | 0, 0 => (Real.cos θ₁₂ : ℂ)
        | 0, 1 => (Real.sin θ₁₂ : ℂ)
        | 1, 0 => -(Real.sin θ₁₂ : ℂ)
        | 1, 1 => (Real.cos θ₁₂ : ℂ)
        | 2, 2 => 1
        | _, _ => 0 := by
  rfl

/-- The 13-sector complex phase rotation matrix `U₁₃(θ₁₃, δ)` in `M₃(ℂ)`. -/
noncomputable def phaseRot13 (θ₁₃ δ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => (Real.cos θ₁₃ : ℂ)
    | 0, 2 => (Real.sin θ₁₃ : ℂ) * Complex.exp (-Complex.I * (δ : ℂ))
    | 1, 1 => 1
    | 2, 0 => -(Real.sin θ₁₃ : ℂ) * Complex.exp (Complex.I * (δ : ℂ))
    | 2, 2 => (Real.cos θ₁₃ : ℂ)
    | _, _ => 0

/-- Definitional expansion of `phaseRot13`. -/
theorem phaseRot13_def (θ₁₃ δ : ℝ) :
    phaseRot13 θ₁₃ δ =
      Matrix.of fun i j =>
        match i, j with
        | 0, 0 => (Real.cos θ₁₃ : ℂ)
        | 0, 2 => (Real.sin θ₁₃ : ℂ) * Complex.exp (-Complex.I * (δ : ℂ))
        | 1, 1 => 1
        | 2, 0 => -(Real.sin θ₁₃ : ℂ) * Complex.exp (Complex.I * (δ : ℂ))
        | 2, 2 => (Real.cos θ₁₃ : ℂ)
        | _, _ => 0 := by
  rfl

/-- The 23-sector real rotation matrix `R₂₃(θ₂₃)` in `M₃(ℂ)`. -/
noncomputable def rot23 (θ₂₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 1
    | 1, 1 => (Real.cos θ₂₃ : ℂ)
    | 1, 2 => (Real.sin θ₂₃ : ℂ)
    | 2, 1 => -(Real.sin θ₂₃ : ℂ)
    | 2, 2 => (Real.cos θ₂₃ : ℂ)
    | _, _ => 0

/-- Definitional expansion of `rot23`. -/
theorem rot23_def (θ₂₃ : ℝ) :
    rot23 θ₂₃ =
      Matrix.of fun i j =>
        match i, j with
        | 0, 0 => 1
        | 1, 1 => (Real.cos θ₂₃ : ℂ)
        | 1, 2 => (Real.sin θ₂₃ : ℂ)
        | 2, 1 => -(Real.sin θ₂₃ : ℂ)
        | 2, 2 => (Real.cos θ₂₃ : ℂ)
        | _, _ => 0 := by
  rfl

/-- The three-flavor Pontecorvo–Maki–Nakagawa–Sakata (PMNS) unitary mixing matrix
`U(θ₁₂, θ₁₃, θ₂₃, δ)` with flavor rows `0 ↔ e, 1 ↔ μ, 2 ↔ τ` and mass columns `0, 1, 2`. -/
noncomputable def pmnsMatrix (θ₁₂ θ₁₃ θ₂₃ δ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => (Real.cos θ₁₂ : ℂ) * (Real.cos θ₁₃ : ℂ)
    | 0, 1 => (Real.sin θ₁₂ : ℂ) * (Real.cos θ₁₃ : ℂ)
    | 0, 2 => (Real.sin θ₁₃ : ℂ) * Complex.exp (-Complex.I * (δ : ℂ))
    | 1, 0 => -(Real.sin θ₁₂ : ℂ) * (Real.cos θ₂₃ : ℂ) -
        (Real.cos θ₁₂ : ℂ) * (Real.sin θ₂₃ : ℂ) * (Real.sin θ₁₃ : ℂ) *
          Complex.exp (Complex.I * (δ : ℂ))
    | 1, 1 => (Real.cos θ₁₂ : ℂ) * (Real.cos θ₂₃ : ℂ) -
        (Real.sin θ₁₂ : ℂ) * (Real.sin θ₂₃ : ℂ) * (Real.sin θ₁₃ : ℂ) *
          Complex.exp (Complex.I * (δ : ℂ))
    | 1, 2 => (Real.sin θ₂₃ : ℂ) * (Real.cos θ₁₃ : ℂ)
    | 2, 0 => (Real.sin θ₁₂ : ℂ) * (Real.sin θ₂₃ : ℂ) -
        (Real.cos θ₁₂ : ℂ) * (Real.cos θ₂₃ : ℂ) * (Real.sin θ₁₃ : ℂ) *
          Complex.exp (Complex.I * (δ : ℂ))
    | 2, 1 => -(Real.cos θ₁₂ : ℂ) * (Real.sin θ₂₃ : ℂ) -
        (Real.sin θ₁₂ : ℂ) * (Real.cos θ₂₃ : ℂ) * (Real.sin θ₁₃ : ℂ) *
          Complex.exp (Complex.I * (δ : ℂ))
    | 2, 2 => (Real.cos θ₂₃ : ℂ) * (Real.cos θ₁₃ : ℂ)

/-- Definitional expansion of `pmnsMatrix`. -/
theorem pmnsMatrix_def (θ₁₂ θ₁₃ θ₂₃ δ : ℝ) :
    pmnsMatrix θ₁₂ θ₁₃ θ₂₃ δ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => (Real.cos θ₁₂ : ℂ) * (Real.cos θ₁₃ : ℂ)
        | 0, 1 => (Real.sin θ₁₂ : ℂ) * (Real.cos θ₁₃ : ℂ)
        | 0, 2 => (Real.sin θ₁₃ : ℂ) * Complex.exp (-Complex.I * (δ : ℂ))
        | 1, 0 => -(Real.sin θ₁₂ : ℂ) * (Real.cos θ₂₃ : ℂ) -
            (Real.cos θ₁₂ : ℂ) * (Real.sin θ₂₃ : ℂ) * (Real.sin θ₁₃ : ℂ) *
              Complex.exp (Complex.I * (δ : ℂ))
        | 1, 1 => (Real.cos θ₁₂ : ℂ) * (Real.cos θ₂₃ : ℂ) -
            (Real.sin θ₁₂ : ℂ) * (Real.sin θ₂₃ : ℂ) * (Real.sin θ₁₃ : ℂ) *
              Complex.exp (Complex.I * (δ : ℂ))
        | 1, 2 => (Real.sin θ₂₃ : ℂ) * (Real.cos θ₁₃ : ℂ)
        | 2, 0 => (Real.sin θ₁₂ : ℂ) * (Real.sin θ₂₃ : ℂ) -
            (Real.cos θ₁₂ : ℂ) * (Real.cos θ₂₃ : ℂ) * (Real.sin θ₁₃ : ℂ) *
              Complex.exp (Complex.I * (δ : ℂ))
        | 2, 1 => -(Real.cos θ₁₂ : ℂ) * (Real.sin θ₂₃ : ℂ) -
            (Real.sin θ₁₂ : ℂ) * (Real.cos θ₂₃ : ℂ) * (Real.sin θ₁₃ : ℂ) *
              Complex.exp (Complex.I * (δ : ℂ))
        | 2, 2 => (Real.cos θ₂₃ : ℂ) * (Real.cos θ₁₃ : ℂ) := by
  rfl

/-- Factorization of `pmnsMatrix` into elementary 23, 13-phase, and 12 rotations. -/
theorem pmnsMatrix_eq_mul (θ₁₂ θ₁₃ θ₂₃ δ : ℝ) :
    pmnsMatrix θ₁₂ θ₁₃ θ₂₃ δ = rot23 θ₂₃ * phaseRot13 θ₁₃ δ * rot12 θ₁₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pmnsMatrix, rot23, phaseRot13, rot12, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

/-- The 12-rotation `rot12 θ₁₂` belongs to `SU(3)`. -/
theorem rot12_mem_specialUnitaryGroup (θ₁₂ : ℝ) :
    rot12 θ₁₂ ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rot12, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three,
        ← Complex.cos_conj, ← Complex.sin_conj, Complex.conj_ofReal] <;>
      ring_nf <;> simp [Complex.cos_sq_add_sin_sq, Complex.sin_sq_add_cos_sq]
  · simp [rot12, Matrix.det_fin_three]
    ring_nf
    simpa [pow_two] using Complex.cos_sq_add_sin_sq (θ₁₂ : ℂ)

/-- The 13-phase rotation `phaseRot13 θ₁₃ δ` belongs to `SU(3)`. -/
theorem phaseRot13_mem_specialUnitaryGroup (θ₁₃ δ : ℝ) :
    phaseRot13 θ₁₃ δ ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j
    · have h00 : Complex.cos ↑θ₁₃ * Complex.cos ↑θ₁₃ +
          Complex.sin ↑θ₁₃ * Complex.exp (-(Complex.I * ↑δ)) *
            (Complex.sin ↑θ₁₃ * Complex.exp (Complex.I * ↑δ)) = 1 := by
        calc _ = Complex.cos ↑θ₁₃ ^ 2 +
              Complex.sin ↑θ₁₃ ^ 2 *
                (Complex.exp (-(Complex.I * ↑δ)) * Complex.exp (Complex.I * ↑δ)) := by ring
          _ = Complex.cos ↑θ₁₃ ^ 2 + Complex.sin ↑θ₁₃ ^ 2 * 1 := by
            rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
          _ = 1 := by rw [mul_one, Complex.cos_sq_add_sin_sq]
      simpa [phaseRot13, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three,
        ← Complex.cos_conj, ← Complex.sin_conj, Complex.conj_ofReal, ← Complex.exp_conj] using h00
    · simp [phaseRot13, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three]
    · simp [phaseRot13, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three,
        ← Complex.cos_conj, ← Complex.sin_conj, Complex.conj_ofReal, ← Complex.exp_conj]
      ring
    · simp [phaseRot13, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three]
    · simp [phaseRot13, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three]
    · simp [phaseRot13, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three]
    · simp [phaseRot13, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three,
        ← Complex.cos_conj, ← Complex.sin_conj, Complex.conj_ofReal, ← Complex.exp_conj]
      ring
    · simp [phaseRot13, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three]
    · have h22 : Complex.sin ↑θ₁₃ * Complex.exp (Complex.I * ↑δ) *
            (Complex.sin ↑θ₁₃ * Complex.exp (-(Complex.I * ↑δ))) +
          Complex.cos ↑θ₁₃ * Complex.cos ↑θ₁₃ = 1 := by
        calc _ = Complex.sin ↑θ₁₃ ^ 2 *
                (Complex.exp (Complex.I * ↑δ) * Complex.exp (-(Complex.I * ↑δ))) +
              Complex.cos ↑θ₁₃ ^ 2 := by ring
          _ = Complex.sin ↑θ₁₃ ^ 2 * 1 + Complex.cos ↑θ₁₃ ^ 2 := by
            rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
          _ = 1 := by rw [mul_one, Complex.sin_sq_add_cos_sq]
      simpa [phaseRot13, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three,
        ← Complex.cos_conj, ← Complex.sin_conj, Complex.conj_ofReal, ← Complex.exp_conj] using h22
  · have hdet : Complex.cos ↑θ₁₃ * Complex.cos ↑θ₁₃ -
        Complex.sin ↑θ₁₃ * Complex.exp (-(Complex.I * ↑δ)) *
          (-(Complex.sin ↑θ₁₃) * Complex.exp (Complex.I * ↑δ)) = 1 := by
      calc _ = Complex.cos ↑θ₁₃ ^ 2 +
            Complex.sin ↑θ₁₃ ^ 2 *
              (Complex.exp (-(Complex.I * ↑δ)) * Complex.exp (Complex.I * ↑δ)) := by ring
        _ = Complex.cos ↑θ₁₃ ^ 2 + Complex.sin ↑θ₁₃ ^ 2 * 1 := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
        _ = 1 := by rw [mul_one, Complex.cos_sq_add_sin_sq]
    simpa [phaseRot13, Matrix.det_fin_three] using hdet

/-- The 23-rotation `rot23 θ₂₃` belongs to `SU(3)`. -/
theorem rot23_mem_specialUnitaryGroup (θ₂₃ : ℝ) :
    rot23 θ₂₃ ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rot23, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three,
        ← Complex.cos_conj, ← Complex.sin_conj, Complex.conj_ofReal] <;>
      ring_nf <;> simp [Complex.cos_sq_add_sin_sq, Complex.sin_sq_add_cos_sq]
  · simp [rot23, Matrix.det_fin_three]
    ring_nf
    simpa [pow_two] using Complex.cos_sq_add_sin_sq (θ₂₃ : ℂ)

/-- The 3-flavor PMNS mixing matrix belongs to `SU(3)`. -/
theorem pmnsMatrix_mem_specialUnitaryGroup (θ₁₂ θ₁₃ θ₂₃ δ : ℝ) :
    pmnsMatrix θ₁₂ θ₁₃ θ₂₃ δ ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  rw [pmnsMatrix_eq_mul]
  exact mul_mem
    (mul_mem (rot23_mem_specialUnitaryGroup θ₂₃) (phaseRot13_mem_specialUnitaryGroup θ₁₃ δ))
    (rot12_mem_specialUnitaryGroup θ₁₂)

/-- The 3-flavor PMNS mixing matrix belongs to `U(3)`. -/
theorem pmnsMatrix_mem_unitaryGroup (θ₁₂ θ₁₃ θ₂₃ δ : ℝ) :
    pmnsMatrix θ₁₂ θ₁₃ θ₂₃ δ ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
  Matrix.specialUnitaryGroup_le_unitaryGroup (pmnsMatrix_mem_specialUnitaryGroup θ₁₂ θ₁₃ θ₂₃ δ)

/-- The 3-flavor PMNS mixing matrix bundled as an element of `Matrix.unitaryGroup (Fin 3) ℂ`. -/
noncomputable def pmnsUnitary (θ₁₂ θ₁₃ θ₂₃ δ : ℝ) : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨pmnsMatrix θ₁₂ θ₁₃ θ₂₃ δ, pmnsMatrix_mem_unitaryGroup θ₁₂ θ₁₃ θ₂₃ δ⟩

/-- Matrix coercion of `pmnsUnitary`. -/
@[simp]
theorem pmnsUnitary_coe (θ₁₂ θ₁₃ θ₂₃ δ : ℝ) :
    (pmnsUnitary θ₁₂ θ₁₃ θ₂₃ δ : Matrix (Fin 3) (Fin 3) ℂ) = pmnsMatrix θ₁₂ θ₁₃ θ₂₃ δ := by
  rfl

/-- Negating the CP phase `δ` entrywise complex-conjugates the PMNS mixing matrix. -/
theorem pmnsMatrix_neg_phase (θ₁₂ θ₁₃ θ₂₃ δ : ℝ) :
    pmnsMatrix θ₁₂ θ₁₃ θ₂₃ (-δ) = (pmnsMatrix θ₁₂ θ₁₃ θ₂₃ δ).map (starRingEnd ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pmnsMatrix, Matrix.map_apply, ← Complex.cos_conj, ← Complex.sin_conj,
      Complex.conj_ofReal, ← Complex.exp_conj]

/-- When `Real.sin δ = 0`, the PMNS mixing matrix is real (invariant under entrywise
complex conjugation). -/
theorem pmnsMatrix_conj_eq_self_of_sin_eq_zero {θ₁₂ θ₁₃ θ₂₃ δ : ℝ} (hδ : Real.sin δ = 0) :
    (pmnsMatrix θ₁₂ θ₁₃ θ₂₃ δ).map (starRingEnd ℂ) = pmnsMatrix θ₁₂ θ₁₃ θ₂₃ δ := by
  have hexp : Complex.exp (Complex.I * (δ : ℂ)) = Complex.exp (-Complex.I * (δ : ℂ)) := by
    rw [show Complex.I * (δ : ℂ) = (δ : ℂ) * Complex.I by ring,
      show -Complex.I * (δ : ℂ) = (-(δ : ℂ)) * Complex.I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    rw [← Complex.ofReal_sin, hδ, Complex.ofReal_zero]
    ring
  rw [← pmnsMatrix_neg_phase]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pmnsMatrix, hexp]

/-! ### 2. Two-Flavor Mixing Matrix -/

/-- The two-flavor orthogonal rotation matrix `U(θ)` in `M₂(ℂ)`. -/
noncomputable def twoFlavorMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => (Real.cos θ : ℂ)
    | 0, 1 => (Real.sin θ : ℂ)
    | 1, 0 => -(Real.sin θ : ℂ)
    | 1, 1 => (Real.cos θ : ℂ)

/-- Definitional expansion of `twoFlavorMatrix`. -/
theorem twoFlavorMatrix_def (θ : ℝ) :
    twoFlavorMatrix θ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => (Real.cos θ : ℂ)
        | 0, 1 => (Real.sin θ : ℂ)
        | 1, 0 => -(Real.sin θ : ℂ)
        | 1, 1 => (Real.cos θ : ℂ) := by
  rfl

/-- The two-flavor mixing matrix belongs to `SU(2)`. -/
theorem twoFlavorMatrix_mem_specialUnitaryGroup (θ : ℝ) :
    twoFlavorMatrix θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [twoFlavorMatrix, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
        ← Complex.cos_conj, ← Complex.sin_conj, Complex.conj_ofReal] <;>
      ring_nf <;> simp [Complex.cos_sq_add_sin_sq, Complex.sin_sq_add_cos_sq]
  · simp [twoFlavorMatrix, Matrix.det_fin_two]
    ring_nf
    simpa [pow_two] using Complex.cos_sq_add_sin_sq (θ : ℂ)

/-- The two-flavor mixing matrix belongs to `U(2)`. -/
theorem twoFlavorMatrix_mem_unitaryGroup (θ : ℝ) :
    twoFlavorMatrix θ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Matrix.specialUnitaryGroup_le_unitaryGroup (twoFlavorMatrix_mem_specialUnitaryGroup θ)

/-- The two-flavor mixing matrix bundled as an element of `Matrix.unitaryGroup (Fin 2) ℂ`. -/
noncomputable def twoFlavorUnitary (θ : ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨twoFlavorMatrix θ, twoFlavorMatrix_mem_unitaryGroup θ⟩

/-- Matrix coercion of `twoFlavorUnitary`. -/
@[simp]
theorem twoFlavorUnitary_coe (θ : ℝ) :
    (twoFlavorUnitary θ : Matrix (Fin 2) (Fin 2) ℂ) = twoFlavorMatrix θ := by
  rfl

/-- Entry evaluation of `twoFlavorUnitary` at `(0, 0)`. -/
theorem twoFlavorUnitary_apply_zero_zero (θ : ℝ) :
    (twoFlavorUnitary θ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (Real.cos θ : ℂ) := by
  rfl

/-- Entry evaluation of `twoFlavorUnitary` at `(0, 1)`. -/
theorem twoFlavorUnitary_apply_zero_one (θ : ℝ) :
    (twoFlavorUnitary θ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = (Real.sin θ : ℂ) := by
  rfl

/-- Entry evaluation of `twoFlavorUnitary` at `(1, 0)`. -/
theorem twoFlavorUnitary_apply_one_zero (θ : ℝ) :
    (twoFlavorUnitary θ : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -(Real.sin θ : ℂ) := by
  rfl

/-- Entry evaluation of `twoFlavorUnitary` at `(1, 1)`. -/
theorem twoFlavorUnitary_apply_one_one (θ : ℝ) :
    (twoFlavorUnitary θ : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (Real.cos θ : ℂ) := by
  rfl

/-- The two-flavor mixing matrix is real (invariant under entrywise complex conjugation). -/
theorem twoFlavorMatrix_conj (θ : ℝ) :
    (twoFlavorMatrix θ).map (starRingEnd ℂ) = twoFlavorMatrix θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoFlavorMatrix, Matrix.map_apply, ← Complex.cos_conj, ← Complex.sin_conj,
      Complex.conj_ofReal]

/-! ### 3. General $N$-Flavor Unitary Evolution and Symmetries -/

/-- The diagonal unitary mass-eigenstate evolution operator
`U₀(t) = diag(e^{-i E₁ t}, …, e^{-i E_N t})`. -/
noncomputable def massEvolutionUnitary {N : ℕ} (E : Fin N → ℝ) (t : ℝ) :
    Matrix.unitaryGroup (Fin N) ℂ :=
  ⟨Matrix.diagonal fun j => Complex.exp (-Complex.I * (E j : ℂ) * (t : ℂ)), by
    rw [Matrix.diagonal_mem_unitary, Unitary.mem_iff]
    constructor <;> ext j <;>
      simp [← Complex.exp_add, Complex.conj_ofReal, ← Complex.exp_conj]⟩

/-- Matrix coercion of `massEvolutionUnitary`. -/
@[simp]
theorem massEvolutionUnitary_coe {N : ℕ} (E : Fin N → ℝ) (t : ℝ) :
    (massEvolutionUnitary E t : Matrix (Fin N) (Fin N) ℂ) =
      Matrix.diagonal fun j => Complex.exp (-Complex.I * (E j : ℂ) * (t : ℂ)) := by
  rfl

/-- Entrywise complex conjugation of a unitary matrix as an element of `U(N)`. -/
noncomputable def conjUnitary {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    Matrix.unitaryGroup (Fin N) ℂ :=
  Matrix.UnitaryGroup.map_star U

/-- Matrix coercion of `conjUnitary`. -/
@[simp]
theorem conjUnitary_coe {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (conjUnitary U : Matrix (Fin N) (Fin N) ℂ) = (U : Matrix (Fin N) (Fin N) ℂ).map star := by
  rfl

/-- The flavor-basis time-evolution operator `Ũ(t) = U U₀(t) U⁻¹`. -/
noncomputable def flavorEvolution {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) : Matrix.unitaryGroup (Fin N) ℂ :=
  U * massEvolutionUnitary E t * U⁻¹

/-- Definitional expansion of `flavorEvolution`. -/
theorem flavorEvolution_def {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (E : Fin N → ℝ) (t : ℝ) :
    flavorEvolution U E t = U * massEvolutionUnitary E t * U⁻¹ := by
  rfl

/-- Explicit matrix formula `Ũ(t) = U U₀(t) Uᴴ`. -/
theorem flavorEvolution_coe_eq_mul_conjTranspose {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) :
    (flavorEvolution U E t : Matrix (Fin N) (Fin N) ℂ) =
      (U : Matrix (Fin N) (Fin N) ℂ) *
        (massEvolutionUnitary E t : Matrix (Fin N) (Fin N) ℂ) *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
  rfl

/-- Entrywise sum formula for the flavor evolution matrix:
`Ũ_{α β}(t) = ∑ j, U_{α j} e^{-i E_j t} star(U_{β j})`. -/
theorem flavorEvolution_apply {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) (α β : Fin N) :
    (flavorEvolution U E t : Matrix (Fin N) (Fin N) ℂ) α β =
      ∑ j, (U : Matrix (Fin N) (Fin N) ℂ) α j *
        Complex.exp (-Complex.I * (E j : ℂ) * (t : ℂ)) *
        star ((U : Matrix (Fin N) (Fin N) ℂ) β j) := by
  rw [flavorEvolution_coe_eq_mul_conjTranspose, massEvolutionUnitary_coe, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]

/-- At `t = 0`, the flavor evolution operator is the identity `Ũ(0) = 1`. -/
@[simp]
theorem flavorEvolution_zero {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (E : Fin N → ℝ) :
    flavorEvolution U E 0 = 1 := by
  ext i j
  have hmass : massEvolutionUnitary E 0 = 1 := by
    ext a b
    simp [massEvolutionUnitary, Matrix.diagonal_one]
  simp [flavorEvolution, hmass]

/-- Group law `Ũ(s + t) = Ũ(s) Ũ(t)` for flavor time evolution. -/
theorem flavorEvolution_add {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (s t : ℝ) :
    flavorEvolution U E (s + t) = flavorEvolution U E s * flavorEvolution U E t := by
  have hmass : massEvolutionUnitary E (s + t) =
      massEvolutionUnitary E s * massEvolutionUnitary E t := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.UnitaryGroup.mul_apply, massEvolutionUnitary_coe, Matrix.mul_apply,
        Matrix.diagonal_apply_eq]
      rw [Finset.sum_eq_single i]
      · simp [← Complex.exp_add]
        ring_nf
      · intro b _ hbi
        simp [Matrix.diagonal_apply_ne _ hbi]
      · simp
    · simp only [Matrix.UnitaryGroup.mul_apply, massEvolutionUnitary_coe, Matrix.mul_apply,
        Matrix.diagonal_apply_ne _ hij]
      rw [Finset.sum_eq_zero]
      intro b _
      by_cases hib : i = b
      · subst hib; simp [Matrix.diagonal_apply_ne _ hij]
      · simp [Matrix.diagonal_apply_ne _ hib]
  simp only [flavorEvolution, hmass]
  group

/-- Time reversal `Ũ(-t) = Ũ(t)ᴴ` as matrices. -/
theorem flavorEvolution_neg {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) :
    (flavorEvolution U E (-t) : Matrix (Fin N) (Fin N) ℂ) =
      (flavorEvolution U E t : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
  have hneg : flavorEvolution U E (-t) = (flavorEvolution U E t)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← flavorEvolution_add, neg_add_cancel, flavorEvolution_zero]
  rw [hneg]
  exact Matrix.UnitaryGroup.inv_apply (flavorEvolution U E t)

/-- Entrywise conjugation of `U` transposes the flavor evolution matrix:
`Ũ_{U*}(t) = Ũ_U(t)ᵀ`. -/
theorem flavorEvolution_conjUnitary {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (t : ℝ) :
    (flavorEvolution (conjUnitary U) E t : Matrix (Fin N) (Fin N) ℂ) =
      (flavorEvolution U E t : Matrix (Fin N) (Fin N) ℂ)ᵀ := by
  ext α β
  simp only [flavorEvolution_apply, conjUnitary_coe, Matrix.transpose_apply, Matrix.map_apply,
    star_star]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Diagonal phase unitary matrix `diag(e^{i φ₀}, ..., e^{i φ_{N-1}})`, modeling Majorana
CP-violating phases multiplying the mixing matrix on the right. -/
noncomputable def diagPhaseUnitary {N : ℕ} (φ : Fin N → ℝ) : Matrix.unitaryGroup (Fin N) ℂ :=
  ⟨Matrix.diagonal fun j ↦ Complex.exp (Complex.I * (φ j : ℂ)), by
    rw [Matrix.diagonal_mem_unitary, Unitary.mem_iff]
    constructor <;> ext j <;>
      simp [← Complex.exp_add, Complex.conj_ofReal, ← Complex.exp_conj]⟩

/-- Matrix coercion of `diagPhaseUnitary`. -/
@[simp]
theorem diagPhaseUnitary_coe {N : ℕ} (φ : Fin N → ℝ) :
    (diagPhaseUnitary φ : Matrix (Fin N) (Fin N) ℂ) =
      Matrix.diagonal fun j ↦ Complex.exp (Complex.I * (φ j : ℂ)) := by
  rfl

/-- Right-multiplying a mixing matrix by diagonal Majorana phases leaves `flavorEvolution`
invariant. -/
theorem flavorEvolution_mul_diagPhaseUnitary {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (φ E : Fin N → ℝ) (t : ℝ) :
    flavorEvolution (U * diagPhaseUnitary φ) E t = flavorEvolution U E t := by
  have hcomm : diagPhaseUnitary φ * massEvolutionUnitary E t * (diagPhaseUnitary φ)⁻¹ =
      massEvolutionUnitary E t := by
    have hinv : (((diagPhaseUnitary φ)⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ) =
        Matrix.diagonal fun j ↦ Complex.exp (-Complex.I * (φ j : ℂ)) := by
      ext a b
      rw [Matrix.UnitaryGroup.inv_apply, diagPhaseUnitary_coe, Matrix.star_apply]
      by_cases hab : a = b
      · subst hab; simp [Complex.conj_ofReal, ← Complex.exp_conj]
      · simp [hab, Ne.symm hab]
    apply Subtype.ext
    simp only [Matrix.UnitaryGroup.mul_apply, diagPhaseUnitary_coe, massEvolutionUnitary_coe, hinv,
      Matrix.diagonal_mul_diagonal]
    congr 1
    ext j
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  calc flavorEvolution (U * diagPhaseUnitary φ) E t
      = U * (diagPhaseUnitary φ * massEvolutionUnitary E t * (diagPhaseUnitary φ)⁻¹) * U⁻¹ := by
        simp only [flavorEvolution, mul_inv_rev, mul_assoc]
    _ = flavorEvolution U E t := by rw [hcomm, ← flavorEvolution_def]

/-- Shifting all energies by a constant `E₀` multiplies `flavorEvolution` by the global phase
`e^{-i E₀ t}`. -/
theorem flavorEvolution_shift {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (E₀ t : ℝ) :
    (flavorEvolution U (fun j ↦ E j + E₀) t : Matrix (Fin N) (Fin N) ℂ) =
      Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) •
        (flavorEvolution U E t : Matrix (Fin N) (Fin N) ℂ) := by
  ext α β
  simp only [flavorEvolution_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp :
      Complex.exp (-Complex.I * ((E j + E₀ : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) *
          Complex.exp (-Complex.I * (E j : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

end Papers.arxiv_0707_4476
