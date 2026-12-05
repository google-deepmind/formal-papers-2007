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

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Multipartite Reduced Density Matrices and Linear Entropies

Formalization of the multipartite entanglement framework from M. Blasone, F. Dell'Anno,
S. De Siena, and F. Illuminati, *Entanglement in neutrino oscillations* (`arXiv:0707.4476v1`,
Europhys. Lett. 85, 50002, 2009), under standard Lean axioms.

## Main declarations

- **Multipartite reduced states and linear entropies**:
  `univCfgEquiv`, `bipartiteCfgEquiv`, `reducedDensityMatrix`,
  `isDensityMatrix_reducedDensityMatrix`, `purity_reducedDensityMatrix_compl`,
  `linearEntropy_reducedDensityMatrix_compl`, `bipartitionDim`, `bipartiteLinearEntropy`,
  `bipartiteLinearEntropy_compl`, `bipartiteLinearEntropy_nonneg`,
  `bipartiteLinearEntropy_le_one`, `avgLinearEntropy`, `avgLinearEntropy_symm`,
  `avgLinearEntropy_nonneg`, `avgLinearEntropy_le_one`, `avgLinearEntropy_two_one`.
- **Two-level spectral and determinant identities**:
  `two_mul_linearEntropy_eq_eigenvalue_formula`, `two_mul_linearEntropy_eq_four_mul_det`,
  `multiset_map_eigenvalues_diagonal`, `exists_eigenvalues_of_eq_diagonal_of_card_eq_two`.
-/

public section

noncomputable section

namespace Papers.arxiv_0707_4476

open Matrix QuantumInformation
open scoped ComplexOrder InnerProductSpace Matrix

/-! ### Section 1: Multipartite Reduced Density Matrices and Linear Entropies -/

/-- Equivalence between bitstrings on the universal subtype `↥(Finset.univ : Finset (Fin N))`
and bitstrings on `Fin N`. -/
def univCfgEquiv (N : ℕ) :
    (↥(Finset.univ : Finset (Fin N)) → Bool) ≃ (Fin N → Bool) where
  toFun σ i := σ ⟨i, Finset.mem_univ i⟩
  invFun σ i := σ i.1
  left_inv σ := by ext i; rfl
  right_inv σ := by ext i; rfl

/-- Evaluation of `univCfgEquiv` at an index `i : Fin N`. -/
@[simp, grind =]
theorem univCfgEquiv_apply (N : ℕ) (σ : ↥(Finset.univ : Finset (Fin N)) → Bool) (i : Fin N) :
    univCfgEquiv N σ i = σ ⟨i, Finset.mem_univ i⟩ :=
  by rfl

/-- Evaluation of `(univCfgEquiv N).symm` at a universal-subtype index. -/
@[simp, grind =]
theorem univCfgEquiv_symm_apply (N : ℕ) (σ : Fin N → Bool)
    (i : ↥(Finset.univ : Finset (Fin N))) :
    (univCfgEquiv N).symm σ i = σ i.1 :=
  by rfl

/-- Equivalence splitting an `N`-qubit bitstring `Fin N → Bool` into a subsystem bitstring on
`A : Finset (Fin N)` and its complement bitstring on `Aᶜ`. -/
def bipartiteCfgEquiv {N : ℕ} (A : Finset (Fin N)) :
    (A → Bool) × (↥Aᶜ → Bool) ≃ (Fin N → Bool) where
  toFun p i := if hi : i ∈ A then p.1 ⟨i, hi⟩ else p.2 ⟨i, Finset.mem_compl.mpr hi⟩
  invFun σ := (fun i ↦ σ i.1, fun j ↦ σ j.1)
  left_inv p := by
    ext x
    · simp [x.2]
    · simp [Finset.mem_compl.mp x.2]
  right_inv σ := by
    ext i
    by_cases hi : i ∈ A <;> simp [hi]

/-- Evaluating `bipartiteCfgEquiv A p` at an index `i ∈ A`. -/
@[simp]
theorem bipartiteCfgEquiv_apply_of_mem {N : ℕ} (A : Finset (Fin N))
    (p : (A → Bool) × (↥Aᶜ → Bool)) {i : Fin N} (hi : i ∈ A) :
    bipartiteCfgEquiv A p i = p.1 ⟨i, hi⟩ := by
  simp [bipartiteCfgEquiv, hi]

/-- Evaluating `bipartiteCfgEquiv A p` at an index `i ∉ A`. -/
@[simp]
theorem bipartiteCfgEquiv_apply_of_notMem {N : ℕ} (A : Finset (Fin N))
    (p : (A → Bool) × (↥Aᶜ → Bool)) {i : Fin N} (hi : i ∉ A) :
    bipartiteCfgEquiv A p i = p.2 ⟨i, Finset.mem_compl.mpr hi⟩ := by
  simp [bipartiteCfgEquiv, hi]

/-- First projection of `(bipartiteCfgEquiv A).symm σ`. -/
@[simp]
theorem bipartiteCfgEquiv_symm_apply_fst {N : ℕ} (A : Finset (Fin N))
    (σ : Fin N → Bool) (i : A) :
    ((bipartiteCfgEquiv A).symm σ).1 i = σ i.1 :=
  by rfl

/-- Second projection of `(bipartiteCfgEquiv A).symm σ`. -/
@[simp]
theorem bipartiteCfgEquiv_symm_apply_snd {N : ℕ} (A : Finset (Fin N))
    (σ : Fin N → Bool) (j : ↥Aᶜ) :
    ((bipartiteCfgEquiv A).symm σ).2 j = σ j.1 :=
  by rfl

private def complUnivEquiv {N : ℕ} (A : Finset (Fin N)) :
    {i : ↥(Finset.univ : Finset (Fin N)) // (i : Fin N) ∉ A} ≃ ↥Aᶜ where
  toFun i := ⟨i.1.1, Finset.mem_compl.mpr i.2⟩
  invFun i := ⟨⟨i.1, Finset.mem_univ i.1⟩, Finset.mem_compl.mp i.2⟩
  left_inv i := by ext; rfl
  right_inv i := by ext; rfl

private def notMemComplUnivEquiv {N : ℕ} (A : Finset (Fin N)) :
    {i : ↥(Finset.univ : Finset (Fin N)) // (i : Fin N) ∉ Aᶜ} ≃ ↥A where
  toFun i := ⟨i.1.1, Finset.notMem_compl.mp i.2⟩
  invFun i := ⟨⟨i.1, Finset.mem_univ i.1⟩, Finset.notMem_compl.mpr i.2⟩
  left_inv i := by ext; rfl
  right_inv i := by ext; rfl

/-- The reduced density matrix `ρ_A = Tr_{Aᶜ}(ρ)` of an `N`-qubit operator `ρ` on subsystem
`A : Finset (Fin N)`, obtained by tracing out the complement `Aᶜ` via
`TauCeti.QuantumSpin.partialTrace`. -/
def reducedDensityMatrix {N : ℕ} (A : Finset (Fin N))
    (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    Matrix (A → Bool) (A → Bool) ℂ :=
  TauCeti.QuantumSpin.partialTrace (Finset.subset_univ A)
    (ρ.submatrix (univCfgEquiv N) (univCfgEquiv N))

/-- Definitional expansion of `reducedDensityMatrix`. -/
theorem reducedDensityMatrix_def {N : ℕ} (A : Finset (Fin N))
    (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    reducedDensityMatrix A ρ =
      TauCeti.QuantumSpin.partialTrace (Finset.subset_univ A)
        (ρ.submatrix (univCfgEquiv N) (univCfgEquiv N)) :=
  by rfl

/-- Equivalence identifying `reducedDensityMatrix A ρ` with `Matrix.partialTraceRight` under
the bipartite bitstring splitting `bipartiteCfgEquiv A`. -/
theorem reducedDensityMatrix_eq_partialTraceRight {N : ℕ} (A : Finset (Fin N))
    (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    reducedDensityMatrix A ρ =
      (ρ.submatrix (bipartiteCfgEquiv A) (bipartiteCfgEquiv A)).partialTraceRight := by
  let e : ({i : ↥(Finset.univ : Finset (Fin N)) // (i : Fin N) ∉ A} → Bool) ≃
      (↥Aᶜ → Bool) :=
    Equiv.arrowCongr (complUnivEquiv A) (.refl Bool)
  have hcfg (σ₀ : A → Bool)
      (ζ : {i : ↥(Finset.univ : Finset (Fin N)) // (i : Fin N) ∉ A} → Bool) :
      univCfgEquiv N ((TauCeti.QuantumSpin.configurationEquiv (Finset.subset_univ A)).symm
        (σ₀, ζ)) = bipartiteCfgEquiv A (σ₀, e ζ) := by
    ext i
    by_cases hi : i ∈ A
    · rw [univCfgEquiv_apply,
        TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem _ _ hi,
        bipartiteCfgEquiv_apply_of_mem _ _ hi]
    · rw [univCfgEquiv_apply,
        TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem _ _ hi,
        bipartiteCfgEquiv_apply_of_notMem _ _ hi]
      rfl
  ext σ₀ τ₀
  rw [reducedDensityMatrix_def, TauCeti.QuantumSpin.partialTrace_apply,
    Matrix.partialTraceRight_apply]
  simp only [Matrix.submatrix_apply, hcfg]
  exact Equiv.sum_comp e
    (fun ζ ↦ ρ (bipartiteCfgEquiv A (σ₀, ζ)) (bipartiteCfgEquiv A (τ₀, ζ)))

/-- Equivalence identifying `reducedDensityMatrix Aᶜ ρ` with `Matrix.partialTraceLeft` under
the bipartite bitstring splitting `bipartiteCfgEquiv A`. -/
theorem reducedDensityMatrix_compl_eq_partialTraceLeft {N : ℕ} (A : Finset (Fin N))
    (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    reducedDensityMatrix Aᶜ ρ =
      (ρ.submatrix (bipartiteCfgEquiv A) (bipartiteCfgEquiv A)).partialTraceLeft := by
  let e : ({i : ↥(Finset.univ : Finset (Fin N)) // (i : Fin N) ∉ Aᶜ} → Bool) ≃
      (A → Bool) :=
    Equiv.arrowCongr (notMemComplUnivEquiv A) (.refl Bool)
  have hcfg (σ₀ : ↥Aᶜ → Bool)
      (ξ : {i : ↥(Finset.univ : Finset (Fin N)) // (i : Fin N) ∉ Aᶜ} → Bool) :
      univCfgEquiv N ((TauCeti.QuantumSpin.configurationEquiv (Finset.subset_univ Aᶜ)).symm
        (σ₀, ξ)) = bipartiteCfgEquiv A (e ξ, σ₀) := by
    ext i
    by_cases hi : i ∈ A
    · have hic : i ∉ Aᶜ := Finset.notMem_compl.mpr hi
      rw [univCfgEquiv_apply,
        TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem _ _ hic,
        bipartiteCfgEquiv_apply_of_mem _ _ hi]
      rfl
    · have hic : i ∈ Aᶜ := Finset.mem_compl.mpr hi
      rw [univCfgEquiv_apply,
        TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem _ _ hic,
        bipartiteCfgEquiv_apply_of_notMem _ _ hi]
  ext σ₀ τ₀
  rw [reducedDensityMatrix_def, TauCeti.QuantumSpin.partialTrace_apply,
    Matrix.partialTraceLeft_apply]
  simp only [Matrix.submatrix_apply, hcfg]
  exact Equiv.sum_comp e
    (fun ξ ↦ ρ (bipartiteCfgEquiv A (ξ, σ₀)) (bipartiteCfgEquiv A (ξ, τ₀)))

/-- Entrywise evaluation of `reducedDensityMatrix` as a trace sum over `↥Aᶜ → Bool`. -/
@[simp, grind =]
theorem reducedDensityMatrix_apply {N : ℕ} (A : Finset (Fin N))
    (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (σ₀ τ₀ : A → Bool) :
    reducedDensityMatrix A ρ σ₀ τ₀ =
      ∑ ζ : (↥Aᶜ → Bool), ρ (bipartiteCfgEquiv A (σ₀, ζ)) (bipartiteCfgEquiv A (τ₀, ζ)) := by
  rw [reducedDensityMatrix_eq_partialTraceRight, Matrix.partialTraceRight_apply]
  rfl

/-- Tracing over `A` after taking the reduced density matrix recovers `ρ.trace`. -/
@[simp]
theorem trace_reducedDensityMatrix {N : ℕ} (A : Finset (Fin N))
    (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    (reducedDensityMatrix A ρ).trace = ρ.trace := by
  rw [reducedDensityMatrix_def, TauCeti.QuantumSpin.trace_partialTrace]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp (univCfgEquiv N) (fun σ ↦ ρ σ σ)

/-- The reduced density matrix of a Hermitian matrix is Hermitian. -/
theorem reducedDensityMatrix_isHermitian {N : ℕ} (A : Finset (Fin N))
    {ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hρ : ρ.IsHermitian) :
    (reducedDensityMatrix A ρ).IsHermitian := by
  change (reducedDensityMatrix A ρ)ᴴ = reducedDensityMatrix A ρ
  rw [reducedDensityMatrix_def, ← TauCeti.QuantumSpin.partialTrace_conjTranspose,
    Matrix.conjTranspose_submatrix, hρ.eq]

/-- The reduced density matrix of a positive semidefinite matrix is positive semidefinite. -/
theorem reducedDensityMatrix_posSemidef {N : ℕ} (A : Finset (Fin N))
    {ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hρ : ρ.PosSemidef) :
    (reducedDensityMatrix A ρ).PosSemidef :=
  (hρ.submatrix (univCfgEquiv N)).quantumSpinPartialTrace (Finset.subset_univ A)

/-- The reduced density matrix of a density matrix is again a density matrix. -/
theorem isDensityMatrix_reducedDensityMatrix {N : ℕ} (A : Finset (Fin N))
    {ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hρ : ρ.IsDensityMatrix) :
    (reducedDensityMatrix A ρ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨reducedDensityMatrix_posSemidef A hρ.posSemidef,
      by rw [trace_reducedDensityMatrix, hρ.trace]⟩

private lemma pureVecDensity_submatrix {𝕜 α β : Type*} [RCLike 𝕜] (v : β → 𝕜) (e : α → β) :
    (Matrix.pureVecDensity v).submatrix e e = Matrix.pureVecDensity (v ∘ e) := by
  ext x y
  simp [Matrix.pureVecDensity_apply]

/-- **Schmidt purity symmetry** for a pure vector `v : (Fin N → Bool) → ℂ`: the reduced states on
`A` and `Aᶜ` have equal purity. -/
theorem purity_reducedDensityMatrix_compl_pureVecDensity {N : ℕ} (A : Finset (Fin N))
    (v : (Fin N → Bool) → ℂ) :
    (reducedDensityMatrix A (Matrix.pureVecDensity v)).purity =
      (reducedDensityMatrix Aᶜ (Matrix.pureVecDensity v)).purity := by
  rw [reducedDensityMatrix_eq_partialTraceRight, reducedDensityMatrix_compl_eq_partialTraceLeft,
    pureVecDensity_submatrix]
  exact Matrix.purity_partialTraceRight_pureVecDensity (v ∘ bipartiteCfgEquiv A)

/-- **Schmidt purity symmetry** for an `N`-qubit pure state `ψ : QubitSpace N`: the reduced states
on `A` and `Aᶜ` have equal purity. -/
theorem purity_reducedDensityMatrix_compl {N : ℕ} (A : Finset (Fin N)) (ψ : QubitSpace N) :
    (reducedDensityMatrix A (Matrix.pureStateDensity ψ)).purity =
      (reducedDensityMatrix Aᶜ (Matrix.pureStateDensity ψ)).purity := by
  rw [Matrix.pureStateDensity_def]
  exact purity_reducedDensityMatrix_compl_pureVecDensity A ψ.ofLp

/-- Complementary reduced density matrices of an `N`-qubit pure state have equal unnormalized
linear entropy `1 - Tr(ρ_A²)`. -/
theorem linearEntropy_reducedDensityMatrix_compl {N : ℕ} (A : Finset (Fin N))
    (ψ : QubitSpace N) :
    (reducedDensityMatrix A (Matrix.pureStateDensity ψ)).linearEntropy =
      (reducedDensityMatrix Aᶜ (Matrix.pureStateDensity ψ)).linearEntropy := by
  rw [Matrix.linearEntropy_def, Matrix.linearEntropy_def, purity_reducedDensityMatrix_compl]

/-- Effective Hilbert-space dimension `d = min (2 ^ n) (2 ^ (N - n))` for an `(n, N - n)`
bipartition of an `N`-qubit system. -/
def bipartitionDim (N n : ℕ) : ℕ :=
  min (2 ^ n) (2 ^ (N - n))

/-- Definitional expansion of `bipartitionDim`. -/
theorem bipartitionDim_def (N n : ℕ) :
    bipartitionDim N n = min (2 ^ n) (2 ^ (N - n)) :=
  by rfl

/-- Simp-normal expansion of `bipartitionDim`. -/
@[simp, grind =]
theorem bipartitionDim_apply (N n : ℕ) :
    bipartitionDim N n = min (2 ^ n) (2 ^ (N - n)) :=
  by rfl

/-- `bipartitionDim N n` is strictly positive for all `N, n`. -/
theorem bipartitionDim_pos (N n : ℕ) : 0 < bipartitionDim N n :=
  lt_min (Nat.two_pow_pos n) (Nat.two_pow_pos (N - n))

/-- Symmetry of `bipartitionDim` under `n ↦ N - n` for `n ≤ N`. -/
theorem bipartitionDim_symm {N n : ℕ} (hn : n ≤ N) :
    bipartitionDim N (N - n) = bipartitionDim N n := by
  simp only [bipartitionDim_def, Nat.sub_sub_self hn, min_comm]

/-- `bipartitionDim N` takes the same value on a subset `A` and its complement `Aᶜ`. -/
theorem bipartitionDim_compl {N : ℕ} (A : Finset (Fin N)) :
    bipartitionDim N Aᶜ.card = bipartitionDim N A.card := by
  have hcard : A.card ≤ N := by simpa using Finset.card_le_univ A
  have hc : Aᶜ.card = N - A.card := by rw [Finset.card_compl, Fintype.card_fin]
  rw [hc, bipartitionDim_symm hcard]

/-- For every nontrivial bipartition (`1 ≤ n < N`), `2 ≤ bipartitionDim N n`. -/
theorem two_le_bipartitionDim {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n < N) :
    2 ≤ bipartitionDim N n := by
  have hsub : 1 ≤ N - n := by omega
  refine le_min ?_ ?_
  · calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn1
  · calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (N - n) := Nat.pow_le_pow_right (by norm_num) hsub

/-- When `1 < N` and `n = 1` or `n = N - 1`, `bipartitionDim N n = 2`. -/
theorem bipartitionDim_eq_two_of_one_or_pred {N n : ℕ} (hN : 1 < N) (hn : n = 1 ∨ n = N - 1) :
    bipartitionDim N n = 2 := by
  rcases hn with rfl | rfl
  · have hsub : 1 ≤ N - 1 := by omega
    have hpow : 2 ≤ 2 ^ (N - 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (N - 1) := Nat.pow_le_pow_right (by norm_num) hsub
    rw [bipartitionDim_def, pow_one, min_eq_left hpow]
  · have hsub : N - (N - 1) = 1 := by omega
    have hpow : 2 ≤ 2 ^ (N - 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (N - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [bipartitionDim_def, hsub, pow_one, min_eq_right hpow]

/-- When `n = 0` or `n = N`, `bipartitionDim N n = 1`. -/
theorem bipartitionDim_eq_one_of_zero_or_eq {N n : ℕ} (hn : n = 0 ∨ n = N) :
    bipartitionDim N n = 1 := by
  rcases hn with rfl | rfl <;> simp [Nat.one_le_two_pow]

/-- The normalized bipartite linear entropy
`S_L^{(A; Aᶜ)}(ρ) = (d / (d - 1)) * (1 - Tr_A(ρ_A²))` where `d = min (2^|A|) (2^(N - |A|))`. -/
def bipartiteLinearEntropy {N : ℕ} (A : Finset (Fin N))
    (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) : ℝ :=
  let d := bipartitionDim N A.card
  ((d : ℝ) / ((d : ℝ) - 1)) * (reducedDensityMatrix A ρ).linearEntropy

/-- Definitional expansion of `bipartiteLinearEntropy`. -/
theorem bipartiteLinearEntropy_def {N : ℕ} (A : Finset (Fin N))
    (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    bipartiteLinearEntropy A ρ =
      ((bipartitionDim N A.card : ℝ) / ((bipartitionDim N A.card : ℝ) - 1)) *
        (reducedDensityMatrix A ρ).linearEntropy :=
  by rfl

/-- Simp-normal expansion of `bipartiteLinearEntropy`. -/
@[simp, grind =]
theorem bipartiteLinearEntropy_apply {N : ℕ} (A : Finset (Fin N))
    (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    bipartiteLinearEntropy A ρ =
      ((bipartitionDim N A.card : ℝ) / ((bipartitionDim N A.card : ℝ) - 1)) *
        (reducedDensityMatrix A ρ).linearEntropy :=
  by rfl

/-- Symmetry of normalized bipartite linear entropy under taking the complement `Aᶜ` for a pure
state `|ψ⟩`. -/
theorem bipartiteLinearEntropy_compl {N : ℕ} (A : Finset (Fin N)) (ψ : QubitSpace N) :
    bipartiteLinearEntropy A (Matrix.pureStateDensity ψ) =
      bipartiteLinearEntropy Aᶜ (Matrix.pureStateDensity ψ) := by
  rw [bipartiteLinearEntropy_def, bipartiteLinearEntropy_def, bipartitionDim_compl,
    linearEntropy_reducedDensityMatrix_compl]

/-- The normalized bipartite linear entropy of any density matrix is nonnegative. -/
theorem bipartiteLinearEntropy_nonneg {N : ℕ} (A : Finset (Fin N))
    {ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hρ : ρ.IsDensityMatrix) :
    0 ≤ bipartiteLinearEntropy A ρ := by
  rw [bipartiteLinearEntropy_def]
  have hle : 0 ≤ (reducedDensityMatrix A ρ).linearEntropy :=
    (isDensityMatrix_reducedDensityMatrix A hρ).linearEntropy_nonneg
  have hd : 1 ≤ bipartitionDim N A.card := bipartitionDim_pos N A.card
  have hfac : 0 ≤ (bipartitionDim N A.card : ℝ) / ((bipartitionDim N A.card : ℝ) - 1) := by
    apply div_nonneg (Nat.cast_nonneg _)
    have : (1 : ℝ) ≤ (bipartitionDim N A.card : ℝ) := by exact_mod_cast hd
    linarith
  exact mul_nonneg hfac hle

/-- The normalized bipartite linear entropy of a normalized pure state `|ψ⟩` is at most `1`. -/
theorem bipartiteLinearEntropy_le_one {N : ℕ} (A : Finset (Fin N))
    {ψ : QubitSpace N} (hψ : IsNormalizedState ψ) :
    bipartiteLinearEntropy A (Matrix.pureStateDensity ψ) ≤ 1 := by
  rw [bipartiteLinearEntropy_def]
  set d := bipartitionDim N A.card
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (bipartitionDim_pos N A.card)) with hd1 | hd2
  · have hd_eq : d = 1 := hd1.symm
    simp [hd_eq]
  · have hd2' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
    have hnorm : ‖ψ‖ = 1 := (isNormalizedState_iff ψ).mp hψ
    have hdm : (Matrix.pureStateDensity ψ).IsDensityMatrix :=
      Matrix.isDensityMatrix_pureStateDensity hnorm
    have hA : (reducedDensityMatrix A (Matrix.pureStateDensity ψ)).IsDensityMatrix :=
      isDensityMatrix_reducedDensityMatrix A hdm
    have hAc : (reducedDensityMatrix Aᶜ (Matrix.pureStateDensity ψ)).IsDensityMatrix :=
      isDensityMatrix_reducedDensityMatrix Aᶜ hdm
    have hcardA : Fintype.card (A → Bool) = 2 ^ A.card := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    have hcardAc : Fintype.card (↥Aᶜ → Bool) = 2 ^ (N - A.card) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_compl,
        Fintype.card_fin]
    have hpA : (2 ^ A.card : ℝ)⁻¹ ≤
        (reducedDensityMatrix A (Matrix.pureStateDensity ψ)).purity := by
      simpa [hcardA] using hA.inv_card_le_purity
    have hpAc : (2 ^ (N - A.card) : ℝ)⁻¹ ≤
        (reducedDensityMatrix A (Matrix.pureStateDensity ψ)).purity := by
      rw [purity_reducedDensityMatrix_compl]
      simpa [hcardAc] using hAc.inv_card_le_purity
    have hd_inv : (d : ℝ)⁻¹ ≤ (reducedDensityMatrix A (Matrix.pureStateDensity ψ)).purity := by
      change (bipartitionDim N A.card : ℝ)⁻¹ ≤ _
      rw [bipartitionDim_def]
      rcases le_total (2 ^ A.card) (2 ^ (N - A.card)) with hle | hle
      · rw [min_eq_left hle]
        simpa using hpA
      · rw [min_eq_right hle]
        simpa using hpAc
    have hlin : (reducedDensityMatrix A (Matrix.pureStateDensity ψ)).linearEntropy ≤
        ((d : ℝ) - 1) / (d : ℝ) := by
      rw [Matrix.linearEntropy_def]
      have : ((d : ℝ) - 1) / (d : ℝ) = 1 - (d : ℝ)⁻¹ := by
        field_simp [hdpos.ne']
      linarith
    calc ((d : ℝ) / ((d : ℝ) - 1)) *
          (reducedDensityMatrix A (Matrix.pureStateDensity ψ)).linearEntropy
        ≤ ((d : ℝ) / ((d : ℝ) - 1)) * (((d : ℝ) - 1) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hlin (div_nonneg hdpos.le hdm1.le)
      _ = 1 := by field_simp [hdpos.ne', hdm1.ne']

/-- The average linear entropy `⟨S_L^{(n:N-n)}(ρ)⟩` over all bipartitions into subsets of size
`n` and `N - n`. -/
def avgLinearEntropy (N n : ℕ) (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) : ℝ :=
  (Nat.choose N n : ℝ)⁻¹ *
    ∑ A ∈ Finset.powersetCard n Finset.univ, bipartiteLinearEntropy A ρ

/-- Definitional expansion of `avgLinearEntropy`. -/
theorem avgLinearEntropy_def (N n : ℕ) (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    avgLinearEntropy N n ρ =
      (Nat.choose N n : ℝ)⁻¹ *
        ∑ A ∈ Finset.powersetCard n Finset.univ, bipartiteLinearEntropy A ρ :=
  by rfl

/-- Simp-normal expansion of `avgLinearEntropy`. -/
@[simp, grind =]
theorem avgLinearEntropy_apply (N n : ℕ) (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    avgLinearEntropy N n ρ =
      (Nat.choose N n : ℝ)⁻¹ *
        ∑ A ∈ Finset.powersetCard n Finset.univ, bipartiteLinearEntropy A ρ :=
  by rfl

/-- Bipartition symmetry of the average linear entropy for pure states:
`⟨S_L^{(n:N-n)}⟩ = ⟨S_L^{(N-n:n)}⟩` for `n ≤ N`. -/
theorem avgLinearEntropy_symm {N n : ℕ} (hn : n ≤ N) (ψ : QubitSpace N) :
    avgLinearEntropy N n (Matrix.pureStateDensity ψ) =
      avgLinearEntropy N (N - n) (Matrix.pureStateDensity ψ) := by
  rw [avgLinearEntropy_def, avgLinearEntropy_def, Nat.choose_symm hn]
  congr 1
  refine Finset.sum_bij (fun A _ ↦ Aᶜ) ?_ ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_powersetCard] at hA ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, hA.2]⟩
  · intro A₁ _ A₂ _ h
    exact compl_injective h
  · intro B hB
    rw [Finset.mem_powersetCard] at hB
    refine ⟨Bᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, compl_compl B⟩
    rw [Finset.card_compl, Fintype.card_fin, hB.2, Nat.sub_sub_self hn]
  · intro A _
    exact bipartiteLinearEntropy_compl A ψ

/-- The average linear entropy of any density matrix is nonnegative. -/
theorem avgLinearEntropy_nonneg {N n : ℕ} {ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    0 ≤ avgLinearEntropy N n ρ := by
  rw [avgLinearEntropy_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun A _ ↦ bipartiteLinearEntropy_nonneg A hρ

/-- The average linear entropy of a normalized pure state is at most `1`. -/
theorem avgLinearEntropy_le_one {N n : ℕ} {ψ : QubitSpace N} (hψ : IsNormalizedState ψ) :
    avgLinearEntropy N n (Matrix.pureStateDensity ψ) ≤ 1 := by
  rw [avgLinearEntropy_def]
  by_cases hn : n ≤ N
  · have hsum : ∑ A ∈ Finset.powersetCard n (Finset.univ : Finset (Fin N)),
        bipartiteLinearEntropy A (Matrix.pureStateDensity ψ) ≤ (Nat.choose N n : ℝ) := by
      calc ∑ A ∈ Finset.powersetCard n (Finset.univ : Finset (Fin N)),
            bipartiteLinearEntropy A (Matrix.pureStateDensity ψ)
          ≤ ∑ _A ∈ Finset.powersetCard n (Finset.univ : Finset (Fin N)), (1 : ℝ) :=
            Finset.sum_le_sum fun A _ ↦ bipartiteLinearEntropy_le_one A hψ
        _ = (Nat.choose N n : ℝ) := by
            simp [Finset.card_powersetCard]
    rcases Nat.eq_zero_or_pos (Nat.choose N n) with h0 | hpos
    · have hc : (Nat.choose N n : ℝ) = 0 := by exact_mod_cast h0
      simp [hc]
    · have hpos' : (0 : ℝ) < (Nat.choose N n : ℝ) := by exact_mod_cast hpos
      calc (Nat.choose N n : ℝ)⁻¹ *
            ∑ A ∈ Finset.powersetCard n (Finset.univ : Finset (Fin N)),
              bipartiteLinearEntropy A (Matrix.pureStateDensity ψ)
          ≤ (Nat.choose N n : ℝ)⁻¹ * (Nat.choose N n : ℝ) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos'.le)
        _ = 1 := inv_mul_cancel₀ hpos'.ne'
  · have hch : Nat.choose N n = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hn)
    simp [hch]

/-- For two qubits (`N = 2`), the `(1 : 1)` average linear entropy of a pure state coincides with
the bipartite linear entropy of `{0}`. -/
theorem avgLinearEntropy_two_one (ψ : QubitSpace 2) :
    avgLinearEntropy 2 1 (Matrix.pureStateDensity ψ) =
      bipartiteLinearEntropy ({0} : Finset (Fin 2)) (Matrix.pureStateDensity ψ) := by
  have hpc : Finset.powersetCard 1 (Finset.univ : Finset (Fin 2)) = {{0}, {1}} := by
    ext A
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hcard
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
      fin_cases a <;> simp
    · rintro (rfl | rfl) <;> simp
  have hne : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  have hcompl : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  rw [avgLinearEntropy_def, hpc, Finset.sum_pair hne, ← hcompl, ← bipartiteLinearEntropy_compl,
    Nat.choose_one_right]
  norm_num
  ring

/-! ### Section 2: Two-Level Spectral and Determinant Identities -/

private lemma exists_other_of_card_eq_two {m : Type*} [Fintype m] [DecidableEq m]
    (hm : Fintype.card m = 2) (i : m) :
    ∃ j : m, j ≠ i ∧ (Finset.univ : Finset m) = {i, j} := by
  have herase : (Finset.univ.erase i).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hm]
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp herase
  have hji : j ≠ i := by
    have hmem : j ∈ Finset.univ.erase i := by rw [hj]; exact Finset.mem_singleton_self j
    exact (Finset.mem_erase.mp hmem).1
  refine ⟨j, hji, (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm⟩
  rw [Finset.card_pair hji.symm, Finset.card_univ, hm]

/-- For any two-level (`card m = 2`) Hermitian matrix `ρ` with `Tr(ρ) = 1`, twice the linear
entropy equals `4 * λ_i * (1 - λ_i)` for either eigenvalue `λ_i`. -/
theorem two_mul_linearEntropy_eq_eigenvalue_formula {m : Type*} [Fintype m] [DecidableEq m]
    (hm : Fintype.card m = 2) {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian)
    (htr : ρ.trace = 1) (i : m) :
    2 * ρ.linearEntropy = 4 * hρ.eigenvalues i * (1 - hρ.eigenvalues i) := by
  obtain ⟨j, hji, huniv⟩ := exists_other_of_card_eq_two hm i
  have hsum : hρ.eigenvalues i + hρ.eigenvalues j = 1 := by
    have hre := congrArg Complex.re hρ.trace_eq_sum_eigenvalues
    rw [htr, Complex.one_re, Complex.re_sum] at hre
    simp only [huniv, Finset.sum_pair hji.symm] at hre
    exact hre.symm
  have hpur : ρ.purity = hρ.eigenvalues i ^ 2 + hρ.eigenvalues j ^ 2 := by
    rw [hρ.purity_eq_sum_sq_eigenvalues, huniv, Finset.sum_pair hji.symm]
  rw [Matrix.linearEntropy_def, hpur]
  have hj_eq : hρ.eigenvalues j = 1 - hρ.eigenvalues i := by linarith
  rw [hj_eq]
  ring

/-- For any two-level (`card m = 2`) Hermitian matrix `ρ` with `Tr(ρ) = 1`, twice the linear
entropy equals `4 * Re(det ρ)`. -/
theorem two_mul_linearEntropy_eq_four_mul_det {m : Type*} [Fintype m] [DecidableEq m]
    (hm : Fintype.card m = 2) {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian)
    (htr : ρ.trace = 1) :
    2 * ρ.linearEntropy = 4 * RCLike.re ρ.det := by
  have hpos : 0 < Fintype.card m := by omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hpos
  obtain ⟨j, hji, huniv⟩ := exists_other_of_card_eq_two hm i
  have hsum : hρ.eigenvalues i + hρ.eigenvalues j = 1 := by
    have hre := congrArg Complex.re hρ.trace_eq_sum_eigenvalues
    rw [htr, Complex.one_re, Complex.re_sum] at hre
    simp only [huniv, Finset.sum_pair hji.symm] at hre
    exact hre.symm
  have hdet : RCLike.re ρ.det = hρ.eigenvalues i * hρ.eigenvalues j := by
    rw [hρ.det_eq_prod_eigenvalues, huniv, Finset.prod_pair hji.symm]
    simp
  rw [two_mul_linearEntropy_eq_eigenvalue_formula hm hρ htr i, hdet]
  have hj_eq : hρ.eigenvalues j = 1 - hρ.eigenvalues i := by linarith
  rw [hj_eq]
  ring

/-- The multiset of eigenvalues of a real-valued diagonal matrix `diagonal (fun x ↦ (d x : ℂ))`
coincides with the multiset of its diagonal entries `d`. -/
theorem multiset_map_eigenvalues_diagonal {m : Type*} [Fintype m] [DecidableEq m]
    (d : m → ℝ) (hD : (Matrix.diagonal (fun x ↦ (d x : ℂ))).IsHermitian) :
    Finset.univ.val.map hD.eigenvalues = Finset.univ.val.map d := by
  have hroots : (Matrix.diagonal (fun x ↦ (d x : ℂ))).charpoly.roots =
      Finset.univ.val.map (fun x ↦ (d x : ℂ)) := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · exact Finset.prod_ne_zero_iff.mpr fun x _ ↦ Polynomial.X_sub_C_ne_zero _
  have hcp := hD.roots_charpoly_eq_eigenvalues
  rw [hroots] at hcp
  have hmap := congrArg (Multiset.map (RCLike.re (K := ℂ))) hcp.symm
  simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re] at hmap
  simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hmap

/-- For a two-level (`card m = 2`) Hermitian matrix equal to `diagonal (fun x ↦ (d x : ℂ))` with
distinct indices `x₀ ≠ x₁`, the two eigenvalues match `d x₀` and `d x₁`. -/
theorem exists_eigenvalues_of_eq_diagonal_of_card_eq_two {m : Type*} [Fintype m] [DecidableEq m]
    (hm : Fintype.card m = 2) {x₀ x₁ : m} (hx : x₀ ≠ x₁) (d : m → ℝ)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian)
    (hρeq : ρ = Matrix.diagonal (fun x ↦ (d x : ℂ))) :
    ∃ i₀ i₁ : m, i₀ ≠ i₁ ∧ hρ.eigenvalues i₀ = d x₀ ∧ hρ.eigenvalues i₁ = d x₁ := by
  have huniv : (Finset.univ : Finset m) = {x₀, x₁} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw [Finset.card_pair hx, Finset.card_univ, hm]
  have hD : (Matrix.diagonal (fun x ↦ (d x : ℂ))).IsHermitian := by
    rw [← hρeq]
    exact hρ
  have heq : hρ.eigenvalues = hD.eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff hρ hD).mpr (by rw [hρeq])
  have hmult := multiset_map_eigenvalues_diagonal d hD
  have hval : (Finset.univ : Finset m).val = x₀ ::ₘ ({x₁} : Multiset m) := by
    have hpair : ({x₀, x₁} : Finset m).val = x₀ ::ₘ ({x₁} : Multiset m) := by
      simp [Finset.insert_val_of_notMem (Finset.notMem_singleton.mpr hx)]
    simpa [← huniv] using hpair
  rw [hval, Multiset.map_cons, Multiset.map_singleton, Multiset.map_cons,
    Multiset.map_singleton] at hmult
  rcases Multiset.cons_eq_cons.mp hmult with ⟨h0, h1⟩ | ⟨_, u, hu1, hu2⟩
  · exact ⟨x₀, x₁, hx, by simp [heq, h0], by simpa [heq] using h1⟩
  · have hu0 : u = 0 := Multiset.card_eq_zero.mp (by simpa using congrArg Multiset.card hu1)
    subst u
    have h1 : hD.eigenvalues x₁ = d x₀ := by simpa using hu1
    have h0 : d x₁ = hD.eigenvalues x₀ := by simpa using hu2
    exact ⟨x₁, x₀, hx.symm, by simp [heq, h1], by simp [heq, h0]⟩

end Papers.arxiv_0707_4476
