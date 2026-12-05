module

/- Source paper attribution (adapted work):
Title: Generating functions for borders
Author: Jan Snellman
Source: arXiv:0710.5415 (2025-03-02 source revision), https://arxiv.org/abs/0710.5415
Journal / DOI: Journal of Difference Equations and Applications 32(8) (2026),
https://doi.org/10.1080/10236198.2026.2677520
Copyright: Copyright (c) 2007-2026 Jan Snellman
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source paper.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_0710_5415.AdmissibleCones
public import Papers.arxiv_0710_5415.BoundingBox
public import Papers.arxiv_0710_5415.DimensionTwo

/-!
# Higher-Dimensional Border-Index Generating Functions and Rationality

This module formalizes Subsection 2.2 (Theorem 22 `\label{thm:IndGenForm}`, and Notes 1–2) of
Jan Snellman, *Generating functions for borders*
(`arXiv:0710.5415`, `2025-03-02` source revision), combining the admissible-cone-family framework
from `Papers.arxiv_0710_5415.AdmissibleCones`, the bounding-box geometry and linear
border-index growth lemmas from `Papers.arxiv_0710_5415.BoundingBox`, and the two-dimensional
Young-diagram generating-function theorem from `Papers.arxiv_0710_5415.DimensionTwo`. All
results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_0710_5415.isAdmissibleConeFamily_of_conePartition_expandedBoundingBox`,
  `Papers.arxiv_0710_5415.exists_admissibleConeFamily_expandedBoundingBox_univ`,
  `Papers.arxiv_0710_5415.exists_admissibleConeFamily_expandedBoundingBox_compl`: canonical
  admissible cone decompositions of `Set.univ` and `Oᶜ` indexed by `O.expandedBoundingBox` and
  `O.expandedBoundingBox \ O` with direction sets `O.expandedBoundingBox.freeDirections`.
* `Papers.arxiv_0710_5415.indSeries_eq_sum_expandedBoundingBox`,
  `Papers.arxiv_0710_5415.indSeries_eq_sum_expandedBoundingBox_sdiff`,
  `Papers.arxiv_0710_5415.exists_mvPolynomial_indSeries_mul_prod_one_sub_sq`,
  `Papers.arxiv_0710_5415.indSeries_eq_mvPolynomial_mul_prod_inv_sq`: general higher-dimensional
  generating-series formulas for `indSeries O`, polynomiality of
  `indSeries O * ∏ i : Fin n, (1 - X i) ^ 2` in `MvPolynomial (Fin n) ℚ`, and rational
  representation over `∏ i : Fin n, (1 - X i)⁻¹ ^ 2`.
* `Papers.arxiv_0710_5415.printedUnshiftedClosedBorderSum_ne_indSeries_ex311`,
  `Papers.arxiv_0710_5415.shiftedClosedBorderSum_ne_indSeries_ex311`,
  `Papers.arxiv_0710_5415.monomial_mul_affineSubseries_expandedBoundingBox_of_mem_boundingBox`,
  `Papers.arxiv_0710_5415.indSeries_expandedBoundingBox_fin_two_eq`: counterexamples on
  `ex311OrderIdeal` for the unshifted and `closedBorder`-indexed sums in `\label{eq:IndGeneral}`,
  single-term reduction inside `O.boundingBox`, and recovery of the two-dimensional four-region
  formula at `n = 2`.

## Source correspondence

* `border.tex` (`arXiv:0710.5415`, `2025-03-02` source revision):
  * Theorem 22 (`\label{thm:IndGenForm}`, lines 702–722):
    `Papers.arxiv_0710_5415.isAdmissibleConeFamily_of_conePartition_expandedBoundingBox`,
    `Papers.arxiv_0710_5415.exists_admissibleConeFamily_expandedBoundingBox_univ`,
    `Papers.arxiv_0710_5415.exists_admissibleConeFamily_expandedBoundingBox_compl`,
    `Papers.arxiv_0710_5415.indSeries_eq_sum_expandedBoundingBox`,
    `Papers.arxiv_0710_5415.indSeries_eq_sum_expandedBoundingBox_sdiff`,
    `Papers.arxiv_0710_5415.exists_mvPolynomial_indSeries_mul_prod_one_sub_sq`,
    `Papers.arxiv_0710_5415.indSeries_eq_mvPolynomial_mul_prod_inv_sq`.
  * Note 1 (lines 726–729):
    `Papers.arxiv_0710_5415.monomial_mul_affineSubseries_expandedBoundingBox_of_mem_boundingBox`
    (bounding-box elements have empty free-direction sets and contribute single monomial terms),
    `Papers.arxiv_0710_5415.indSeries_expandedBoundingBox_fin_two_eq` (specialization at `n = 2`
    to Theorem 11 in `Papers.arxiv_0710_5415.DimensionTwo`).
  * Note 2 (lines 730–734): double-counting obstruction when replacing `O.expandedBoundingBox` by
    `O` or `O.boundingBox.closedBorder`
    (`Papers.arxiv_0710_5415.shiftedClosedBorderSum_ne_indSeries_ex311`, complementing
    `Papers.arxiv_0710_5415.freeDirections_ex311_border_eq_univ` and
    `Papers.arxiv_0710_5415.freeDirections_closedBorder_ex311_eq_univ` in
    `Papers.arxiv_0710_5415.BoundingBox`).

## Formalization Notes

* In `border.tex` (`arXiv:0710.5415`, `2025-03-02` source revision,
  Section 2.2, Theorem 22 `\label{thm:IndGenForm}`, Equation `\label{eq:IndGeneral}`,
  lines 702–713), the generating-series identity omits the monomial shift `y^u`
  (`MvPowerSeries.monomial u 1`) and indexes the sum over `O.boundingBox.closedBorder`
  (`\overline{\partial B}`) with free-direction set `O.boundingBox.closedBorder.freeDirections u`
  instead of `O.expandedBoundingBox`. On `ex311OrderIdeal`, omitting `MvPowerSeries.monomial u 1`
  produces a strictly positive constant coefficient
  (`Papers.arxiv_0710_5415.printedUnshiftedClosedBorderSum_ne_indSeries_ex311`), and even with
  `MvPowerSeries.monomial u 1` restored, summing over `ex311OrderIdeal.boundingBox.closedBorder`
  double-counts `pairExp 3 3` with coefficient `8 ≠ 4`
  (`Papers.arxiv_0710_5415.shiftedClosedBorderSum_ne_indSeries_ex311`, complementing the
  geometric separation results in `Papers.arxiv_0710_5415.BoundingBox`). Replacing
  `O.boundingBox.closedBorder` by `O.expandedBoundingBox` and restoring
  `MvPowerSeries.monomial u 1` yields the true identities
  `Papers.arxiv_0710_5415.indSeries_eq_sum_expandedBoundingBox` and
  `Papers.arxiv_0710_5415.indSeries_eq_sum_expandedBoundingBox_sdiff`.
-/

public section

namespace Papers.arxiv_0710_5415

/-! ### 1. Admissible Cone Families on the Expanded Bounding Box -/

section ExpandedBoxAdmissible

/-- Any cone partition of `E` indexed by `u j ∈ O.expandedBoundingBox` with direction sets
`O.expandedBoundingBox.freeDirections (u j)` is admissible for a nonempty finite order ideal `O`.
-/
theorem isAdmissibleConeFamily_of_conePartition_expandedBoundingBox {n m : ℕ}
    {O : LowerSet (Fin n →₀ ℕ)} (hO_ne : (O : Set (Fin n →₀ ℕ)).Nonempty)
    (hO_fin : (O : Set (Fin n →₀ ℕ)).Finite) {E : Set (Fin n →₀ ℕ)}
    {u : Fin m → (Fin n →₀ ℕ)} (hu : ∀ j : Fin m, u j ∈ O.expandedBoundingBox)
    (hP : MvPolynomial.IsExponentConePartition E u
      (fun j ↦ O.expandedBoundingBox.freeDirections (u j))) :
    IsAdmissibleConeFamily O E u (fun j ↦ O.expandedBoundingBox.freeDirections (u j)) :=
  isAdmissibleConeFamily_iff.mpr ⟨hP, fun j _ hβ ↦
    borderIndex_add_eq_of_mem_expandedBoundingBox hO_ne hO_fin (hu j) hβ⟩

/-- Canonical admissible cone family partitioning `Set.univ` indexed by `O.expandedBoundingBox`.
-/
theorem exists_admissibleConeFamily_expandedBoundingBox_univ {n : ℕ} {O : LowerSet (Fin n →₀ ℕ)}
    (hO_ne : (O : Set (Fin n →₀ ℕ)).Nonempty) (hO_fin : (O : Set (Fin n →₀ ℕ)).Finite) :
    ∃ (m : ℕ) (u : Fin m → (Fin n →₀ ℕ)), Function.Injective u ∧
      Set.range u = (O.expandedBoundingBox : Set (Fin n →₀ ℕ)) ∧
      IsAdmissibleConeFamily O Set.univ u
        (fun j ↦ O.expandedBoundingBox.freeDirections (u j)) ∧
      ∃! j : Fin m, O.expandedBoundingBox.freeDirections (u j) = Finset.univ := by
  obtain ⟨m, u, hu_inj, hu_range, hP, huniq⟩ := O.exists_conePartition_univ_expandedBoundingBox
  have hu_mem : ∀ j : Fin m, u j ∈ O.expandedBoundingBox := fun j ↦ by
    have h : u j ∈ Set.range u := ⟨j, rfl⟩
    rwa [hu_range] at h
  exact ⟨m, u, hu_inj, hu_range,
    isAdmissibleConeFamily_of_conePartition_expandedBoundingBox hO_ne hO_fin hu_mem hP, huniq⟩

/-- Canonical admissible cone family partitioning `Oᶜ` indexed by `O.expandedBoundingBox \ O`. -/
theorem exists_admissibleConeFamily_expandedBoundingBox_compl {n : ℕ} {O : LowerSet (Fin n →₀ ℕ)}
    (hO_ne : (O : Set (Fin n →₀ ℕ)).Nonempty) (hO_fin : (O : Set (Fin n →₀ ℕ)).Finite) :
    ∃ (m : ℕ) (u : Fin m → (Fin n →₀ ℕ)), Function.Injective u ∧
      Set.range u = (O.expandedBoundingBox : Set (Fin n →₀ ℕ)) \ (O : Set (Fin n →₀ ℕ)) ∧
      IsAdmissibleConeFamily O ((O : Set (Fin n →₀ ℕ))ᶜ) u
        (fun j ↦ O.expandedBoundingBox.freeDirections (u j)) := by
  obtain ⟨m, u, hu_inj, hu_range, hP⟩ := O.exists_conePartition_compl_expandedBoundingBox hO_fin
  have hu_mem : ∀ j : Fin m, u j ∈ O.expandedBoundingBox := fun j ↦ by
    have h : u j ∈ Set.range u := ⟨j, rfl⟩
    rw [hu_range] at h
    exact h.1
  exact ⟨m, u, hu_inj, hu_range,
    isAdmissibleConeFamily_of_conePartition_expandedBoundingBox hO_ne hO_fin hu_mem hP⟩

end ExpandedBoxAdmissible

/-! ### 2. General Generating-Function Formula and Rationality (Theorem 22) -/

section GeneralFormula

/-- **General higher-dimensional border-index generating function**: for every nonempty finite
order ideal `O : LowerSet (Fin n →₀ ℕ)`, `indSeries O` sums
`monomial u 1 * affineSubseries (O.expandedBoundingBox.freeDirections u) (fun _ ↦ 1)
(O.borderIndex u)` over `u ∈ O.expandedBoundingBox`. -/
theorem indSeries_eq_sum_expandedBoundingBox {n : ℕ} {O : LowerSet (Fin n →₀ ℕ)}
    (hO_ne : (O : Set (Fin n →₀ ℕ)).Nonempty) (hO_fin : (O : Set (Fin n →₀ ℕ)).Finite) :
    indSeries O = ∑ u ∈ O.finite_expandedBoundingBox.toFinset,
      MvPowerSeries.monomial u 1 *
        affineSubseries (O.expandedBoundingBox.freeDirections u) (fun _ ↦ 1)
          (O.borderIndex u) := by
  obtain ⟨m, u, hu_inj, hu_range, hA, _⟩ :=
    exists_admissibleConeFamily_expandedBoundingBox_univ hO_ne hO_fin
  rw [indSeries_eq_sum_of_isAdmissibleConeFamily_univ hA]
  have himg : Finset.univ.map ⟨u, hu_inj⟩ = O.finite_expandedBoundingBox.toFinset := by
    ext α
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Set.Finite.mem_toFinset]
    change α ∈ Set.range u ↔ α ∈ (O.expandedBoundingBox : Set (Fin n →₀ ℕ))
    rw [hu_range]
  rw [← himg, Finset.sum_map]
  rfl

/-- Variant of `indSeries_eq_sum_expandedBoundingBox` summing over `O.expandedBoundingBox \ O`. -/
theorem indSeries_eq_sum_expandedBoundingBox_sdiff {n : ℕ} {O : LowerSet (Fin n →₀ ℕ)}
    (hO_ne : (O : Set (Fin n →₀ ℕ)).Nonempty) (hO_fin : (O : Set (Fin n →₀ ℕ)).Finite) :
    indSeries O =
      ∑ u ∈ (O.finite_expandedBoundingBox.sdiff (t := (O : Set (Fin n →₀ ℕ)))).toFinset,
        MvPowerSeries.monomial u 1 *
          affineSubseries (O.expandedBoundingBox.freeDirections u) (fun _ ↦ 1)
            (O.borderIndex u) := by
  obtain ⟨m, u, hu_inj, hu_range, hA⟩ :=
    exists_admissibleConeFamily_expandedBoundingBox_compl hO_ne hO_fin
  rw [indSeries_eq_sum_of_isAdmissibleConeFamily_compl hA]
  have himg : Finset.univ.map ⟨u, hu_inj⟩ =
      (O.finite_expandedBoundingBox.sdiff (t := (O : Set (Fin n →₀ ℕ)))).toFinset := by
    ext α
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Set.Finite.mem_toFinset]
    change α ∈ Set.range u ↔ _
    rw [hu_range]
  rw [← himg, Finset.sum_map]
  rfl

/-- **Polynomial numerator theorem**: for every finite `O : LowerSet (Fin n →₀ ℕ)`,
`indSeries O * ∏ i : Fin n, (1 - X i) ^ 2` is the coercion of a polynomial in
`MvPolynomial (Fin n) ℚ`. -/
theorem exists_mvPolynomial_indSeries_mul_prod_one_sub_sq {n : ℕ} {O : LowerSet (Fin n →₀ ℕ)}
    (hO_fin : (O : Set (Fin n →₀ ℕ)).Finite) :
    ∃ P : MvPolynomial (Fin n) ℚ,
      indSeries O * ∏ i : Fin n, (1 - MvPowerSeries.X i) ^ 2 =
        (P : MvPowerSeries (Fin n) ℚ) := by
  by_cases hO_ne : (O : Set (Fin n →₀ ℕ)).Nonempty
  · refine ⟨∑ u ∈ O.finite_expandedBoundingBox.toFinset, MvPolynomial.monomial u 1 *
        affineSubseriesNumeratorPoly (O.expandedBoundingBox.freeDirections u) (fun _ ↦ 1)
          (O.borderIndex u), ?_⟩
    rw [indSeries_eq_sum_expandedBoundingBox hO_ne hO_fin, Finset.sum_mul]
    simp only [monomial_mul_affineSubseries_mul_prod_one_sub_sq,
      ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
  · have hbot : O = ⊥ := by ext α; exact ⟨fun hα ↦ (hO_ne ⟨α, hα⟩).elim, False.elim⟩
    subst hbot
    exact ⟨0, by simp⟩

/-- **Rational generating-function representation**: for every finite `O : LowerSet (Fin n →₀ ℕ)`,
`indSeries O = P * ∏ i : Fin n, (1 - X i)⁻¹ ^ 2` for some `P : MvPolynomial (Fin n) ℚ`. -/
theorem indSeries_eq_mvPolynomial_mul_prod_inv_sq {n : ℕ} {O : LowerSet (Fin n →₀ ℕ)}
    (hO_fin : (O : Set (Fin n →₀ ℕ)).Finite) :
    ∃ P : MvPolynomial (Fin n) ℚ,
      indSeries O =
        (P : MvPowerSeries (Fin n) ℚ) * ∏ i : Fin n, (1 - MvPowerSeries.X i)⁻¹ ^ 2 := by
  obtain ⟨P, hP⟩ := exists_mvPolynomial_indSeries_mul_prod_one_sub_sq hO_fin
  refine ⟨P, ?_⟩
  have hcancel := congrArg (· * ∏ i : Fin n, (1 - MvPowerSeries.X i)⁻¹ ^ 2) hP
  have hinv := prod_one_sub_sq_mul_prod_inv_sq (Finset.univ : Finset (Fin n))
  rwa [mul_assoc, hinv, mul_one] at hcancel

end GeneralFormula

/-! ### 3. Closed-Border Counterexamples and Two-Dimensional Specialization (Notes 1–2) -/

section CounterexamplesAndNotes

/-- Without the `monomial u 1` shift, summing over `u ∈ ex311OrderIdeal.boundingBox.closedBorder`
has positive constant coefficient and hence differs from `indSeries ex311OrderIdeal`. -/
theorem printedUnshiftedClosedBorderSum_ne_indSeries_ex311 :
    let S_unshifted := ∑ u ∈ (finite_closedBorder_boundingBox ex311OrderIdeal).toFinset,
      affineSubseries (ex311OrderIdeal.boundingBox.closedBorder.freeDirections u) (fun _ ↦ 1)
        (ex311OrderIdeal.borderIndex u)
    0 < MvPowerSeries.constantCoeff S_unshifted ∧ S_unshifted ≠ indSeries ex311OrderIdeal := by
  intro S_unshifted
  have hconst_sub (S : Finset (Fin 2)) (b : ℚ) :
      MvPowerSeries.constantCoeff (affineSubseries S (fun _ ↦ 1) b) = b := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_affineSubseries]
    simp
  have hpos : 0 < MvPowerSeries.constantCoeff S_unshifted := by
    simp only [S_unshifted, map_sum, hconst_sub]
    refine Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _) ⟨pairExp 1 1, ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset]
      apply ex311OrderIdeal.boundingBox.le_closedBorder
      rw [SetLike.mem_coe, LowerSet.mem_boundingBox_iff_le_extremeCorner,
        extremeCorner_ex311OrderIdeal]
      simp
    · simp [borderIndex_ex311_one_one]
  refine ⟨hpos, fun heq ↦ ?_⟩
  have hc := congrArg MvPowerSeries.constantCoeff heq
  rw [constantCoeff_indSeries] at hc
  exact lt_irrefl 0 (hc ▸ hpos)

/-- Even with `monomial u 1` restored, summing over `ex311OrderIdeal.boundingBox.closedBorder`
double-counts `pairExp 3 3` with coefficient `8 ≠ 4`. -/
theorem shiftedClosedBorderSum_ne_indSeries_ex311 :
    let S_shifted := ∑ u ∈ (finite_closedBorder_boundingBox ex311OrderIdeal).toFinset,
      MvPowerSeries.monomial u 1 *
        affineSubseries (ex311OrderIdeal.boundingBox.closedBorder.freeDirections u) (fun _ ↦ 1)
          (ex311OrderIdeal.borderIndex u)
    MvPowerSeries.coeff (pairExp 3 3) S_shifted = 8 ∧
      MvPowerSeries.coeff (pairExp 3 3) (indSeries ex311OrderIdeal) = 4 ∧
      S_shifted ≠ indSeries ex311OrderIdeal := by
  intro S_shifted
  have hind33 : MvPowerSeries.coeff (pairExp 3 3) (indSeries ex311OrderIdeal) = 4 := by
    rw [coeff_indSeries, borderIndex_ex311OrderIdeal_pairExp]
    norm_num
  let C := (finite_closedBorder_boundingBox ex311OrderIdeal).toFinset
  have h32_pair : ex311OrderIdeal.extremeCorner + Finsupp.single 0 1 = pairExp 3 2 := by
    rw [extremeCorner_ex311OrderIdeal, ← pairExp_zero_right 1, pairExp_add]
  have h23_pair : ex311OrderIdeal.extremeCorner + Finsupp.single 1 1 = pairExp 2 3 := by
    rw [extremeCorner_ex311OrderIdeal, ← pairExp_zero_left 1, pairExp_add]
  obtain ⟨h32_cb, h32_free⟩ := freeDirections_closedBorder_boundingBox_eq_univ ex311OrderIdeal 0
  obtain ⟨h23_cb, h23_free⟩ := freeDirections_closedBorder_boundingBox_eq_univ ex311OrderIdeal 1
  rw [h32_pair] at h32_cb h32_free
  rw [h23_pair] at h23_cb h23_free
  have h32_C : pairExp 3 2 ∈ C := (Set.Finite.mem_toFinset _).mpr h32_cb
  have h23_erase : pairExp 2 3 ∈ C.erase (pairExp 3 2) :=
    Finset.mem_erase.mpr ⟨by simp, (Set.Finite.mem_toFinset _).mpr h23_cb⟩
  have hcoeff8 : MvPowerSeries.coeff (pairExp 3 3) S_shifted = 8 := by
    change MvPowerSeries.coeff (pairExp 3 3) (∑ u ∈ C, _) = 8
    rw [map_sum, ← Finset.add_sum_erase _ _ h32_C, ← Finset.add_sum_erase _ _ h23_erase]
    have ht {x y : ℕ} (hf : ex311OrderIdeal.boundingBox.closedBorder.freeDirections
          (pairExp x y) = Finset.univ) (hxy : (x = 3 ∧ y = 2) ∨ (x = 2 ∧ y = 3)) :
        MvPowerSeries.coeff (pairExp 3 3) (MvPowerSeries.monomial (pairExp x y) 1 *
          affineSubseries (ex311OrderIdeal.boundingBox.closedBorder.freeDirections (pairExp x y))
            (fun _ ↦ 1) (ex311OrderIdeal.borderIndex (pairExp x y))) = 4 := by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (rw [hf, coeff_monomial_mul_affineSubseries_ones, borderIndex_ex311OrderIdeal_pairExp]
         simp [pairExp_le_pairExp_iff, Finset.subset_univ]
         norm_num)
    have hrest : ∑ u ∈ (C.erase (pairExp 3 2)).erase (pairExp 2 3),
        MvPowerSeries.coeff (pairExp 3 3) (MvPowerSeries.monomial u 1 *
          affineSubseries (ex311OrderIdeal.boundingBox.closedBorder.freeDirections u)
            (fun _ ↦ 1) (ex311OrderIdeal.borderIndex u)) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      obtain ⟨hu23, hu'⟩ := Finset.mem_erase.mp hu
      obtain ⟨hu32, huC⟩ := Finset.mem_erase.mp hu'
      have hu_cb : u ∈ ex311OrderIdeal.boundingBox.closedBorder :=
        (Set.Finite.mem_toFinset _).mp huC
      have hu_exp := closedBorder_boundingBox_le_expandedBoundingBox ex311OrderIdeal hu_cb
      have hu0_le : u 0 ≤ 3 := by
        simpa [extremeCorner_ex311OrderIdeal] using
          LowerSet.mem_expandedBoundingBox_iff.mp hu_exp 0
      have hu1_le : u 1 ≤ 3 := by
        simpa [extremeCorner_ex311OrderIdeal] using
          LowerSet.mem_expandedBoundingBox_iff.mp hu_exp 1
      have hnot33 : u ≠ pairExp 3 3 := fun heq ↦ by
        apply (notMem_closedBorder_boundingBox_outerCorner_of_two_le (by decide)
          ex311OrderIdeal).2
        convert hu_cb using 1
        ext i
        rw [heq, Finsupp.equivFunOnFinite_symm_apply_apply, extremeCorner_ex311OrderIdeal]
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp
      rw [coeff_monomial_mul_affineSubseries_ones]
      refine ite_eq_right_iff.mpr fun ⟨_, hsupp⟩ ↦ ?_
      have hcases : u 0 ≤ 1 ∨ u 1 ≤ 1 ∨ (u 0 ≤ 2 ∧ u 1 ≤ 2) := by
        by_contra hnone
        push Not at hnone
        rcases (show (u 0 = 3 ∧ u 1 = 3) ∨ (u 0 = 3 ∧ u 1 = 2) ∨ (u 0 = 2 ∧ u 1 = 3) by omega)
          with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
        · exact hnot33 (by rw [eq_pairExp u, h0, h1])
        · exact hu32 (by rw [eq_pairExp u, h0, h1])
        · exact hu23 (by rw [eq_pairExp u, h0, h1])
      rcases hcases with hu0 | hu1 | hbox_coords
      · have h0s : (0 : Fin 2) ∈ (pairExp 3 3 - u).support := by
          rw [eq_pairExp u, pairExp_sub, Finsupp.mem_support_iff, pairExp_zero_apply]
          omega
        refine False.elim (LowerSet.mem_freeDirections_iff.mp (hsupp h0s)
          (ex311OrderIdeal.boundingBox.closedBorder.lower ?_ h23_cb))
        rw [eq_pairExp u, ← pairExp_zero_right 1, pairExp_add, pairExp_le_pairExp_iff]
        omega
      · have h1s : (1 : Fin 2) ∈ (pairExp 3 3 - u).support := by
          rw [eq_pairExp u, pairExp_sub, Finsupp.mem_support_iff, pairExp_one_apply]
          omega
        refine False.elim (LowerSet.mem_freeDirections_iff.mp (hsupp h1s)
          (ex311OrderIdeal.boundingBox.closedBorder.lower ?_ h32_cb))
        rw [eq_pairExp u, ← pairExp_zero_left 1, pairExp_add, pairExp_le_pairExp_iff]
        omega
      · have hbox : u ∈ ex311OrderIdeal.boundingBox := by
          rw [LowerSet.mem_boundingBox_iff_le_extremeCorner, extremeCorner_ex311OrderIdeal,
            eq_pairExp u, pairExp_le_pairExp_iff]
          exact hbox_coords
        rw [freeDirections_closedBorder_boundingBox_eq_empty_of_mem_boundingBox hbox,
          Finset.subset_empty, Finsupp.support_eq_empty] at hsupp
        have hle' := tsub_eq_zero_iff_le.mp hsupp
        rw [eq_pairExp u, pairExp_le_pairExp_iff] at hle'
        omega
    rw [ht h32_free (Or.inl ⟨rfl, rfl⟩), ht h23_free (Or.inr ⟨rfl, rfl⟩), hrest]
    norm_num
  refine ⟨hcoeff8, hind33, fun heq ↦ ?_⟩
  have hc := congrArg (MvPowerSeries.coeff (pairExp 3 3)) heq
  rw [hcoeff8, hind33] at hc
  norm_num at hc

/-- Points `u ∈ O.boundingBox` have no free directions in `O.expandedBoundingBox`, so their
summand in `indSeries_eq_sum_expandedBoundingBox` reduces to `monomial u (O.borderIndex u : ℚ)`.
-/
theorem monomial_mul_affineSubseries_expandedBoundingBox_of_mem_boundingBox {n : ℕ}
    (O : LowerSet (Fin n →₀ ℕ)) {u : Fin n →₀ ℕ} (hu : u ∈ O.boundingBox) :
    MvPowerSeries.monomial u 1 *
        affineSubseries (O.expandedBoundingBox.freeDirections u) (fun _ ↦ 1) (O.borderIndex u) =
      MvPowerSeries.monomial u (O.borderIndex u : ℚ) := by
  rw [O.freeDirections_expandedBoundingBox_eq_empty_of_mem_boundingBox hu, affineSubseries_empty,
    ← MvPowerSeries.monomial_zero_eq_C_apply, MvPowerSeries.monomial_mul_monomial, add_zero,
    one_mul]

/-- Two-dimensional specialization connecting `indSeries_eq_sum_expandedBoundingBox` with
`indSeries_orderIdealOfYoungDiagram_eq` for `μ ≠ ⊥`. -/
theorem indSeries_expandedBoundingBox_fin_two_eq {μ : YoungDiagram} (hμ : μ ≠ ⊥) :
    let O := orderIdealOfYoungDiagram μ
    ∑ u ∈ O.finite_expandedBoundingBox.toFinset,
        MvPowerSeries.monomial u 1 *
          affineSubseries (O.expandedBoundingBox.freeDirections u) (fun _ ↦ 1)
            (O.borderIndex u) =
      MvPowerSeries.monomial (pairExp (μ.colLen 0) (μ.rowLen 0)) 1 *
          affineSeries (fun _ : Fin 2 ↦ 1)
            (O.borderIndex (pairExp (μ.colLen 0) (μ.rowLen 0))) +
        (∑ j ∈ Finset.range (μ.colLen 0), MvPowerSeries.monomial (pairExp j (μ.rowLen 0)) 1 *
          affineSubseries {1} (fun _ ↦ 1) (O.borderIndex (pairExp j (μ.rowLen 0)))) +
        (∑ i ∈ Finset.range (μ.rowLen 0), MvPowerSeries.monomial (pairExp (μ.colLen 0) i) 1 *
          affineSubseries {0} (fun _ ↦ 1) (O.borderIndex (pairExp (μ.colLen 0) i))) +
        (∑ p ∈ (Finset.range (μ.colLen 0) ×ˢ Finset.range (μ.rowLen 0)).filter (· ∉ μ),
          MvPowerSeries.monomial (pairExp p.1 p.2) 1 *
            affineSubseries ∅ (fun _ ↦ 1) (O.borderIndex (pairExp p.1 p.2))) := by
  intro O
  rw [← indSeries_eq_sum_expandedBoundingBox (nonempty_orderIdealOfYoungDiagram_iff.mpr hμ)
    (finite_orderIdealOfYoungDiagram μ), indSeries_orderIdealOfYoungDiagram_eq hμ]

end CounterexamplesAndNotes

end Papers.arxiv_0710_5415
