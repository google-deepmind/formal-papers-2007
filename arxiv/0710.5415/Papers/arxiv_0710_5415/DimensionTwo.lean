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

public import Papers.arxiv_0710_5415.YoungEncoding

import Papers.arxiv_0710_5415.AffineDerivative

/-!
# Two-Dimensional Border-Index Generating Functions

This module formalizes the two-dimensional generating-function theorem of Jan Snellman,
*Generating functions for borders* (`arXiv:0710.5415`, 2025-03-02 source revision), building
on the `indSeries` definition, `YoungDiagram` encoding, and outside-box linear growth lemmas in
`Papers.arxiv_0710_5415.YoungEncoding` and the explicit low-dimensional affine series closed
forms in `Papers.arxiv_0710_5415.AffineDerivative`. All declarations are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_0710_5415.coeff_quadrant_term`,
  `Papers.arxiv_0710_5415.coeff_top_strip_sum`,
  `Papers.arxiv_0710_5415.coeff_right_strip_sum_general`,
  `Papers.arxiv_0710_5415.coeff_right_strip_sum`,
  `Papers.arxiv_0710_5415.coeff_box_compl_sum`: exact coefficient evaluations on the four
  disjoint regions relative to the minimal bounding rectangle `[0, m - 1] × [0, r_0 - 1]`.
* `Papers.arxiv_0710_5415.indSeries_orderIdealOfYoungDiagram_eq`,
  `Papers.arxiv_0710_5415.indSeries_orderIdealOfYoungDiagram_eq_rename`,
  `Papers.arxiv_0710_5415.indSeries_orderIdealOfYoungDiagram_eq_inv`,
  `Papers.arxiv_0710_5415.indSeries_eq_of_finite_fin_two`: four-region generating-function
  decompositions for `indSeries (orderIdealOfYoungDiagram μ)` (`μ ≠ ⊥`) and for arbitrary
  nonempty finite order ideals `O : LowerSet (Fin 2 →₀ ℕ)`, including the explicit rational
  expansion in terms of `(1 - X 0)⁻¹ ^ 2` and `(1 - X 1)⁻¹ ^ 2`.
* `Papers.arxiv_0710_5415.partition31YoungDiagram`,
  `Papers.arxiv_0710_5415.printedIndDim2Series`,
  `Papers.arxiv_0710_5415.printedIndDim2ThirdSum_counterexample_partition31`: counterexample on
  the partition `(3, 1)` showing that evaluating the third-sum border index at `(i, r_0 - 1)`
  with `y_2^i` disagrees with `indSeries` at `y_1^2`.
* Polynomiality and rationality (`Papers.arxiv_0710_5415`):
  `exists_mvPolynomial_indSeries_orderIdealOfYoungDiagram_mul_one_sub_sq`,
  `exists_mvPolynomial_indSeries_mul_one_sub_sq_fin_two`,
  `indSeries_eq_mvPolynomial_mul_one_sub_inv_sq_fin_two`,
  `indSeries_orderIdealOfYoungDiagram_eq_mul_inv_sq`: polynomiality after clearing
  `(1 - X 0) ^ 2 * (1 - X 1) ^ 2` and rational representation in `MvPowerSeries (Fin 2) ℚ`.

## Source correspondence

* `border.tex` (`arXiv:0710.5415`, 2025-03-02 source revision):
  * Theorem 11 (`\label{thm:IndDim2}`, lines 284–331;
    all in `Papers.arxiv_0710_5415`): `coeff_quadrant_term`, `coeff_top_strip_sum`,
    `coeff_right_strip_sum_general`, `coeff_right_strip_sum`, `coeff_box_compl_sum`,
    `indSeries_orderIdealOfYoungDiagram_eq`, `indSeries_orderIdealOfYoungDiagram_eq_rename`,
    `indSeries_orderIdealOfYoungDiagram_eq_inv`, `indSeries_eq_of_finite_fin_two`,
    `partition31YoungDiagram`, `partition31YoungDiagram_def`, `printedIndDim2Series`,
    `printedIndDim2Series_def`, `printedIndDim2ThirdSum_counterexample_partition31`,
    `exists_mvPolynomial_indSeries_orderIdealOfYoungDiagram_mul_one_sub_sq`,
    `exists_mvPolynomial_indSeries_mul_one_sub_sq_fin_two`,
    `indSeries_eq_mvPolynomial_mul_one_sub_inv_sq_fin_two`,
    `indSeries_orderIdealOfYoungDiagram_eq_mul_inv_sq`.

## Formalization Notes

* In `border.tex` (`arXiv:0710.5415`, 2025-03-02 source revision, lines 311–312), the third sum
  (over points `(m + k, i)` to the right of the
  bounding rectangle with `0 \le i \le \lambda_1 - 1`) is printed with summand
  `y_1^m y_2^j P_1(y_1; 1; \mathrm{ind}_{\mathcal{O}}(i, \lambda_1 - 1))`, using unbound exponent
  `y_2^j` for `y_2^i` and border-index argument `(i, \lambda_1 - 1)` in place of `(m, i)`
  (compare `\label{eq:IndGeneral}` specialized to `n = 2`).
  `Papers.arxiv_0710_5415.printedIndDim2ThirdSum_counterexample_partition31` shows on the
  partition `\lambda = (3, 1)` (`m = 2`, `\lambda_1 = 3`) that using
  `\mathrm{ind}_{\mathcal{O}}(i, \lambda_1 - 1)` with `y_2^i` gives coefficient `0` at `y_1^2`,
  whereas `\mathrm{Ind}_{\mathcal{O}}` has coefficient `1`, and
  `Papers.arxiv_0710_5415.indSeries_orderIdealOfYoungDiagram_eq` proves the identity with
  `\mathrm{ind}_{\mathcal{O}}(m, i)`. (For the `\label{rem:man}` grid-bound erratum, see
  `Papers.arxiv_0710_5415.YoungEncoding`; for the `\label{eq:P12}` `i_1 + i_2 b` erratum, see
  `Papers.arxiv_0710_5415.AffineDerivative`.)
-/

public section

namespace Papers.arxiv_0710_5415

/-! ### 1. Region Coefficient Lemmas -/

/-- Coefficient of the outer-quadrant term `y_1^m y_2^{r_0} P_2(y_1, y_2; 1, 1; b)` on
`Fin 2 →₀ ℕ`: equals `(orderIdealOfYoungDiagram μ).borderIndex α` when `μ.colLen 0 ≤ α 0` and
`μ.rowLen 0 ≤ α 1`, and `0` elsewhere. -/
theorem coeff_quadrant_term {μ : YoungDiagram} (hμ : μ ≠ ⊥) (α : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff α
        (MvPowerSeries.monomial (pairExp (μ.colLen 0) (μ.rowLen 0)) (1 : ℚ) *
          affineSeries (fun _ : Fin 2 ↦ 1)
            ((orderIdealOfYoungDiagram μ).borderIndex
              (pairExp (μ.colLen 0) (μ.rowLen 0)))) =
      if μ.colLen 0 ≤ α 0 ∧ μ.rowLen 0 ≤ α 1 then
        ((orderIdealOfYoungDiagram μ).borderIndex α : ℚ)
      else 0 := by
  have hle_iff :
      pairExp (μ.colLen 0) (μ.rowLen 0) ≤ α ↔ μ.colLen 0 ≤ α 0 ∧ μ.rowLen 0 ≤ α 1 := by
    conv_lhs => rw [eq_pairExp α]
    exact pairExp_le_pairExp_iff
  rw [MvPowerSeries.coeff_monomial_mul, one_mul]
  simp only [hle_iff]
  split_ifs with h
  · rcases h with ⟨h0, h1⟩
    rw [coeff_affineSeries_ones]
    have hsub : α - pairExp (μ.colLen 0) (μ.rowLen 0) =
        pairExp (α 0 - μ.colLen 0) (α 1 - μ.rowLen 0) := by
      conv_lhs => rw [eq_pairExp α]
      exact pairExp_sub _ _ _ _
    rw [hsub, degree_pairExp]
    have hgrow : (orderIdealOfYoungDiagram μ).borderIndex α =
        (orderIdealOfYoungDiagram μ).borderIndex (pairExp (μ.colLen 0) (μ.rowLen 0)) +
          (α 0 - μ.colLen 0) + (α 1 - μ.rowLen 0) := by
      conv_lhs => rw [eq_pairExp α]
      rw [show α 0 = μ.colLen 0 + (α 0 - μ.colLen 0) by omega,
        show α 1 = μ.rowLen 0 + (α 1 - μ.rowLen 0) by omega,
        borderIndex_pairExp_add_left_of_le hμ le_rfl,
        borderIndex_pairExp_add_right_of_le hμ le_rfl]
      omega
    rw [hgrow]
    push_cast
    ring
  · rfl

private lemma support_pairExp_sub_subset_singleton_one {j r₀ a₀ a₁ : ℕ} (h0 : j ≤ a₀) :
    (pairExp a₀ a₁ - pairExp j r₀).support ⊆ ({1} : Finset (Fin 2)) ↔ a₀ ≤ j := by
  rw [pairExp_sub]
  refine ⟨fun h ↦ ?_, fun h k hk ↦ ?_⟩
  · by_contra hgt
    have hmem : (0 : Fin 2) ∈ (pairExp (a₀ - j) (a₁ - r₀)).support := by
      rw [Finsupp.mem_support_iff, pairExp_zero_apply]
      omega
    exact Fin.zero_ne_one (Finset.mem_singleton.mp (h hmem))
  · rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · rw [Finsupp.mem_support_iff, pairExp_zero_apply] at hk
      omega
    · exact Finset.mem_singleton_self 1

private lemma support_pairExp_sub_subset_singleton_zero {m i a₀ a₁ : ℕ} (h1 : i ≤ a₁) :
    (pairExp a₀ a₁ - pairExp m i).support ⊆ ({0} : Finset (Fin 2)) ↔ a₁ ≤ i := by
  rw [pairExp_sub]
  refine ⟨fun h ↦ ?_, fun h k hk ↦ ?_⟩
  · by_contra hgt
    have hmem : (1 : Fin 2) ∈ (pairExp (a₀ - m) (a₁ - i)).support := by
      rw [Finsupp.mem_support_iff, pairExp_one_apply]
      omega
    exact Fin.zero_ne_one.symm (Finset.mem_singleton.mp (h hmem))
  · rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · exact Finset.mem_singleton_self 0
    · rw [Finsupp.mem_support_iff, pairExp_one_apply] at hk
      omega

/-- Coefficient of the top-strip sum (points above, but not to the right of, the bounding
rectangle): equals `(orderIdealOfYoungDiagram μ).borderIndex α` when `α 0 < μ.colLen 0` and
`μ.rowLen 0 ≤ α 1`, and `0` elsewhere. -/
theorem coeff_top_strip_sum {μ : YoungDiagram} (hμ : μ ≠ ⊥) (α : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff α
        (∑ j ∈ Finset.range (μ.colLen 0),
          MvPowerSeries.monomial (pairExp j (μ.rowLen 0)) 1 *
            affineSubseries {1} (fun _ ↦ 1)
              ((orderIdealOfYoungDiagram μ).borderIndex (pairExp j (μ.rowLen 0)))) =
      if α 0 < μ.colLen 0 ∧ μ.rowLen 0 ≤ α 1 then
        ((orderIdealOfYoungDiagram μ).borderIndex α : ℚ)
      else 0 := by
  rw [map_sum]
  have hterm : ∀ j ∈ Finset.range (μ.colLen 0),
      MvPowerSeries.coeff α
          (MvPowerSeries.monomial (pairExp j (μ.rowLen 0)) 1 *
            affineSubseries {1} (fun _ ↦ 1)
              ((orderIdealOfYoungDiagram μ).borderIndex (pairExp j (μ.rowLen 0)))) =
        if j = α 0 ∧ μ.rowLen 0 ≤ α 1 then
          ((orderIdealOfYoungDiagram μ).borderIndex α : ℚ)
        else 0 := fun j _ ↦ by
    rw [MvPowerSeries.coeff_monomial_mul, one_mul, coeff_affineSubseries]
    have hle_iff : pairExp j (μ.rowLen 0) ≤ α ↔ j ≤ α 0 ∧ μ.rowLen 0 ≤ α 1 := by
      (conv_lhs => rw [eq_pairExp α])
      exact pairExp_le_pairExp_iff
    by_cases hle : pairExp j (μ.rowLen 0) ≤ α
    · rw [ite_eq_left hle]
      obtain ⟨hj0, hr1⟩ := hle_iff.mp hle
      have hsupp :
          (α - pairExp j (μ.rowLen 0)).support ⊆ ({1} : Finset (Fin 2)) ↔ α 0 ≤ j := by
        (conv_lhs => rw [eq_pairExp α])
        exact support_pairExp_sub_subset_singleton_one hj0
      by_cases h0le : α 0 ≤ j
      · obtain rfl : j = α 0 := le_antisymm hj0 h0le
        rw [ite_eq_left (hsupp.mpr le_rfl), ite_eq_left ⟨rfl, hr1⟩, Finset.sum_singleton,
          one_mul]
        have h1val : (α - pairExp (α 0) (μ.rowLen 0)) 1 = α 1 - μ.rowLen 0 := by
          (conv_lhs => rw [eq_pairExp α])
          simp
        have hgrow : (orderIdealOfYoungDiagram μ).borderIndex α =
            (orderIdealOfYoungDiagram μ).borderIndex (pairExp (α 0) (μ.rowLen 0)) +
              (α 1 - μ.rowLen 0) := by
          conv_lhs => rw [eq_pairExp α, show α 1 = μ.rowLen 0 + (α 1 - μ.rowLen 0) by omega]
          exact borderIndex_pairExp_add_right_of_le hμ le_rfl (α 0) (α 1 - μ.rowLen 0)
        rw [h1val, hgrow]
        push_cast
        ring
      · rw [ite_eq_right (mt hsupp.mp h0le), ite_eq_right (fun ⟨heq, _⟩ ↦ h0le heq.symm.le)]
    · rw [ite_eq_right hle, ite_eq_right (fun ⟨heq, hr1⟩ ↦ hle (hle_iff.mpr ⟨heq.le, hr1⟩))]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with h
  · rw [Finset.sum_eq_single (α 0)]
    · simp [h.2]
    · intro j _ hj
      simp [hj]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr h.1)).elim
  · exact Finset.sum_eq_zero fun j hj ↦
      ite_eq_right fun ⟨heq, h1⟩ ↦ h ⟨heq ▸ Finset.mem_range.mp hj, h1⟩

/-- Coefficient evaluation for a general right-strip sum
`∑ i < r₀, monomial (pairExp m i) 1 * affineSubseries {0} (fun _ ↦ 1) (f i)`. -/
theorem coeff_right_strip_sum_general (m r₀ : ℕ) (f : ℕ → ℚ) (α : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff α
        (∑ i ∈ Finset.range r₀,
          MvPowerSeries.monomial (pairExp m i) 1 * affineSubseries {0} (fun _ ↦ 1) (f i)) =
      if m ≤ α 0 ∧ α 1 < r₀ then ((α 0 - m : ℕ) : ℚ) + f (α 1) else 0 := by
  rw [map_sum]
  have hterm : ∀ i ∈ Finset.range r₀,
      MvPowerSeries.coeff α
          (MvPowerSeries.monomial (pairExp m i) 1 * affineSubseries {0} (fun _ ↦ 1) (f i)) =
        if m ≤ α 0 ∧ i = α 1 then ((α 0 - m : ℕ) : ℚ) + f (α 1) else 0 := fun i _ ↦ by
    rw [MvPowerSeries.coeff_monomial_mul, one_mul, coeff_affineSubseries]
    have hle_iff : pairExp m i ≤ α ↔ m ≤ α 0 ∧ i ≤ α 1 := by
      (conv_lhs => rw [eq_pairExp α])
      exact pairExp_le_pairExp_iff
    by_cases hle : pairExp m i ≤ α
    · rw [ite_eq_left hle]
      obtain ⟨hm0, hi1⟩ := hle_iff.mp hle
      have hsupp : (α - pairExp m i).support ⊆ ({0} : Finset (Fin 2)) ↔ α 1 ≤ i := by
        (conv_lhs => rw [eq_pairExp α])
        exact support_pairExp_sub_subset_singleton_zero hi1
      by_cases h1le : α 1 ≤ i
      · obtain rfl : i = α 1 := le_antisymm hi1 h1le
        rw [ite_eq_left (hsupp.mpr le_rfl), ite_eq_left ⟨hm0, rfl⟩, Finset.sum_singleton,
          one_mul]
        have h0val : (α - pairExp m (α 1)) 0 = α 0 - m := by
          (conv_lhs => rw [eq_pairExp α])
          simp
        rw [h0val]
      · rw [ite_eq_right (mt hsupp.mp h1le),
          ite_eq_right (fun ⟨_, heq⟩ ↦ h1le heq.symm.le)]
    · rw [ite_eq_right hle, ite_eq_right (fun ⟨hm0, heq⟩ ↦ hle (hle_iff.mpr ⟨hm0, heq.le⟩))]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with h
  · rw [Finset.sum_eq_single (α 1)]
    · simp [h.1]
    · intro i _ hi
      simp [hi]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr h.2)).elim
  · exact Finset.sum_eq_zero fun i hi ↦
      ite_eq_right fun ⟨h0, heq⟩ ↦ h ⟨h0, heq ▸ Finset.mem_range.mp hi⟩

/-- Coefficient of the right-strip sum (points to the right of, but not above, the bounding
rectangle): equals `(orderIdealOfYoungDiagram μ).borderIndex α` when `μ.colLen 0 ≤ α 0` and
`α 1 < μ.rowLen 0`, and `0` elsewhere. -/
theorem coeff_right_strip_sum {μ : YoungDiagram} (hμ : μ ≠ ⊥) (α : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff α
        (∑ i ∈ Finset.range (μ.rowLen 0),
          MvPowerSeries.monomial (pairExp (μ.colLen 0) i) 1 *
            affineSubseries {0} (fun _ ↦ 1)
              ((orderIdealOfYoungDiagram μ).borderIndex (pairExp (μ.colLen 0) i))) =
      if μ.colLen 0 ≤ α 0 ∧ α 1 < μ.rowLen 0 then
        ((orderIdealOfYoungDiagram μ).borderIndex α : ℚ)
      else 0 := by
  rw [coeff_right_strip_sum_general]
  split_ifs with h
  · have hgrow : (orderIdealOfYoungDiagram μ).borderIndex α =
        (orderIdealOfYoungDiagram μ).borderIndex (pairExp (μ.colLen 0) (α 1)) +
          (α 0 - μ.colLen 0) := by
      conv_lhs => rw [eq_pairExp α, show α 0 = μ.colLen 0 + (α 0 - μ.colLen 0) by omega]
      exact borderIndex_pairExp_add_left_of_le hμ le_rfl (α 1) (α 0 - μ.colLen 0)
    rw [hgrow]
    push_cast
    ring
  · rfl

/-- Coefficient of the interior complement sum (points inside the bounding rectangle
`[0, μ.colLen 0 - 1] × [0, μ.rowLen 0 - 1]` and outside `μ`): equals
`(orderIdealOfYoungDiagram μ).borderIndex α` when `α 0 < μ.colLen 0` and `α 1 < μ.rowLen 0`,
and `0` elsewhere. -/
theorem coeff_box_compl_sum (μ : YoungDiagram) (α : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff α
        (∑ p ∈ (Finset.range (μ.colLen 0) ×ˢ Finset.range (μ.rowLen 0)).filter (· ∉ μ),
          MvPowerSeries.monomial (pairExp p.1 p.2) 1 *
            affineSubseries ∅ (fun _ ↦ 1)
              ((orderIdealOfYoungDiagram μ).borderIndex (pairExp p.1 p.2))) =
      if α 0 < μ.colLen 0 ∧ α 1 < μ.rowLen 0 then
        ((orderIdealOfYoungDiagram μ).borderIndex α : ℚ)
      else 0 := by
  rw [map_sum]
  have hterm :
      ∀ p ∈ (Finset.range (μ.colLen 0) ×ˢ Finset.range (μ.rowLen 0)).filter (· ∉ μ),
        MvPowerSeries.coeff α
            (MvPowerSeries.monomial (pairExp p.1 p.2) 1 *
              affineSubseries ∅ (fun _ ↦ 1)
                ((orderIdealOfYoungDiagram μ).borderIndex (pairExp p.1 p.2))) =
          if p = (α 0, α 1) then
            ((orderIdealOfYoungDiagram μ).borderIndex α : ℚ)
          else 0 := by
    intro p _
    rw [affineSubseries_empty, ← MvPowerSeries.monomial_zero_eq_C_apply,
      MvPowerSeries.monomial_mul_monomial, add_zero, one_mul, MvPowerSeries.coeff_monomial]
    have heq_iff : α = pairExp p.1 p.2 ↔ p = (α 0, α 1) := by
      (conv_lhs => rw [eq_pairExp α])
      rcases p with ⟨p1, p2⟩
      simp [pairExp_inj, eq_comm]
    by_cases hp : p = (α 0, α 1)
    · rw [ite_eq_left (heq_iff.mpr hp), ite_eq_left hp]
      rcases hp with ⟨⟩
      rw [← eq_pairExp α]
    · rw [ite_eq_right (mt heq_iff.mp hp), ite_eq_right hp]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with h
  · by_cases hmem : (α 0, α 1) ∈ μ
    · rw [(orderIdealOfYoungDiagram μ).borderIndex_of_mem (mem_orderIdealOfYoungDiagram_iff.mpr
        hmem), Nat.cast_zero]
      exact Finset.sum_eq_zero fun p hp ↦
        ite_eq_right fun (heq : p = (α 0, α 1)) ↦ (Finset.mem_filter.mp hp).2 (heq.symm ▸ hmem)
    · rw [Finset.sum_eq_single (α 0, α 1)]
      · simp
      · intro p _ hp
        exact ite_eq_right hp
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨⟨h.1, h.2⟩, hmem⟩
  · refine Finset.sum_eq_zero fun p hp ↦ ite_eq_right ?_
    rintro rfl
    have hp' := (Finset.mem_filter.mp hp).1
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp'
    exact h hp'

/-! ### 2. Four-Region Decomposition of `indSeries` in Dimension Two -/

/-- **Two-dimensional border-index generating function**: for every nonempty `YoungDiagram`
`μ ≠ ⊥`, `indSeries (orderIdealOfYoungDiagram μ)` decomposes across the four regions relative to
the bounding rectangle `[0, μ.colLen 0 - 1] × [0, μ.rowLen 0 - 1]`, with the third sum evaluated
at `(orderIdealOfYoungDiagram μ).borderIndex (pairExp (μ.colLen 0) i)`. -/
theorem indSeries_orderIdealOfYoungDiagram_eq {μ : YoungDiagram} (hμ : μ ≠ ⊥) :
    indSeries (orderIdealOfYoungDiagram μ) =
      MvPowerSeries.monomial (pairExp (μ.colLen 0) (μ.rowLen 0)) 1 *
          affineSeries (fun _ : Fin 2 ↦ 1)
            ((orderIdealOfYoungDiagram μ).borderIndex
              (pairExp (μ.colLen 0) (μ.rowLen 0))) +
        (∑ j ∈ Finset.range (μ.colLen 0),
          MvPowerSeries.monomial (pairExp j (μ.rowLen 0)) 1 *
            affineSubseries {1} (fun _ ↦ 1)
              ((orderIdealOfYoungDiagram μ).borderIndex (pairExp j (μ.rowLen 0)))) +
        (∑ i ∈ Finset.range (μ.rowLen 0),
          MvPowerSeries.monomial (pairExp (μ.colLen 0) i) 1 *
            affineSubseries {0} (fun _ ↦ 1)
              ((orderIdealOfYoungDiagram μ).borderIndex (pairExp (μ.colLen 0) i))) +
        (∑ p ∈ (Finset.range (μ.colLen 0) ×ˢ Finset.range (μ.rowLen 0)).filter (· ∉ μ),
          MvPowerSeries.monomial (pairExp p.1 p.2) 1 *
            affineSubseries ∅ (fun _ ↦ 1)
              ((orderIdealOfYoungDiagram μ).borderIndex (pairExp p.1 p.2))) := by
  ext α
  simp only [map_add, coeff_indSeries, coeff_quadrant_term hμ, coeff_top_strip_sum hμ,
    coeff_right_strip_sum hμ, coeff_box_compl_sum]
  by_cases h0 : μ.colLen 0 ≤ α 0 <;> by_cases h1 : μ.rowLen 0 ≤ α 1
  · simp [h0, h1, not_lt.mpr h0, not_lt.mpr h1]
  · simp [h0, h1, not_lt.mpr h0, lt_of_not_ge h1]
  · simp [h0, h1, lt_of_not_ge h0, not_lt.mpr h1]
  · simp [h0, h1, lt_of_not_ge h0, lt_of_not_ge h1]

/-- Equivalent formulation of `indSeries_orderIdealOfYoungDiagram_eq` written explicitly with
`P_2`, renamed `P_1` along variables `1` and `0`, and `P_0 = affineSeries Fin.elim0`. -/
theorem indSeries_orderIdealOfYoungDiagram_eq_rename {μ : YoungDiagram} (hμ : μ ≠ ⊥) :
    indSeries (orderIdealOfYoungDiagram μ) =
      MvPowerSeries.monomial (pairExp (μ.colLen 0) (μ.rowLen 0)) 1 *
          affineSeries (fun _ : Fin 2 ↦ 1)
            ((orderIdealOfYoungDiagram μ).borderIndex
              (pairExp (μ.colLen 0) (μ.rowLen 0))) +
        (∑ j ∈ Finset.range (μ.colLen 0),
          MvPowerSeries.monomial (pairExp j (μ.rowLen 0)) 1 *
            MvPowerSeries.rename (fun _ : Fin 1 ↦ (1 : Fin 2))
              (affineSeries (fun _ : Fin 1 ↦ 1)
                ((orderIdealOfYoungDiagram μ).borderIndex (pairExp j (μ.rowLen 0))))) +
        (∑ i ∈ Finset.range (μ.rowLen 0),
          MvPowerSeries.monomial (pairExp (μ.colLen 0) i) 1 *
            MvPowerSeries.rename (fun _ : Fin 1 ↦ (0 : Fin 2))
              (affineSeries (fun _ : Fin 1 ↦ 1)
                ((orderIdealOfYoungDiagram μ).borderIndex (pairExp (μ.colLen 0) i)))) +
        (∑ p ∈ (Finset.range (μ.colLen 0) ×ˢ Finset.range (μ.rowLen 0)).filter (· ∉ μ),
          MvPowerSeries.monomial (pairExp p.1 p.2) 1 *
            MvPowerSeries.rename Fin.elim0
              (affineSeries Fin.elim0
                ((orderIdealOfYoungDiagram μ).borderIndex (pairExp p.1 p.2)))) := by
  rw [indSeries_orderIdealOfYoungDiagram_eq hμ]
  simp_rw [affineSubseries_singleton, affineSubseries_empty, affineSeries_zero,
    MvPowerSeries.rename_C]

/-- Rational closed-form expansion of `indSeries (orderIdealOfYoungDiagram μ)` for `μ ≠ ⊥`,
substituting the explicit `P_2`, `P_1`, and `P_0` rational formulas in terms of `(1 - X 0)⁻¹ ^ 2`
and `(1 - X 1)⁻¹ ^ 2`. -/
theorem indSeries_orderIdealOfYoungDiagram_eq_inv {μ : YoungDiagram} (hμ : μ ≠ ⊥) :
    let O := orderIdealOfYoungDiagram μ
    let m := μ.colLen 0
    let r₀ := μ.rowLen 0
    let b₀ := (O.borderIndex (pairExp m r₀) : ℚ)
    indSeries O =
      MvPowerSeries.monomial (pairExp m r₀) 1 *
          ((MvPowerSeries.C b₀ -
              MvPowerSeries.C (b₀ - 1) * (MvPowerSeries.X 0 + MvPowerSeries.X 1) +
              MvPowerSeries.C (b₀ - 2) * (MvPowerSeries.X 0 * MvPowerSeries.X 1)) *
            ((1 - MvPowerSeries.X 0)⁻¹ ^ 2 * (1 - MvPowerSeries.X 1)⁻¹ ^ 2)) +
        (∑ j ∈ Finset.range m,
          let bj := (O.borderIndex (pairExp j r₀) : ℚ)
          MvPowerSeries.monomial (pairExp j r₀) 1 *
            ((MvPowerSeries.C bj - MvPowerSeries.C (bj - 1) * MvPowerSeries.X 1) *
              (1 - MvPowerSeries.X 1)⁻¹ ^ 2)) +
        (∑ i ∈ Finset.range r₀,
          let bi := (O.borderIndex (pairExp m i) : ℚ)
          MvPowerSeries.monomial (pairExp m i) 1 *
            ((MvPowerSeries.C bi - MvPowerSeries.C (bi - 1) * MvPowerSeries.X 0) *
              (1 - MvPowerSeries.X 0)⁻¹ ^ 2)) +
        (∑ p ∈ (Finset.range m ×ˢ Finset.range r₀).filter (· ∉ μ),
          MvPowerSeries.monomial (pairExp p.1 p.2) 1 *
            MvPowerSeries.C (O.borderIndex (pairExp p.1 p.2) : ℚ)) := by
  intro O m r₀ b₀
  rw [indSeries_orderIdealOfYoungDiagram_eq hμ]
  simp only [affineSeries_fin_two, affineSubseries_singleton_eq_inv, affineSubseries_empty,
    O, m, r₀, b₀]

/-- Four-region generating-function identity stated directly for an arbitrary nonempty finite
order ideal `O : LowerSet (Fin 2 →₀ ℕ)` via its canonical `YoungDiagram` encoding
`μ := youngDiagramOfFiniteOrderIdeal O hO_fin`. -/
theorem indSeries_eq_of_finite_fin_two {O : LowerSet (Fin 2 →₀ ℕ)}
    (hO_ne : (O : Set (Fin 2 →₀ ℕ)).Nonempty) (hO_fin : (O : Set (Fin 2 →₀ ℕ)).Finite) :
    let μ := youngDiagramOfFiniteOrderIdeal O hO_fin
    indSeries O =
      MvPowerSeries.monomial (pairExp (μ.colLen 0) (μ.rowLen 0)) 1 *
          affineSeries (fun _ : Fin 2 ↦ 1) (O.borderIndex (pairExp (μ.colLen 0) (μ.rowLen 0))) +
        (∑ j ∈ Finset.range (μ.colLen 0),
          MvPowerSeries.monomial (pairExp j (μ.rowLen 0)) 1 *
            affineSubseries {1} (fun _ ↦ 1) (O.borderIndex (pairExp j (μ.rowLen 0)))) +
        (∑ i ∈ Finset.range (μ.rowLen 0),
          MvPowerSeries.monomial (pairExp (μ.colLen 0) i) 1 *
            affineSubseries {0} (fun _ ↦ 1) (O.borderIndex (pairExp (μ.colLen 0) i))) +
        (∑ p ∈ (Finset.range (μ.colLen 0) ×ˢ Finset.range (μ.rowLen 0)).filter (· ∉ μ),
          MvPowerSeries.monomial (pairExp p.1 p.2) 1 *
            affineSubseries ∅ (fun _ ↦ 1) (O.borderIndex (pairExp p.1 p.2))) := by
  intro μ
  have hO_eq : orderIdealOfYoungDiagram μ = O :=
    orderIdealOfYoungDiagram_youngDiagramOfFiniteOrderIdeal O hO_fin
  have hμ : μ ≠ ⊥ := nonempty_orderIdealOfYoungDiagram_iff.mp (hO_eq.symm ▸ hO_ne)
  simpa only [hO_eq] using indSeries_orderIdealOfYoungDiagram_eq hμ

/-! ### 3. Counterexample for the Printed Third Sum on `(3, 1)` -/

/-- The `YoungDiagram` with row lengths `[3, 1]` (`m = 2`, `r_0 = 3`), encoding the four-element
order ideal `O = {1, x_2, x_2^2, x_1}` in `Fin 2 →₀ ℕ`. -/
def partition31YoungDiagram : YoungDiagram := YoungDiagram.ofRowLens [3, 1] (by decide)

/-- Explicit definition of `partition31YoungDiagram`. -/
theorem partition31YoungDiagram_def :
    partition31YoungDiagram = YoungDiagram.ofRowLens [3, 1] (by decide) := (rfl)

/-- The four-part series obtained when the third sum uses
`(orderIdealOfYoungDiagram μ).borderIndex (pairExp i (μ.rowLen 0 - 1))` (with `y_2^i`) instead
of `(orderIdealOfYoungDiagram μ).borderIndex (pairExp (μ.colLen 0) i)`. -/
noncomputable def printedIndDim2Series (μ : YoungDiagram) : MvPowerSeries (Fin 2) ℚ :=
  MvPowerSeries.monomial (pairExp (μ.colLen 0) (μ.rowLen 0)) 1 *
      affineSeries (fun _ : Fin 2 ↦ 1)
        ((orderIdealOfYoungDiagram μ).borderIndex (pairExp (μ.colLen 0) (μ.rowLen 0))) +
    (∑ j ∈ Finset.range (μ.colLen 0),
      MvPowerSeries.monomial (pairExp j (μ.rowLen 0)) 1 *
        affineSubseries {1} (fun _ ↦ 1)
          ((orderIdealOfYoungDiagram μ).borderIndex (pairExp j (μ.rowLen 0)))) +
    (∑ i ∈ Finset.range (μ.rowLen 0),
      MvPowerSeries.monomial (pairExp (μ.colLen 0) i) 1 *
        affineSubseries {0} (fun _ ↦ 1)
          ((orderIdealOfYoungDiagram μ).borderIndex (pairExp i (μ.rowLen 0 - 1)))) +
    (∑ p ∈ (Finset.range (μ.colLen 0) ×ˢ Finset.range (μ.rowLen 0)).filter (· ∉ μ),
      MvPowerSeries.monomial (pairExp p.1 p.2) 1 *
        affineSubseries ∅ (fun _ ↦ 1)
          ((orderIdealOfYoungDiagram μ).borderIndex (pairExp p.1 p.2)))

/-- Explicit definition of `printedIndDim2Series`. -/
theorem printedIndDim2Series_def (μ : YoungDiagram) :
    printedIndDim2Series μ =
      MvPowerSeries.monomial (pairExp (μ.colLen 0) (μ.rowLen 0)) 1 *
          affineSeries (fun _ : Fin 2 ↦ 1)
            ((orderIdealOfYoungDiagram μ).borderIndex
              (pairExp (μ.colLen 0) (μ.rowLen 0))) +
        (∑ j ∈ Finset.range (μ.colLen 0),
          MvPowerSeries.monomial (pairExp j (μ.rowLen 0)) 1 *
            affineSubseries {1} (fun _ ↦ 1)
              ((orderIdealOfYoungDiagram μ).borderIndex (pairExp j (μ.rowLen 0)))) +
        (∑ i ∈ Finset.range (μ.rowLen 0),
          MvPowerSeries.monomial (pairExp (μ.colLen 0) i) 1 *
            affineSubseries {0} (fun _ ↦ 1)
              ((orderIdealOfYoungDiagram μ).borderIndex (pairExp i (μ.rowLen 0 - 1)))) +
        (∑ p ∈ (Finset.range (μ.colLen 0) ×ˢ Finset.range (μ.rowLen 0)).filter (· ∉ μ),
          MvPowerSeries.monomial (pairExp p.1 p.2) 1 *
            affineSubseries ∅ (fun _ ↦ 1)
              ((orderIdealOfYoungDiagram μ).borderIndex (pairExp p.1 p.2))) := (rfl)

/-- On `partition31YoungDiagram` (`m = 2`, `r_0 = 3`), the encoded order ideal is nonempty and
finite, `indSeries` has coefficient `1` at `pairExp 2 0` (`y_1^2`), whereas
`printedIndDim2Series` has coefficient `0` at `pairExp 2 0` (since `(0, 2)` belongs to the
diagram and has border index `0`), so the two formal power series are unequal. -/
theorem printedIndDim2ThirdSum_counterexample_partition31 :
    (orderIdealOfYoungDiagram partition31YoungDiagram : Set (Fin 2 →₀ ℕ)).Nonempty ∧
      (orderIdealOfYoungDiagram partition31YoungDiagram : Set (Fin 2 →₀ ℕ)).Finite ∧
      partition31YoungDiagram.colLen 0 = 2 ∧
      partition31YoungDiagram.rowLen 0 = 3 ∧
      MvPowerSeries.coeff (pairExp 2 0)
        (indSeries (orderIdealOfYoungDiagram partition31YoungDiagram)) = 1 ∧
      MvPowerSeries.coeff (pairExp 2 0) (printedIndDim2Series partition31YoungDiagram) = 0 ∧
      printedIndDim2Series partition31YoungDiagram ≠
        indSeries (orderIdealOfYoungDiagram partition31YoungDiagram) := by
  have hm : partition31YoungDiagram.colLen 0 = 2 := by
    rw [← YoungDiagram.length_rowLens, partition31YoungDiagram_def,
      YoungDiagram.rowLens_length_ofRowLens (by decide)]
    rfl
  have hr : partition31YoungDiagram.rowLen 0 = 3 := by
    rw [partition31YoungDiagram_def]
    exact YoungDiagram.rowLen_ofRowLens ⟨0, by decide⟩
  have h10_mem : pairExp 1 0 ∈ orderIdealOfYoungDiagram partition31YoungDiagram := by
    rw [pairExp_mem_orderIdealOfYoungDiagram_iff, partition31YoungDiagram_def,
      YoungDiagram.mem_ofRowLens]
    exact ⟨by decide, by decide⟩
  have h02_mem : pairExp 0 2 ∈ orderIdealOfYoungDiagram partition31YoungDiagram := by
    rw [pairExp_mem_orderIdealOfYoungDiagram_iff, partition31YoungDiagram_def,
      YoungDiagram.mem_ofRowLens]
    exact ⟨by decide, by decide⟩
  have h20_notMem : pairExp 2 0 ∉ orderIdealOfYoungDiagram partition31YoungDiagram := by
    rw [pairExp_mem_orderIdealOfYoungDiagram_iff, partition31YoungDiagram_def,
      YoungDiagram.mem_ofRowLens]
    rintro ⟨h, _⟩
    exact absurd h (by decide)
  have hne : (orderIdealOfYoungDiagram partition31YoungDiagram : Set (Fin 2 →₀ ℕ)).Nonempty :=
    ⟨pairExp 1 0, h10_mem⟩
  have hμ : partition31YoungDiagram ≠ ⊥ := nonempty_orderIdealOfYoungDiagram_iff.mp hne
  have h20_border : pairExp 2 0 ∈ (orderIdealOfYoungDiagram partition31YoungDiagram).border := by
    rw [LowerSet.mem_border_iff]
    exact ⟨⟨0, pairExp 1 0, h10_mem, by rw [← pairExp_zero_right 1, pairExp_add]⟩, h20_notMem⟩
  have hind20 : MvPowerSeries.coeff (pairExp 2 0)
      (indSeries (orderIdealOfYoungDiagram partition31YoungDiagram)) = 1 := by
    rw [coeff_indSeries,
      (orderIdealOfYoungDiagram partition31YoungDiagram).borderIndex_eq_one_iff.mpr h20_border,
      Nat.cast_one]
  have hprint20 :
      MvPowerSeries.coeff (pairExp 2 0) (printedIndDim2Series partition31YoungDiagram) = 0 := by
    rw [printedIndDim2Series_def]
    simp only [map_add, coeff_quadrant_term hμ, coeff_top_strip_sum hμ,
      coeff_right_strip_sum_general, coeff_box_compl_sum]
    have h02_idx :
        (orderIdealOfYoungDiagram partition31YoungDiagram).borderIndex (pairExp 0 2) = 0 :=
      (orderIdealOfYoungDiagram partition31YoungDiagram).borderIndex_of_mem h02_mem
    simp [hm, hr, h02_idx]
  refine ⟨hne, finite_orderIdealOfYoungDiagram partition31YoungDiagram, hm, hr, hind20, hprint20,
    fun heq ↦ ?_⟩
  have hcoeff := congrArg (MvPowerSeries.coeff (pairExp 2 0)) heq
  rw [hprint20, hind20] at hcoeff
  exact zero_ne_one hcoeff

/-! ### 4. Polynomiality and Rationality over `(1 - y_1)^2 (1 - y_2)^2` -/

/-- For every `YoungDiagram` `μ` (including `⊥`), multiplying
`indSeries (orderIdealOfYoungDiagram μ)` by `(1 - X 0) ^ 2 * (1 - X 1) ^ 2` yields a polynomial
in `MvPolynomial (Fin 2) ℚ`. -/
theorem exists_mvPolynomial_indSeries_orderIdealOfYoungDiagram_mul_one_sub_sq
    (μ : YoungDiagram) :
    ∃ P : MvPolynomial (Fin 2) ℚ,
      indSeries (orderIdealOfYoungDiagram μ) *
          ((1 - MvPowerSeries.X 0) ^ 2 * (1 - MvPowerSeries.X 1) ^ 2) =
        (P : MvPowerSeries (Fin 2) ℚ) := by
  by_cases hμ : μ = ⊥
  · subst hμ
    exact ⟨0, by simp⟩
  · let O := orderIdealOfYoungDiagram μ
    let m := μ.colLen 0
    let r₀ := μ.rowLen 0
    let Q1 : MvPolynomial (Fin 2) ℚ := MvPolynomial.monomial (pairExp m r₀) 1 *
      affineSubseriesNumeratorPoly Finset.univ (fun _ ↦ 1) (O.borderIndex (pairExp m r₀))
    let Q2 : MvPolynomial (Fin 2) ℚ := ∑ j ∈ Finset.range m,
      MvPolynomial.monomial (pairExp j r₀) 1 *
        affineSubseriesNumeratorPoly {1} (fun _ ↦ 1) (O.borderIndex (pairExp j r₀))
    let Q3 : MvPolynomial (Fin 2) ℚ := ∑ i ∈ Finset.range r₀,
      MvPolynomial.monomial (pairExp m i) 1 *
        affineSubseriesNumeratorPoly {0} (fun _ ↦ 1) (O.borderIndex (pairExp m i))
    let Q4 : MvPolynomial (Fin 2) ℚ :=
      ∑ p ∈ (Finset.range m ×ˢ Finset.range r₀).filter (· ∉ μ),
        MvPolynomial.monomial (pairExp p.1 p.2) 1 *
          affineSubseriesNumeratorPoly ∅ (fun _ ↦ 1) (O.borderIndex (pairExp p.1 p.2))
    refine ⟨Q1 + Q2 + Q3 + Q4, ?_⟩
    have hprod := (Fin.prod_univ_two
      (fun i : Fin 2 ↦ (1 - MvPowerSeries.X i : MvPowerSeries (Fin 2) ℚ) ^ 2)).symm
    rw [hprod, indSeries_orderIdealOfYoungDiagram_eq hμ, ← affineSubseries_univ]
    simp only [add_mul, Finset.sum_mul, monomial_mul_affineSubseries_mul_prod_one_sub_sq,
      MvPolynomial.coe_add, Q1, Q2, Q3, Q4, O, m, r₀]
    simp only [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]

/-- For every finite two-variable order ideal `O : LowerSet (Fin 2 →₀ ℕ)`, clearing
`(1 - X 0) ^ 2 * (1 - X 1) ^ 2` on `indSeries O` yields a polynomial `P : MvPolynomial (Fin 2) ℚ`,
and consequently `indSeries O = P * ((1 - X 0)⁻¹ ^ 2 * (1 - X 1)⁻¹ ^ 2)`. -/
theorem exists_mvPolynomial_indSeries_mul_one_sub_sq_fin_two
    {O : LowerSet (Fin 2 →₀ ℕ)} (hO : (O : Set (Fin 2 →₀ ℕ)).Finite) :
    ∃ P : MvPolynomial (Fin 2) ℚ,
      indSeries O * ((1 - MvPowerSeries.X 0) ^ 2 * (1 - MvPowerSeries.X 1) ^ 2) =
        (P : MvPowerSeries (Fin 2) ℚ) ∧
      indSeries O =
        (P : MvPowerSeries (Fin 2) ℚ) *
          ((1 - MvPowerSeries.X 0)⁻¹ ^ 2 * (1 - MvPowerSeries.X 1)⁻¹ ^ 2) := by
  let μ := youngDiagramOfFiniteOrderIdeal O hO
  obtain ⟨P, hP⟩ := exists_mvPolynomial_indSeries_orderIdealOfYoungDiagram_mul_one_sub_sq μ
  rw [orderIdealOfYoungDiagram_youngDiagramOfFiniteOrderIdeal O hO] at hP
  refine ⟨P, hP, ?_⟩
  have hcancel := congrArg
    (· * ((1 - MvPowerSeries.X (0 : Fin 2))⁻¹ ^ 2 * (1 - MvPowerSeries.X 1)⁻¹ ^ 2)) hP
  have hinv := prod_one_sub_sq_mul_prod_inv_sq (Finset.univ : Finset (Fin 2))
  rw [Fin.prod_univ_two, Fin.prod_univ_two] at hinv
  rwa [mul_assoc, hinv, mul_one] at hcancel

/-- Rational power-series representation of `indSeries O` for every finite two-variable order
ideal `O : LowerSet (Fin 2 →₀ ℕ)`: `indSeries O = P * ((1 - X 0)⁻¹ ^ 2 * (1 - X 1)⁻¹ ^ 2)` for
some polynomial `P : MvPolynomial (Fin 2) ℚ`. -/
theorem indSeries_eq_mvPolynomial_mul_one_sub_inv_sq_fin_two
    {O : LowerSet (Fin 2 →₀ ℕ)} (hO : (O : Set (Fin 2 →₀ ℕ)).Finite) :
    ∃ P : MvPolynomial (Fin 2) ℚ,
      indSeries O =
        (P : MvPowerSeries (Fin 2) ℚ) *
          ((1 - MvPowerSeries.X 0)⁻¹ ^ 2 * (1 - MvPowerSeries.X 1)⁻¹ ^ 2) :=
  let ⟨P, _, hrat⟩ := exists_mvPolynomial_indSeries_mul_one_sub_sq_fin_two hO
  ⟨P, hrat⟩

/-- Rational power-series representation of `indSeries (orderIdealOfYoungDiagram μ)` for every
`YoungDiagram` `μ` (including `⊥`). -/
theorem indSeries_orderIdealOfYoungDiagram_eq_mul_inv_sq
    (μ : YoungDiagram) :
    ∃ P : MvPolynomial (Fin 2) ℚ,
      indSeries (orderIdealOfYoungDiagram μ) =
        (P : MvPowerSeries (Fin 2) ℚ) *
          ((1 - MvPowerSeries.X 0)⁻¹ ^ 2 * (1 - MvPowerSeries.X 1)⁻¹ ^ 2) :=
  indSeries_eq_mvPolynomial_mul_one_sub_inv_sq_fin_two (finite_orderIdealOfYoungDiagram μ)

end Papers.arxiv_0710_5415
