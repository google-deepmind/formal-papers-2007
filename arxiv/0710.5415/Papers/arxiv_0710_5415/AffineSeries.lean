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

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Rename

import TauCeti.RingTheory.MvPowerSeries.Rename

/-!
# Affine Weight Formal Power Series

This module develops the multivariate formal power series
$$P_n(x_1, \dots, x_n; a_1, \dots, a_n; b) =
  \sum_{\alpha \in \mathbb{N}^n} \left(\sum_{i=1}^n a_i \alpha_i + b\right) x^\alpha$$
in `MvPowerSeries (Fin n) ℚ`, its coordinate-subset restrictions `affineSubseries`, its
cleared-denominator polynomial identities, and its rational closed form over `(1 - x_i)^2`.

## Main declarations

* `Papers.arxiv_0710_5415.affineSeries`: the affine-weight multivariate formal power series
  `P_n(x_1, …, x_n; a_1, …, a_n; b)` in `MvPowerSeries (Fin n) ℚ`, together with
  `Papers.arxiv_0710_5415.affineSeries_zero` for `P_0(;;b) = b`.
* `Papers.arxiv_0710_5415.affineSubseries`: the subset-restricted series
  `P_{|S|}({y_ℓ : ℓ ∈ S}; (a_ℓ)_{ℓ ∈ S}; b)` embedded into `MvPowerSeries (Fin n) ℚ` via
  `Finset.orderEmbOfFin`, with coefficient characterizations
  `Papers.arxiv_0710_5415.coeff_affineSubseries` and
  `Papers.arxiv_0710_5415.coeff_affineSubseries_coe` and boundary specializations
  `Papers.arxiv_0710_5415.affineSubseries_empty`,
  `Papers.arxiv_0710_5415.affineSubseries_singleton`, and
  `Papers.arxiv_0710_5415.affineSubseries_univ`.
* `Papers.arxiv_0710_5415.affineNumeratorPoly`,
  `Papers.arxiv_0710_5415.affineSeries_mul_prod_one_sub_sq_eq_linear`,
  `Papers.arxiv_0710_5415.affineSeries_mul_prod_one_sub_sq`,
  `Papers.arxiv_0710_5415.prod_one_sub_sq_mul_prod_inv_sq`,
  `Papers.arxiv_0710_5415.affineSeries_eq_prod_inv_sq_mul`,
  `Papers.arxiv_0710_5415.affineSeries_eq_prod_inv_sq_mul_of_pos`,
  `Papers.arxiv_0710_5415.coeff_affineSeries_ones`,
  `Papers.arxiv_0710_5415.affineSeries_ones_eq`: cleared-denominator polynomial identity and
  rational power-series closed form for general rational weights and unit weights.
* `Papers.arxiv_0710_5415.affineSubseriesNumeratorPoly`,
  `Papers.arxiv_0710_5415.affineSubseries_mul_prod_one_sub_sq`,
  `Papers.arxiv_0710_5415.monomial_mul_affineSubseries_mul_prod_one_sub_sq`,
  `Papers.arxiv_0710_5415.exists_mvPolynomial_affineSubseries_mul_prod_one_sub_sq`,
  `Papers.arxiv_0710_5415.exists_mvPolynomial_monomial_mul_affineSubseries_mul_prod_one_sub_sq`:
  explicit polynomial numerators after clearing `∏ i, (1 - X i) ^ 2` on subset-restricted
  series and their monomial shifts.

## Source correspondence

* `border.tex` (arXiv:0710.5415, 2025-03-02 source revision):
  * `\label{def:P}` (lines 337–346): `Papers.arxiv_0710_5415.affineSeries`,
    `Papers.arxiv_0710_5415.affineSeries_def`,
    `Papers.arxiv_0710_5415.coeff_affineSeries`,
    `Papers.arxiv_0710_5415.constantCoeff_affineSeries`,
    `Papers.arxiv_0710_5415.affineSeries_zero`,
    `Papers.arxiv_0710_5415.affineSubseries`,
    `Papers.arxiv_0710_5415.affineSubseries_def`,
    `Papers.arxiv_0710_5415.coeff_affineSubseries`,
    `Papers.arxiv_0710_5415.coeff_affineSubseries_coe`,
    `Papers.arxiv_0710_5415.affineSubseries_empty`,
    `Papers.arxiv_0710_5415.affineSubseries_singleton`,
    `Papers.arxiv_0710_5415.affineSubseries_univ`
  * `\label{thm:Pn}`, `\label{eq:1}` (lines 349–371):
    `Papers.arxiv_0710_5415.affineNumeratorPoly`,
    `Papers.arxiv_0710_5415.affineNumeratorPoly_def`,
    `Papers.arxiv_0710_5415.affineSeries_mul_prod_one_sub_sq_eq_linear`,
    `Papers.arxiv_0710_5415.affineSeries_mul_prod_one_sub_sq`,
    `Papers.arxiv_0710_5415.prod_one_sub_sq_mul_prod_inv_sq`,
    `Papers.arxiv_0710_5415.affineSeries_succ_eq_prod_inv_sq_mul`,
    `Papers.arxiv_0710_5415.affineSeries_eq_prod_inv_sq_mul_of_pos`,
    `Papers.arxiv_0710_5415.affineSeries_eq_prod_inv_sq_mul`,
    `Papers.arxiv_0710_5415.coeff_affineSeries_ones`,
    `Papers.arxiv_0710_5415.affineSeries_ones_eq`,
    `Papers.arxiv_0710_5415.affineSeries_ones_eq_of_pos`,
    `Papers.arxiv_0710_5415.affineSubseriesNumeratorPoly`,
    `Papers.arxiv_0710_5415.affineSubseriesNumeratorPoly_def`,
    `Papers.arxiv_0710_5415.affineSubseries_mul_prod_mem_one_sub_sq`,
    `Papers.arxiv_0710_5415.affineSubseries_mul_prod_one_sub_sq`,
    `Papers.arxiv_0710_5415.monomial_mul_affineSubseries_mul_prod_one_sub_sq`,
    `Papers.arxiv_0710_5415.exists_mvPolynomial_affineSubseries_mul_prod_one_sub_sq`,
  `Papers.arxiv_0710_5415.exists_mvPolynomial_monomial_mul_affineSubseries_mul_prod_one_sub_sq`
-/

public section

namespace Papers.arxiv_0710_5415

/-! ### 1. Affine-Weight Formal Power Series and Coordinate-Subset Restrictions -/

/-- The multivariate formal power series
`P_n(x_1, …, x_n; a_1, …, a_n; b) = ∑_{α ∈ ℕ^n} (∑_{i=1}^n a_i α_i + b) x^α`
in `MvPowerSeries (Fin n) ℚ` with rational linear weights `a` and constant offset `b`. -/
def affineSeries {n : ℕ} (a : Fin n → ℚ) (b : ℚ) : MvPowerSeries (Fin n) ℚ :=
  fun α ↦ ∑ i : Fin n, a i * (α i : ℚ) + b

/-- Explicit function-level formula for `affineSeries`. -/
theorem affineSeries_def {n : ℕ} (a : Fin n → ℚ) (b : ℚ) :
    affineSeries a b = fun α ↦ ∑ i : Fin n, a i * (α i : ℚ) + b := (rfl)

/-- The `α`-th coefficient of `affineSeries a b` is `∑ i, a i * α i + b`. -/
@[simp, grind =]
theorem coeff_affineSeries {n : ℕ} (a : Fin n → ℚ) (b : ℚ) (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α (affineSeries a b) = ∑ i : Fin n, a i * (α i : ℚ) + b := (rfl)

/-- The constant coefficient of `affineSeries a b` is `b`. -/
@[simp]
theorem constantCoeff_affineSeries {n : ℕ} (a : Fin n → ℚ) (b : ℚ) :
    MvPowerSeries.constantCoeff (affineSeries a b) = b := by
  simp [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- In zero variables (`n = 0`), `affineSeries a b` is the scalar series `C b`. -/
@[simp]
theorem affineSeries_zero {a : Fin 0 → ℚ} (b : ℚ) :
    affineSeries a b = MvPowerSeries.C b := by
  ext α
  rw [coeff_affineSeries, MvPowerSeries.coeff_C, Subsingleton.elim α 0, ite_eq_left rfl,
    Finset.univ_eq_empty, Finset.sum_empty, zero_add]

/-- The subset-restricted affine-weight formal power series
`P_{|S|}({y_ℓ : ℓ ∈ S}; (a_ℓ)_{ℓ ∈ S}; b)` embedded into `MvPowerSeries (Fin n) ℚ` along the
order-preserving bijection `S.orderEmbOfFin rfl : Fin S.card ↪o Fin n`. -/
noncomputable def affineSubseries {n : ℕ} (S : Finset (Fin n)) (a : Fin n → ℚ) (b : ℚ) :
    MvPowerSeries (Fin n) ℚ :=
  MvPowerSeries.rename (S.orderEmbOfFin rfl)
    (affineSeries (fun k ↦ a (S.orderEmbOfFin rfl k)) b)

/-- Explicit definition of `affineSubseries` via `MvPowerSeries.rename` and `orderEmbOfFin`. -/
theorem affineSubseries_def {n : ℕ} (S : Finset (Fin n)) (a : Fin n → ℚ) (b : ℚ) :
    affineSubseries S a b =
      MvPowerSeries.rename (S.orderEmbOfFin rfl)
        (affineSeries (fun k ↦ a (S.orderEmbOfFin rfl k)) b) := (rfl)

private theorem map_univ_orderEmbOfFin {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ : Finset (Fin S.card)).map (S.orderEmbOfFin rfl).toEmbedding = S := by
  ext i
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  change (∃ a, S.orderEmbOfFin rfl a = i) ↔ i ∈ S
  rw [← Set.mem_range, Finset.range_orderEmbOfFin, Finset.mem_coe]

/-- The `α`-th coefficient of `affineSubseries S a b` equals `∑ i ∈ S, a i * α i + b` when the
support of `α` is contained in `S`, and `0` otherwise. -/
@[simp, grind =]
theorem coeff_affineSubseries {n : ℕ} (S : Finset (Fin n)) (a : Fin n → ℚ) (b : ℚ)
    (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α (affineSubseries S a b) =
      if α.support ⊆ S then ∑ i ∈ S, a i * (α i : ℚ) + b else 0 := by
  let e : Fin S.card ↪ Fin n := (S.orderEmbOfFin rfl).toEmbedding
  have hrange : Set.range e = (S : Set (Fin n)) := Finset.range_orderEmbOfFin S rfl
  change MvPowerSeries.coeff α (MvPowerSeries.rename e (affineSeries (fun k ↦ a (e k)) b)) = _
  split_ifs with hsub
  · have hmem : α ∈ Set.range (Finsupp.embDomain e) := by
      rwa [Finsupp.mem_range_embDomain_iff, hrange, Finset.coe_subset]
    obtain ⟨β, hβ⟩ := hmem
    conv_lhs => rw [← hβ, MvPowerSeries.coeff_embDomain_rename, coeff_affineSeries]
    conv_rhs => rw [← map_univ_orderEmbOfFin S, Finset.sum_map]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hβ, Finsupp.embDomain_apply_self]
  · refine MvPowerSeries.coeff_rename_eq_zero _ _ fun ⟨β, hβ⟩ ↦ hsub ?_
    have hmem : α ∈ Set.range (Finsupp.embDomain e) :=
      ⟨β, (Finsupp.embDomain_eq_mapDomain e β).trans hβ⟩
    rwa [Finsupp.mem_range_embDomain_iff, hrange, Finset.coe_subset] at hmem

/-- Set-inclusion variant of `coeff_affineSubseries` with `(α.support : Set (Fin n)) ⊆ S`. -/
theorem coeff_affineSubseries_coe {n : ℕ} (S : Finset (Fin n)) (a : Fin n → ℚ) (b : ℚ)
    (α : Fin n →₀ ℕ) [Decidable ((α.support : Set (Fin n)) ⊆ (S : Set (Fin n)))] :
    MvPowerSeries.coeff α (affineSubseries S a b) =
      if (α.support : Set (Fin n)) ⊆ (S : Set (Fin n)) then ∑ i ∈ S, a i * (α i : ℚ) + b
      else 0 := by
  rw [coeff_affineSubseries]
  congr 1

/-- Restricting `affineSubseries` to the empty variable set `∅` yields the constant series
`C b`. -/
@[simp]
theorem affineSubseries_empty {n : ℕ} (a : Fin n → ℚ) (b : ℚ) :
    affineSubseries (∅ : Finset (Fin n)) a b = MvPowerSeries.C b := by
  ext α
  rw [coeff_affineSubseries, MvPowerSeries.coeff_C]
  by_cases hα : α = 0
  · subst hα; simp
  · have hnsub : ¬ α.support ⊆ (∅ : Finset (Fin n)) := by
      rwa [Finset.subset_empty, Finsupp.support_eq_empty]
    rw [ite_eq_right hnsub, ite_eq_right hα]

/-- Restricting `affineSubseries` to a singleton `{i}` embeds the one-variable series
`affineSeries (fun _ : Fin 1 ↦ a i) b` along `fun _ : Fin 1 ↦ i`. -/
theorem affineSubseries_singleton {n : ℕ} (i : Fin n) (a : Fin n → ℚ) (b : ℚ) :
    affineSubseries ({i} : Finset (Fin n)) a b =
      MvPowerSeries.rename (fun _ : Fin 1 ↦ i) (affineSeries (fun _ : Fin 1 ↦ a i) b) := by
  let e : Fin 1 ↪ Fin n := ⟨fun _ ↦ i, fun x y _ ↦ Subsingleton.elim x y⟩
  have hrange : Set.range e = ({i} : Set (Fin n)) := by
    ext j; simp only [Set.mem_range, Set.mem_singleton_iff, e]
    exact ⟨fun ⟨_, hk⟩ ↦ hk.symm, fun hj ↦ ⟨0, hj.symm⟩⟩
  ext α
  rw [coeff_affineSubseries]
  change _ = MvPowerSeries.coeff α (MvPowerSeries.rename e (affineSeries (fun _ ↦ a i) b))
  split_ifs with hsub
  · have hmem : α ∈ Set.range (Finsupp.embDomain e) := by
      rwa [Finsupp.mem_range_embDomain_iff, hrange, ← Finset.coe_singleton, Finset.coe_subset]
    rcases hmem with ⟨β, rfl⟩
    rw [MvPowerSeries.coeff_embDomain_rename, coeff_affineSeries, Finset.sum_singleton,
      Fin.sum_univ_one]
    have hβ : (β.embDomain e) i = β 0 := Finsupp.embDomain_apply_self e β 0
    rw [hβ]
  · symm
    refine MvPowerSeries.coeff_rename_eq_zero _ _ fun ⟨β, hβ⟩ ↦ hsub ?_
    have hmem : α ∈ Set.range (Finsupp.embDomain e) :=
      ⟨β, (Finsupp.embDomain_eq_mapDomain e β).trans hβ⟩
    rwa [Finsupp.mem_range_embDomain_iff, hrange, ← Finset.coe_singleton,
      Finset.coe_subset] at hmem

/-- Restricting `affineSubseries` to `Finset.univ` recovers `affineSeries a b`. -/
@[simp]
theorem affineSubseries_univ {n : ℕ} (a : Fin n → ℚ) (b : ℚ) :
    affineSubseries (Finset.univ : Finset (Fin n)) a b = affineSeries a b := by
  ext α; simp [coeff_affineSubseries, coeff_affineSeries]

/-! ### 2. Rational Closed Form and Polynomial Numerators -/

/-- The alternating subset-sum numerator polynomial
`∑_{A ⊆ [n]} (-1)^{|A|} (b - ∑_{j ∈ A} a_j) ∏_{j ∈ A} X_j`
associated with `affineSeries a b`. -/
noncomputable def affineNumeratorPoly {n : ℕ} (a : Fin n → ℚ) (b : ℚ) : MvPolynomial (Fin n) ℚ :=
  ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
    (-1 : MvPolynomial (Fin n) ℚ) ^ A.card *
      MvPolynomial.C (b - ∑ j ∈ A, a j) * ∏ j ∈ A, MvPolynomial.X j

/-- Explicit formula for `affineNumeratorPoly`. -/
theorem affineNumeratorPoly_def {n : ℕ} (a : Fin n → ℚ) (b : ℚ) :
    affineNumeratorPoly a b =
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
        (-1 : MvPolynomial (Fin n) ℚ) ^ A.card *
          MvPolynomial.C (b - ∑ j ∈ A, a j) * ∏ j ∈ A, MvPolynomial.X j := (rfl)

private def allOnesSeries (n : ℕ) : MvPowerSeries (Fin n) ℚ := fun _ ↦ 1

private def coordSeries {n : ℕ} (i : Fin n) : MvPowerSeries (Fin n) ℚ := fun α ↦ (α i : ℚ)

private def zeroOnFinsetSeries {n : ℕ} (s : Finset (Fin n)) : MvPowerSeries (Fin n) ℚ :=
  fun α ↦ if ∀ j ∈ s, α j = 0 then 1 else 0

private lemma single_one_le_iff {n : ℕ} (i : Fin n) (α : Fin n →₀ ℕ) :
    Finsupp.single i 1 ≤ α ↔ α i ≠ 0 := by
  refine ⟨fun h h0 ↦ Nat.not_succ_le_zero 0 (by simpa [h0] using h i), fun h j ↦ ?_⟩
  by_cases hj : j = i
  · subst hj; simpa using Nat.one_le_iff_ne_zero.mpr h
  · simp [Finsupp.single_eq_of_ne hj]

private lemma zeroOnFinsetSeries_mul_one_sub_X {n : ℕ} {s : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ s) :
    zeroOnFinsetSeries s * (1 - MvPowerSeries.X i) = zeroOnFinsetSeries (insert i s) := by
  ext α
  rw [mul_sub, mul_one, map_sub, mul_comm (zeroOnFinsetSeries s), MvPowerSeries.X_def,
    MvPowerSeries.coeff_monomial_mul, one_mul]
  simp only [single_one_le_iff]
  change (if ∀ j ∈ s, α j = 0 then (1 : ℚ) else 0) -
      (if α i ≠ 0 then
        (if ∀ j ∈ s, ((α - Finsupp.single i 1 : Fin n →₀ ℕ) j) = 0 then 1 else 0) else 0) =
    if ∀ j ∈ insert i s, α j = 0 then 1 else 0
  have hsub_eq :
      (∀ j ∈ s, ((α - Finsupp.single i 1 : Fin n →₀ ℕ) j) = 0) ↔ ∀ j ∈ s, α j = 0 := by
    refine forall₂_congr fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
    rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji, Nat.sub_zero]
  simp only [hsub_eq]
  by_cases hs : ∀ j ∈ s, α j = 0
  · by_cases hαi : α i = 0 <;> simp [hαi]
  · simp [hs]

private lemma allOnesSeries_mul_prod_one_sub_X {n : ℕ} (s : Finset (Fin n)) :
    allOnesSeries n * ∏ i ∈ s, (1 - MvPowerSeries.X i) = zeroOnFinsetSeries s := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.prod_empty, mul_one]; ext α
    change (1 : ℚ) = if ∀ j ∈ (∅ : Finset (Fin n)), α j = 0 then 1 else 0; simp
  | cons i s hi ih =>
    rw [Finset.prod_cons, ← mul_assoc, mul_right_comm (allOnesSeries n), ih,
      Finset.cons_eq_insert, zeroOnFinsetSeries_mul_one_sub_X hi]

private lemma allOnesSeries_mul_prod_univ_one_sub_X (n : ℕ) :
    allOnesSeries n * ∏ i : Fin n, (1 - MvPowerSeries.X i) = 1 := by
  rw [allOnesSeries_mul_prod_one_sub_X]; ext α; rw [MvPowerSeries.coeff_one]
  change (if ∀ j ∈ (Finset.univ : Finset (Fin n)), α j = 0 then (1 : ℚ) else 0) = _
  have hall : (∀ j ∈ (Finset.univ : Finset (Fin n)), α j = 0) ↔ α = 0 := by simp [Finsupp.ext_iff]
  simp only [hall]

private lemma coordSeries_mul_one_sub_X {n : ℕ} (i : Fin n) :
    coordSeries i * (1 - MvPowerSeries.X i) = MvPowerSeries.X i * allOnesSeries n := by
  ext α
  rw [mul_sub, mul_one, map_sub, mul_comm (coordSeries i), MvPowerSeries.X_def,
    MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_monomial_mul, one_mul, one_mul]
  simp only [single_one_le_iff]
  change (α i : ℚ) -
      (if α i ≠ 0 then (((α - Finsupp.single i 1 : Fin n →₀ ℕ) i) : ℚ) else 0) =
    if α i ≠ 0 then 1 else 0
  by_cases hαi : α i = 0
  · simp [hαi]
  · rw [ite_eq_left hαi, ite_eq_left hαi, Finsupp.tsub_apply, Finsupp.single_eq_same,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hαi), Nat.cast_one]; ring

private lemma affineSeries_eq_sum_coordSeries {n : ℕ} (a : Fin n → ℚ) (b : ℚ) :
    affineSeries a b =
      (∑ i : Fin n, MvPowerSeries.C (a i) * coordSeries i) +
        MvPowerSeries.C b * allOnesSeries n := by
  ext α
  simp only [coeff_affineSeries, map_add, map_sum, MvPowerSeries.coeff_C_mul]
  change _ = ∑ i : Fin n, a i * (α i : ℚ) + b * 1
  rw [mul_one]

/-- Clearing `∏ j : Fin n, (1 - X j) ^ 2` on `affineSeries a b` yields the linear-factor sum
`C b * ∏ j, (1 - X j) + ∑ i, C (a i) * X i * ∏ j ∈ Finset.univ.erase i, (1 - X j)`. -/
theorem affineSeries_mul_prod_one_sub_sq_eq_linear {n : ℕ} (a : Fin n → ℚ) (b : ℚ) :
    affineSeries a b * ∏ j : Fin n, (1 - MvPowerSeries.X j) ^ 2 =
      MvPowerSeries.C b * (∏ j : Fin n, (1 - MvPowerSeries.X j)) +
        ∑ i : Fin n, MvPowerSeries.C (a i) * MvPowerSeries.X i *
          ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (1 - MvPowerSeries.X j) := by
  have hsq : (∏ j : Fin n, (1 - MvPowerSeries.X j : MvPowerSeries (Fin n) ℚ) ^ 2) =
      (∏ j : Fin n, (1 - MvPowerSeries.X j)) * (∏ j : Fin n, (1 - MvPowerSeries.X j)) := by
    simp_rw [sq, Finset.prod_mul_distrib]
  rw [hsq, affineSeries_eq_sum_coordSeries, add_mul, add_comm, Finset.sum_mul]
  congr 1
  · rw [show MvPowerSeries.C b * allOnesSeries n *
        ((∏ j : Fin n, (1 - MvPowerSeries.X j)) * ∏ j : Fin n, (1 - MvPowerSeries.X j)) =
      MvPowerSeries.C b * (allOnesSeries n * ∏ j : Fin n, (1 - MvPowerSeries.X j)) *
        ∏ j : Fin n, (1 - MvPowerSeries.X j) by ring,
      allOnesSeries_mul_prod_univ_one_sub_X, mul_one]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have herase := (Finset.mul_prod_erase Finset.univ
      (fun j : Fin n ↦ (1 - MvPowerSeries.X j : MvPowerSeries (Fin n) ℚ))
      (Finset.mem_univ i)).symm
    nth_rw 2 [herase]
    rw [show MvPowerSeries.C (a i) * coordSeries i *
        ((∏ j : Fin n, (1 - MvPowerSeries.X j)) *
          ((1 - MvPowerSeries.X i) *
            ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (1 - MvPowerSeries.X j))) =
      MvPowerSeries.C (a i) * (coordSeries i * (1 - MvPowerSeries.X i)) *
        (∏ j : Fin n, (1 - MvPowerSeries.X j)) *
        ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (1 - MvPowerSeries.X j) by ring,
      coordSeries_mul_one_sub_X]
    rw [show MvPowerSeries.C (a i) * (MvPowerSeries.X i * allOnesSeries n) *
        (∏ j : Fin n, (1 - MvPowerSeries.X j)) *
        ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (1 - MvPowerSeries.X j) =
      MvPowerSeries.C (a i) * MvPowerSeries.X i *
        (allOnesSeries n * ∏ j : Fin n, (1 - MvPowerSeries.X j)) *
        ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (1 - MvPowerSeries.X j) by ring,
      allOnesSeries_mul_prod_univ_one_sub_X, mul_one]

private lemma prod_one_sub_eq_sum_powerset {ι R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → R) :
    ∏ j ∈ s, (1 - f j) = ∑ A ∈ s.powerset, (-1 : R) ^ A.card * ∏ j ∈ A, f j := by
  classical
  have heq : (∏ j ∈ s, (1 - f j)) = ∏ j ∈ s, (-f j + 1) :=
    Finset.prod_congr rfl fun j _ ↦ by ring
  rw [heq, Finset.prod_add]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg]

private lemma X_mul_prod_erase_one_sub {n : ℕ} (i : Fin n) :
    MvPolynomial.X i *
        (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
          (1 - MvPolynomial.X j : MvPolynomial (Fin n) ℚ)) =
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
        if i ∈ A then -((-1 : MvPolynomial (Fin n) ℚ) ^ A.card * ∏ j ∈ A, MvPolynomial.X j)
        else 0 := by
  rw [prod_one_sub_eq_sum_powerset, Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_bij (fun B _ ↦ insert i B) (fun B _ ↦ by simp [Finset.mem_filter]) ?_ ?_ ?_
  · intro B₁ hB₁ B₂ hB₂ hEq
    rw [Finset.mem_powerset, Finset.subset_erase] at hB₁ hB₂
    simpa only [Finset.erase_insert hB₁.2, Finset.erase_insert hB₂.2] using
      congrArg (fun S ↦ S.erase i) hEq
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA
    refine ⟨A.erase i, ?_, Finset.insert_erase hA.2⟩
    rw [Finset.mem_powerset, Finset.subset_erase]
    exact ⟨(Finset.erase_subset i A).trans hA.1, Finset.notMem_erase i A⟩
  · intro B hB
    rw [Finset.mem_powerset, Finset.subset_erase] at hB
    rw [Finset.card_insert_of_notMem hB.2, Finset.prod_insert hB.2, pow_succ]; ring

private lemma linear_poly_eq_affineNumeratorPoly {n : ℕ} (a : Fin n → ℚ) (b : ℚ) :
    MvPolynomial.C b * (∏ j : Fin n, (1 - MvPolynomial.X j)) +
        (∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i *
          ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (1 - MvPolynomial.X j)) =
      affineNumeratorPoly a b := by
  have h1 : MvPolynomial.C b * (∏ j : Fin n, (1 - MvPolynomial.X j : MvPolynomial (Fin n) ℚ)) =
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
        (-1 : MvPolynomial (Fin n) ℚ) ^ A.card * MvPolynomial.C b *
          ∏ j ∈ A, MvPolynomial.X j := by
    rw [prod_one_sub_eq_sum_powerset, Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ ↦ by ring
  have h2 : (∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i *
        ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
          (1 - MvPolynomial.X j : MvPolynomial (Fin n) ℚ)) =
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
        -((-1 : MvPolynomial (Fin n) ℚ) ^ A.card * MvPolynomial.C (∑ j ∈ A, a j) *
          ∏ j ∈ A, MvPolynomial.X j) := by
    have hrewrite : ∀ i : Fin n,
        MvPolynomial.C (a i) * MvPolynomial.X i *
            (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
              (1 - MvPolynomial.X j : MvPolynomial (Fin n) ℚ)) =
          ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
            if i ∈ A then
              -((-1 : MvPolynomial (Fin n) ℚ) ^ A.card * MvPolynomial.C (a i) *
                ∏ j ∈ A, MvPolynomial.X j)
            else 0 := fun i ↦ by
      rw [mul_assoc, X_mul_prod_erase_one_sub, Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ ↦ by split_ifs <;> ring
    simp_rw [hrewrite]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hfilter : Finset.filter (fun i : Fin n ↦ i ∈ A) Finset.univ = A := by ext i; simp
    rw [← Finset.sum_filter, hfilter, map_sum, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_neg_distrib]
  rw [h1, h2, ← Finset.sum_add_distrib, affineNumeratorPoly_def]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [map_sub]; ring

/-- Clearing the denominator `∏ i : Fin n, (1 - X i) ^ 2` on `affineSeries a b` yields the
polynomial `affineNumeratorPoly a b` for all `n : ℕ`, `a : Fin n → ℚ`, and `b : ℚ`. -/
theorem affineSeries_mul_prod_one_sub_sq {n : ℕ} (a : Fin n → ℚ) (b : ℚ) :
    affineSeries a b * ∏ i : Fin n, (1 - MvPowerSeries.X i) ^ 2 =
      (affineNumeratorPoly a b : MvPowerSeries (Fin n) ℚ) := by
  rw [affineSeries_mul_prod_one_sub_sq_eq_linear, ← linear_poly_eq_affineNumeratorPoly,
    ← MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  simp only [map_add, map_mul, map_prod, map_sum, map_sub, map_one,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, MvPolynomial.coe_X]

/-- Multiplying `∏ i ∈ s, (1 - X i) ^ 2` by `∏ i ∈ s, (1 - X i)⁻¹ ^ 2` in
`MvPowerSeries σ ℚ` cancels to `1`. -/
theorem prod_one_sub_sq_mul_prod_inv_sq {σ : Type*} (s : Finset σ) :
    (∏ i ∈ s, (1 - MvPowerSeries.X i : MvPowerSeries σ ℚ) ^ 2) *
        (∏ i ∈ s, (1 - MvPowerSeries.X i : MvPowerSeries σ ℚ)⁻¹ ^ 2) = 1 := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [← mul_pow, MvPowerSeries.mul_inv_cancel _ (by simp), one_pow]

/-- In positive dimension `m + 1`, `affineSeries a b` equals the product of
`∏ i, (1 - X i)⁻¹ ^ 2` with the alternating subset sum over `[m + 1]`. -/
theorem affineSeries_succ_eq_prod_inv_sq_mul (m : ℕ) (a : Fin (m + 1) → ℚ) (b : ℚ) :
    affineSeries a b =
      (∏ i : Fin (m + 1), (1 - MvPowerSeries.X i)⁻¹ ^ 2) *
        ∑ A ∈ (Finset.univ : Finset (Fin (m + 1))).powerset,
          (-1) ^ A.card * MvPowerSeries.C (b - ∑ j ∈ A, a j) *
            ∏ j ∈ A, MvPowerSeries.X j := by
  have hmul := congrArg (· * ∏ i : Fin (m + 1), (1 - MvPowerSeries.X i)⁻¹ ^ 2)
    (affineSeries_mul_prod_one_sub_sq a b)
  rw [mul_assoc, prod_one_sub_sq_mul_prod_inv_sq, mul_one, mul_comm] at hmul
  rw [hmul, affineNumeratorPoly_def, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  congr 1
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_prod,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, MvPolynomial.coe_X]

/-- For every positive integer `n > 0`, rational weights `a : Fin n → ℚ`, and `b : ℚ`,
`affineSeries a b` equals `(∏ i, (1 - X i)⁻¹ ^ 2)` times the alternating subset sum
`∑_{A ⊆ [n]} (-1)^{|A|} (b - ∑_{j ∈ A} a_j) ∏_{j ∈ A} X_j`. -/
theorem affineSeries_eq_prod_inv_sq_mul_of_pos {n : ℕ} (hn : 0 < n) (a : Fin n → ℚ) (b : ℚ) :
    affineSeries a b =
      (∏ i : Fin n, (1 - MvPowerSeries.X i)⁻¹ ^ 2) *
        ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
          (-1) ^ A.card * MvPowerSeries.C (b - ∑ j ∈ A, a j) * ∏ j ∈ A, MvPowerSeries.X j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact affineSeries_succ_eq_prod_inv_sq_mul m a b

/-- For every `n : ℕ`, `a : Fin n → ℚ`, and `b : ℚ`, `affineSeries a b` equals
`(∏ i, (1 - X i)⁻¹ ^ 2)` times the alternating subset sum
`∑_{A ⊆ [n]} (-1)^{|A|} (b - ∑_{j ∈ A} a_j) ∏_{j ∈ A} X_j`. -/
theorem affineSeries_eq_prod_inv_sq_mul {n : ℕ} (a : Fin n → ℚ) (b : ℚ) :
    affineSeries a b =
      (∏ i : Fin n, (1 - MvPowerSeries.X i)⁻¹ ^ 2) *
        ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
          (-1) ^ A.card * MvPowerSeries.C (b - ∑ j ∈ A, a j) * ∏ j ∈ A, MvPowerSeries.X j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [affineSeries_zero]
  · exact affineSeries_eq_prod_inv_sq_mul_of_pos hn a b

/-- With unit weights `a = 1`, the `α`-th coefficient of `affineSeries (fun _ ↦ 1) b` equals
`|α| + b`, where `|α| = α.degree`. -/
theorem coeff_affineSeries_ones {n : ℕ} (b : ℚ) (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α (affineSeries (fun _ : Fin n ↦ 1) b) = (α.degree : ℚ) + b := by
  rw [coeff_affineSeries]; simp only [one_mul]; congr 1
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp

/-- Rational closed form for the unit-weight series `affineSeries (fun _ : Fin n ↦ 1) b` for all
`n : ℕ` and `b : ℚ`. -/
theorem affineSeries_ones_eq {n : ℕ} (b : ℚ) :
    affineSeries (fun _ : Fin n ↦ 1) b =
      (∏ i : Fin n, (1 - MvPowerSeries.X i)⁻¹ ^ 2) *
        ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
          (-1) ^ A.card * MvPowerSeries.C (b - (A.card : ℚ)) * ∏ j ∈ A, MvPowerSeries.X j := by
  simpa using affineSeries_eq_prod_inv_sq_mul (fun _ : Fin n ↦ (1 : ℚ)) b

/-- Positive-dimension specialization of `affineSeries_ones_eq` for `0 < n`. -/
theorem affineSeries_ones_eq_of_pos {n : ℕ} (hn : 0 < n) (b : ℚ) :
    affineSeries (fun _ : Fin n ↦ 1) b =
      (∏ i : Fin n, (1 - MvPowerSeries.X i)⁻¹ ^ 2) *
        ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
          (-1) ^ A.card * MvPowerSeries.C (b - (A.card : ℚ)) * ∏ j ∈ A, MvPowerSeries.X j := by
  simpa using affineSeries_eq_prod_inv_sq_mul_of_pos hn (fun _ : Fin n ↦ (1 : ℚ)) b

/-- Explicit polynomial numerator obtained when clearing `∏ i : Fin n, (1 - X i) ^ 2` on the
subset-restricted series `affineSubseries S a b`. -/
noncomputable def affineSubseriesNumeratorPoly {n : ℕ} (S : Finset (Fin n))
    (a : Fin n → ℚ) (b : ℚ) : MvPolynomial (Fin n) ℚ :=
  MvPolynomial.rename (S.orderEmbOfFin rfl)
      (affineNumeratorPoly (fun k ↦ a (S.orderEmbOfFin rfl k)) b) *
    ∏ i ∈ Finset.univ \ S, (1 - MvPolynomial.X i) ^ 2

/-- Explicit formula for `affineSubseriesNumeratorPoly`. -/
theorem affineSubseriesNumeratorPoly_def {n : ℕ} (S : Finset (Fin n))
    (a : Fin n → ℚ) (b : ℚ) :
    affineSubseriesNumeratorPoly S a b =
      MvPolynomial.rename (S.orderEmbOfFin rfl)
          (affineNumeratorPoly (fun k ↦ a (S.orderEmbOfFin rfl k)) b) *
        ∏ i ∈ Finset.univ \ S, (1 - MvPolynomial.X i) ^ 2 := (rfl)

/-- Clearing only the active-variable factors `∏ i ∈ S, (1 - X i) ^ 2` on `affineSubseries S a b`
yields the renamed numerator polynomial in `MvPolynomial (Fin n) ℚ`. -/
theorem affineSubseries_mul_prod_mem_one_sub_sq {n : ℕ} (S : Finset (Fin n))
    (a : Fin n → ℚ) (b : ℚ) :
    affineSubseries S a b * (∏ i ∈ S, (1 - MvPowerSeries.X i) ^ 2) =
      ((MvPolynomial.rename (S.orderEmbOfFin rfl)
          (affineNumeratorPoly (fun k ↦ a (S.orderEmbOfFin rfl k)) b) :
          MvPolynomial (Fin n) ℚ) : MvPowerSeries (Fin n) ℚ) := by
  let e := S.orderEmbOfFin rfl
  have hprod : (∏ i ∈ S, (1 - MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ) ^ 2) =
      MvPowerSeries.rename e
        (∏ k : Fin S.card, (1 - MvPowerSeries.X k : MvPowerSeries (Fin S.card) ℚ) ^ 2) := by
    conv_lhs => rw [← map_univ_orderEmbOfFin S, Finset.prod_map]
    rw [map_prod]; exact Finset.prod_congr rfl fun k _ ↦ by simp [e]
  rw [affineSubseries_def, hprod, ← map_mul, affineSeries_mul_prod_one_sub_sq,
    MvPowerSeries.rename_coe]

/-- Multiplying `affineSubseries S a b` by the full denominator `∏ i : Fin n, (1 - X i) ^ 2`
produces `(affineSubseriesNumeratorPoly S a b : MvPowerSeries (Fin n) ℚ)`. -/
theorem affineSubseries_mul_prod_one_sub_sq {n : ℕ} (S : Finset (Fin n))
    (a : Fin n → ℚ) (b : ℚ) :
    affineSubseries S a b * (∏ i : Fin n, (1 - MvPowerSeries.X i) ^ 2) =
      ((affineSubseriesNumeratorPoly S a b : MvPolynomial (Fin n) ℚ) :
        MvPowerSeries (Fin n) ℚ) := by
  have hsplit : (∏ i : Fin n, (1 - MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ) ^ 2) =
      (∏ i ∈ S, (1 - MvPowerSeries.X i) ^ 2) *
        ∏ i ∈ Finset.univ \ S, (1 - MvPowerSeries.X i) ^ 2 := by
    rw [mul_comm, Finset.prod_sdiff (Finset.subset_univ S)]
  rw [hsplit, ← mul_assoc, affineSubseries_mul_prod_mem_one_sub_sq,
    affineSubseriesNumeratorPoly_def, MvPolynomial.coe_mul]
  congr 1; rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  simp only [map_prod, map_pow, map_sub, map_one,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]

/-- Multiplying a monomial-shifted subseries `monomial u 1 * affineSubseries S a b` by
`∏ i : Fin n, (1 - X i) ^ 2` yields an explicit polynomial in `MvPolynomial (Fin n) ℚ`. -/
theorem monomial_mul_affineSubseries_mul_prod_one_sub_sq {n : ℕ} (u : Fin n →₀ ℕ)
    (S : Finset (Fin n)) (a : Fin n → ℚ) (b : ℚ) :
    (MvPowerSeries.monomial u (1 : ℚ) * affineSubseries S a b) *
        (∏ i : Fin n, (1 - MvPowerSeries.X i) ^ 2) =
      ((MvPolynomial.monomial u 1 * affineSubseriesNumeratorPoly S a b :
          MvPolynomial (Fin n) ℚ) : MvPowerSeries (Fin n) ℚ) := by
  rw [mul_assoc, affineSubseries_mul_prod_one_sub_sq, MvPolynomial.coe_mul,
    MvPolynomial.coe_monomial]

/-- For every subset `S : Finset (Fin n)`, rational weights `a : Fin n → ℚ`, and `b : ℚ`,
`affineSubseries S a b * ∏ i : Fin n, (1 - X i) ^ 2` is the coercion of a polynomial in
`MvPolynomial (Fin n) ℚ`. -/
theorem exists_mvPolynomial_affineSubseries_mul_prod_one_sub_sq {n : ℕ} (S : Finset (Fin n))
    (a : Fin n → ℚ) (b : ℚ) :
    ∃ p : MvPolynomial (Fin n) ℚ,
      affineSubseries S a b * (∏ i : Fin n, (1 - MvPowerSeries.X i) ^ 2) =
        (p : MvPowerSeries (Fin n) ℚ) :=
  ⟨affineSubseriesNumeratorPoly S a b, affineSubseries_mul_prod_one_sub_sq S a b⟩

/-- For every multi-index `u : Fin n →₀ ℕ`, subset `S : Finset (Fin n)`, weights `a : Fin n → ℚ`,
and `b : ℚ`, `(monomial u 1 * affineSubseries S a b) * ∏ i : Fin n, (1 - X i) ^ 2` is the coercion
of a polynomial in `MvPolynomial (Fin n) ℚ`. -/
theorem exists_mvPolynomial_monomial_mul_affineSubseries_mul_prod_one_sub_sq {n : ℕ}
    (u : Fin n →₀ ℕ) (S : Finset (Fin n)) (a : Fin n → ℚ) (b : ℚ) :
    ∃ p : MvPolynomial (Fin n) ℚ,
      (MvPowerSeries.monomial u (1 : ℚ) * affineSubseries S a b) *
          (∏ i : Fin n, (1 - MvPowerSeries.X i) ^ 2) =
        (p : MvPowerSeries (Fin n) ℚ) :=
  ⟨MvPolynomial.monomial u 1 * affineSubseriesNumeratorPoly S a b,
    monomial_mul_affineSubseries_mul_prod_one_sub_sq u S a b⟩

end Papers.arxiv_0710_5415
