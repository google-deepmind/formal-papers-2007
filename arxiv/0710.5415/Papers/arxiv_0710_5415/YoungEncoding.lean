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

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Papers.arxiv_0710_5415.AffineSeries
public import Papers.arxiv_0710_5415.BorderProperties

/-!
# Border-Index Generating Series and Two-Dimensional Young-Diagram Encoding

This module defines the multivariate border-index generating series
$$\mathrm{Ind}_{\mathcal{O}}(y_1, \dots, y_n) =
  \sum_{\alpha \in \mathbb{N}^n} \mathrm{ind}_{\mathcal{O}}(x^\alpha) y^\alpha$$
in `MvPowerSeries (Fin n) ℚ` and develops the two-dimensional encoding of finite order ideals
`O : LowerSet (Fin 2 →₀ ℕ)` via integer partitions and `YoungDiagram`s: the order isomorphism
between `YoungDiagram` and finite order ideals in `Fin 2 →₀ ℕ`, the minimal bounding rectangle,
the `2 × 2` grid manipulation step, and linear growth of `O.borderIndex` outside the bounding
rectangle.

## Main declarations

* `Papers.arxiv_0710_5415.indSeries`: the border-index generating series
  `∑_α O.borderIndex α · y^α` in `MvPowerSeries (Fin n) ℚ`, with `coeff_indSeries`,
  `coeff_indSeries_of_mem`, `indSeries_bot`, and `constantCoeff_indSeries`.
* `Papers.arxiv_0710_5415.pairExpOrderIso`,
  `Papers.arxiv_0710_5415.orderIdealOfYoungDiagram`,
  `Papers.arxiv_0710_5415.orderIdealOfPartition`,
  `Papers.arxiv_0710_5415.youngDiagramOfFiniteOrderIdeal`,
  `Papers.arxiv_0710_5415.youngDiagramOrderIsoFiniteOrderIdeal`: partition / Young-diagram
  encoding of finite two-variable order ideals, row-length membership characterizations
  `mem_orderIdealOfYoungDiagram_iff_lt` and `mem_orderIdealOfYoungDiagram_iff_rowLens`, minimal
  bounding rectangle `isLeast_boundingRectangle_orderIdealOfYoungDiagram`, and verification on
  `ex311YoungDiagram` (`[3, 1, 1]`).
* `Papers.arxiv_0710_5415.eq_add_one_of_eq_one_add_min_of_le`,
  `Papers.arxiv_0710_5415.exists_counterexample_eq_one_add_min_le_add_two`,
  `Papers.arxiv_0710_5415.not_forall_eq_add_one_of_eq_one_add_min_of_le_add_two`: arithmetic
  `2 × 2` grid step `c = 1 + min b (a + 1)` with `b ≤ a + 1`, alongside the witness `(0, 2, 2)`
  showing `c ≤ a + 2` alone is insufficient.
* `Papers.arxiv_0710_5415.borderIndex_pairExp_add_left_of_le`,
  `Papers.arxiv_0710_5415.borderIndex_pairExp_add_left_of_gt`,
  `Papers.arxiv_0710_5415.borderIndex_pairExp_add_right_of_le`,
  `Papers.arxiv_0710_5415.borderIndex_pairExp_add_right_of_gt`,
  `Papers.arxiv_0710_5415.borderIndex_pairExp_add_add_of_gt`: linear growth of `O.borderIndex`
  to the right of, above, and strictly outside the bounding rectangle `[0, m - 1] × [0, r_0 - 1]`.

## Source correspondence

* `border.tex` (arXiv:0710.5415, 2025-03-02 source revision):
  * Definition 8 (`\label{eq:6}`, lines 194–202):
    `Papers.arxiv_0710_5415.indSeries`, `Papers.arxiv_0710_5415.indSeries_def`,
    `Papers.arxiv_0710_5415.coeff_indSeries`, `Papers.arxiv_0710_5415.coeff_indSeries_of_mem`,
    `Papers.arxiv_0710_5415.indSeries_bot`, `Papers.arxiv_0710_5415.constantCoeff_indSeries`.
  * Subsection 2.1 (`\label{eq:2dim}`, lines 205–216):
    `Papers.arxiv_0710_5415.pairExpOrderIso`,
    `Papers.arxiv_0710_5415.pairExpOrderIso_apply`,
    `Papers.arxiv_0710_5415.pairExpOrderIso_symm_apply`,
    `Papers.arxiv_0710_5415.orderIdealOfYoungDiagram`,
    `Papers.arxiv_0710_5415.orderIdealOfYoungDiagram_def`,
    `Papers.arxiv_0710_5415.mem_orderIdealOfYoungDiagram_iff`,
    `Papers.arxiv_0710_5415.pairExp_mem_orderIdealOfYoungDiagram_iff`,
    `Papers.arxiv_0710_5415.orderIdealOfYoungDiagram_bot`,
    `Papers.arxiv_0710_5415.mem_orderIdealOfYoungDiagram_iff_lt`,
    `Papers.arxiv_0710_5415.mem_orderIdealOfYoungDiagram_iff_rowLens`,
    `Papers.arxiv_0710_5415.finite_orderIdealOfYoungDiagram`,
    `Papers.arxiv_0710_5415.nonempty_orderIdealOfYoungDiagram_iff`,
    `Papers.arxiv_0710_5415.colLen_zero_pos_of_ne_bot`,
    `Papers.arxiv_0710_5415.rowLen_zero_pos_of_ne_bot`,
    `Papers.arxiv_0710_5415.orderIdealOfPartition`,
    `Papers.arxiv_0710_5415.orderIdealOfPartition_def`,
    `Papers.arxiv_0710_5415.mem_orderIdealOfPartition_iff`,
    `Papers.arxiv_0710_5415.nonempty_orderIdealOfPartition`,
    `Papers.arxiv_0710_5415.youngDiagramOfFiniteOrderIdeal`,
    `Papers.arxiv_0710_5415.mem_youngDiagramOfFiniteOrderIdeal_iff`,
    `Papers.arxiv_0710_5415.orderIdealOfYoungDiagram_youngDiagramOfFiniteOrderIdeal`,
    `Papers.arxiv_0710_5415.youngDiagramOfFiniteOrderIdeal_orderIdealOfYoungDiagram`,
    `Papers.arxiv_0710_5415.youngDiagramOrderIsoFiniteOrderIdeal`,
    `Papers.arxiv_0710_5415.youngDiagramOrderIsoFiniteOrderIdeal_apply`,
    `Papers.arxiv_0710_5415.youngDiagramOrderIsoFiniteOrderIdeal_symm_apply`,
    `Papers.arxiv_0710_5415.isLeast_boundingRectangle_orderIdealOfYoungDiagram`,
    `Papers.arxiv_0710_5415.ex311YoungDiagram`,
    `Papers.arxiv_0710_5415.ex311YoungDiagram_def`,
    `Papers.arxiv_0710_5415.orderIdealOfYoungDiagram_ex311YoungDiagram`,
    `Papers.arxiv_0710_5415.colLen_zero_ex311YoungDiagram`,
    `Papers.arxiv_0710_5415.rowLen_zero_ex311YoungDiagram`,
    `Papers.arxiv_0710_5415.isLeast_boundingRectangle_ex311OrderIdeal`.
  * Remark 10 (`\label{rem:man}`, lines 268–278):
    `Papers.arxiv_0710_5415.eq_add_one_of_eq_one_add_min_of_le`,
    `Papers.arxiv_0710_5415.exists_counterexample_eq_one_add_min_le_add_two`,
    `Papers.arxiv_0710_5415.not_forall_eq_add_one_of_eq_one_add_min_of_le_add_two`.
  * Lemma 9 (`\label{lemma:increase2}`, lines 218–266):
    `Papers.arxiv_0710_5415.borderIndex_pairExp_add_left_of_le`,
    `Papers.arxiv_0710_5415.borderIndex_pairExp_add_left_of_gt`,
    `Papers.arxiv_0710_5415.borderIndex_pairExp_add_right_of_le`,
    `Papers.arxiv_0710_5415.borderIndex_pairExp_add_right_of_gt`,
    `Papers.arxiv_0710_5415.borderIndex_pairExp_add_add_of_gt`.

## Formalization Notes

* In `border.tex` (arXiv:0710.5415, 2025-03-02 source revision, lines 276–277), the `2 × 2` grid
  summary writes `"We know that
  c = 1 + \min(b, a + 1) and that c \le a + 2. It follows that c = b + 1"`. Because
  `1 + \min(b, a + 1) \le a + 2` holds unconditionally for all `a, b \in \mathbb{N}`, those two
  conditions alone allow `(a, b, c) = (0, 2, 2)`, verified in
  `Papers.arxiv_0710_5415.exists_counterexample_eq_one_add_min_le_add_two` and
  `Papers.arxiv_0710_5415.not_forall_eq_add_one_of_eq_one_add_min_of_le_add_two`. In the proof
  of `\label{lemma:increase2}`, subadditivity supplies the stronger
  column bound `b \le a + 1`, formalized in
  `Papers.arxiv_0710_5415.eq_add_one_of_eq_one_add_min_of_le`.
-/

public section

namespace Papers.arxiv_0710_5415

/-! ### 1. Border-Index Multivariate Generating Series -/

/-- The border-index formal power series
`Ind_O(y_1, …, y_n) = ∑_{α ∈ ℕ^n} O.borderIndex α · y^α` in `MvPowerSeries (Fin n) ℚ`
associated to an order ideal `O : LowerSet (Fin n →₀ ℕ)`. -/
noncomputable def indSeries {n : ℕ} (O : LowerSet (Fin n →₀ ℕ)) : MvPowerSeries (Fin n) ℚ :=
  fun α ↦ (O.borderIndex α : ℚ)

/-- Explicit function-level formula for `indSeries`. -/
theorem indSeries_def {n : ℕ} (O : LowerSet (Fin n →₀ ℕ)) :
    indSeries O = fun α ↦ (O.borderIndex α : ℚ) := (rfl)

/-- The `α`-th coefficient of `indSeries O` is `(O.borderIndex α : ℚ)`. -/
@[simp, grind =]
theorem coeff_indSeries {n : ℕ} (O : LowerSet (Fin n →₀ ℕ)) (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α (indSeries O) = (O.borderIndex α : ℚ) := (rfl)

/-- Every exponent `α ∈ O` contributes coefficient `0` to `indSeries O`. -/
theorem coeff_indSeries_of_mem {n : ℕ} {O : LowerSet (Fin n →₀ ℕ)} {α : Fin n →₀ ℕ}
    (hα : α ∈ O) : MvPowerSeries.coeff α (indSeries O) = 0 := by
  rw [coeff_indSeries, O.borderIndex_of_mem hα, Nat.cast_zero]

/-- The border-index generating series of the empty order ideal `⊥` vanishes identically. -/
@[simp]
theorem indSeries_bot {n : ℕ} : indSeries (⊥ : LowerSet (Fin n →₀ ℕ)) = 0 := by
  ext α
  rw [coeff_indSeries, map_zero, LowerSet.borderIndex_bot, Nat.cast_zero]

/-- The constant coefficient of `indSeries O` is `0` for every order ideal `O`. -/
@[simp]
theorem constantCoeff_indSeries {n : ℕ} (O : LowerSet (Fin n →₀ ℕ)) :
    MvPowerSeries.constantCoeff (indSeries O) = 0 := by
  by_cases hO : (O : Set (Fin n →₀ ℕ)).Nonempty
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact coeff_indSeries_of_mem (O.zero_mem_iff_nonempty.mpr hO)
  · have hbot : O = ⊥ := by
      ext α; exact ⟨fun hα ↦ (hO ⟨α, hα⟩).elim, False.elim⟩
    rw [hbot, indSeries_bot, map_zero]

/-! ### 2. Partition / Young-Diagram Encoding and Minimal Bounding Rectangle -/

/-- Order isomorphism `(ℕ × ℕ) ≃o (Fin 2 →₀ ℕ)` identifying `(i, j)` with `pairExp i j`. -/
noncomputable def pairExpOrderIso : (ℕ × ℕ) ≃o (Fin 2 →₀ ℕ) where
  toFun p := pairExp p.1 p.2
  invFun α := (α 0, α 1)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv α := (eq_pairExp α).symm
  map_rel_iff' := by rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [Prod.mk_le_mk]

/-- Evaluating `pairExpOrderIso` at `(i, j)` gives `pairExp i j`. -/
@[simp]
theorem pairExpOrderIso_apply (p : ℕ × ℕ) : pairExpOrderIso p = pairExp p.1 p.2 := (rfl)

/-- Evaluating `pairExpOrderIso.symm` at `α` gives `(α 0, α 1)`. -/
@[simp]
theorem pairExpOrderIso_symm_apply (α : Fin 2 →₀ ℕ) :
    pairExpOrderIso.symm α = (α 0, α 1) := (rfl)

/-- The two-variable order ideal `O : LowerSet (Fin 2 →₀ ℕ)` encoded by a `YoungDiagram` `μ`,
with carrier `{α : Fin 2 →₀ ℕ | (α 0, α 1) ∈ μ}`. -/
def orderIdealOfYoungDiagram (μ : YoungDiagram) : LowerSet (Fin 2 →₀ ℕ) where
  carrier := {α : Fin 2 →₀ ℕ | (α 0, α 1) ∈ μ}
  lower' _ _ hle hβ := μ.up_left_mem (hle 0) (hle 1) hβ

/-- Explicit carrier formula for `orderIdealOfYoungDiagram μ`. -/
theorem orderIdealOfYoungDiagram_def (μ : YoungDiagram) :
    (orderIdealOfYoungDiagram μ : Set (Fin 2 →₀ ℕ)) =
      {α : Fin 2 →₀ ℕ | (α 0, α 1) ∈ μ} := (rfl)

/-- Membership in `orderIdealOfYoungDiagram μ` holds if and only if `(α 0, α 1) ∈ μ`. -/
@[simp, grind =]
theorem mem_orderIdealOfYoungDiagram_iff {μ : YoungDiagram} {α : Fin 2 →₀ ℕ} :
    α ∈ orderIdealOfYoungDiagram μ ↔ (α 0, α 1) ∈ μ := Iff.rfl

/-- `pairExp i j` belongs to `orderIdealOfYoungDiagram μ` if and only if `(i, j) ∈ μ`. -/
theorem pairExp_mem_orderIdealOfYoungDiagram_iff {μ : YoungDiagram} {i j : ℕ} :
    pairExp i j ∈ orderIdealOfYoungDiagram μ ↔ (i, j) ∈ μ := by simp

/-- The empty Young diagram `⊥` corresponds to the empty order ideal `⊥`. -/
@[simp]
theorem orderIdealOfYoungDiagram_bot : orderIdealOfYoungDiagram ⊥ = ⊥ := by ext α; simp

/-- Column-and-row bound characterization of `orderIdealOfYoungDiagram μ`: `α` belongs to
`orderIdealOfYoungDiagram μ` if and only if `α 0 < μ.colLen 0` and `α 1 < μ.rowLen (α 0)`. -/
theorem mem_orderIdealOfYoungDiagram_iff_lt {μ : YoungDiagram} {α : Fin 2 →₀ ℕ} :
    α ∈ orderIdealOfYoungDiagram μ ↔ α 0 < μ.colLen 0 ∧ α 1 < μ.rowLen (α 0) := by
  rw [mem_orderIdealOfYoungDiagram_iff]
  refine ⟨fun h ↦ ⟨?_, μ.mem_iff_lt_rowLen.mp h⟩, fun ⟨_, hj⟩ ↦ μ.mem_iff_lt_rowLen.mpr hj⟩
  exact μ.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le _) h)

/-- Row-length list characterization of `orderIdealOfYoungDiagram μ`: `α` belongs to
`orderIdealOfYoungDiagram μ` if and only if `α 0 < μ.rowLens.length` and `α 1 < μ.rowLens[α 0]`.
-/
theorem mem_orderIdealOfYoungDiagram_iff_rowLens {μ : YoungDiagram} {α : Fin 2 →₀ ℕ} :
    α ∈ orderIdealOfYoungDiagram μ ↔ ∃ h : α 0 < μ.rowLens.length, α 1 < μ.rowLens[α 0] := by
  rw [mem_orderIdealOfYoungDiagram_iff_lt]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by simpa using h0, by simpa using h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨by simpa using h0, by simpa using h1⟩⟩

/-- For every `YoungDiagram` `μ`, the carrier of `orderIdealOfYoungDiagram μ` is finite. -/
theorem finite_orderIdealOfYoungDiagram (μ : YoungDiagram) :
    (orderIdealOfYoungDiagram μ : Set (Fin 2 →₀ ℕ)).Finite :=
  (μ.cells.finite_toSet.image pairExpOrderIso).subset fun α hα ↦
    ⟨(α 0, α 1), (μ.mem_cells _).mpr hα, (eq_pairExp α).symm⟩

/-- `orderIdealOfYoungDiagram μ` is nonempty if and only if `μ ≠ ⊥`. -/
theorem nonempty_orderIdealOfYoungDiagram_iff {μ : YoungDiagram} :
    (orderIdealOfYoungDiagram μ : Set (Fin 2 →₀ ℕ)).Nonempty ↔ μ ≠ ⊥ := by
  refine ⟨fun ⟨α, hα⟩ hbot ↦ ?_, fun hne ↦ ?_⟩
  · rw [hbot] at hα; exact YoungDiagram.notMem_bot _ hα
  · obtain ⟨⟨i, j⟩, hij⟩ :=
      Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ hne (YoungDiagram.ext hemp)
    exact ⟨pairExp i j, by simpa using hij⟩

/-- Every nonempty Young diagram `μ ≠ ⊥` has positive first column length `1 ≤ μ.colLen 0`. -/
theorem colLen_zero_pos_of_ne_bot {μ : YoungDiagram} (hμ : μ ≠ ⊥) : 1 ≤ μ.colLen 0 := by
  obtain ⟨α, hα⟩ := nonempty_orderIdealOfYoungDiagram_iff.mpr hμ
  exact Nat.succ_le_of_lt
    (μ.mem_iff_lt_colLen.mp (μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hα))

/-- Every nonempty Young diagram `μ ≠ ⊥` has positive first row length `1 ≤ μ.rowLen 0`. -/
theorem rowLen_zero_pos_of_ne_bot {μ : YoungDiagram} (hμ : μ ≠ ⊥) : 1 ≤ μ.rowLen 0 := by
  obtain ⟨α, hα⟩ := nonempty_orderIdealOfYoungDiagram_iff.mpr hμ
  exact Nat.succ_le_of_lt
    (μ.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hα))

/-- The two-variable order ideal encoded by an integer partition `p : Nat.Partition N` via its
sorted Young diagram `YoungDiagram.ofPartition p`. -/
def orderIdealOfPartition {N : ℕ} (p : Nat.Partition N) : LowerSet (Fin 2 →₀ ℕ) :=
  orderIdealOfYoungDiagram (YoungDiagram.ofPartition p)

/-- Explicit definition of `orderIdealOfPartition` via `orderIdealOfYoungDiagram`. -/
theorem orderIdealOfPartition_def {N : ℕ} (p : Nat.Partition N) :
    orderIdealOfPartition p = orderIdealOfYoungDiagram (YoungDiagram.ofPartition p) := (rfl)

/-- Membership in `orderIdealOfPartition p` holds if and only if `(α 0, α 1)` lies in
`YoungDiagram.ofPartition p`. -/
@[simp, grind =]
theorem mem_orderIdealOfPartition_iff {N : ℕ} {p : Nat.Partition N} {α : Fin 2 →₀ ℕ} :
    α ∈ orderIdealOfPartition p ↔ (α 0, α 1) ∈ YoungDiagram.ofPartition p := Iff.rfl

/-- Every partition `p : Nat.Partition N` of a positive integer `0 < N` defines a nonempty finite
order ideal in `Fin 2 →₀ ℕ`. -/
theorem nonempty_orderIdealOfPartition {N : ℕ} (hN : 0 < N) (p : Nat.Partition N) :
    (orderIdealOfPartition p : Set (Fin 2 →₀ ℕ)).Nonempty := by
  rw [orderIdealOfPartition_def, nonempty_orderIdealOfYoungDiagram_iff]
  intro hbot
  have hcard : (YoungDiagram.ofPartition p).card = N := YoungDiagram.card_ofPartition p
  rw [hbot] at hcard; exact hN.ne hcard

/-- Reconstructs the `YoungDiagram` encoding a finite two-variable order ideal
`O : LowerSet (Fin 2 →₀ ℕ)`. -/
noncomputable def youngDiagramOfFiniteOrderIdeal (O : LowerSet (Fin 2 →₀ ℕ))
    (hO : (O : Set (Fin 2 →₀ ℕ)).Finite) : YoungDiagram where
  cells := (hO.preimage pairExpOrderIso.injective.injOn).toFinset
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi, hj⟩ hmem
    simp only [Set.Finite.coe_toFinset, Set.mem_preimage, SetLike.mem_coe,
      pairExpOrderIso_apply] at hmem ⊢
    exact O.lower (pairExp_le_pairExp_iff.mpr ⟨hi, hj⟩) hmem

/-- A cell `(i, j)` lies in `youngDiagramOfFiniteOrderIdeal O hO` if and only if
`pairExp i j ∈ O`. -/
@[simp, grind =]
theorem mem_youngDiagramOfFiniteOrderIdeal_iff {O : LowerSet (Fin 2 →₀ ℕ)}
    {hO : (O : Set (Fin 2 →₀ ℕ)).Finite} {c : ℕ × ℕ} :
    c ∈ youngDiagramOfFiniteOrderIdeal O hO ↔ pairExp c.1 c.2 ∈ O := by
  change c ∈ (hO.preimage pairExpOrderIso.injective.injOn).toFinset ↔ _
  simp

/-- Encoding `youngDiagramOfFiniteOrderIdeal O hO` back as an order ideal recovers `O`. -/
@[simp]
theorem orderIdealOfYoungDiagram_youngDiagramOfFiniteOrderIdeal (O : LowerSet (Fin 2 →₀ ℕ))
    (hO : (O : Set (Fin 2 →₀ ℕ)).Finite) :
    orderIdealOfYoungDiagram (youngDiagramOfFiniteOrderIdeal O hO) = O := by
  ext α
  simp only [SetLike.mem_coe, mem_orderIdealOfYoungDiagram_iff,
    mem_youngDiagramOfFiniteOrderIdeal_iff, ← eq_pairExp α]

/-- Taking `youngDiagramOfFiniteOrderIdeal` of `orderIdealOfYoungDiagram μ` recovers `μ`. -/
@[simp]
theorem youngDiagramOfFiniteOrderIdeal_orderIdealOfYoungDiagram (μ : YoungDiagram) :
    youngDiagramOfFiniteOrderIdeal (orderIdealOfYoungDiagram μ)
      (finite_orderIdealOfYoungDiagram μ) = μ := by
  ext ⟨i, j⟩; simp

/-- Order isomorphism between `YoungDiagram` and finite order ideals in `Fin 2 →₀ ℕ`. -/
noncomputable def youngDiagramOrderIsoFiniteOrderIdeal :
    YoungDiagram ≃o {O : LowerSet (Fin 2 →₀ ℕ) // (O : Set (Fin 2 →₀ ℕ)).Finite} where
  toFun μ := ⟨orderIdealOfYoungDiagram μ, finite_orderIdealOfYoungDiagram μ⟩
  invFun O := youngDiagramOfFiniteOrderIdeal O.1 O.2
  left_inv := youngDiagramOfFiniteOrderIdeal_orderIdealOfYoungDiagram
  right_inv O := Subtype.ext (orderIdealOfYoungDiagram_youngDiagramOfFiniteOrderIdeal O.1 O.2)
  map_rel_iff' := by
    intro μ ν
    refine ⟨fun h c hc ↦ ?_, fun h α hα ↦ h hα⟩
    have hpair : pairExp c.1 c.2 ∈ orderIdealOfYoungDiagram μ := by simpa using hc
    simpa using h hpair

/-- Forward coercion of `youngDiagramOrderIsoFiniteOrderIdeal`. -/
@[simp]
theorem youngDiagramOrderIsoFiniteOrderIdeal_apply (μ : YoungDiagram) :
    (youngDiagramOrderIsoFiniteOrderIdeal μ : LowerSet (Fin 2 →₀ ℕ)) =
      orderIdealOfYoungDiagram μ := (rfl)

/-- Inverse evaluation of `youngDiagramOrderIsoFiniteOrderIdeal`. -/
@[simp]
theorem youngDiagramOrderIsoFiniteOrderIdeal_symm_apply
    (O : {O : LowerSet (Fin 2 →₀ ℕ) // (O : Set (Fin 2 →₀ ℕ)).Finite}) :
    youngDiagramOrderIsoFiniteOrderIdeal.symm O = youngDiagramOfFiniteOrderIdeal O.1 O.2 := (rfl)

/-- For every nonempty `YoungDiagram` `μ ≠ ⊥`, the upper-right corner
`pairExp (μ.colLen 0 - 1) (μ.rowLen 0 - 1)` is the least exponent `u : Fin 2 →₀ ℕ` whose principal
rectangle `Set.Iic u` contains `orderIdealOfYoungDiagram μ`. -/
theorem isLeast_boundingRectangle_orderIdealOfYoungDiagram {μ : YoungDiagram} (hμ : μ ≠ ⊥) :
    IsLeast {u : Fin 2 →₀ ℕ | (orderIdealOfYoungDiagram μ : Set (Fin 2 →₀ ℕ)) ⊆ Set.Iic u}
      (pairExp (μ.colLen 0 - 1) (μ.rowLen 0 - 1)) := by
  have hm : 1 ≤ μ.colLen 0 := colLen_zero_pos_of_ne_bot hμ
  have hr : 1 ≤ μ.rowLen 0 := rowLen_zero_pos_of_ne_bot hμ
  refine ⟨fun α hα ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨h0, h1⟩ := mem_orderIdealOfYoungDiagram_iff_lt.mp hα
    have h1' : α 1 < μ.rowLen 0 := lt_of_lt_of_le h1 (μ.rowLen_anti 0 (α 0) (Nat.zero_le _))
    rw [Set.mem_Iic, eq_pairExp α, pairExp_le_pairExp_iff]; omega
  · have hmem_col : pairExp (μ.colLen 0 - 1) 0 ∈ orderIdealOfYoungDiagram μ := by
      rw [pairExp_mem_orderIdealOfYoungDiagram_iff, μ.mem_iff_lt_colLen]; omega
    have hmem_row : pairExp 0 (μ.rowLen 0 - 1) ∈ orderIdealOfYoungDiagram μ := by
      rw [pairExp_mem_orderIdealOfYoungDiagram_iff, μ.mem_iff_lt_rowLen]; omega
    rw [eq_pairExp u, pairExp_le_pairExp_iff]
    exact ⟨by simpa using (hu hmem_col) 0, by simpa using (hu hmem_row) 1⟩

/-- The `YoungDiagram` with row lengths `[3, 1, 1]`, encoding the five-element order ideal
`ex311OrderIdeal = {1, x_1, x_1^2, x_2, x_2^2}`. -/
def ex311YoungDiagram : YoungDiagram := YoungDiagram.ofRowLens [3, 1, 1] (by decide)

/-- Explicit definition of `ex311YoungDiagram`. -/
theorem ex311YoungDiagram_def :
    ex311YoungDiagram = YoungDiagram.ofRowLens [3, 1, 1] (by decide) := (rfl)

/-- `ex311YoungDiagram` encodes `ex311OrderIdeal`. -/
theorem orderIdealOfYoungDiagram_ex311YoungDiagram :
    orderIdealOfYoungDiagram ex311YoungDiagram = ex311OrderIdeal := by
  ext α
  simp only [SetLike.mem_coe, mem_orderIdealOfYoungDiagram_iff, ex311YoungDiagram_def,
    YoungDiagram.mem_ofRowLens, mem_ex311OrderIdeal_iff]
  generalize α 0 = i, α 1 = j
  change (∃ h : i < ([3, 1, 1] : List ℕ).length, j < [3, 1, 1][i]) ↔
    (i ≤ 2 ∧ j = 0) ∨ (i = 0 ∧ j ≤ 2)
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun h ↦ ?_⟩
  · match i, h0 with
    | 0, _ => have hj : j < 3 := h1; exact Or.inr ⟨rfl, by omega⟩
    | 1, _ => have hj : j < 1 := h1; exact Or.inl ⟨by decide, by omega⟩
    | 2, _ => have hj : j < 1 := h1; exact Or.inl ⟨by decide, by omega⟩
  · rcases h with ⟨h0, rfl⟩ | ⟨rfl, h1⟩
    · have h0lt : i < 3 := by omega
      refine ⟨h0lt, ?_⟩
      match i, h0lt with
      | 0, _ | 1, _ | 2, _ => simp
    · exact ⟨by decide, by change j < 3; omega⟩

/-- First column length of `ex311YoungDiagram` (`m = 3`). -/
@[simp]
theorem colLen_zero_ex311YoungDiagram : ex311YoungDiagram.colLen 0 = 3 := by
  rw [← YoungDiagram.length_rowLens, ex311YoungDiagram_def,
    YoungDiagram.rowLens_length_ofRowLens (by decide)]; rfl

/-- First row length of `ex311YoungDiagram` (`r_0 = 3`). -/
@[simp]
theorem rowLen_zero_ex311YoungDiagram : ex311YoungDiagram.rowLen 0 = 3 := by
  rw [ex311YoungDiagram_def]; exact YoungDiagram.rowLen_ofRowLens ⟨0, by decide⟩

/-- The minimal bounding rectangle of `ex311OrderIdeal` has upper-right corner `pairExp 2 2`. -/
theorem isLeast_boundingRectangle_ex311OrderIdeal :
    IsLeast {u : Fin 2 →₀ ℕ | (ex311OrderIdeal : Set (Fin 2 →₀ ℕ)) ⊆ Set.Iic u}
      (pairExp 2 2) := by
  have hne : ex311YoungDiagram ≠ ⊥ := by
    rw [← nonempty_orderIdealOfYoungDiagram_iff, orderIdealOfYoungDiagram_ex311YoungDiagram]
    exact nonempty_ex311OrderIdeal
  simpa [orderIdealOfYoungDiagram_ex311YoungDiagram] using
    isLeast_boundingRectangle_orderIdealOfYoungDiagram hne

/-! ### 3. Grid Manipulation Step and Linear Border-Index Growth Outside the Bounding Rectangle -/

/-- Arithmetic `2 × 2` grid step: if `c = 1 + min b (a + 1)` and `b ≤ a + 1`, then `c = b + 1`. -/
theorem eq_add_one_of_eq_one_add_min_of_le {a b c : ℕ}
    (hc : c = 1 + min b (a + 1)) (hb : b ≤ a + 1) : c = b + 1 := by omega

/-- Concrete witness `(a, b, c) = (0, 2, 2)` satisfying `c = 1 + min b (a + 1)` and `c ≤ a + 2`
while `c ≠ b + 1`. -/
theorem exists_counterexample_eq_one_add_min_le_add_two :
    (2 : ℕ) = 1 + min 2 (0 + 1) ∧ 2 ≤ 0 + 2 ∧ 2 ≠ 2 + 1 := by decide

/-- Negation of the universal `2 × 2` grid implication when the column bound `b ≤ a + 1` is
replaced by `c ≤ a + 2`. -/
theorem not_forall_eq_add_one_of_eq_one_add_min_of_le_add_two :
    ¬ ∀ a b c : ℕ, c = 1 + min b (a + 1) → c ≤ a + 2 → c = b + 1 := by
  intro h; have hbad := h 0 2 2 rfl (by decide); omega

private lemma borderIndex_pairExp_succ_left_of_le {μ : YoungDiagram} (hμ : μ ≠ ⊥) {i : ℕ}
    (hi : μ.colLen 0 ≤ i) (j : ℕ) :
    (orderIdealOfYoungDiagram μ).borderIndex (pairExp (i + 1) j) =
      (orderIdealOfYoungDiagram μ).borderIndex (pairExp i j) + 1 := by
  have hne := nonempty_orderIdealOfYoungDiagram_iff.mpr hμ
  have hnot : ∀ q : ℕ, pairExp (i + 1) q ∉ orderIdealOfYoungDiagram μ := fun q hmem ↦ by
    have hlt := (mem_orderIdealOfYoungDiagram_iff_lt.mp hmem).1
    simp only [pairExp_zero_apply] at hlt; omega
  induction j with
  | zero => rw [borderIndex_pairExp_succ_zero_of_notMem hne (hnot 0), add_comm]
  | succ j ih =>
    have hrec := borderIndex_pairExp_succ_succ_of_notMem hne (hnot (j + 1))
    rw [ih] at hrec
    have hsub := kehrein_borderIndex_add_le hne (pairExp 0 1) (pairExp i j)
    rw [pairExp_add, zero_add, add_comm 1 j, degree_pairExp, zero_add, add_comm 1] at hsub
    exact eq_add_one_of_eq_one_add_min_of_le hrec hsub

/-- Horizontal linear growth of `borderIndex` for `μ.colLen 0 ≤ i`: shifting the first coordinate
by `k` adds `k` to `(orderIdealOfYoungDiagram μ).borderIndex`. -/
theorem borderIndex_pairExp_add_left_of_le {μ : YoungDiagram} (hμ : μ ≠ ⊥) {i : ℕ}
    (hi : μ.colLen 0 ≤ i) (j k : ℕ) :
    (orderIdealOfYoungDiagram μ).borderIndex (pairExp (i + k) j) =
      (orderIdealOfYoungDiagram μ).borderIndex (pairExp i j) + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hik : μ.colLen 0 ≤ i + k := hi.trans (Nat.le_add_right i k)
    rw [← add_assoc, borderIndex_pairExp_succ_left_of_le hμ hik j, ih, add_assoc]

/-- Horizontal linear growth of `borderIndex` strictly to the right of the bounding rectangle
(`μ.colLen 0 - 1 < i`). -/
theorem borderIndex_pairExp_add_left_of_gt {μ : YoungDiagram} (hμ : μ ≠ ⊥) {i : ℕ}
    (hi : μ.colLen 0 - 1 < i) (j k : ℕ) :
    (orderIdealOfYoungDiagram μ).borderIndex (pairExp (i + k) j) =
      (orderIdealOfYoungDiagram μ).borderIndex (pairExp i j) + k := by
  have hm : 1 ≤ μ.colLen 0 := colLen_zero_pos_of_ne_bot hμ
  exact borderIndex_pairExp_add_left_of_le hμ (by omega) j k

private lemma borderIndex_pairExp_succ_right_of_le {μ : YoungDiagram} (hμ : μ ≠ ⊥) {j : ℕ}
    (hj : μ.rowLen 0 ≤ j) (i : ℕ) :
    (orderIdealOfYoungDiagram μ).borderIndex (pairExp i (j + 1)) =
      (orderIdealOfYoungDiagram μ).borderIndex (pairExp i j) + 1 := by
  have hne := nonempty_orderIdealOfYoungDiagram_iff.mpr hμ
  have hnot : ∀ p : ℕ, pairExp p (j + 1) ∉ orderIdealOfYoungDiagram μ := fun p hmem ↦ by
    have hlt := (mem_orderIdealOfYoungDiagram_iff_lt.mp hmem).2
    simp only [pairExp_zero_apply, pairExp_one_apply] at hlt
    have hanti := μ.rowLen_anti 0 p (Nat.zero_le p); omega
  induction i with
  | zero => rw [borderIndex_pairExp_zero_succ_of_notMem hne (hnot 0), add_comm]
  | succ i ih =>
    have hrec := borderIndex_pairExp_succ_succ_of_notMem hne (hnot (i + 1))
    rw [min_comm, ih] at hrec
    have hsub := kehrein_borderIndex_add_le hne (pairExp 1 0) (pairExp i j)
    rw [pairExp_add, add_comm 1 i, zero_add, degree_pairExp, add_zero, add_comm 1] at hsub
    exact eq_add_one_of_eq_one_add_min_of_le hrec hsub

/-- Vertical linear growth of `borderIndex` for `μ.rowLen 0 ≤ j`: shifting the second coordinate
by `k` adds `k` to `(orderIdealOfYoungDiagram μ).borderIndex`. -/
theorem borderIndex_pairExp_add_right_of_le {μ : YoungDiagram} (hμ : μ ≠ ⊥) {j : ℕ}
    (hj : μ.rowLen 0 ≤ j) (i k : ℕ) :
    (orderIdealOfYoungDiagram μ).borderIndex (pairExp i (j + k)) =
      (orderIdealOfYoungDiagram μ).borderIndex (pairExp i j) + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hjk : μ.rowLen 0 ≤ j + k := hj.trans (Nat.le_add_right j k)
    rw [← add_assoc, borderIndex_pairExp_succ_right_of_le hμ hjk i, ih, add_assoc]

/-- Vertical linear growth of `borderIndex` strictly above the bounding rectangle
(`μ.rowLen 0 - 1 < j`). -/
theorem borderIndex_pairExp_add_right_of_gt {μ : YoungDiagram} (hμ : μ ≠ ⊥) {j : ℕ}
    (hj : μ.rowLen 0 - 1 < j) (i k : ℕ) :
    (orderIdealOfYoungDiagram μ).borderIndex (pairExp i (j + k)) =
      (orderIdealOfYoungDiagram μ).borderIndex (pairExp i j) + k := by
  have hr : 1 ≤ μ.rowLen 0 := rowLen_zero_pos_of_ne_bot hμ
  exact borderIndex_pairExp_add_right_of_le hμ (by omega) i k

/-- Combined two-directional linear growth of `borderIndex` when both `μ.colLen 0 - 1 < i` and
`μ.rowLen 0 - 1 < j`. -/
theorem borderIndex_pairExp_add_add_of_gt {μ : YoungDiagram} (hμ : μ ≠ ⊥) {i j : ℕ}
    (hi : μ.colLen 0 - 1 < i) (hj : μ.rowLen 0 - 1 < j) (k ℓ : ℕ) :
    (orderIdealOfYoungDiagram μ).borderIndex (pairExp (i + k) (j + ℓ)) =
      (orderIdealOfYoungDiagram μ).borderIndex (pairExp i j) + k + ℓ := by
  rw [borderIndex_pairExp_add_left_of_gt hμ hi (j + ℓ) k,
    borderIndex_pairExp_add_right_of_gt hμ hj i ℓ]; omega

end Papers.arxiv_0710_5415
