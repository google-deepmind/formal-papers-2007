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

public import PaperLib.RingTheory.Groebner.RiquierCone
public import Papers.arxiv_0710_5415.YoungEncoding

/-!
# Bounding Boxes, Linear Border-Index Growth, and Free Directions in Higher Dimensions

This module formalizes Subsection 2.2 (Definitions 19 and 21, Lemma 20, and the closed-border vs.
expanded-bounding-box geometry underlying Example 18 and Theorem 22) of Jan Snellman,
*Generating functions for borders* (`arXiv:0710.5415`, 2025-03-02 source revision), built on the
canonical bounding-box and free-direction API in `PaperLib.RingTheory.Groebner.RiquierCone`
(`LowerSet.extremeCorner`, `LowerSet.boundingBox`, `LowerSet.expandedBoundingBox`, and
`LowerSet.freeDirections`) and the two-dimensional Young-diagram encoding in
`Papers.arxiv_0710_5415.YoungEncoding`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_0710_5415.isLeast_boundingBox_orderIdeal`,
  `Papers.arxiv_0710_5415.boundingBox_le_Iic_iff`,
  `Papers.arxiv_0710_5415.extremeCorner_orderIdealOfYoungDiagram`,
  `Papers.arxiv_0710_5415.extremeCorner_ex311OrderIdeal`,
  `Papers.arxiv_0710_5415.boundingBox_ex311OrderIdeal`: minimality of `O.extremeCorner` and
  `O.boundingBox = LowerSet.Iic O.extremeCorner` among principal boxes containing a nonempty
  finite order ideal `O`, together with explicit evaluation on Young-diagram ideals and
  `ex311OrderIdeal`.
* `Papers.arxiv_0710_5415.borderIndex_add_eq_of_extremeCorner_le`,
  `Papers.arxiv_0710_5415.borderIndex_add_eq_of_extremeCorner_lt`,
  `Papers.arxiv_0710_5415.borderIndex_add_nsmul_single_of_extremeCorner_lt`,
  `Papers.arxiv_0710_5415.borderIndex_add_single_of_extremeCorner_lt`,
  `Papers.arxiv_0710_5415.borderIndex_add_eq_of_mem_expandedBoundingBox`: linear growth of
  `O.borderIndex` along coordinates on or strictly outside `O.boundingBox`, single-variable ray
  shifts `α + r • Finsupp.single i 1`, and free directions of `O.expandedBoundingBox`.
* `Papers.arxiv_0710_5415.finite_closedBorder_of_finite`,
  `Papers.arxiv_0710_5415.finite_closedBorder_boundingBox`,
  `Papers.arxiv_0710_5415.closedBorder_boundingBox_le_expandedBoundingBox`,
  `Papers.arxiv_0710_5415.closedBorder_boundingBox_eq_expandedBoundingBox_of_le_one`,
  `Papers.arxiv_0710_5415.notMem_closedBorder_boundingBox_outerCorner_of_two_le`,
  `Papers.arxiv_0710_5415.freeDirections_closedBorder_boundingBox_eq_univ`,
  `Papers.arxiv_0710_5415.freeDirections_closedBorder_boundingBox_eq_empty_of_mem_boundingBox`,
  `Papers.arxiv_0710_5415.freeDirections_ex311_border_eq_univ`,
  `Papers.arxiv_0710_5415.freeDirections_closedBorder_ex311_eq_univ`: finiteness, containment,
  low-dimensional coincidence (`n ≤ 1`), higher-dimensional outer-corner separation (`2 ≤ n`),
  and free-direction behavior on `O.boundingBox.closedBorder` and `ex311OrderIdeal`.

## Source correspondence

* `border.tex` (arXiv:0710.5415, 2025-03-02 source revision):
  * Definition 19 (lines 598–604): `LowerSet.extremeCorner` and `LowerSet.boundingBox` (from
    `PaperLib.RingTheory.Groebner.RiquierCone`),
    `Papers.arxiv_0710_5415.isLeast_boundingBox_orderIdeal`,
    `Papers.arxiv_0710_5415.boundingBox_le_Iic_iff`,
    `Papers.arxiv_0710_5415.extremeCorner_orderIdealOfYoungDiagram`,
    `Papers.arxiv_0710_5415.extremeCorner_ex311OrderIdeal`,
    `Papers.arxiv_0710_5415.boundingBox_ex311OrderIdeal`.
  * Lemma 20 (`\label{lemma:increaseGeneral}`,
    lines 606–684): `Papers.arxiv_0710_5415.borderIndex_add_eq_of_extremeCorner_le`,
    `Papers.arxiv_0710_5415.borderIndex_add_eq_of_extremeCorner_lt`,
    `Papers.arxiv_0710_5415.borderIndex_add_nsmul_single_of_extremeCorner_lt`,
    `Papers.arxiv_0710_5415.borderIndex_add_single_of_extremeCorner_lt`,
    `Papers.arxiv_0710_5415.borderIndex_add_eq_of_mem_expandedBoundingBox`.
  * Definition 21 (`\label{eq:7}`, lines 688–699), Example 18 (`\label{ex:311cont}`,
    lines 551–556), and Theorem 22 (`\label{thm:IndGenForm}`, lines 702–713):
    `LowerSet.freeDirections` and `LowerSet.expandedBoundingBox` (from
    `PaperLib.RingTheory.Groebner.RiquierCone`),
    `Papers.arxiv_0710_5415.finite_closedBorder_of_finite`,
    `Papers.arxiv_0710_5415.finite_closedBorder_boundingBox`,
    `Papers.arxiv_0710_5415.closedBorder_boundingBox_le_expandedBoundingBox`,
    `Papers.arxiv_0710_5415.closedBorder_boundingBox_eq_expandedBoundingBox_of_le_one`,
    `Papers.arxiv_0710_5415.notMem_closedBorder_boundingBox_outerCorner_of_two_le`,
    `Papers.arxiv_0710_5415.freeDirections_closedBorder_boundingBox_eq_univ`,
    `freeDirections_closedBorder_boundingBox_eq_empty_of_mem_boundingBox`,
    `Papers.arxiv_0710_5415.freeDirections_ex311_border_eq_univ`,
    `Papers.arxiv_0710_5415.freeDirections_closedBorder_ex311_eq_univ`.

## Formalization Notes

* In `border.tex` (arXiv:0710.5415, 2025-03-02 source revision,
  Section 2.2, Theorem 22 `\label{thm:IndGenForm}`, lines 702–713), the generating-function sum
  is indexed by `u \in \overline{\partial B}` (`O.boundingBox.closedBorder`) with free-direction
  set `f(u) = \mathrm{free}_{\overline{\partial B}}(u)`. For `n \ge 2`,
  `O.boundingBox.closedBorder` omits the outer corner `(m_1 + 1, \dots, m_n + 1)`
  (`Papers.arxiv_0710_5415.notMem_closedBorder_boundingBox_outerCorner_of_two_le`) and assigns
  full free-direction set `Finset.univ` to all `n` distinct border points
  `O.extremeCorner + Finsupp.single k 1`
  (`Papers.arxiv_0710_5415.freeDirections_closedBorder_boundingBox_eq_univ`), whereas
  `O.expandedBoundingBox` (`LowerSet.Iic (O.extremeCorner + 1)`) agrees with
  `O.boundingBox.closedBorder` for `n \le 1`
  (`Papers.arxiv_0710_5415.closedBorder_boundingBox_eq_expandedBoundingBox_of_le_one`) and
  partitions `T([n])` into disjoint admissible cones in every dimension.
* In the proof of Lemma 20 (`\label{lemma:increaseGeneral}`, line 683), the closing sentence
  invokes Remark 10, whose standalone `2 × 2` inequality summary omits the
  column subadditivity hypothesis; see
  `Papers.arxiv_0710_5415.exists_counterexample_eq_one_add_min_le_add_two` and
  `Papers.arxiv_0710_5415.eq_add_one_of_eq_one_add_min_of_le` in
  `Papers/arxiv_0710_5415/YoungEncoding.lean`.
-/

public section

namespace Papers.arxiv_0710_5415

/-! ### 1. Minimal Bounding Box and Extreme Corner (Definition 19) -/

section BoundingBox

/-- For every nonempty finite order ideal `O : LowerSet (Fin n →₀ ℕ)`, `O.extremeCorner` is
the least exponent `u : Fin n →₀ ℕ` whose principal box `Set.Iic u` contains `O`. -/
theorem isLeast_boundingBox_orderIdeal {n : ℕ} {O : LowerSet (Fin n →₀ ℕ)}
    (hO_ne : (O : Set (Fin n →₀ ℕ)).Nonempty) (hO_fin : (O : Set (Fin n →₀ ℕ)).Finite) :
    IsLeast {u : Fin n →₀ ℕ | (O : Set (Fin n →₀ ℕ)) ⊆ Set.Iic u} O.extremeCorner :=
  O.isLeast_boundingBox hO_ne hO_fin

/-- For a nonempty finite order ideal `O : LowerSet (Fin n →₀ ℕ)` and any `u : Fin n →₀ ℕ`,
`O.boundingBox ≤ LowerSet.Iic u` holds if and only if `O ≤ LowerSet.Iic u`. -/
theorem boundingBox_le_Iic_iff {n : ℕ} {O : LowerSet (Fin n →₀ ℕ)}
    (hO_ne : (O : Set (Fin n →₀ ℕ)).Nonempty) (hO_fin : (O : Set (Fin n →₀ ℕ)).Finite)
    (u : Fin n →₀ ℕ) :
    O.boundingBox ≤ LowerSet.Iic u ↔ O ≤ LowerSet.Iic u := by
  refine ⟨fun h ↦ (O.le_boundingBox_of_finite hO_fin).trans h, fun h α hα ↦ ?_⟩
  have hleast := (isLeast_boundingBox_orderIdeal hO_ne hO_fin).2 fun β hβ ↦ h hβ
  exact (LowerSet.mem_boundingBox_iff_le_extremeCorner.mp hα).trans hleast

/-- For `μ ≠ ⊥`, the extreme corner of `orderIdealOfYoungDiagram μ` is
`pairExp (μ.colLen 0 - 1) (μ.rowLen 0 - 1)`. -/
theorem extremeCorner_orderIdealOfYoungDiagram {μ : YoungDiagram} (hμ : μ ≠ ⊥) :
    (orderIdealOfYoungDiagram μ).extremeCorner =
      pairExp (μ.colLen 0 - 1) (μ.rowLen 0 - 1) := by
  let O := orderIdealOfYoungDiagram μ
  have hne : (O : Set (Fin 2 →₀ ℕ)).Nonempty := nonempty_orderIdealOfYoungDiagram_iff.mpr hμ
  have hfin : (O : Set (Fin 2 →₀ ℕ)).Finite := finite_orderIdealOfYoungDiagram μ
  have hleast := isLeast_boundingRectangle_orderIdealOfYoungDiagram hμ
  refine le_antisymm (fun i ↦ ?_) (hleast.2 fun _ hα ↦ O.le_extremeCorner_of_mem hfin hα)
  obtain ⟨α, hα, hαi⟩ := O.exists_mem_eq_extremeCorner_apply hne hfin i
  exact hαi ▸ hleast.1 hα i

/-- The extreme corner of `ex311OrderIdeal` is `pairExp 2 2`. -/
@[simp]
theorem extremeCorner_ex311OrderIdeal : ex311OrderIdeal.extremeCorner = pairExp 2 2 := by
  have hne : ex311YoungDiagram ≠ ⊥ := by
    rw [← nonempty_orderIdealOfYoungDiagram_iff, orderIdealOfYoungDiagram_ex311YoungDiagram]
    exact nonempty_ex311OrderIdeal
  simpa [orderIdealOfYoungDiagram_ex311YoungDiagram] using
    extremeCorner_orderIdealOfYoungDiagram hne

/-- The bounding box of `ex311OrderIdeal` is `LowerSet.Iic (pairExp 2 2)`. -/
@[simp]
theorem boundingBox_ex311OrderIdeal :
    ex311OrderIdeal.boundingBox = LowerSet.Iic (pairExp 2 2) := by
  rw [LowerSet.boundingBox_def, extremeCorner_ex311OrderIdeal]

end BoundingBox

/-! ### 2. Linear Growth of `borderIndex` Outside the Bounding Box (Lemma 20) -/

section LinearGrowth

/-- **Linear border-index growth on or outside the bounding box**: if `O` is nonempty and
finite, `O.extremeCorner i ≤ α i` for all `i ∈ S`, and `β ∈ termSet S`, then
`O.borderIndex (α + β) = O.borderIndex α + β.degree`. -/
theorem borderIndex_add_eq_of_extremeCorner_le {n : ℕ} {O : LowerSet (Fin n →₀ ℕ)}
    (hO_ne : (O : Set (Fin n →₀ ℕ)).Nonempty) (hO_fin : (O : Set (Fin n →₀ ℕ)).Finite)
    {S : Finset (Fin n)} {α β : Fin n →₀ ℕ}
    (hα : ∀ i ∈ S, O.extremeCorner i ≤ α i) (hβ : β ∈ termSet S) :
    O.borderIndex (α + β) = O.borderIndex α + β.degree := by
  have hset : {γ : Fin n →₀ ℕ | γ ∈ O ∧ γ ≤ α + β} = {γ : Fin n →₀ ℕ | γ ∈ O ∧ γ ≤ α} := by
    ext γ
    refine ⟨fun ⟨hγO, hle⟩ ↦ ⟨hγO, fun i ↦ ?_⟩, fun ⟨hγO, hle⟩ ↦ ⟨hγO, hle.trans le_self_add⟩⟩
    by_cases hi : i ∈ S
    · exact (O.le_extremeCorner_of_mem hO_fin hγO i).trans (hα i hi)
    · have hi' := hle i; simpa [mem_termSet_iff.mp hβ i hi] using hi'
  rw [O.borderIndex_eq_degree_sub_sSup hO_ne (α + β), O.borderIndex_eq_degree_sub_sSup hO_ne α,
    hset, map_add]
  obtain ⟨γ₀, ⟨_, hγ₀α⟩, hsup⟩ :=
    Nat.sSup_mem ((O.nonempty_mem_and_le hO_ne α).image Finsupp.degree)
      ((O.finite_mem_and_le α).image Finsupp.degree).bddAbove
  have hM_le : sSup (Finsupp.degree '' {γ : Fin n →₀ ℕ | γ ∈ O ∧ γ ≤ α}) ≤ α.degree := by
    rw [← hsup]; exact Finsupp.degree_mono hγ₀α
  omega

/-- **Linear border-index growth strictly outside the bounding box**: if `O` is nonempty and
finite, `O.extremeCorner i < α i` for all `i ∈ S`, and `β i = 0` for all `i ∉ S`, then
`O.borderIndex (α + β) = O.borderIndex α + β.degree`. -/
theorem borderIndex_add_eq_of_extremeCorner_lt {n : ℕ} {O : LowerSet (Fin n →₀ ℕ)}
    (hO_ne : (O : Set (Fin n →₀ ℕ)).Nonempty) (hO_fin : (O : Set (Fin n →₀ ℕ)).Finite)
    {S : Finset (Fin n)} {α β : Fin n →₀ ℕ}
    (hα : ∀ i ∈ S, O.extremeCorner i < α i) (hβ : ∀ i ∉ S, β i = 0) :
    O.borderIndex (α + β) = O.borderIndex α + β.degree :=
  borderIndex_add_eq_of_extremeCorner_le hO_ne hO_fin
    (fun i hi ↦ (hα i hi).le) (mem_termSet_iff.mpr hβ)

/-- **Single-coordinate linear border-index growth**: if `O` is nonempty and finite and
`O.extremeCorner i < α i`, then `O.borderIndex (α + r • Finsupp.single i 1) =
O.borderIndex α + r` for every `r : ℕ`. -/
theorem borderIndex_add_nsmul_single_of_extremeCorner_lt {n : ℕ} {O : LowerSet (Fin n →₀ ℕ)}
    (hO_ne : (O : Set (Fin n →₀ ℕ)).Nonempty) (hO_fin : (O : Set (Fin n →₀ ℕ)).Finite)
    {i : Fin n} {α : Fin n →₀ ℕ} (hα : O.extremeCorner i < α i) (r : ℕ) :
    O.borderIndex (α + r • Finsupp.single i 1) = O.borderIndex α + r := by
  have hdeg : (r • Finsupp.single i 1).degree = r := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.degree_single]
  rw [borderIndex_add_eq_of_extremeCorner_lt hO_ne hO_fin (S := {i})
    (fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; exact hα)
    (fun j hj ↦ by
      rw [Finset.mem_singleton] at hj
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hj, smul_zero]), hdeg]

/-- Single-step (`r = 1`) specialization of
`borderIndex_add_nsmul_single_of_extremeCorner_lt`. -/
theorem borderIndex_add_single_of_extremeCorner_lt {n : ℕ} {O : LowerSet (Fin n →₀ ℕ)}
    (hO_ne : (O : Set (Fin n →₀ ℕ)).Nonempty) (hO_fin : (O : Set (Fin n →₀ ℕ)).Finite)
    {i : Fin n} {α : Fin n →₀ ℕ} (hα : O.extremeCorner i < α i) :
    O.borderIndex (α + Finsupp.single i 1) = O.borderIndex α + 1 := by
  simpa using borderIndex_add_nsmul_single_of_extremeCorner_lt hO_ne hO_fin hα 1

/-- Along the free directions `O.expandedBoundingBox.freeDirections u` of any exponent
`u ∈ O.expandedBoundingBox`, `O.borderIndex` grows linearly by `β.degree`. -/
theorem borderIndex_add_eq_of_mem_expandedBoundingBox {n : ℕ} {O : LowerSet (Fin n →₀ ℕ)}
    (hO_ne : (O : Set (Fin n →₀ ℕ)).Nonempty) (hO_fin : (O : Set (Fin n →₀ ℕ)).Finite)
    {u β : Fin n →₀ ℕ} (hu : u ∈ O.expandedBoundingBox)
    (hβ : β ∈ termSet (O.expandedBoundingBox.freeDirections u)) :
    O.borderIndex (u + β) = O.borderIndex u + β.degree :=
  borderIndex_add_eq_of_extremeCorner_lt hO_ne hO_fin
    (fun i hi ↦ by
      rw [(O.mem_freeDirections_expandedBoundingBox_iff hu).mp hi]
      exact Nat.lt_succ_self _)
    (mem_termSet_iff.mp hβ)

end LinearGrowth

/-! ### 3. Closed Border of the Bounding Box and Free Directions (Definition 21) -/

section ClosedBorderGeometry

/-- The closed border `C.closedBorder` of any finite order ideal `C` is finite. -/
theorem finite_closedBorder_of_finite {n : ℕ} {C : LowerSet (Fin n →₀ ℕ)}
    (hC : (C : Set (Fin n →₀ ℕ)).Finite) : (C.closedBorder : Set (Fin n →₀ ℕ)).Finite := by
  have hslice : (Finsupp.degreeSlice (Set.univ : Set (Fin n)) 1).Finite :=
    (Set.finite_range (fun i : Fin n ↦ Finsupp.single i (1 : ℕ))).subset fun _ hα ↦
      (Finsupp.mem_degreeSlice_univ_one_iff.mp hα).imp fun _ h ↦ h.symm
  refine ((hslice.add hC).union hC).subset fun α hα ↦ ?_
  rw [LowerSet.closedBorder_def] at hα
  exact hα

/-- `O.boundingBox.closedBorder` is finite for every `O : LowerSet (Fin n →₀ ℕ)`. -/
theorem finite_closedBorder_boundingBox {n : ℕ} (O : LowerSet (Fin n →₀ ℕ)) :
    (O.boundingBox.closedBorder : Set (Fin n →₀ ℕ)).Finite :=
  finite_closedBorder_of_finite O.finite_boundingBox

/-- `O.boundingBox.closedBorder ≤ O.expandedBoundingBox` in every dimension. -/
theorem closedBorder_boundingBox_le_expandedBoundingBox {n : ℕ} (O : LowerSet (Fin n →₀ ℕ)) :
    O.boundingBox.closedBorder ≤ O.expandedBoundingBox := by
  intro α hα
  rcases LowerSet.mem_closedBorder_iff.mp hα with hbox | ⟨i, β, hβ, rfl⟩
  · exact O.boundingBox_le_expandedBoundingBox hbox
  · refine LowerSet.mem_expandedBoundingBox_iff.mpr fun j ↦ ?_
    have hβj := LowerSet.mem_boundingBox_iff.mp hβ j
    by_cases hji : j = i
    · subst hji; simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
    · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, zero_add]; omega

/-- In dimensions `0` and `1` (`n ≤ 1`), `O.boundingBox.closedBorder = O.expandedBoundingBox`. -/
theorem closedBorder_boundingBox_eq_expandedBoundingBox_of_le_one {n : ℕ} (hn : n ≤ 1)
    (O : LowerSet (Fin n →₀ ℕ)) : O.boundingBox.closedBorder = O.expandedBoundingBox := by
  refine le_antisymm (closedBorder_boundingBox_le_expandedBoundingBox O) fun u hu ↦ ?_
  by_cases hbox : u ∈ O.boundingBox
  · exact O.boundingBox.le_closedBorder hbox
  · rw [LowerSet.mem_boundingBox_iff] at hbox; push Not at hbox; obtain ⟨i₀, hi₀⟩ := hbox
    have hall_eq : ∀ j : Fin n, j = i₀ := fun j ↦ Fin.ext (by omega)
    have hui₀ : u i₀ = O.extremeCorner i₀ + 1 := by
      have h := LowerSet.mem_expandedBoundingBox_iff.mp hu i₀; omega
    have hle : Finsupp.single i₀ 1 ≤ u := Finsupp.single_le_iff.mpr (by omega)
    have hsub : u - Finsupp.single i₀ 1 ∈ O.boundingBox :=
      LowerSet.mem_boundingBox_iff.mpr fun j ↦ by
        rw [hall_eq j, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    exact LowerSet.mem_closedBorder_iff.mpr
      (Or.inr ⟨i₀, u - Finsupp.single i₀ 1, hsub, add_tsub_cancel_of_le hle⟩)

/-- In dimension `n ≥ 2`, the outer corner `fun i ↦ O.extremeCorner i + 1` lies in
`O.expandedBoundingBox \ O.boundingBox.closedBorder`. -/
theorem notMem_closedBorder_boundingBox_outerCorner_of_two_le {n : ℕ} (hn : 2 ≤ n)
    (O : LowerSet (Fin n →₀ ℕ)) :
    let u := Finsupp.equivFunOnFinite.symm (fun i : Fin n ↦ O.extremeCorner i + 1)
    u ∈ O.expandedBoundingBox ∧ u ∉ O.boundingBox.closedBorder := by
  intro u
  refine ⟨LowerSet.mem_expandedBoundingBox_iff.mpr fun i ↦ by simp [u], fun hcb ↦ ?_⟩
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hne01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  rcases LowerSet.mem_closedBorder_iff.mp hcb with hbox | ⟨k, β, hβ, hsum⟩
  · have h0 := LowerSet.mem_boundingBox_iff.mp hbox i₀
    simp only [u, Finsupp.equivFunOnFinite_symm_apply_apply] at h0; omega
  · by_cases hk0 : k = i₀
    · have h1 := congrArg (fun f : Fin n →₀ ℕ ↦ f i₁) hsum
      have hβ1 := LowerSet.mem_boundingBox_iff.mp hβ i₁
      simp only [u, hk0, Finsupp.add_apply, Finsupp.single_eq_of_ne hne01.symm, zero_add,
        Finsupp.equivFunOnFinite_symm_apply_apply] at h1; omega
    · have h0 := congrArg (fun f : Fin n →₀ ℕ ↦ f i₀) hsum
      have hβ0 := LowerSet.mem_boundingBox_iff.mp hβ i₀
      simp only [u, Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hk0), zero_add,
        Finsupp.equivFunOnFinite_symm_apply_apply] at h0; omega

/-- Every `O.extremeCorner + Finsupp.single k 1` lies in `O.boundingBox.closedBorder` and has
full free-direction set `Finset.univ` relative to `O.boundingBox.closedBorder`. -/
theorem freeDirections_closedBorder_boundingBox_eq_univ {n : ℕ} (O : LowerSet (Fin n →₀ ℕ))
    (k : Fin n) : O.extremeCorner + Finsupp.single k 1 ∈ O.boundingBox.closedBorder ∧
      O.boundingBox.closedBorder.freeDirections (O.extremeCorner + Finsupp.single k 1) =
        Finset.univ := by
  have hmem : O.extremeCorner + Finsupp.single k 1 ∈ O.boundingBox.closedBorder :=
    LowerSet.mem_closedBorder_iff.mpr (Or.inr
      ⟨k, O.extremeCorner, LowerSet.mem_boundingBox_iff_le_extremeCorner.mpr le_rfl,
        add_comm _ _⟩)
  refine ⟨hmem, Finset.eq_univ_iff_forall.mpr fun i ↦ ?_⟩
  rw [LowerSet.mem_freeDirections_iff]; intro hcb
  by_cases hik : i = k
  · subst hik
    have hi_le := LowerSet.mem_expandedBoundingBox_iff.mp
      (closedBorder_boundingBox_le_expandedBoundingBox O hcb) i
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hi_le; omega
  · rcases LowerSet.mem_closedBorder_iff.mp hcb with hbox | ⟨r, β, hβ, hsum⟩
    · have hk_le := LowerSet.mem_boundingBox_iff.mp hbox k
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (Ne.symm hik), add_zero] at hk_le; omega
    · by_cases hrk : r = k
      · subst hrk
        have hi_eq := congrArg (fun f : Fin n →₀ ℕ ↦ f i) hsum
        have hβi := LowerSet.mem_boundingBox_iff.mp hβ i
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hik,
          zero_add] at hi_eq; omega
      · have hk_eq := congrArg (fun f : Fin n →₀ ℕ ↦ f k) hsum
        have hβk := LowerSet.mem_boundingBox_iff.mp hβ k
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (Ne.symm hrk), Finsupp.single_eq_of_ne (Ne.symm hik),
          zero_add, add_zero] at hk_eq; omega

/-- Every `u ∈ O.boundingBox` has empty free-direction set in `O.boundingBox.closedBorder`. -/
theorem freeDirections_closedBorder_boundingBox_eq_empty_of_mem_boundingBox {n : ℕ}
    {O : LowerSet (Fin n →₀ ℕ)} {u : Fin n →₀ ℕ} (hu : u ∈ O.boundingBox) :
    O.boundingBox.closedBorder.freeDirections u = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
    (LowerSet.mem_freeDirections_iff.mp hi)
      (LowerSet.mem_closedBorder_iff.mpr (Or.inr ⟨i, u, hu, add_comm _ _⟩))

/-- Multiple distinct border elements of `ex311OrderIdeal` (`pairExp 3 0`, `pairExp 1 1`, and
`pairExp 0 3`) satisfy `ex311OrderIdeal.freeDirections u = Finset.univ`. -/
theorem freeDirections_ex311_border_eq_univ :
    pairExp 3 0 ∈ ex311OrderIdeal.border ∧ pairExp 1 1 ∈ ex311OrderIdeal.border ∧
      pairExp 0 3 ∈ ex311OrderIdeal.border ∧
      ex311OrderIdeal.freeDirections (pairExp 3 0) = Finset.univ ∧
      ex311OrderIdeal.freeDirections (pairExp 1 1) = Finset.univ ∧
      ex311OrderIdeal.freeDirections (pairExp 0 3) = Finset.univ := by
  have hb30 : pairExp 3 0 ∈ ex311OrderIdeal.border := LowerSet.mem_border_iff.mpr
    ⟨⟨0, pairExp 2 0, by simp, by rw [← pairExp_zero_right 1, pairExp_add]⟩, by simp⟩
  have hb11 : pairExp 1 1 ∈ ex311OrderIdeal.border := LowerSet.mem_border_iff.mpr
    ⟨⟨0, pairExp 0 1, by simp, by rw [← pairExp_zero_right 1, pairExp_add]⟩, by simp⟩
  have hb03 : pairExp 0 3 ∈ ex311OrderIdeal.border := LowerSet.mem_border_iff.mpr
    ⟨⟨1, pairExp 0 2, by simp, by rw [← pairExp_zero_left 1, pairExp_add]⟩, by simp⟩
  refine ⟨hb30, hb11, hb03, ?_, ?_, ?_⟩ <;>
    (refine Finset.eq_univ_iff_forall.mpr fun i ↦ ?_; rw [LowerSet.mem_freeDirections_iff];
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        simp [← pairExp_zero_right 1, ← pairExp_zero_left 1, pairExp_add])

private lemma notMem_closedBorder_ex311_of_gt {x y : ℕ}
    (h : 4 ≤ x ∨ 4 ≤ y ∨ (3 ≤ x ∧ 1 ≤ y) ∨ (1 ≤ x ∧ 3 ≤ y)) :
    pairExp x y ∉ ex311OrderIdeal.closedBorder := by
  rw [LowerSet.mem_closedBorder_iff]
  rintro (hO | ⟨k, β, hβ, hsum⟩)
  · rw [mem_ex311OrderIdeal_iff, pairExp_zero_apply, pairExp_one_apply] at hO; omega
  · rw [eq_pairExp β] at hsum; rw [mem_ex311OrderIdeal_iff] at hβ
    rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · rw [← pairExp_zero_right 1, pairExp_add, pairExp_inj] at hsum; omega
    · rw [← pairExp_zero_left 1, pairExp_add, pairExp_inj] at hsum; omega

/-- Relative to `ex311OrderIdeal.closedBorder`, distinct border elements `pairExp 3 0` and
`pairExp 0 3` both satisfy `ex311OrderIdeal.closedBorder.freeDirections u = Finset.univ`. -/
theorem freeDirections_closedBorder_ex311_eq_univ :
    pairExp 3 0 ∈ ex311OrderIdeal.closedBorder ∧ pairExp 0 3 ∈ ex311OrderIdeal.closedBorder ∧
      pairExp 3 0 ≠ pairExp 0 3 ∧
      ex311OrderIdeal.closedBorder.freeDirections (pairExp 3 0) = Finset.univ ∧
      ex311OrderIdeal.closedBorder.freeDirections (pairExp 0 3) = Finset.univ := by
  have h30 : pairExp 3 0 ∈ ex311OrderIdeal.closedBorder := LowerSet.mem_closedBorder_iff.mpr
    (Or.inr ⟨0, pairExp 2 0, by simp, by rw [← pairExp_zero_right 1, pairExp_add]⟩)
  have h03 : pairExp 0 3 ∈ ex311OrderIdeal.closedBorder := LowerSet.mem_closedBorder_iff.mpr
    (Or.inr ⟨1, pairExp 0 2, by simp, by rw [← pairExp_zero_left 1, pairExp_add]⟩)
  have hfree {x y : ℕ} (hx : (x = 3 ∧ y = 0) ∨ (x = 0 ∧ y = 3)) :
      ex311OrderIdeal.closedBorder.freeDirections (pairExp x y) = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun i ↦ ?_; rw [LowerSet.mem_freeDirections_iff]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [← pairExp_zero_right 1, pairExp_add]
      exact notMem_closedBorder_ex311_of_gt (by omega)
    · rw [← pairExp_zero_left 1, pairExp_add]
      exact notMem_closedBorder_ex311_of_gt (by omega)
  exact ⟨h30, h03, by simp, hfree (Or.inl ⟨rfl, rfl⟩), hfree (Or.inr ⟨rfl, rfl⟩)⟩

end ClosedBorderGeometry

end Papers.arxiv_0710_5415
