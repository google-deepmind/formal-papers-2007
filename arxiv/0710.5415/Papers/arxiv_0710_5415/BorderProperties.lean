module

/- Source paper attribution (adapted work):
Title: Generating functions for borders
Author: Jan Snellman
Source: arXiv:0710.5415 (v3), https://arxiv.org/abs/0710.5415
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

public import PaperLib.RingTheory.Groebner.BorderOrderIdeal
public import Mathlib.Data.Fin.VecNotation

/-!
# Borders and Border Index of Order Ideals

This module formalizes Section 2 ("Definition and elementary properties of borders") of Jan
Snellman, *Generating functions for borders* (`arXiv:0710.5415v3`, `borderv3.tex`). We
specialize variable-restricted exponent sets, degree slices, degree sublevels, order ideals
`LowerSet (Fin n →₀ ℕ)`, iterated borders, Kehrein--Kreuzer characterizations, and the border
index to the `n`-variable monomial monoid `T([n]) ≅ (Fin n →₀ ℕ)`, establish the finite-variable
`Finset.inf'` recursion for `borderIndex`, and evaluate the complete border-index table for the
five-element two-variable order ideal `{1, x_1, x_1^2, x_2, x_2^2}`.

## Main declarations

* `Papers.arxiv_0710_5415.termSet`, `Papers.arxiv_0710_5415.termSlice`,
  `Papers.arxiv_0710_5415.termSublevel`: variable-restricted exponent subsets `T(S)`,
  homogeneous degree slices `T(S)_a`, and strict degree sublevels `T(S)_{< a}` in `Fin n →₀ ℕ`,
  together with `mem_termSet_iff`, `termSet_univ`, `termSet_empty`, `zero_mem_termSet`,
  `add_mem_termSet`, `mem_termSlice_iff`, `termSlice_zero`, `termSlice_univ_eq`,
  `mem_termSublevel_iff`, `termSublevel_zero`, `termSublevel_one`, and `termSublevel_univ_eq`.
* `Papers.arxiv_0710_5415.pairExp`: two-variable exponent constructor `(i, j) ↦ (i, j)` in
  `Fin 2 →₀ ℕ`, with coordinate, addition, subtraction, degree, order, and η-expansion lemmas
  (`pairExp_zero_apply`, `pairExp_one_apply`, `pairExp_zero_zero`, `pairExp_add`, `pairExp_sub`,
  `degree_pairExp`, `pairExp_inj`, `pairExp_le_pairExp_iff`, `eq_pairExp`, `pairExp_zero_right`,
  `pairExp_zero_left`).
* `Papers.arxiv_0710_5415.iteratedBorder_eq_termSlice_sdiff`,
  `Papers.arxiv_0710_5415.iteratedClosedBorder_disjoint_biUnion`,
  `Papers.arxiv_0710_5415.univ_disjoint_iUnion_iteratedBorder`,
  `Papers.arxiv_0710_5415.mem_compl_iff_exists_border_le`: degree-slice difference formula,
  disjoint-union decompositions of iterated closed borders and `T([n])`, and border-divisibility
  characterization of `T([n]) \ O`.
* `Papers.arxiv_0710_5415.kehrein_isLeast_borderIndex`,
  `Papers.arxiv_0710_5415.kehrein_borderIndex_add_le`: minimal-degree factorization
  characterization and degree-subadditivity of `O.borderIndex` on `Fin n →₀ ℕ`.
* `Papers.arxiv_0710_5415.exists_single_le_of_notMem`,
  `Papers.arxiv_0710_5415.borderIndex_eq_inf'_of_notMem`,
  `Papers.arxiv_0710_5415.borderIndex_rec_ite`,
  `Papers.arxiv_0710_5415.borderIndex_pairExp_succ_zero_of_notMem`,
  `Papers.arxiv_0710_5415.borderIndex_pairExp_zero_succ_of_notMem`,
  `Papers.arxiv_0710_5415.borderIndex_pairExp_succ_succ_of_notMem`: recursive `Finset.inf'`
  evaluation of `O.borderIndex` via coordinate quotients `t - e_i` (`t / x_i`) and its
  two-dimensional specializations.
* `Papers.arxiv_0710_5415.ex311Finset`, `Papers.arxiv_0710_5415.card_ex311Finset`,
  `Papers.arxiv_0710_5415.isLowerSet_ex311Finset`,
  `Papers.arxiv_0710_5415.ex311OrderIdeal`,
  `Papers.arxiv_0710_5415.nonempty_ex311OrderIdeal`,
  `Papers.arxiv_0710_5415.finite_ex311OrderIdeal`,
  `Papers.arxiv_0710_5415.borderIndex_ex311OrderIdeal_pairExp`,
  `Papers.arxiv_0710_5415.borderIndex_ex311_one_one`,
  `Papers.arxiv_0710_5415.borderIndex_ex311_two_one`,
  `Papers.arxiv_0710_5415.ex311Matrix`, `Papers.arxiv_0710_5415.ex311Matrix_eq_printed`:
  the order ideal `O = {1, x_1, x_1^2, x_2, x_2^2}` in `Fin 2 →₀ ℕ`, closed-form border index for
  all `(i, j) ∈ ℕ²`, and verification of all `64` entries of the `8 × 8` display table.
* `Papers.arxiv_0710_5415.not_forall_exists_mem_le_iff_notMem_ex311`,
  `Papers.arxiv_0710_5415.ex311_x1Cube_not_dvd_x1`: concrete counterexamples on
  `ex311OrderIdeal`.

## Source correspondence

* `borderv3.tex` (`arXiv:0710.5415v3`, Section 2):
  * Definition 1: `Papers.arxiv_0710_5415.termSet`,
    `Papers.arxiv_0710_5415.termSet_def`, `Papers.arxiv_0710_5415.mem_termSet_iff`,
    `Papers.arxiv_0710_5415.termSlice`, `Papers.arxiv_0710_5415.termSlice_def`,
    `Papers.arxiv_0710_5415.mem_termSlice_iff`, `Papers.arxiv_0710_5415.termSublevel`,
    `Papers.arxiv_0710_5415.termSublevel_def`, `Papers.arxiv_0710_5415.mem_termSublevel_iff`
  * Definition 2: `LowerSet.border`, `LowerSet.closedBorder`,
    `LowerSet.iteratedBorder`, `LowerSet.iteratedClosedBorder` (re-exported via
    `PaperLib.RingTheory.Groebner.BorderOrderIdeal`)
  * Lemma 3(a)–(c):
    `Papers.arxiv_0710_5415.iteratedBorder_eq_termSlice_sdiff`,
    `Papers.arxiv_0710_5415.iteratedClosedBorder_disjoint_biUnion`,
    `Papers.arxiv_0710_5415.univ_disjoint_iUnion_iteratedBorder`,
    `Papers.arxiv_0710_5415.mem_compl_iff_exists_border_le`,
    `Papers.arxiv_0710_5415.not_forall_exists_mem_le_iff_notMem_ex311`
    (Note: in `borderv3.tex`, Section 2, Lemma 3(c) omits `\partial` before the first
    `\mathcal{O}`; `not_forall_exists_mem_le_iff_notMem_ex311` refutes the literal phrasing at
    `t = 0`, and `mem_compl_iff_exists_border_le` proves the intended equivalence with `O.border`.)
  * Definition 4 & Lemma 5:
    `LowerSet.borderIndex`, `LowerSet.isLeast_borderIndex`,
    `Papers.arxiv_0710_5415.kehrein_isLeast_borderIndex`,
    `Papers.arxiv_0710_5415.kehrein_borderIndex_add_le`
  * Lemma 6 (Eq. (3)):
    `Papers.arxiv_0710_5415.exists_single_le_of_notMem`,
    `Papers.arxiv_0710_5415.borderIndex_eq_inf'_of_notMem`,
    `Papers.arxiv_0710_5415.borderIndex_rec_ite`
  * Example 7:
    `Papers.arxiv_0710_5415.ex311Finset`, `Papers.arxiv_0710_5415.ex311OrderIdeal`,
    `Papers.arxiv_0710_5415.borderIndex_ex311OrderIdeal_pairExp`,
    `Papers.arxiv_0710_5415.borderIndex_ex311_one_one`,
    `Papers.arxiv_0710_5415.borderIndex_ex311_two_one`,
    `Papers.arxiv_0710_5415.ex311Matrix`, `Papers.arxiv_0710_5415.ex311Matrix_eq_printed`
-/

public section

open scoped Pointwise

namespace Papers.arxiv_0710_5415

/-! ### 1. Variable-restricted term sets `T(S)`, degree slices, and 2D exponent pairs -/

section TermSets

/-- Variable-restricted exponent set `T(S) ⊆ (Fin n →₀ ℕ)` consisting of all exponent vectors
supported on `S : Finset (Fin n)`. -/
def termSet {n : ℕ} (S : Finset (Fin n)) : Set (Fin n →₀ ℕ) :=
  Finsupp.supportedOn (S : Set (Fin n))

/-- Definitional unfolding of `Papers.arxiv_0710_5415.termSet`. -/
lemma termSet_def {n : ℕ} (S : Finset (Fin n)) :
    termSet S = Finsupp.supportedOn (S : Set (Fin n)) := (rfl)

@[simp, grind =]
theorem mem_termSet_iff {n : ℕ} {S : Finset (Fin n)} {α : Fin n →₀ ℕ} :
    α ∈ termSet S ↔ ∀ i : Fin n, i ∉ S → α i = 0 := by
  rw [termSet_def, Finsupp.mem_supportedOn_iff]
  simp only [Finset.mem_coe]

@[simp]
theorem termSet_univ (n : ℕ) :
    termSet (Finset.univ : Finset (Fin n)) = Set.univ := by
  rw [termSet_def, Finset.coe_univ, Finsupp.supportedOn_univ]

@[simp]
theorem termSet_empty (n : ℕ) :
    termSet (∅ : Finset (Fin n)) = {0} := by
  rw [termSet_def, Finset.coe_empty, Finsupp.supportedOn_empty]

/-- The zero exponent vector belongs to `termSet S` for every variable subset `S`. -/
theorem zero_mem_termSet {n : ℕ} (S : Finset (Fin n)) :
    (0 : Fin n →₀ ℕ) ∈ termSet S := by
  rw [termSet_def]
  exact Finsupp.zero_mem_supportedOn (S : Set (Fin n))

/-- `termSet S` is closed under addition of exponent vectors (monomial multiplication). -/
theorem add_mem_termSet {n : ℕ} {S : Finset (Fin n)} {α β : Fin n →₀ ℕ}
    (hα : α ∈ termSet S) (hβ : β ∈ termSet S) :
    α + β ∈ termSet S :=
  Finsupp.add_mem_supportedOn hα hβ

/-- Homogeneous degree slice `T(S)_a` consisting of all exponent vectors in `termSet S` of total
degree `a`. -/
def termSlice {n : ℕ} (S : Finset (Fin n)) (a : ℕ) : Set (Fin n →₀ ℕ) :=
  Finsupp.degreeSlice (S : Set (Fin n)) a

/-- Definitional unfolding of `Papers.arxiv_0710_5415.termSlice`. -/
lemma termSlice_def {n : ℕ} (S : Finset (Fin n)) (a : ℕ) :
    termSlice S a = Finsupp.degreeSlice (S : Set (Fin n)) a := (rfl)

@[simp, grind =]
theorem mem_termSlice_iff {n : ℕ} {S : Finset (Fin n)} {a : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ termSlice S a ↔ α ∈ termSet S ∧ α.degree = a := by
  rw [termSlice_def, Finsupp.mem_degreeSlice_iff, termSet_def]

@[simp]
theorem termSlice_zero {n : ℕ} (S : Finset (Fin n)) :
    termSlice S 0 = {0} := by
  rw [termSlice_def, Finsupp.degreeSlice_zero]

/-- Identification of `termSlice Finset.univ a` with `Finsupp.degreeSlice Set.univ a`. -/
theorem termSlice_univ_eq {n : ℕ} (a : ℕ) :
    termSlice (Finset.univ : Finset (Fin n)) a = Finsupp.degreeSlice Set.univ a := by
  rw [termSlice_def, Finset.coe_univ]

/-- Strict degree sublevel set `T(S)_{< a}` consisting of all exponent vectors in `termSet S` of
total degree strictly less than `a`. -/
def termSublevel {n : ℕ} (S : Finset (Fin n)) (a : ℕ) : Set (Fin n →₀ ℕ) :=
  Finsupp.degreeSublevel (S : Set (Fin n)) a

/-- Definitional unfolding of `Papers.arxiv_0710_5415.termSublevel`. -/
lemma termSublevel_def {n : ℕ} (S : Finset (Fin n)) (a : ℕ) :
    termSublevel S a = Finsupp.degreeSublevel (S : Set (Fin n)) a := (rfl)

@[simp, grind =]
theorem mem_termSublevel_iff {n : ℕ} {S : Finset (Fin n)} {a : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ termSublevel S a ↔ α ∈ termSet S ∧ α.degree < a := by
  rw [termSublevel_def, Finsupp.mem_degreeSublevel_iff, termSet_def]

@[simp]
theorem termSublevel_zero {n : ℕ} (S : Finset (Fin n)) :
    termSublevel S 0 = ∅ := by
  rw [termSublevel_def, Finsupp.degreeSublevel_zero]

@[simp]
theorem termSublevel_one {n : ℕ} (S : Finset (Fin n)) :
    termSublevel S 1 = {0} := by
  rw [termSublevel_def, Finsupp.degreeSublevel_one]

/-- Identification of `termSublevel Finset.univ a` with `Finsupp.degreeSublevel Set.univ a`. -/
theorem termSublevel_univ_eq {n : ℕ} (a : ℕ) :
    termSublevel (Finset.univ : Finset (Fin n)) a = Finsupp.degreeSublevel Set.univ a := by
  rw [termSublevel_def, Finset.coe_univ]

/-- Two-variable exponent constructor `pairExp i j : Fin 2 →₀ ℕ` representing `x_1^i x_2^j`. -/
noncomputable def pairExp (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

/-- Definitional unfolding of `Papers.arxiv_0710_5415.pairExp`. -/
lemma pairExp_def (i j : ℕ) :
    pairExp i j = Finsupp.single 0 i + Finsupp.single 1 j := (rfl)

@[simp, grind =]
theorem pairExp_zero_apply (i j : ℕ) :
    pairExp i j 0 = i := by
  simp [pairExp_def]

@[simp, grind =]
theorem pairExp_one_apply (i j : ℕ) :
    pairExp i j 1 = j := by
  simp [pairExp_def]

@[simp]
theorem pairExp_zero_zero :
    pairExp 0 0 = 0 := by
  simp [pairExp_def]

/-- `pairExp i 0` coincides with the first coordinate multiple `Finsupp.single 0 i`. -/
theorem pairExp_zero_right (i : ℕ) :
    pairExp i 0 = Finsupp.single 0 i := by
  simp [pairExp_def]

/-- `pairExp 0 j` coincides with the second coordinate multiple `Finsupp.single 1 j`. -/
theorem pairExp_zero_left (j : ℕ) :
    pairExp 0 j = Finsupp.single 1 j := by
  simp [pairExp_def]

@[simp]
theorem pairExp_add (i₁ j₁ i₂ j₂ : ℕ) :
    pairExp i₁ j₁ + pairExp i₂ j₂ = pairExp (i₁ + i₂) (j₁ + j₂) := by
  ext k
  rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> simp

@[simp]
theorem pairExp_sub (i₁ j₁ i₂ j₂ : ℕ) :
    pairExp i₁ j₁ - pairExp i₂ j₂ = pairExp (i₁ - i₂) (j₁ - j₂) := by
  ext k
  rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> simp

@[simp]
theorem degree_pairExp (i j : ℕ) :
    (pairExp i j).degree = i + j := by
  simp [pairExp_def, map_add]

@[simp, grind =]
theorem pairExp_inj {i₁ j₁ i₂ j₂ : ℕ} :
    pairExp i₁ j₁ = pairExp i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hi, hj⟩ ↦ by rw [hi, hj]⟩
  · simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
  · simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h

@[simp, grind =]
theorem pairExp_le_pairExp_iff {i₁ j₁ i₂ j₂ : ℕ} :
    pairExp i₁ j₁ ≤ pairExp i₂ j₂ ↔ i₁ ≤ i₂ ∧ j₁ ≤ j₂ := by
  refine ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩, fun ⟨hi, hj⟩ k ↦ ?_⟩
  rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> simp [hi, hj]

/-- Every exponent vector `α : Fin 2 →₀ ℕ` decomposes uniquely as `pairExp (α 0) (α 1)`. -/
theorem eq_pairExp (α : Fin 2 →₀ ℕ) :
    α = pairExp (α 0) (α 1) := by
  ext k
  rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> simp

end TermSets

/-! ### 2. Iterated borders, disjoint unions, and border divisibility -/

section IteratedBorders

/-- For every `1 ≤ k` and every order ideal `O : LowerSet (Fin n →₀ ℕ)`, the `k`-th iterated
border equals `(T([n])_k + O) \ (T([n])_{< k} + O)`. -/
theorem iteratedBorder_eq_termSlice_sdiff {n k : ℕ} (hk : 1 ≤ k)
    (O : LowerSet (Fin n →₀ ℕ)) :
    O.iteratedBorder k =
      (termSlice Finset.univ k + (O : Set (Fin n →₀ ℕ))) \
        (termSublevel Finset.univ k + (O : Set (Fin n →₀ ℕ))) := by
  rw [termSlice_univ_eq, termSublevel_univ_eq, O.iteratedBorder_eq_sdiff hk]

/-- For every `k : ℕ` (and in particular for every `1 ≤ k`), the `k`-th iterated closed border
`O.iteratedClosedBorder k` is the pairwise disjoint union of `O.iteratedBorder i` for `0 ≤ i ≤ k`.
-/
theorem iteratedClosedBorder_disjoint_biUnion {n : ℕ} (k : ℕ)
    (O : LowerSet (Fin n →₀ ℕ)) :
    Set.PairwiseDisjoint (↑(Finset.range (k + 1)) : Set ℕ)
        (fun i : ℕ ↦ O.iteratedBorder i) ∧
      (O.iteratedClosedBorder k : Set (Fin n →₀ ℕ)) =
        ⋃ i ∈ Finset.range (k + 1), O.iteratedBorder i :=
  ⟨O.pairwiseDisjoint_iteratedBorder.subset (Set.subset_univ _), by
    simpa only [Finset.mem_range, Nat.lt_succ_iff] using
      O.coe_iteratedClosedBorder_eq_biUnion k⟩

/-- For every nonempty order ideal `O : LowerSet (Fin n →₀ ℕ)`, the iterated borders
`O.iteratedBorder i` (`i : ℕ`) form a pairwise disjoint partition of `Fin n →₀ ℕ`. -/
theorem univ_disjoint_iUnion_iteratedBorder {n : ℕ} {O : LowerSet (Fin n →₀ ℕ)}
    (hO : (O : Set (Fin n →₀ ℕ)).Nonempty) :
    Set.PairwiseDisjoint Set.univ (fun i : ℕ ↦ O.iteratedBorder i) ∧
      (⋃ i : ℕ, O.iteratedBorder i) = Set.univ :=
  ⟨O.pairwiseDisjoint_iteratedBorder, O.iUnion_iteratedBorder_eq_univ hO⟩

/-- Kehrein--Kreuzer border-divisibility characterization: for a nonempty order ideal
`O : LowerSet (Fin n →₀ ℕ)`, an exponent vector `t : Fin n →₀ ℕ` is divisible by an element of
`O.border` if and only if `t ∈ Set.univ \ O`. -/
theorem mem_compl_iff_exists_border_le {n : ℕ} {O : LowerSet (Fin n →₀ ℕ)}
    (hO : (O : Set (Fin n →₀ ℕ)).Nonempty) (t : Fin n →₀ ℕ) :
    (∃ b ∈ O.border, b ≤ t) ↔
      t ∈ (Set.univ : Set (Fin n →₀ ℕ)) \ (O : Set (Fin n →₀ ℕ)) := by
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, SetLike.mem_coe]
  exact (O.notMem_iff_exists_border_le hO).symm

end IteratedBorders

/-! ### 3. Kehrein--Kreuzer index bounds and finite-variable recursion -/

section BorderIndexRecursion

/-- Minimal-degree decomposition characterization of `O.borderIndex t` on `Fin n →₀ ℕ`: for a
nonempty order ideal `O`, `O.borderIndex t` is the smallest `k : ℕ` such that `t = t₁ + t₂` with
`t₁ ∈ O` and `t₂ ∈ termSlice Finset.univ k`. -/
theorem kehrein_isLeast_borderIndex {n : ℕ} {O : LowerSet (Fin n →₀ ℕ)}
    (hO : (O : Set (Fin n →₀ ℕ)).Nonempty) (t : Fin n →₀ ℕ) :
    IsLeast {k : ℕ | ∃ t₁ ∈ O, ∃ t₂ ∈ termSlice Finset.univ k, t₁ + t₂ = t}
      (O.borderIndex t) := by
  simp_rw [termSlice_univ_eq]
  exact O.isLeast_degree_decomp_borderIndex hO t

/-- Degree subadditivity of the border index on `Fin n →₀ ℕ`: for a nonempty order ideal `O`,
`O.borderIndex (t + t') ≤ t.degree + O.borderIndex t'`. -/
theorem kehrein_borderIndex_add_le {n : ℕ} {O : LowerSet (Fin n →₀ ℕ)}
    (hO : (O : Set (Fin n →₀ ℕ)).Nonempty) (t t' : Fin n →₀ ℕ) :
    O.borderIndex (t + t') ≤ t.degree + O.borderIndex t' :=
  O.borderIndex_add_le hO t t'

/-- For a nonempty order ideal `O : LowerSet (Fin n →₀ ℕ)` and `t ∉ O`, at least one coordinate
basis vector `Finsupp.single i 1` (`i : Fin n`) divides `t`. -/
theorem exists_single_le_of_notMem {n : ℕ} {O : LowerSet (Fin n →₀ ℕ)}
    (hO : (O : Set (Fin n →₀ ℕ)).Nonempty) {t : Fin n →₀ ℕ} (ht : t ∉ O) :
    (Finset.univ.filter (fun i : Fin n ↦ Finsupp.single i 1 ≤ t)).Nonempty := by
  obtain ⟨i, hi, _⟩ := (O.isLeast_step_borderIndex hO ht).1
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Explicit `Finset.inf'` step formula for `O.borderIndex t` when `t ∉ O` and `O` is nonempty. -/
theorem borderIndex_eq_inf'_of_notMem {n : ℕ} {O : LowerSet (Fin n →₀ ℕ)}
    (hO : (O : Set (Fin n →₀ ℕ)).Nonempty) {t : Fin n →₀ ℕ} (ht : t ∉ O) :
    O.borderIndex t =
      (Finset.univ.filter (fun i : Fin n ↦ Finsupp.single i 1 ≤ t)).inf'
        (exists_single_le_of_notMem hO ht)
        (fun i ↦ 1 + O.borderIndex (t - Finsupp.single i 1)) := by
  have hleast := O.isLeast_step_borderIndex hO ht
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun i hi ↦ ?_
    exact hleast.2 ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
  · obtain ⟨i, hi, hval⟩ := hleast.1
    have himem : i ∈ Finset.univ.filter (fun j : Fin n ↦ Finsupp.single j 1 ≤ t) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    exact (Finset.inf'_le (fun j ↦ 1 + O.borderIndex (t - Finsupp.single j 1)) himem).trans
      hval.symm.le

/-- Recursive characterization of `O.borderIndex t` on `Fin n →₀ ℕ`: for a nonempty order ideal
`O`, `O.borderIndex t` equals `0` if `t ∈ O` and equals the minimum of
`1 + O.borderIndex (t - e_i)` over all coordinates `i` dividing `t` if `t ∉ O`. -/
theorem borderIndex_rec_ite {n : ℕ} {O : LowerSet (Fin n →₀ ℕ)}
    (hO : (O : Set (Fin n →₀ ℕ)).Nonempty) (t : Fin n →₀ ℕ) [Decidable (t ∈ O)] :
    O.borderIndex t =
      if ht : t ∈ O then 0
      else (Finset.univ.filter (fun i : Fin n ↦ Finsupp.single i 1 ≤ t)).inf'
        (exists_single_le_of_notMem hO ht)
        (fun i ↦ 1 + O.borderIndex (t - Finsupp.single i 1)) := by
  split_ifs with ht
  · exact O.borderIndex_of_mem ht
  · exact borderIndex_eq_inf'_of_notMem hO ht

/-- Two-variable horizontal boundary recursion: if `O : LowerSet (Fin 2 →₀ ℕ)` is nonempty and
`pairExp (i + 1) 0 ∉ O`, then
`O.borderIndex (pairExp (i + 1) 0) = 1 + O.borderIndex (pairExp i 0)`. -/
theorem borderIndex_pairExp_succ_zero_of_notMem {O : LowerSet (Fin 2 →₀ ℕ)}
    (hO : (O : Set (Fin 2 →₀ ℕ)).Nonempty) {i : ℕ} (ht : pairExp (i + 1) 0 ∉ O) :
    O.borderIndex (pairExp (i + 1) 0) = 1 + O.borderIndex (pairExp i 0) := by
  rw [borderIndex_eq_inf'_of_notMem hO ht]
  have hfilt :
      Finset.univ.filter (fun k : Fin 2 ↦ Finsupp.single k 1 ≤ pairExp (i + 1) 0) = {0} := by
    ext k
    rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> simp
  have hsub : pairExp (i + 1) 0 - Finsupp.single 0 1 = pairExp i 0 := by
    rw [← pairExp_zero_right 1, pairExp_sub]
    simp
  simp only [hfilt, Finset.inf'_singleton, hsub]

/-- Two-variable vertical boundary recursion: if `O : LowerSet (Fin 2 →₀ ℕ)` is nonempty and
`pairExp 0 (j + 1) ∉ O`, then
`O.borderIndex (pairExp 0 (j + 1)) = 1 + O.borderIndex (pairExp 0 j)`. -/
theorem borderIndex_pairExp_zero_succ_of_notMem {O : LowerSet (Fin 2 →₀ ℕ)}
    (hO : (O : Set (Fin 2 →₀ ℕ)).Nonempty) {j : ℕ} (ht : pairExp 0 (j + 1) ∉ O) :
    O.borderIndex (pairExp 0 (j + 1)) = 1 + O.borderIndex (pairExp 0 j) := by
  rw [borderIndex_eq_inf'_of_notMem hO ht]
  have hfilt :
      Finset.univ.filter (fun k : Fin 2 ↦ Finsupp.single k 1 ≤ pairExp 0 (j + 1)) = {1} := by
    ext k
    rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> simp
  have hsub : pairExp 0 (j + 1) - Finsupp.single 1 1 = pairExp 0 j := by
    rw [← pairExp_zero_left 1, pairExp_sub]
    simp
  simp only [hfilt, Finset.inf'_singleton, hsub]

/-- Two-variable interior recursion: if `O : LowerSet (Fin 2 →₀ ℕ)` is nonempty and
`pairExp (i + 1) (j + 1) ∉ O`, then `O.borderIndex (pairExp (i + 1) (j + 1))` equals
`1 + min (O.borderIndex (pairExp i (j + 1))) (O.borderIndex (pairExp (i + 1) j))`. -/
theorem borderIndex_pairExp_succ_succ_of_notMem {O : LowerSet (Fin 2 →₀ ℕ)}
    (hO : (O : Set (Fin 2 →₀ ℕ)).Nonempty) {i j : ℕ} (ht : pairExp (i + 1) (j + 1) ∉ O) :
    O.borderIndex (pairExp (i + 1) (j + 1)) =
      1 + min (O.borderIndex (pairExp i (j + 1))) (O.borderIndex (pairExp (i + 1) j)) := by
  rw [borderIndex_eq_inf'_of_notMem hO ht]
  have hfilt :
      Finset.univ.filter (fun k : Fin 2 ↦ Finsupp.single k 1 ≤ pairExp (i + 1) (j + 1)) =
        {0, 1} := by
    ext k
    rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> simp
  have hsub0 : pairExp (i + 1) (j + 1) - Finsupp.single 0 1 = pairExp i (j + 1) := by
    rw [← pairExp_zero_right 1, pairExp_sub]
    simp
  have hsub1 : pairExp (i + 1) (j + 1) - Finsupp.single 1 1 = pairExp (i + 1) j := by
    rw [← pairExp_zero_left 1, pairExp_sub]
    simp
  simp only [hfilt, Finset.inf'_insert, Finset.singleton_nonempty, Finset.inf'_singleton,
    hsub0, hsub1]
  omega

end BorderIndexRecursion

/-! ### 4. Five-element order ideal `{1, x_1, x_1^2, x_2, x_2^2}`, errata witnesses, and table -/

section Ex311

/-- Finite carrier `{1, x_1, x_1^2, x_2, x_2^2}` in `Fin 2 →₀ ℕ`. -/
noncomputable def ex311Finset : Finset (Fin 2 →₀ ℕ) :=
  {pairExp 0 0, pairExp 1 0, pairExp 2 0, pairExp 0 1, pairExp 0 2}

/-- Definitional unfolding of `Papers.arxiv_0710_5415.ex311Finset`. -/
lemma ex311Finset_def :
    ex311Finset = {pairExp 0 0, pairExp 1 0, pairExp 2 0, pairExp 0 1, pairExp 0 2} := (rfl)

/-- `ex311Finset` has cardinality `5`. -/
theorem card_ex311Finset :
    ex311Finset.card = 5 := by
  rw [ex311Finset_def]
  repeat rw [Finset.card_insert_of_notMem
    (by simp only [Finset.mem_insert, Finset.mem_singleton, pairExp_inj]; omega)]
  rfl

@[simp, grind =]
theorem mem_ex311Finset_iff {α : Fin 2 →₀ ℕ} :
    α ∈ ex311Finset ↔ (α 0 ≤ 2 ∧ α 1 = 0) ∨ (α 0 = 0 ∧ α 1 ≤ 2) := by
  conv_lhs => rw [eq_pairExp α]
  simp only [ex311Finset_def, Finset.mem_insert, Finset.mem_singleton, pairExp_inj]
  omega

/-- `(ex311Finset : Set (Fin 2 →₀ ℕ))` is a lower set under componentwise divisibility. -/
theorem isLowerSet_ex311Finset :
    IsLowerSet (ex311Finset : Set (Fin 2 →₀ ℕ)) := by
  intro β α hle hβ
  rw [Finset.mem_coe, mem_ex311Finset_iff] at hβ ⊢
  have h0 : α 0 ≤ β 0 := hle 0
  have h1 : α 1 ≤ β 1 := hle 1
  omega

/-- The five-element order ideal `O = {1, x_1, x_1^2, x_2, x_2^2}` in `Fin 2 →₀ ℕ`, bundled as a
`LowerSet` with carrier `(ex311Finset : Set (Fin 2 →₀ ℕ))`. -/
noncomputable def ex311OrderIdeal : LowerSet (Fin 2 →₀ ℕ) :=
  ⟨(ex311Finset : Set (Fin 2 →₀ ℕ)), isLowerSet_ex311Finset⟩

/-- Definitional unfolding of `Papers.arxiv_0710_5415.ex311OrderIdeal`. -/
lemma ex311OrderIdeal_def :
    ex311OrderIdeal = ⟨(ex311Finset : Set (Fin 2 →₀ ℕ)), isLowerSet_ex311Finset⟩ := (rfl)

@[simp]
theorem coe_ex311OrderIdeal :
    (ex311OrderIdeal : Set (Fin 2 →₀ ℕ)) = (ex311Finset : Set (Fin 2 →₀ ℕ)) := (rfl)

@[simp, grind =]
theorem mem_ex311OrderIdeal_iff {α : Fin 2 →₀ ℕ} :
    α ∈ ex311OrderIdeal ↔ (α 0 ≤ 2 ∧ α 1 = 0) ∨ (α 0 = 0 ∧ α 1 ≤ 2) :=
  mem_ex311Finset_iff

/-- `ex311OrderIdeal` is nonempty. -/
theorem nonempty_ex311OrderIdeal :
    (ex311OrderIdeal : Set (Fin 2 →₀ ℕ)).Nonempty :=
  ⟨0, by simp⟩

/-- `ex311OrderIdeal` is finite. -/
theorem finite_ex311OrderIdeal :
    (ex311OrderIdeal : Set (Fin 2 →₀ ℕ)).Finite := by
  rw [coe_ex311OrderIdeal]
  exact ex311Finset.finite_toSet

/-- Counterexample on `ex311OrderIdeal` for the literal phrasing `"t is divisible by a term in
O iff t ∈ T([n]) \ O"`: `ex311OrderIdeal` is a nonempty finite order ideal, `t = 0` (`1 ∈ T([2])`)
is divisible by `0 ∈ ex311OrderIdeal`, yet `0 ∉ Set.univ \ ex311OrderIdeal`, refuting the
universal biconditional without `∂`. -/
theorem not_forall_exists_mem_le_iff_notMem_ex311 :
    (ex311OrderIdeal : Set (Fin 2 →₀ ℕ)).Nonempty ∧
      (ex311OrderIdeal : Set (Fin 2 →₀ ℕ)).Finite ∧
      (∃ s ∈ ex311OrderIdeal, s ≤ (0 : Fin 2 →₀ ℕ)) ∧
      (0 : Fin 2 →₀ ℕ) ∉
        (Set.univ : Set (Fin 2 →₀ ℕ)) \ (ex311OrderIdeal : Set (Fin 2 →₀ ℕ)) ∧
      ¬ ∀ t : Fin 2 →₀ ℕ,
        ((∃ s ∈ ex311OrderIdeal, s ≤ t) ↔
          t ∈ (Set.univ : Set (Fin 2 →₀ ℕ)) \ (ex311OrderIdeal : Set (Fin 2 →₀ ℕ))) := by
  have h0_mem : (0 : Fin 2 →₀ ℕ) ∈ ex311OrderIdeal := by simp
  have h0_dvd : ∃ s ∈ ex311OrderIdeal, s ≤ (0 : Fin 2 →₀ ℕ) := ⟨0, h0_mem, le_rfl⟩
  have h0_not_sdiff :
      (0 : Fin 2 →₀ ℕ) ∉
        (Set.univ : Set (Fin 2 →₀ ℕ)) \ (ex311OrderIdeal : Set (Fin 2 →₀ ℕ)) := by
    simp
  refine ⟨nonempty_ex311OrderIdeal, finite_ex311OrderIdeal, h0_dvd, h0_not_sdiff, fun hall ↦ ?_⟩
  exact h0_not_sdiff ((hall 0).mp h0_dvd)

/-- Witness on `ex311OrderIdeal` that the inverted quotient `x_1 / t` does not exist in `T([2])`
when `t ∉ O` and `x_1 ∣ t`: for `t = pairExp 3 0` (`x_1^3`), `Finsupp.single 0 1 ≤ t` and
`t ∉ ex311OrderIdeal`, yet there is no `q : Fin 2 →₀ ℕ` with `t + q = Finsupp.single 0 1`. -/
theorem ex311_x1Cube_not_dvd_x1 :
    Finsupp.single 0 1 ≤ pairExp 3 0 ∧
      pairExp 3 0 ∉ ex311OrderIdeal ∧
      ¬ ∃ q : Fin 2 →₀ ℕ, pairExp 3 0 + q = Finsupp.single 0 1 := by
  refine ⟨by simp, by simp, ?_⟩
  rintro ⟨q, hq⟩
  have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hq
  simp only [Finsupp.add_apply, pairExp_zero_apply, Finsupp.single_eq_same] at h0
  omega

/-- Closed-form evaluation of `ex311OrderIdeal.borderIndex (pairExp i j)` for all `i j : ℕ`. -/
theorem borderIndex_ex311OrderIdeal_pairExp (i j : ℕ) :
    ex311OrderIdeal.borderIndex (pairExp i j) =
      if (i ≤ 2 ∧ j = 0) ∨ (i = 0 ∧ j ≤ 2) then 0
      else if i = 1 ∧ j = 1 then 1
      else i + j - 2 := by
  split_ifs with hmem h11
  · exact ex311OrderIdeal.borderIndex_of_mem (by simpa using hmem)
  · rcases h11 with ⟨rfl, rfl⟩
    have hnot : pairExp 1 1 ∉ ex311OrderIdeal := by simp
    have hne0 : ex311OrderIdeal.borderIndex (pairExp 1 1) ≠ 0 :=
      fun h0 ↦ hnot ((ex311OrderIdeal.borderIndex_eq_zero_iff nonempty_ex311OrderIdeal).mp h0)
    have hle1 : ex311OrderIdeal.borderIndex (pairExp 1 1) ≤ 1 := by
      refine (kehrein_isLeast_borderIndex nonempty_ex311OrderIdeal (pairExp 1 1)).2 ?_
      exact ⟨pairExp 1 0, by simp, pairExp 0 1, by simp, by simp⟩
    omega
  · apply le_antisymm
    · have h2 : 2 ≤ i ∨ 2 ≤ j := by omega
      rcases h2 with hi | hj
      · refine (kehrein_isLeast_borderIndex nonempty_ex311OrderIdeal (pairExp i j)).2 ?_
        refine ⟨pairExp 2 0, by simp, pairExp (i - 2) j, ?_, ?_⟩
        · simp only [mem_termSlice_iff, termSet_univ, Set.mem_univ, degree_pairExp, true_and]
          omega
        · rw [pairExp_add]
          congr 1 <;> omega
      · refine (kehrein_isLeast_borderIndex nonempty_ex311OrderIdeal (pairExp i j)).2 ?_
        refine ⟨pairExp 0 2, by simp, pairExp i (j - 2), ?_, ?_⟩
        · simp only [mem_termSlice_iff, termSet_univ, Set.mem_univ, degree_pairExp, true_and]
          omega
        · rw [pairExp_add]
          congr 1 <;> omega
    · obtain ⟨β, hβ, γ, hγ, hsum⟩ :=
        (kehrein_isLeast_borderIndex nonempty_ex311OrderIdeal (pairExp i j)).1
      have hβdeg : β.degree ≤ 2 := by
        have hβ' := mem_ex311OrderIdeal_iff.mp hβ
        rw [eq_pairExp β, degree_pairExp]
        omega
      have hdeg : i + j = β.degree + ex311OrderIdeal.borderIndex (pairExp i j) := by
        have h := congrArg Finsupp.degree hsum.symm
        rwa [degree_pairExp, map_add, (mem_termSlice_iff.mp hγ).2] at h
      omega

/-- The embedded `1` in the border-index table of `ex311OrderIdeal` at `(1, 1)` (`x_1 x_2`). -/
@[simp]
theorem borderIndex_ex311_one_one :
    ex311OrderIdeal.borderIndex (pairExp 1 1) = 1 := by
  simp [borderIndex_ex311OrderIdeal_pairExp]

/-- Adjacent entry `(2, 1)` (`x_1^2 x_2`) in `ex311OrderIdeal` also has border index `1`. -/
@[simp]
theorem borderIndex_ex311_two_one :
    ex311OrderIdeal.borderIndex (pairExp 2 1) = 1 := by
  simp [borderIndex_ex311OrderIdeal_pairExp]

/-- The `8 × 8` border-index display matrix for `ex311OrderIdeal`, indexed from top row `r = 0`
(`j = 7`) down to bottom row `r = 7` (`j = 0`) and left column `c = 0` (`i = 0`) to right column
`c = 7` (`i = 7`). -/
noncomputable def ex311Matrix (r c : Fin 8) : ℕ :=
  ex311OrderIdeal.borderIndex (pairExp c.val (7 - r.val))

/-- Definitional unfolding of `Papers.arxiv_0710_5415.ex311Matrix`. -/
lemma ex311Matrix_def (r c : Fin 8) :
    ex311Matrix r c = ex311OrderIdeal.borderIndex (pairExp c.val (7 - r.val)) := (rfl)

@[simp, grind =]
theorem ex311Matrix_apply (r c : Fin 8) :
    ex311Matrix r c = ex311OrderIdeal.borderIndex (pairExp c.val (7 - r.val)) := (rfl)

/-- Verification that all `64` entries of `ex311Matrix` match the `8 × 8` matrix printed in
`borderv3.tex` (Example 7). -/
theorem ex311Matrix_eq_printed :
    ex311Matrix =
      ![![5, 6, 7, 8, 9, 10, 11, 12],
        ![4, 5, 6, 7, 8, 9, 10, 11],
        ![3, 4, 5, 6, 7, 8, 9, 10],
        ![2, 3, 4, 5, 6, 7, 8, 9],
        ![1, 2, 3, 4, 5, 6, 7, 8],
        ![0, 1, 2, 3, 4, 5, 6, 7],
        ![0, 1, 1, 2, 3, 4, 5, 6],
        ![0, 0, 0, 1, 2, 3, 4, 5]] := by
  ext r c
  rw [ex311Matrix_apply, borderIndex_ex311OrderIdeal_pairExp]
  revert r c
  decide

end Ex311

end Papers.arxiv_0710_5415
