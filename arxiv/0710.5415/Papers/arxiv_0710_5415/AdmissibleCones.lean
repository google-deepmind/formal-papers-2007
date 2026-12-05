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
# Admissible Cone Families, Riquier Decompositions, and Singleton Necessity

This module formalizes Subsection 2.2 (Theorem 14, Remark 15, Definition 16, Lemma 17, Example 18,
and Note 3) of Jan Snellman, *Generating functions for borders* (`arXiv:0710.5415`, 2025-03-02
source revision), built on the Dickson minimal-exponent and Riquier--Janet cone partition theory
in `PaperLib.RingTheory.Groebner.RiquierCone` and the generating-series and `ex311OrderIdeal`
framework in `Papers.arxiv_0710_5415.YoungEncoding`. All results are proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_0710_5415.memExponentCone_iff_mem_singleton_add_termSet`,
  `Papers.arxiv_0710_5415.memExponentCone_iff_le_and_support_sub`,
  `Papers.arxiv_0710_5415.add_mem_compl_orderIdeal`,
  `Papers.arxiv_0710_5415.termSet_univ_add_compl_subset`,
  `Papers.arxiv_0710_5415.finite_minimalExponents_compl`,
  `Papers.arxiv_0710_5415.eq_minimalExponents_compl_iff`,
  `Papers.arxiv_0710_5415.lt_top_of_finite_of_pos`,
  `Papers.arxiv_0710_5415.compl_nonempty_iff_lt_top`,
  `Papers.arxiv_0710_5415.exists_riquier_conePartition_compl`,
  `Papers.arxiv_0710_5415.sdiff_univ_ex311OrderIdeal_counterexample`:
  Dickson minimal generators, Riquier--Janet cone partitions of order-ideal complements `Oᶜ`, and
  the `O \ T([2])` discrepancy witness on `ex311OrderIdeal`.
* `Papers.arxiv_0710_5415.IsAdmissibleConeFamily`,
  `Papers.arxiv_0710_5415.isAdmissibleConeFamily_def`,
  `Papers.arxiv_0710_5415.isAdmissibleConeFamily_iff`,
  `Papers.arxiv_0710_5415.coeff_monomial_mul_affineSubseries_ones`,
  `Papers.arxiv_0710_5415.indSeries_eq_sum_of_isAdmissibleConeFamily_univ`,
  `Papers.arxiv_0710_5415.indSeries_eq_sum_of_isAdmissibleConeFamily_compl`:
  admissible cone families and generating-series summation identities on `Set.univ` and `Oᶜ`.
* `Papers.arxiv_0710_5415.ex311FourConeApex`, `Papers.arxiv_0710_5415.ex311FourConeDirs`,
  `Papers.arxiv_0710_5415.isExponentConePartition_ex311FourCone`,
  `Papers.arxiv_0710_5415.not_isAdmissibleConeFamily_ex311FourCone`,
  `Papers.arxiv_0710_5415.indSeries_ex311OrderIdeal_ne_fourConeSum`,
  `Papers.arxiv_0710_5415.ex311PrintedSevenConeApex`,
  `Papers.arxiv_0710_5415.ex311PrintedSevenConeDirs`,
  `Papers.arxiv_0710_5415.not_isExponentConePartition_ex311PrintedSevenCone`,
  `Papers.arxiv_0710_5415.ex311FiveConeApex`, `Papers.arxiv_0710_5415.ex311FiveConeDirs`,
  `Papers.arxiv_0710_5415.isAdmissibleConeFamily_ex311FiveCone`,
  `Papers.arxiv_0710_5415.indSeries_ex311OrderIdeal_eq_fiveConeSum`,
  `Papers.arxiv_0710_5415.exists_singleton_one_one_of_isAdmissibleConeFamily_ex311`,
  `Papers.arxiv_0710_5415.exists_singleton_one_one_of_isAdmissibleConeFamily_ex311_univ`:
  concrete non-admissible `4`-cone, incomplete `7`-cone, and admissible `5`-cone decompositions of
  `ex311OrderIdealᶜ`, plus necessity of the singleton cone `S_j = ∅` at `pairExp 1 1`.

## Source correspondence

* `border.tex` (`arXiv:0710.5415`, 2025-03-02 source revision):
  * Theorem 14 (`\label{eq:Idec}`, lines 488–508), backed by `UpperSet.minimalExponents`,
    `UpperSet.finite_minimalExponents`, `UpperSet.eq_minimalExponents_iff`, and
    `UpperSet.exists_riquier_conePartition` in `PaperLib.RingTheory.Groebner.RiquierCone`:
    `Papers.arxiv_0710_5415.memExponentCone_iff_mem_singleton_add_termSet`,
    `Papers.arxiv_0710_5415.memExponentCone_iff_le_and_support_sub`,
    `Papers.arxiv_0710_5415.add_mem_compl_orderIdeal`,
    `Papers.arxiv_0710_5415.termSet_univ_add_compl_subset`,
    `Papers.arxiv_0710_5415.finite_minimalExponents_compl`,
    `Papers.arxiv_0710_5415.eq_minimalExponents_compl_iff`,
    `Papers.arxiv_0710_5415.lt_top_of_finite_of_pos`,
    `Papers.arxiv_0710_5415.compl_nonempty_iff_lt_top`,
    `Papers.arxiv_0710_5415.exists_riquier_conePartition_compl`,
    `Papers.arxiv_0710_5415.sdiff_univ_ex311OrderIdeal_counterexample`.
  * Remark 15 (lines 512–516): permitting singleton cones `S_j = ∅` (`termSet ∅ = {0}`),
    realized at index `2` in `Papers.arxiv_0710_5415.ex311FiveConeDirs` (`S_j = ∅`) and proved
    unavoidable at `pairExp 1 1` in
    `Papers.arxiv_0710_5415.exists_singleton_one_one_of_isAdmissibleConeFamily_ex311` and
    `Papers.arxiv_0710_5415.exists_singleton_one_one_of_isAdmissibleConeFamily_ex311_univ`.
  * Definition 16 (`\label{eq:indInc}`, lines 520–531) & Lemma 17 (`\label{lemma:admiss}`, lines
    535–548):
    `Papers.arxiv_0710_5415.IsAdmissibleConeFamily`,
    `Papers.arxiv_0710_5415.isAdmissibleConeFamily_def`,
    `Papers.arxiv_0710_5415.isAdmissibleConeFamily_iff`,
    `Papers.arxiv_0710_5415.coeff_monomial_mul_affineSubseries_ones`,
    `Papers.arxiv_0710_5415.indSeries_eq_sum_of_isAdmissibleConeFamily_univ`,
    `Papers.arxiv_0710_5415.indSeries_eq_sum_of_isAdmissibleConeFamily_compl`.
  * Example 18 (`\label{ex:311cont}`, lines 551–595) & Note 3 (lines 735–738):
    `Papers.arxiv_0710_5415.ex311FourConeApex`, `Papers.arxiv_0710_5415.ex311FourConeDirs`,
    `Papers.arxiv_0710_5415.isExponentConePartition_ex311FourCone`,
    `Papers.arxiv_0710_5415.not_isAdmissibleConeFamily_ex311FourCone`,
    `Papers.arxiv_0710_5415.indSeries_ex311OrderIdeal_ne_fourConeSum`,
    `Papers.arxiv_0710_5415.ex311PrintedSevenConeApex`,
    `Papers.arxiv_0710_5415.ex311PrintedSevenConeDirs`,
    `Papers.arxiv_0710_5415.not_isExponentConePartition_ex311PrintedSevenCone`,
    `Papers.arxiv_0710_5415.ex311FiveConeApex`, `Papers.arxiv_0710_5415.ex311FiveConeDirs`,
    `Papers.arxiv_0710_5415.isAdmissibleConeFamily_ex311FiveCone`,
    `Papers.arxiv_0710_5415.indSeries_ex311OrderIdeal_eq_fiveConeSum`,
    `Papers.arxiv_0710_5415.exists_singleton_one_one_of_isAdmissibleConeFamily_ex311`,
    `Papers.arxiv_0710_5415.exists_singleton_one_one_of_isAdmissibleConeFamily_ex311_univ`.

## Formalization Notes

* In `border.tex` (`arXiv:0710.5415`, 2025-03-02 source revision,
  Theorem 14(i), line 491), the complement is printed as `I = \mathcal{O} \setminus T([n])`
  (`= \emptyset`) rather than `T([n]) \setminus \mathcal{O}`
  (`Papers.arxiv_0710_5415.sdiff_univ_ex311OrderIdeal_counterexample`,
  `Papers.arxiv_0710_5415.exists_riquier_conePartition_compl`).
* In `border.tex` (`arXiv:0710.5415`, 2025-03-02 source revision,
  Example 18 `\label{ex:311cont}`, lines 575–583), the decomposition cited from Theorem 11 omits
  the `4` interior singleton cones `x_1 x_2 T(\emptyset)`, `x_1^2 x_2 T(\emptyset)`,
  `x_1 x_2^2 T(\emptyset)`, and `x_1^2 x_2^2 T(\emptyset)` in `ex311OrderIdealᶜ \cap B`
  (`Papers.arxiv_0710_5415.not_isExponentConePartition_ex311PrintedSevenCone`).
-/

public section

namespace Papers.arxiv_0710_5415

open scoped Pointwise

/-! ### 1. Dickson Minimal Generators and Riquier Cone Decompositions of `Oᶜ` -/

/-- `MvPolynomial.MemExponentCone u S γ` holds iff `γ = u + β` for some `β ∈ termSet S`. -/
theorem memExponentCone_iff_mem_singleton_add_termSet {n : ℕ} (u : Fin n →₀ ℕ)
    (S : Finset (Fin n)) (γ : Fin n →₀ ℕ) :
    MvPolynomial.MemExponentCone u S γ ↔ ∃ β ∈ termSet S, u + β = γ := by
  rw [MvPolynomial.memExponentCone_iff]
  refine ⟨fun ⟨hle, hsupp⟩ ↦
      ⟨γ - u, mem_termSet_iff.mpr fun i hiS ↦ ?_, add_tsub_cancel_of_le hle⟩,
    fun ⟨β, hβ, hsum⟩ ↦ ?_⟩
  · rw [Finsupp.tsub_apply]; by_contra hne; exact hiS (hsupp i (by omega))
  · subst hsum; refine ⟨le_self_add, fun i hlt ↦ ?_⟩
    by_contra hiS; simp [mem_termSet_iff.mp hβ i hiS] at hlt

/-- `MvPolynomial.MemExponentCone u S γ` holds iff `u ≤ γ` and `(γ - u).support ⊆ S`. -/
theorem memExponentCone_iff_le_and_support_sub {n : ℕ} {u : Fin n →₀ ℕ}
    {S : Finset (Fin n)} {γ : Fin n →₀ ℕ} :
    MvPolynomial.MemExponentCone u S γ ↔ u ≤ γ ∧ (γ - u).support ⊆ S := by
  rw [MvPolynomial.memExponentCone_iff]
  refine and_congr_right fun hle ↦ ⟨fun hsupp i hi ↦ ?_, fun hsupp i hlt ↦ hsupp ?_⟩
  · rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at hi; exact hsupp i (by omega)
  · rw [Finsupp.mem_support_iff, Finsupp.tsub_apply]; omega

/-- Adding any exponent `α` to `γ ∉ O` remains outside the order ideal `O`. -/
theorem add_mem_compl_orderIdeal {n : ℕ} (O : LowerSet (Fin n →₀ ℕ)) (α : Fin n →₀ ℕ)
    {γ : Fin n →₀ ℕ} (hγ : γ ∉ O) : α + γ ∉ O :=
  fun hmem ↦ hγ (O.lower le_add_self hmem)

/-- Monoid-ideal stability `T([n]) + Oᶜ ⊆ Oᶜ` of the complement of `O : LowerSet (Fin n →₀ ℕ)`.
-/
theorem termSet_univ_add_compl_subset {n : ℕ} (O : LowerSet (Fin n →₀ ℕ)) :
    termSet (Finset.univ : Finset (Fin n)) + (O : Set (Fin n →₀ ℕ))ᶜ ⊆
      (O : Set (Fin n →₀ ℕ))ᶜ := by
  rintro _ ⟨α, _, γ, hγ, rfl⟩; exact add_mem_compl_orderIdeal O α hγ

/-- Dickson's lemma for order-ideal complements: `O.compl.minimalExponents` is finite. -/
theorem finite_minimalExponents_compl {n : ℕ} (O : LowerSet (Fin n →₀ ℕ)) :
    O.compl.minimalExponents.Finite := O.compl.finite_minimalExponents

/-- Uniqueness of the minimal generating antichain of `O.compl`. -/
theorem eq_minimalExponents_compl_iff {n : ℕ} (O : LowerSet (Fin n →₀ ℕ))
    (G : Set (Fin n →₀ ℕ)) :
    (G ⊆ (O : Set (Fin n →₀ ℕ))ᶜ ∧ IsAntichain (· ≤ ·) G ∧ ∀ α ∉ O, ∃ g ∈ G, g ≤ α) ↔
      G = O.compl.minimalExponents :=
  UpperSet.eq_minimalExponents_iff (U := O.compl)

/-- Every finite order ideal in positive dimension `0 < n` satisfies `O < ⊤`. -/
theorem lt_top_of_finite_of_pos {n : ℕ} (hn : 0 < n) {O : LowerSet (Fin n →₀ ℕ)}
    (hfin : (O : Set (Fin n →₀ ℕ)).Finite) : O < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  let i₀ : Fin n := ⟨0, hn⟩
  have hinj : Function.Injective (fun k : ℕ ↦ Finsupp.single i₀ k) := fun a b hab ↦ by
    simpa using congrArg (fun f : Fin n →₀ ℕ ↦ f i₀) hab
  exact Set.infinite_univ_iff.mpr (Infinite.of_injective _ hinj) (by simpa [htop] using hfin)

/-- `(O : Set (Fin n →₀ ℕ))ᶜ` is nonempty if and only if `O < ⊤`. -/
theorem compl_nonempty_iff_lt_top {n : ℕ} {O : LowerSet (Fin n →₀ ℕ)} :
    ((O : Set (Fin n →₀ ℕ))ᶜ).Nonempty ↔ O < ⊤ := by
  rw [lt_top_iff_ne_top]
  refine ⟨fun ⟨α, hα⟩ htop ↦ hα (htop ▸ LowerSet.mem_top), fun hne ↦ ?_⟩
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
  exact hne (SetLike.coe_injective hemp)

/-- **Riquier decomposition of proper order-ideal complements**: for every `O < ⊤`,
`(O : Set (Fin n →₀ ℕ))ᶜ` admits a finite affine variable-cone partition `(u, S)` with `u j ∉ O`
for all `j` and a unique full-dimensional cone `S j = Finset.univ`. -/
theorem exists_riquier_conePartition_compl {n : ℕ} {O : LowerSet (Fin n →₀ ℕ)} (hO : O < ⊤) :
    ∃ (m : ℕ) (u : Fin m → (Fin n →₀ ℕ)) (S : Fin m → Finset (Fin n)),
      (∀ j : Fin m, u j ∉ O) ∧
        MvPolynomial.IsExponentConePartition ((O : Set (Fin n →₀ ℕ))ᶜ) u S ∧
        ∃! j : Fin m, S j = Finset.univ := by
  obtain ⟨m, u, S, hP, huniq⟩ := UpperSet.exists_riquier_conePartition (U := O.compl)
    (compl_nonempty_iff_lt_top.mpr hO)
  exact ⟨m, u, S, fun j ↦ hP.alpha_mem j, hP, huniq⟩

/-- On `ex311OrderIdeal`, the reversed set difference `O \ T([2])` is empty, differs from `Oᶜ`,
and admits no cone partition containing a `Finset.univ` cone. -/
theorem sdiff_univ_ex311OrderIdeal_counterexample :
    (ex311OrderIdeal : Set (Fin 2 →₀ ℕ)) \ Set.univ = ∅ ∧
      ((ex311OrderIdeal : Set (Fin 2 →₀ ℕ))ᶜ).Nonempty ∧
      (ex311OrderIdeal : Set (Fin 2 →₀ ℕ)) \ Set.univ ≠
        (ex311OrderIdeal : Set (Fin 2 →₀ ℕ))ᶜ ∧
      ¬ ∃ (m : ℕ) (u : Fin m → (Fin 2 →₀ ℕ)) (S : Fin m → Finset (Fin 2)),
        MvPolynomial.IsExponentConePartition
          ((ex311OrderIdeal : Set (Fin 2 →₀ ℕ)) \ Set.univ) u S ∧
          ∃! j : Fin m, S j = Finset.univ := by
  have hdiff : (ex311OrderIdeal : Set (Fin 2 →₀ ℕ)) \ Set.univ = ∅ := Set.sdiff_univ _
  have hcompl : ((ex311OrderIdeal : Set (Fin 2 →₀ ℕ))ᶜ).Nonempty := ⟨pairExp 1 1, by simp⟩
  refine ⟨hdiff, hcompl, fun heq ↦ ?_, ?_⟩
  · obtain ⟨α, hα⟩ := hcompl; rw [← heq, hdiff] at hα; exact Set.notMem_empty α hα
  · rintro ⟨_, _, _, hP, j, _, _⟩
    have hmem := hP.alpha_mem j; rw [hdiff] at hmem; exact Set.notMem_empty _ hmem

/-! ### 2. Admissible Cone Families and Generating-Series Summation -/

/-- `(u, S)` is an admissible cone family for `O` on `E` if `(u, S)` partitions `E` into disjoint
variable cones and `O.borderIndex (u j + β) = O.borderIndex (u j) + β.degree` on `termSet (S j)`.
-/
def IsAdmissibleConeFamily {n m : ℕ} (O : LowerSet (Fin n →₀ ℕ)) (E : Set (Fin n →₀ ℕ))
    (u : Fin m → (Fin n →₀ ℕ)) (S : Fin m → Finset (Fin n)) : Prop :=
  MvPolynomial.IsExponentConePartition E u S ∧
    ∀ (j : Fin m) (β : Fin n →₀ ℕ), β ∈ termSet (S j) →
      O.borderIndex (u j + β) = O.borderIndex (u j) + β.degree

/-- Explicit definition of `IsAdmissibleConeFamily`. -/
theorem isAdmissibleConeFamily_def {n m : ℕ} (O : LowerSet (Fin n →₀ ℕ)) (E : Set (Fin n →₀ ℕ))
    (u : Fin m → (Fin n →₀ ℕ)) (S : Fin m → Finset (Fin n)) :
    IsAdmissibleConeFamily O E u S = (MvPolynomial.IsExponentConePartition E u S ∧
      ∀ (j : Fin m) (β : Fin n →₀ ℕ), β ∈ termSet (S j) →
        O.borderIndex (u j + β) = O.borderIndex (u j) + β.degree) := (rfl)

/-- Unfolding equivalence for `IsAdmissibleConeFamily`. -/
@[simp, grind =]
theorem isAdmissibleConeFamily_iff {n m : ℕ} {O : LowerSet (Fin n →₀ ℕ)}
    {E : Set (Fin n →₀ ℕ)} {u : Fin m → (Fin n →₀ ℕ)} {S : Fin m → Finset (Fin n)} :
    IsAdmissibleConeFamily O E u S ↔ MvPolynomial.IsExponentConePartition E u S ∧
      ∀ (j : Fin m) (β : Fin n →₀ ℕ), β ∈ termSet (S j) →
        O.borderIndex (u j + β) = O.borderIndex (u j) + β.degree := Iff.rfl

private lemma sum_coe_eq_degree_of_support_subset {n : ℕ} {β : Fin n →₀ ℕ} {S : Finset (Fin n)}
    (hsupp : β.support ⊆ S) : (∑ i ∈ S, (β i : ℚ)) = (β.degree : ℚ) := by
  have hnat : ∑ i ∈ S, β i = β.degree := by
    rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum]
    simpa using (Finset.sum_subset hsupp fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi).symm
  exact_mod_cast hnat

/-- Coefficient of a monomial-shifted unit-weight affine subseries
`MvPowerSeries.monomial u 1 * affineSubseries S (fun _ ↦ 1) b` at exponent `γ`. -/
theorem coeff_monomial_mul_affineSubseries_ones {n : ℕ} (u : Fin n →₀ ℕ)
    (S : Finset (Fin n)) (b : ℚ) (γ : Fin n →₀ ℕ) :
    MvPowerSeries.coeff γ (MvPowerSeries.monomial u 1 * affineSubseries S (fun _ ↦ 1) b) =
      if u ≤ γ ∧ (γ - u).support ⊆ S then ((γ - u).degree : ℚ) + b else 0 := by
  rw [MvPowerSeries.coeff_monomial_mul, one_mul, coeff_affineSubseries]
  by_cases hle : u ≤ γ
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim]
    by_cases hsupp : (γ - u).support ⊆ S
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hsupp).elim,
        ite_eq_left_iff.mpr fun h ↦ (h ⟨hle, hsupp⟩).elim]
      simp only [one_mul, sum_coe_eq_degree_of_support_subset hsupp]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hsupp h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hsupp h.2).elim]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hle h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hle h.1).elim]

private lemma coeff_admissible_cone_term {n m : ℕ} {O : LowerSet (Fin n →₀ ℕ)}
    {u : Fin m → (Fin n →₀ ℕ)} {S : Fin m → Finset (Fin n)}
    (hadm : ∀ (j : Fin m) (β : Fin n →₀ ℕ), β ∈ termSet (S j) →
      O.borderIndex (u j + β) = O.borderIndex (u j) + β.degree)
    (j : Fin m) (γ : Fin n →₀ ℕ) :
    MvPowerSeries.coeff γ (MvPowerSeries.monomial (u j) 1 *
      affineSubseries (S j) (fun _ ↦ 1) (O.borderIndex (u j))) =
      if u j ≤ γ ∧ (γ - u j).support ⊆ S j then (O.borderIndex γ : ℚ) else 0 := by
  rw [coeff_monomial_mul_affineSubseries_ones]
  split_ifs with h
  · have hmem : γ - u j ∈ termSet (S j) :=
      mem_termSet_iff.mpr fun i hiS ↦ Finsupp.notMem_support_iff.mp fun his ↦ hiS (h.2 his)
    have hidx := hadm j (γ - u j) hmem
    rw [add_tsub_cancel_of_le h.1] at hidx; rw [hidx]; push_cast; ring
  · rfl

/-- Generating-series summation formula for an admissible cone family partitioning `Set.univ`. -/
theorem indSeries_eq_sum_of_isAdmissibleConeFamily_univ {n m : ℕ} {O : LowerSet (Fin n →₀ ℕ)}
    {u : Fin m → (Fin n →₀ ℕ)} {S : Fin m → Finset (Fin n)}
    (hA : IsAdmissibleConeFamily O Set.univ u S) :
    indSeries O = ∑ j : Fin m, MvPowerSeries.monomial (u j) 1 *
      affineSubseries (S j) (fun _ ↦ 1) (O.borderIndex (u j)) := by
  obtain ⟨hP, hadm⟩ := hA; rw [MvPolynomial.isExponentConePartition_iff] at hP
  ext γ; rw [coeff_indSeries, map_sum]
  obtain ⟨j₀, hj₀, huniq⟩ := hP.2 γ (Set.mem_univ γ)
  rw [Finset.sum_eq_single j₀]
  · rw [coeff_admissible_cone_term hadm,
      ite_eq_left_iff.mpr fun h ↦ absurd (memExponentCone_iff_le_and_support_sub.mp hj₀) h]
  · intro j _ hne; rw [coeff_admissible_cone_term hadm]
    exact ite_eq_right_iff.mpr fun h ↦
      (hne (huniq j (memExponentCone_iff_le_and_support_sub.mpr h))).elim
  · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim

/-- Generating-series summation formula for an admissible cone family partitioning `Oᶜ`. -/
theorem indSeries_eq_sum_of_isAdmissibleConeFamily_compl {n m : ℕ} {O : LowerSet (Fin n →₀ ℕ)}
    {u : Fin m → (Fin n →₀ ℕ)} {S : Fin m → Finset (Fin n)}
    (hA : IsAdmissibleConeFamily O ((O : Set (Fin n →₀ ℕ))ᶜ) u S) :
    indSeries O = ∑ j : Fin m, MvPowerSeries.monomial (u j) 1 *
      affineSubseries (S j) (fun _ ↦ 1) (O.borderIndex (u j)) := by
  obtain ⟨hP, hadm⟩ := hA; rw [MvPolynomial.isExponentConePartition_iff] at hP
  ext γ; rw [coeff_indSeries, map_sum]
  by_cases hγ : γ ∈ O
  · rw [O.borderIndex_of_mem hγ, Nat.cast_zero]; symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [coeff_admissible_cone_term hadm]
    exact ite_eq_right_iff.mpr fun h ↦
      (hP.1 j γ (memExponentCone_iff_le_and_support_sub.mpr h) hγ).elim
  · obtain ⟨j₀, hj₀, huniq⟩ := hP.2 γ hγ
    rw [Finset.sum_eq_single j₀]
    · rw [coeff_admissible_cone_term hadm,
        ite_eq_left_iff.mpr fun h ↦ absurd (memExponentCone_iff_le_and_support_sub.mp hj₀) h]
    · intro j _ hne; rw [coeff_admissible_cone_term hadm]
      exact ite_eq_right_iff.mpr fun h ↦
        (hne (huniq j (memExponentCone_iff_le_and_support_sub.mpr h))).elim
    · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim

/-! ### 3. Admissible vs. Non-Admissible Decompositions and Singleton Necessity on `ex311` -/

private lemma memExponentCone_pairExp_empty_iff {a b x y : ℕ} :
    MvPolynomial.MemExponentCone (pairExp a b) ∅ (pairExp x y) ↔ x = a ∧ y = b := by
  rw [MvPolynomial.memExponentCone_iff, pairExp_le_pairExp_iff]
  refine ⟨fun ⟨⟨hx, hy⟩, hsupp⟩ ↦ ⟨?_, ?_⟩,
    fun ⟨rfl, rfl⟩ ↦ ⟨⟨le_rfl, le_rfl⟩, fun _ h ↦ ?_⟩⟩
  · by_contra hne; exact Finset.notMem_empty 0 (hsupp 0 (by simp; omega))
  · by_contra hne; exact Finset.notMem_empty 1 (hsupp 1 (by simp; omega))
  · exact absurd h (lt_irrefl _)

private lemma memExponentCone_pairExp_zero_iff {a b x y : ℕ} :
    MvPolynomial.MemExponentCone (pairExp a b) {0} (pairExp x y) ↔ a ≤ x ∧ y = b := by
  rw [MvPolynomial.memExponentCone_iff, pairExp_le_pairExp_iff]
  refine ⟨fun ⟨⟨hx, hy⟩, hsupp⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, rfl⟩ ↦ ⟨⟨hx, le_rfl⟩, fun k hlt ↦ ?_⟩⟩
  · by_contra hne
    exact Fin.zero_ne_one.symm (Finset.mem_singleton.mp (hsupp 1 (by simp; omega)))
  · rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · exact Finset.mem_singleton_self 0
    · simp at hlt

private lemma memExponentCone_pairExp_pair_iff {a b x y : ℕ} :
    MvPolynomial.MemExponentCone (pairExp a b) {0, 1} (pairExp x y) ↔ a ≤ x ∧ b ≤ y := by
  rw [MvPolynomial.memExponentCone_iff, pairExp_le_pairExp_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun k _ ↦ ?_⟩⟩
  rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> simp

/-- Apex tuple `(x_2^3, x_1 x_2^2, x_1 x_2, x_1^3)` of the four-cone partition. -/
noncomputable def ex311FourConeApex : Fin 4 → (Fin 2 →₀ ℕ) :=
  ![pairExp 0 3, pairExp 1 2, pairExp 1 1, pairExp 3 0]

/-- Explicit formula for `ex311FourConeApex`. -/
theorem ex311FourConeApex_def :
    ex311FourConeApex = ![pairExp 0 3, pairExp 1 2, pairExp 1 1, pairExp 3 0] := (rfl)

/-- Direction sets `({0, 1}, {0}, {0}, {0})` of the four-cone partition of `ex311OrderIdealᶜ`. -/
def ex311FourConeDirs : Fin 4 → Finset (Fin 2) := ![{0, 1}, {0}, {0}, {0}]

/-- Explicit formula for `ex311FourConeDirs`. -/
theorem ex311FourConeDirs_def : ex311FourConeDirs = ![{0, 1}, {0}, {0}, {0}] := (rfl)

/-- `(ex311FourConeApex, ex311FourConeDirs)` partitions `(ex311OrderIdeal : Set (Fin 2 →₀ ℕ))ᶜ`.
-/
theorem isExponentConePartition_ex311FourCone :
    MvPolynomial.IsExponentConePartition ((ex311OrderIdeal : Set (Fin 2 →₀ ℕ))ᶜ)
      ex311FourConeApex ex311FourConeDirs := by
  let P (x y : ℕ) : Fin 4 → Prop := ![3 ≤ y, 1 ≤ x ∧ y = 2, 1 ≤ x ∧ y = 1, 3 ≤ x ∧ y = 0]
  have hj_iff (j : Fin 4) (x y : ℕ) :
      MvPolynomial.MemExponentCone (ex311FourConeApex j) (ex311FourConeDirs j)
        (pairExp x y) ↔ P x y j := by
    rw [ex311FourConeApex_def, ex311FourConeDirs_def]; fin_cases j <;> dsimp [P]
    · rw [memExponentCone_pairExp_pair_iff]; omega
    · exact memExponentCone_pairExp_zero_iff
    · exact memExponentCone_pairExp_zero_iff
    · exact memExponentCone_pairExp_zero_iff
  have huniq {x y : ℕ} (k : Fin 4) (hk : P x y k) (j : Fin 4)
      (hj : MvPolynomial.MemExponentCone (ex311FourConeApex j) (ex311FourConeDirs j)
        (pairExp x y)) : j = k := by
    have hj' := (hj_iff j x y).mp hj; apply Fin.ext
    fin_cases k <;> fin_cases j <;> dsimp [P] at hk hj' ⊢ <;> omega
  rw [MvPolynomial.isExponentConePartition_iff]
  refine ⟨fun j γ hcone hmem ↦ ?_, fun γ hγ ↦ ?_⟩
  · rw [eq_pairExp γ] at hcone; have hcone' := (hj_iff j (γ 0) (γ 1)).mp hcone
    have hmem' := mem_ex311OrderIdeal_iff.mp hmem; fin_cases j <;> dsimp [P] at hcone' <;> omega
  · rw [eq_pairExp γ]
    have hnot : ¬ ((γ 0 ≤ 2 ∧ γ 1 = 0) ∨ (γ 0 = 0 ∧ γ 1 ≤ 2)) := by
      simpa [mem_ex311OrderIdeal_iff] using hγ
    obtain ⟨k, hk⟩ : ∃ k : Fin 4, P (γ 0) (γ 1) k := by
      have hc : P (γ 0) (γ 1) 0 ∨ P (γ 0) (γ 1) 1 ∨ P (γ 0) (γ 1) 2 ∨ P (γ 0) (γ 1) 3 := by
        dsimp [P]; omega
      rcases hc with h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
    exact ⟨k, (hj_iff k _ _).mpr hk, huniq k hk⟩

/-- `(ex311FourConeApex, ex311FourConeDirs)` is not admissible for `ex311OrderIdeal`. -/
theorem not_isAdmissibleConeFamily_ex311FourCone :
    ¬ IsAdmissibleConeFamily ex311OrderIdeal ((ex311OrderIdeal : Set (Fin 2 →₀ ℕ))ᶜ)
      ex311FourConeApex ex311FourConeDirs := by
  intro ⟨_, hadm⟩
  have heq := hadm 2 (pairExp 1 0) (by
    rw [ex311FourConeDirs_def, mem_termSet_iff]; intro i hi
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp at hi ⊢)
  have hu2 : ex311FourConeApex 2 = pairExp 1 1 := rfl
  rw [hu2, pairExp_add, degree_pairExp, borderIndex_ex311_one_one,
    borderIndex_ex311_two_one] at heq
  omega

/-- The four-cone sum disagrees with `indSeries ex311OrderIdeal` at `pairExp 2 1`. -/
theorem indSeries_ex311OrderIdeal_ne_fourConeSum :
    indSeries ex311OrderIdeal ≠ ∑ j : Fin 4, MvPowerSeries.monomial (ex311FourConeApex j) 1 *
      affineSubseries (ex311FourConeDirs j) (fun _ ↦ 1)
        (ex311OrderIdeal.borderIndex (ex311FourConeApex j)) := by
  intro heq; have hc := congrArg (MvPowerSeries.coeff (pairExp 2 1)) heq
  rw [coeff_indSeries, borderIndex_ex311_two_one, Nat.cast_one, map_sum, Fin.sum_univ_four,
    ex311FourConeApex_def, ex311FourConeDirs_def] at hc; dsimp at hc
  have hsupp2 : (pairExp 1 0).support ⊆ ({0} : Finset (Fin 2)) := fun k hk ↦ by
    rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · exact Finset.mem_singleton_self 0
    · simp [Finsupp.mem_support_iff] at hk
  simp only [coeff_monomial_mul_affineSubseries_ones, pairExp_le_pairExp_iff, pairExp_sub,
    degree_pairExp, borderIndex_ex311_one_one, hsupp2] at hc; norm_num at hc

/-- Apex tuple of the seven exterior cones listed in the example discussion of `ex311OrderIdeal`.
-/
noncomputable def ex311PrintedSevenConeApex : Fin 7 → (Fin 2 →₀ ℕ) :=
  ![pairExp 0 3, pairExp 1 3, pairExp 2 3, pairExp 3 3, pairExp 3 2, pairExp 3 1, pairExp 3 0]

/-- Explicit formula for `ex311PrintedSevenConeApex`. -/
theorem ex311PrintedSevenConeApex_def : ex311PrintedSevenConeApex =
    ![pairExp 0 3, pairExp 1 3, pairExp 2 3, pairExp 3 3,
      pairExp 3 2, pairExp 3 1, pairExp 3 0] := (rfl)

/-- Direction sets of the seven exterior cones for `ex311OrderIdeal`. -/
def ex311PrintedSevenConeDirs : Fin 7 → Finset (Fin 2) := ![{1}, {1}, {1}, {0, 1}, {0}, {0}, {0}]

/-- Explicit formula for `ex311PrintedSevenConeDirs`. -/
theorem ex311PrintedSevenConeDirs_def :
    ex311PrintedSevenConeDirs = ![{1}, {1}, {1}, {0, 1}, {0}, {0}, {0}] := (rfl)

/-- The seven exterior cones omit `pairExp 1 1 ∉ ex311OrderIdeal` and do not partition `Oᶜ`. -/
theorem not_isExponentConePartition_ex311PrintedSevenCone :
    pairExp 1 1 ∉ ex311OrderIdeal ∧
      (∀ j : Fin 7, ¬ MvPolynomial.MemExponentCone (ex311PrintedSevenConeApex j)
        (ex311PrintedSevenConeDirs j) (pairExp 1 1)) ∧
      ¬ MvPolynomial.IsExponentConePartition ((ex311OrderIdeal : Set (Fin 2 →₀ ℕ))ᶜ)
          ex311PrintedSevenConeApex ex311PrintedSevenConeDirs := by
  have hnotO : pairExp 1 1 ∉ ex311OrderIdeal := by simp
  have hnone : ∀ j : Fin 7, ¬ MvPolynomial.MemExponentCone (ex311PrintedSevenConeApex j)
      (ex311PrintedSevenConeDirs j) (pairExp 1 1) := fun j hcone ↦ by
    have hle := (MvPolynomial.memExponentCone_iff.mp hcone).1
    fin_cases j <;> simp [ex311PrintedSevenConeApex_def, pairExp_le_pairExp_iff] at hle
  refine ⟨hnotO, hnone, fun hP ↦ ?_⟩
  obtain ⟨j, hj, _⟩ := (MvPolynomial.isExponentConePartition_iff.mp hP).2 (pairExp 1 1) hnotO
  exact hnone j hj

/-- Apex tuple `(x_2^3, x_1 x_2^2, x_1 x_2, x_1^2 x_2, x_1^3)` of the economic five-cone
partition. -/
noncomputable def ex311FiveConeApex : Fin 5 → (Fin 2 →₀ ℕ) :=
  ![pairExp 0 3, pairExp 1 2, pairExp 1 1, pairExp 2 1, pairExp 3 0]

/-- Explicit formula for `ex311FiveConeApex`. -/
theorem ex311FiveConeApex_def : ex311FiveConeApex =
    ![pairExp 0 3, pairExp 1 2, pairExp 1 1, pairExp 2 1, pairExp 3 0] := (rfl)

/-- Direction sets `({0, 1}, {0}, ∅, {0}, {0})` of the economic five-cone partition. -/
def ex311FiveConeDirs : Fin 5 → Finset (Fin 2) := ![{0, 1}, {0}, ∅, {0}, {0}]

/-- Explicit formula for `ex311FiveConeDirs`. -/
theorem ex311FiveConeDirs_def : ex311FiveConeDirs = ![{0, 1}, {0}, ∅, {0}, {0}] := (rfl)

/-- `(ex311FiveConeApex, ex311FiveConeDirs)` is an admissible cone family partitioning
`ex311OrderIdealᶜ`. -/
theorem isAdmissibleConeFamily_ex311FiveCone :
    IsAdmissibleConeFamily ex311OrderIdeal ((ex311OrderIdeal : Set (Fin 2 →₀ ℕ))ᶜ)
      ex311FiveConeApex ex311FiveConeDirs := by
  let P (x y : ℕ) : Fin 5 → Prop :=
    ![3 ≤ y, 1 ≤ x ∧ y = 2, x = 1 ∧ y = 1, 2 ≤ x ∧ y = 1, 3 ≤ x ∧ y = 0]
  have hj_iff (j : Fin 5) (x y : ℕ) :
      MvPolynomial.MemExponentCone (ex311FiveConeApex j) (ex311FiveConeDirs j)
        (pairExp x y) ↔ P x y j := by
    rw [ex311FiveConeApex_def, ex311FiveConeDirs_def]; fin_cases j <;> dsimp [P]
    · rw [memExponentCone_pairExp_pair_iff]; omega
    · exact memExponentCone_pairExp_zero_iff
    · exact memExponentCone_pairExp_empty_iff
    · exact memExponentCone_pairExp_zero_iff
    · exact memExponentCone_pairExp_zero_iff
  have huniq {x y : ℕ} (k : Fin 5) (hk : P x y k) (j : Fin 5)
      (hj : MvPolynomial.MemExponentCone (ex311FiveConeApex j) (ex311FiveConeDirs j)
        (pairExp x y)) : j = k := by
    have hj' := (hj_iff j x y).mp hj; apply Fin.ext
    fin_cases k <;> fin_cases j <;> dsimp [P] at hk hj' ⊢ <;> omega
  refine ⟨MvPolynomial.isExponentConePartition_iff.mpr ⟨fun j γ hcone hmem ↦ ?_, fun γ hγ ↦ ?_⟩,
    fun j β hβ ↦ ?_⟩
  · rw [eq_pairExp γ] at hcone; have hcone' := (hj_iff j (γ 0) (γ 1)).mp hcone
    have hmem' := mem_ex311OrderIdeal_iff.mp hmem; fin_cases j <;> dsimp [P] at hcone' <;> omega
  · rw [eq_pairExp γ]
    have hnot : ¬ ((γ 0 ≤ 2 ∧ γ 1 = 0) ∨ (γ 0 = 0 ∧ γ 1 ≤ 2)) := by
      simpa [mem_ex311OrderIdeal_iff] using hγ
    obtain ⟨k, hk⟩ : ∃ k : Fin 5, P (γ 0) (γ 1) k := by
      have hc : P (γ 0) (γ 1) 0 ∨ P (γ 0) (γ 1) 1 ∨ P (γ 0) (γ 1) 2 ∨ P (γ 0) (γ 1) 3 ∨
          P (γ 0) (γ 1) 4 := by dsimp [P]; omega
      rcases hc with h | h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨4, h⟩
    exact ⟨k, (hj_iff k _ _).mpr hk, huniq k hk⟩
  · rw [eq_pairExp β, ex311FiveConeDirs_def] at hβ; rw [eq_pairExp β, ex311FiveConeApex_def]
    fin_cases j <;> dsimp at hβ ⊢
    · simp [pairExp_add, borderIndex_ex311OrderIdeal_pairExp]; split_ifs <;> omega
    · have hβ1 : β 1 = 0 := by simpa using mem_termSet_iff.mp hβ 1 (by decide)
      simp [hβ1, pairExp_add, borderIndex_ex311OrderIdeal_pairExp]
    · have hβ0 : β 0 = 0 := by simpa using mem_termSet_iff.mp hβ 0 (by decide)
      have hβ1 : β 1 = 0 := by simpa using mem_termSet_iff.mp hβ 1 (by decide)
      simp [hβ0, hβ1]
    · have hβ1 : β 1 = 0 := by simpa using mem_termSet_iff.mp hβ 1 (by decide)
      simp [hβ1, pairExp_add, borderIndex_ex311OrderIdeal_pairExp]; omega
    · have hβ1 : β 1 = 0 := by simpa using mem_termSet_iff.mp hβ 1 (by decide)
      simp [hβ1, pairExp_add, borderIndex_ex311OrderIdeal_pairExp]; split_ifs <;> omega

/-- Closed-form five-term generating series for `ex311OrderIdeal`. -/
theorem indSeries_ex311OrderIdeal_eq_fiveConeSum :
    indSeries ex311OrderIdeal =
      MvPowerSeries.monomial (pairExp 0 3) 1 * affineSeries (fun _ : Fin 2 ↦ 1) 1 +
        MvPowerSeries.monomial (pairExp 1 2) 1 * affineSubseries {0} (fun _ ↦ 1) 1 +
        MvPowerSeries.monomial (pairExp 1 1) 1 +
        MvPowerSeries.monomial (pairExp 2 1) 1 * affineSubseries {0} (fun _ ↦ 1) 1 +
        MvPowerSeries.monomial (pairExp 3 0) 1 * affineSubseries {0} (fun _ ↦ 1) 1 := by
  rw [indSeries_eq_sum_of_isAdmissibleConeFamily_compl isAdmissibleConeFamily_ex311FiveCone,
    Fin.sum_univ_five, ex311FiveConeApex_def, ex311FiveConeDirs_def]; dsimp
  have huniv : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
  have h03 : ex311OrderIdeal.borderIndex (pairExp 0 3) = 1 := by
    simp [borderIndex_ex311OrderIdeal_pairExp]
  have h12 : ex311OrderIdeal.borderIndex (pairExp 1 2) = 1 := by
    simp [borderIndex_ex311OrderIdeal_pairExp]
  have h30 : ex311OrderIdeal.borderIndex (pairExp 3 0) = 1 := by
    simp [borderIndex_ex311OrderIdeal_pairExp]
  have hC1 : (MvPowerSeries.C 1 : MvPowerSeries (Fin 2) ℚ) = 1 := by simp
  rw [huniv, affineSubseries_univ, affineSubseries_empty, h03, h12, borderIndex_ex311_one_one,
    borderIndex_ex311_two_one, h30, Nat.cast_one, hC1, mul_one]

private lemma pairExp_mem_termSet_of_mem_zero {k : ℕ} {S : Finset (Fin 2)} (h0 : 0 ∈ S) :
    pairExp k 0 ∈ termSet S := by
  rw [mem_termSet_iff]; intro i hi
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · exact (hi h0).elim
  · simp

private lemma pairExp_mem_termSet_of_mem_one {k : ℕ} {S : Finset (Fin 2)} (h1 : 1 ∈ S) :
    pairExp 0 k ∈ termSet S := by
  rw [mem_termSet_iff]; intro i hi
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · simp
  · exact (hi h1).elim

private lemma exists_singleton_one_one_of_admissible {m : ℕ} {E : Set (Fin 2 →₀ ℕ)}
    (h11 : pairExp 1 1 ∈ E) {u : Fin m → (Fin 2 →₀ ℕ)} {S : Fin m → Finset (Fin 2)}
    (hA : IsAdmissibleConeFamily ex311OrderIdeal E u S) :
    ∃ j : Fin m, u j = pairExp 1 1 ∧ S j = ∅ := by
  obtain ⟨hP, hadm⟩ := hA
  obtain ⟨j, hcone, _⟩ := (MvPolynomial.isExponentConePartition_iff.mp hP).2 (pairExp 1 1) h11
  obtain ⟨hle, hsupp⟩ := MvPolynomial.memExponentCone_iff.mp hcone
  have hu0 : u j 0 ≤ 1 := by simpa using hle 0
  have hu1 : u j 1 ≤ 1 := by simpa using hle 1
  have h12 : ex311OrderIdeal.borderIndex (pairExp 1 2) = 1 := by
    simp [borderIndex_ex311OrderIdeal_pairExp]
  have huj_eq : u j = pairExp 1 1 := by
    rw [eq_pairExp (u j)]
    rcases Nat.eq_zero_or_pos (u j 0) with h0 | h0 <;>
      rcases Nat.eq_zero_or_pos (u j 1) with h1 | h1
    · have hβ : pairExp 1 1 ∈ termSet (S j) := by
        rw [← pairExp_add 1 0 0 1]
        exact add_mem_termSet (pairExp_mem_termSet_of_mem_zero (hsupp 0 (by simp [h0])))
          (pairExp_mem_termSet_of_mem_one (hsupp 1 (by simp [h1])))
      have heq := hadm j (pairExp 1 1) hβ
      have hju : u j = pairExp 0 0 := by rw [eq_pairExp (u j), h0, h1]
      rw [hju, pairExp_add, borderIndex_ex311_one_one, degree_pairExp,
        ex311OrderIdeal.borderIndex_of_mem (by simp)] at heq; omega
    · have h1_eq : u j 1 = 1 := by omega
      have heq := hadm j (pairExp 2 0) (pairExp_mem_termSet_of_mem_zero (hsupp 0 (by simp [h0])))
      have hju : u j = pairExp 0 1 := by rw [eq_pairExp (u j), h0, h1_eq]
      rw [hju, pairExp_add, degree_pairExp, borderIndex_ex311_two_one,
        ex311OrderIdeal.borderIndex_of_mem (by simp)] at heq; omega
    · have h0_eq : u j 0 = 1 := by omega
      have heq := hadm j (pairExp 0 2) (pairExp_mem_termSet_of_mem_one (hsupp 1 (by simp [h1])))
      have hju : u j = pairExp 1 0 := by rw [eq_pairExp (u j), h0_eq, h1]
      rw [hju, pairExp_add, degree_pairExp, h12,
        ex311OrderIdeal.borderIndex_of_mem (by simp)] at heq; omega
    · congr 1 <;> omega
  refine ⟨j, huj_eq, Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ ?_⟩
  rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
  · have heq := hadm j (pairExp 1 0) (pairExp_mem_termSet_of_mem_zero hk)
    rw [huj_eq, pairExp_add, degree_pairExp, borderIndex_ex311_two_one,
      borderIndex_ex311_one_one] at heq; omega
  · have heq := hadm j (pairExp 0 1) (pairExp_mem_termSet_of_mem_one hk)
    rw [huj_eq, pairExp_add, degree_pairExp, h12, borderIndex_ex311_one_one] at heq; omega

/-- Every admissible cone decomposition of `ex311OrderIdealᶜ` includes `pairExp 1 1` as a
singleton cone (`S j = ∅`). -/
theorem exists_singleton_one_one_of_isAdmissibleConeFamily_ex311 {m : ℕ}
    {u : Fin m → (Fin 2 →₀ ℕ)} {S : Fin m → Finset (Fin 2)}
    (hA : IsAdmissibleConeFamily ex311OrderIdeal ((ex311OrderIdeal : Set (Fin 2 →₀ ℕ))ᶜ) u S) :
    ∃ j : Fin m, u j = pairExp 1 1 ∧ S j = ∅ :=
  exists_singleton_one_one_of_admissible (by simp) hA

/-- Every admissible cone decomposition of `Set.univ` for `ex311OrderIdeal` includes `pairExp 1 1`
as a singleton cone (`S j = ∅`). -/
theorem exists_singleton_one_one_of_isAdmissibleConeFamily_ex311_univ {m : ℕ}
    {u : Fin m → (Fin 2 →₀ ℕ)} {S : Fin m → Finset (Fin 2)}
    (hA : IsAdmissibleConeFamily ex311OrderIdeal Set.univ u S) :
    ∃ j : Fin m, u j = pairExp 1 1 ∧ S j = ∅ :=
  exists_singleton_one_one_of_admissible (Set.mem_univ _) hA

end Papers.arxiv_0710_5415
