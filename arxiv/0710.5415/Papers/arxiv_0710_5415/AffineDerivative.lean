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

public import PaperLib.RingTheory.MvPowerSeries.ExpLog
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Papers.arxiv_0710_5415.AffineSeries

import TauCeti.RingTheory.MvPowerSeries.Rename

/-!
# Formal Binomial Derivative Identity and Low-Dimensional Affine Series

This module continues the formalization of `Papers.arxiv_0710_5415.AffineSeries` by proving the
formal binomial partial-derivative representation `(∂/∂t)(t^b ∏ (1 - t^{a_i} x_i)⁻¹)|_{t=1} =
P_n(x; a; b)` via `t = 1 + u` (`u = X none`), deriving the one- and two-variable rational closed
forms for `n = 1, 2`, and verifying the counterexample for the misprinted two-variable series at
`b = 1`.

## Main declarations

* `Papers.arxiv_0710_5415.evalAuxZero`,
  `Papers.arxiv_0710_5415.constantCoeff_one_sub_formalBinom_mul_X_some`,
  `Papers.arxiv_0710_5415.evalAuxZero_pderiv_formalBinom_mul_prod_inv`: partial-derivative
  representation `(∂/∂t)(t^b ∏ (1 - t^{a_i} x_i)⁻¹)|_{t=1} = P_n(x; a; b)` modeled algebraically
  via `t = 1 + u` (`u = X none`) and `MvPowerSeries.formalBinom` in
  `MvPowerSeries (Option (Fin n)) ℚ`.
* `Papers.arxiv_0710_5415.affineSeries_fin_one_weight`,
  `Papers.arxiv_0710_5415.affineSeries_fin_one`,
  `Papers.arxiv_0710_5415.affineSubseries_singleton_eq_inv`,
  `Papers.arxiv_0710_5415.affineSeries_fin_two`,
  `Papers.arxiv_0710_5415.printedP2Series`,
  `Papers.arxiv_0710_5415.printedP2Series_ne_affineSeries_fin_two`,
  `Papers.arxiv_0710_5415.printedP2Series_ne_affineSeries`: low-dimensional closed forms in
  dimensions `1` and `2`, alongside the counterexample separating the literal `i_1 + i_2 b`
  coefficient formula from the two-variable rational expression at `b = 1`.

## Source correspondence

* `border.tex` (arXiv:0710.5415, 2025-03-02 source revision):
  * `\label{eq:3}` (lines 476–483): `Papers.arxiv_0710_5415.evalAuxZero`,
    `Papers.arxiv_0710_5415.evalAuxZero_def`,
    `Papers.arxiv_0710_5415.evalAuxZero_apply`,
    `Papers.arxiv_0710_5415.coeff_evalAuxZero`,
    `Papers.arxiv_0710_5415.evalAuxZero_C`,
    `Papers.arxiv_0710_5415.evalAuxZero_X_none`,
    `Papers.arxiv_0710_5415.evalAuxZero_X_some`,
    `Papers.arxiv_0710_5415.constantCoeff_evalAuxZero`,
    `Papers.arxiv_0710_5415.evalAuxZero_inv`,
    `Papers.arxiv_0710_5415.evalAuxZero_formalBinom_X_none`,
    `Papers.arxiv_0710_5415.evalAuxZero_pderiv_none_formalBinom_X_none`,
    `Papers.arxiv_0710_5415.constantCoeff_one_sub_formalBinom_mul_X_some`,
    `Papers.arxiv_0710_5415.constantCoeff_one_sub_formalBinom_mul_X_some_ne_zero`,
    `Papers.arxiv_0710_5415.evalAuxZero_pderiv_formalBinom_mul_prod_inv`
  * `\label{eq:P12}` (lines 290–300):
    `Papers.arxiv_0710_5415.affineSeries_fin_one_weight`,
    `Papers.arxiv_0710_5415.affineSeries_fin_one`,
    `Papers.arxiv_0710_5415.affineSubseries_singleton_eq_inv`,
    `Papers.arxiv_0710_5415.affineSeries_fin_two`,
    `Papers.arxiv_0710_5415.printedP2Series`,
    `Papers.arxiv_0710_5415.printedP2Series_def`,
    `Papers.arxiv_0710_5415.coeff_printedP2Series`,
    `Papers.arxiv_0710_5415.printedP2Series_ne_affineSeries_fin_two`,
    `Papers.arxiv_0710_5415.printedP2Series_ne_affineSeries`

## Formalization Notes

* In `border.tex` (arXiv:0710.5415, 2025-03-02 source revision, line 296), the two-variable
  series is printed as
  `\sum_{i_1=0}^\infty \sum_{i_2=0}^\infty (i_1 + i_2 b) y_1^{i_1} y_2^{i_2}`, omitting `+`
  between `i_2` and `b` (whereas `\label{def:P}` and `\label{thm:Pn}` at `a_1 = a_2 = 1` give
  coefficient `i_1 + i_2 + b`, matching the rational expression on line 298).
  `Papers.arxiv_0710_5415.printedP2Series_ne_affineSeries_fin_two` verifies at `b = 1` that the
  printed `i_1 + i_2 b` series has constant coefficient `0` while the rational right-hand side on
  line 298 has constant coefficient `1`, and `Papers.arxiv_0710_5415.affineSeries_fin_two`
  proves the identity for `affineSeries (fun _ : Fin 2 ↦ 1) b` (with coefficient `i_1 + i_2 + b`).
-/

public section

namespace Papers.arxiv_0710_5415

/-! ### 1. Formal Binomial Partial-Derivative Identity at `t = 1` -/

/-- The `ℚ`-algebra homomorphism `MvPowerSeries (Option (Fin n)) ℚ →ₐ[ℚ] MvPowerSeries (Fin n) ℚ`
evaluating the auxiliary variable `u = X none` at `0` (setting `t = 1 + u` equal to `1`) and
mapping each `X (some i)` to `X i`. -/
noncomputable def evalAuxZero {n : ℕ} :
    MvPowerSeries (Option (Fin n)) ℚ →ₐ[ℚ] MvPowerSeries (Fin n) ℚ :=
  MvPowerSeries.killCompl Function.Embedding.some

/-- Explicit definition of `evalAuxZero` in terms of `MvPowerSeries.killCompl`. -/
theorem evalAuxZero_def {n : ℕ} :
    evalAuxZero (n := n) = MvPowerSeries.killCompl Function.Embedding.some := (rfl)

/-- Function-level characterization of `evalAuxZero F` on multi-indices `α : Fin n →₀ ℕ`. -/
theorem evalAuxZero_apply {n : ℕ} (F : MvPowerSeries (Option (Fin n)) ℚ) :
    evalAuxZero F = fun α ↦ MvPowerSeries.coeff (α.embDomain Function.Embedding.some) F := by
  ext α; exact MvPowerSeries.coeff_killCompl F α

/-- The `α`-th coefficient of `evalAuxZero F` is `coeff (α.embDomain Embedding.some) F`. -/
@[simp, grind =]
theorem coeff_evalAuxZero {n : ℕ} (F : MvPowerSeries (Option (Fin n)) ℚ) (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α (evalAuxZero F) =
      MvPowerSeries.coeff (α.embDomain Function.Embedding.some) F :=
  MvPowerSeries.coeff_killCompl F α

/-- `evalAuxZero` preserves scalar power series `C r`. -/
@[simp]
theorem evalAuxZero_C {n : ℕ} (r : ℚ) :
    evalAuxZero (MvPowerSeries.C r : MvPowerSeries (Option (Fin n)) ℚ) = MvPowerSeries.C r :=
  MvPowerSeries.killCompl_C r

/-- `evalAuxZero` sends the auxiliary variable `X none` to `0`. -/
@[simp]
theorem evalAuxZero_X_none {n : ℕ} :
    evalAuxZero (MvPowerSeries.X (none : Option (Fin n))) = 0 :=
  MvPowerSeries.killCompl_X_eq_zero (by simp)

/-- `evalAuxZero` sends each variable `X (some i)` to `X i`. -/
@[simp]
theorem evalAuxZero_X_some {n : ℕ} (i : Fin n) :
    evalAuxZero (MvPowerSeries.X (some i : Option (Fin n))) = MvPowerSeries.X i :=
  MvPowerSeries.killCompl_X (e := Function.Embedding.some) i

/-- `evalAuxZero` preserves constant coefficients. -/
@[simp]
theorem constantCoeff_evalAuxZero {n : ℕ} (F : MvPowerSeries (Option (Fin n)) ℚ) :
    MvPowerSeries.constantCoeff (evalAuxZero F) = MvPowerSeries.constantCoeff F := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_evalAuxZero, Finsupp.embDomain_zero]

/-- `evalAuxZero` commutes with multiplicative inverses in `MvPowerSeries (Option (Fin n)) ℚ`. -/
@[simp]
theorem evalAuxZero_inv {n : ℕ} (F : MvPowerSeries (Option (Fin n)) ℚ) :
    evalAuxZero F⁻¹ = (evalAuxZero F)⁻¹ := by
  by_cases h0 : MvPowerSeries.constantCoeff F = 0
  · have h1 : MvPowerSeries.constantCoeff (evalAuxZero F) = 0 := by simp [h0]
    rw [MvPowerSeries.inv_eq_zero.mpr h0, MvPowerSeries.inv_eq_zero.mpr h1, map_zero]
  · symm
    rw [MvPowerSeries.inv_eq_iff_mul_eq_one (by simpa using h0), ← map_mul,
      MvPowerSeries.inv_mul_cancel F h0, map_one]

private def auxNoneEmb (n : ℕ) : Unit ↪ Option (Fin n) := ⟨fun _ ↦ none, fun _ _ _ ↦ rfl⟩

private lemma evalAuxZero_rename_auxNoneEmb {n : ℕ} (P : MvPowerSeries Unit ℚ) :
    evalAuxZero (MvPowerSeries.rename (auxNoneEmb n) P) =
      MvPowerSeries.C (MvPowerSeries.constantCoeff P) := by
  ext α; rw [coeff_evalAuxZero, MvPowerSeries.coeff_C]
  by_cases hα : α = 0
  · subst hα
    rw [ite_eq_left rfl, Finsupp.embDomain_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.constantCoeff_rename]
  · rw [ite_eq_right hα]
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hα
    exact MvPowerSeries.coeff_rename_eq_zero_of_apply_ne_zero (auxNoneEmb n) P (j := some i)
      (by rintro ⟨⟨⟩, h⟩; simp [auxNoneEmb] at h) (by simpa using hi)

private lemma rename_auxNoneEmb_formalBinom {n : ℕ} (c : ℚ) :
    MvPowerSeries.rename (auxNoneEmb n)
        (MvPowerSeries.formalBinom c (MvPowerSeries.X () : MvPowerSeries Unit ℚ)) =
      MvPowerSeries.formalBinom c (MvPowerSeries.X (none : Option (Fin n))) := by
  let g : Unit → MvPowerSeries (Option (Fin n)) ℚ := MvPowerSeries.X ∘ auxNoneEmb n
  have hg : MvPowerSeries.HasSubst g := MvPowerSeries.HasSubst.X_comp (auxNoneEmb n)
  have hu1 : IsNilpotent
      (MvPowerSeries.constantCoeff ((1 + (MvPowerSeries.X () : MvPowerSeries Unit ℚ)) - 1)) := by
    simp
  have hlog0 : IsNilpotent
      (MvPowerSeries.constantCoeff
        (c • MvPowerSeries.formalLog (1 + (MvPowerSeries.X () : MvPowerSeries Unit ℚ)))) := by
    rw [MvPowerSeries.constantCoeff_smul, MvPowerSeries.constantCoeff_formalLog (by simp),
      smul_zero]
    exact IsNilpotent.zero
  have hsub1 : MvPowerSeries.subst g (1 + (MvPowerSeries.X () : MvPowerSeries Unit ℚ)) =
      1 + MvPowerSeries.X (none : Option (Fin n)) := by
    rw [MvPowerSeries.subst_add hg, ← MvPowerSeries.coe_substAlgHom hg, map_one,
      MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_X hg]; rfl
  rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.formalBinom_def,
    MvPowerSeries.formalBinom_def, MvPowerSeries.subst_formalExp hg hlog0,
    ← MvPowerSeries.coe_substAlgHom hg, map_smul, MvPowerSeries.coe_substAlgHom,
    MvPowerSeries.subst_formalLog hg hu1, hsub1]

/-- Evaluating `formalBinom c (X none)` at `X none = 0` yields `1`. -/
@[simp]
theorem evalAuxZero_formalBinom_X_none {n : ℕ} (c : ℚ) :
    evalAuxZero (MvPowerSeries.formalBinom c (MvPowerSeries.X (none : Option (Fin n)))) = 1 := by
  rw [← rename_auxNoneEmb_formalBinom, evalAuxZero_rename_auxNoneEmb,
    MvPowerSeries.constantCoeff_formalBinom c (by simp), map_one]

/-- Evaluating `∂_{none}(formalBinom c (X none))` at `X none = 0` yields `C c`. -/
@[simp]
theorem evalAuxZero_pderiv_none_formalBinom_X_none {n : ℕ} (c : ℚ) :
    evalAuxZero
      (MvPowerSeries.pderiv (R := ℚ) none
        (MvPowerSeries.formalBinom c (MvPowerSeries.X (none : Option (Fin n))))) =
      MvPowerSeries.C c := by
  have hpde := MvPowerSeries.one_add_mul_pderiv_formalBinom c
    (f := MvPowerSeries.X (none : Option (Fin n))) (by simp) none
  simpa [MvPowerSeries.smul_eq_C_mul] using congrArg evalAuxZero hpde

/-- For every rational weight `a i` and index `i : Fin n`, the factor
`1 - formalBinom (a i) (X none) * X (some i)` has constant coefficient `1` (in particular, it is
invertible in `MvPowerSeries (Option (Fin n)) ℚ`). -/
@[simp]
theorem constantCoeff_one_sub_formalBinom_mul_X_some {n : ℕ} (a : Fin n → ℚ) (i : Fin n) :
    MvPowerSeries.constantCoeff
      (1 - MvPowerSeries.formalBinom (a i) (MvPowerSeries.X (none : Option (Fin n))) *
        MvPowerSeries.X (some i)) = 1 := by simp

/-- Consequently, the constant coefficient of `1 - formalBinom (a i) (X none) * X (some i)` is
nonzero. -/
theorem constantCoeff_one_sub_formalBinom_mul_X_some_ne_zero {n : ℕ} (a : Fin n → ℚ)
    (i : Fin n) :
    MvPowerSeries.constantCoeff
      (1 - MvPowerSeries.formalBinom (a i) (MvPowerSeries.X (none : Option (Fin n))) *
        MvPowerSeries.X (some i)) ≠ 0 := by simp

private lemma derivation_finset_prod {ι R A : Type*} [DecidableEq ι] [CommSemiring R]
    [CommSemiring A] [Algebra R A] (D : Derivation R A A) (s : Finset ι) (f : ι → A) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, D.leibniz, smul_eq_mul, smul_eq_mul, ih, Finset.mul_sum,
      Finset.cons_eq_insert, Finset.sum_insert ha, Finset.erase_insert ha, add_comm]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm,
      Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h)), mul_assoc]

private lemma prod_inv_mul_prod_sq {σ : Type*} (s : Finset σ) :
    (∏ j ∈ s, (1 - MvPowerSeries.X j : MvPowerSeries σ ℚ)⁻¹) *
        (∏ j ∈ s, (1 - MvPowerSeries.X j) ^ 2) =
      ∏ j ∈ s, (1 - MvPowerSeries.X j) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [sq, ← mul_assoc, MvPowerSeries.inv_mul_cancel _ (by simp), one_mul]

/-- **Partial-derivative generating-function identity**: modeling `t = 1 + u` via
`u = X (none : Option (Fin n))` and `t^c = formalBinom c (X none)`, differentiating
`t^b ∏_{i=1}^n (1 - t^{a_i} x_i)⁻¹` with respect to `u` and setting `u = 0` (`t = 1`) via
`evalAuxZero` recovers `affineSeries a b` for all `n : ℕ`, `a : Fin n → ℚ`, and `b : ℚ`. -/
theorem evalAuxZero_pderiv_formalBinom_mul_prod_inv {n : ℕ} (a : Fin n → ℚ) (b : ℚ) :
    evalAuxZero
      (MvPowerSeries.pderiv (R := ℚ) none
        (MvPowerSeries.formalBinom b (MvPowerSeries.X none) *
          ∏ i : Fin n,
            (1 - MvPowerSeries.formalBinom (a i) (MvPowerSeries.X none) *
              MvPowerSeries.X (some i))⁻¹)) =
      affineSeries a b := by
  let F₀ : MvPowerSeries (Option (Fin n)) ℚ :=
    MvPowerSeries.formalBinom b (MvPowerSeries.X none)
  let G : Fin n → MvPowerSeries (Option (Fin n)) ℚ := fun i ↦
    1 - MvPowerSeries.formalBinom (a i) (MvPowerSeries.X none) * MvPowerSeries.X (some i)
  have hG_eval : ∀ i : Fin n, evalAuxZero (G i)⁻¹ = (1 - MvPowerSeries.X i)⁻¹ := fun i ↦ by
    simp [G]
  have hG_pderiv : ∀ i : Fin n,
      evalAuxZero (MvPowerSeries.pderiv (R := ℚ) none (G i)⁻¹) =
        MvPowerSeries.C (a i) * MvPowerSeries.X i * (1 - MvPowerSeries.X i)⁻¹ ^ 2 := fun i ↦ by
    rw [MvPowerSeries.pderiv_inv']
    simp only [G, map_sub, Derivation.map_one_eq_zero, zero_sub, Derivation.leibniz, smul_eq_mul,
      MvPowerSeries.pderiv_X_of_ne (Option.some_ne_none i), mul_zero, zero_add]
    simp only [map_mul, map_neg, map_pow, evalAuxZero_inv, map_sub, map_one,
      evalAuxZero_formalBinom_X_none, evalAuxZero_X_some, one_mul,
      evalAuxZero_pderiv_none_formalBinom_X_none]; ring
  change evalAuxZero (MvPowerSeries.pderiv (R := ℚ) none (F₀ * ∏ i : Fin n, (G i)⁻¹)) = _
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivation_finset_prod]
  simp only [map_add, map_mul, map_sum, map_prod, F₀, evalAuxZero_formalBinom_X_none,
    evalAuxZero_pderiv_none_formalBinom_X_none, hG_eval, hG_pderiv, one_mul]
  suffices hmul :
      ((∑ x : Fin n,
          (∏ j ∈ (Finset.univ : Finset (Fin n)).erase x, (1 - MvPowerSeries.X j)⁻¹) *
            (MvPowerSeries.C (a x) * MvPowerSeries.X x * (1 - MvPowerSeries.X x)⁻¹ ^ 2)) +
        (∏ x : Fin n, (1 - MvPowerSeries.X x)⁻¹) * MvPowerSeries.C b) *
        (∏ j : Fin n, (1 - MvPowerSeries.X j) ^ 2) =
      affineSeries a b * (∏ j : Fin n, (1 - MvPowerSeries.X j) ^ 2) by
    have hcancel := congrArg (· * ∏ j : Fin n, (1 - MvPowerSeries.X j)⁻¹ ^ 2) hmul
    rw [mul_assoc, prod_one_sub_sq_mul_prod_inv_sq, mul_one, mul_assoc,
      prod_one_sub_sq_mul_prod_inv_sq, mul_one] at hcancel
    exact hcancel
  rw [affineSeries_mul_prod_one_sub_sq_eq_linear, add_mul, add_comm, Finset.sum_mul]
  congr 1
  · rw [show (∏ x : Fin n, (1 - MvPowerSeries.X x)⁻¹) * MvPowerSeries.C b *
        (∏ j : Fin n, (1 - MvPowerSeries.X j) ^ 2) =
      MvPowerSeries.C b *
        ((∏ x : Fin n, (1 - MvPowerSeries.X x)⁻¹) *
          ∏ j : Fin n, (1 - MvPowerSeries.X j) ^ 2) by ring,
      prod_inv_mul_prod_sq]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit := (Finset.mul_prod_erase Finset.univ
      (fun j : Fin n ↦ (1 - MvPowerSeries.X j : MvPowerSeries (Fin n) ℚ) ^ 2)
      (Finset.mem_univ i)).symm
    have hi_inv : (1 - MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ)⁻¹ ^ 2 *
        (1 - MvPowerSeries.X i) ^ 2 = 1 := by
      rw [← mul_pow, MvPowerSeries.inv_mul_cancel _ (by simp), one_pow]
    rw [hsplit, show (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (1 - MvPowerSeries.X j)⁻¹) *
        (MvPowerSeries.C (a i) * MvPowerSeries.X i * (1 - MvPowerSeries.X i)⁻¹ ^ 2) *
        ((1 - MvPowerSeries.X i) ^ 2 *
          ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (1 - MvPowerSeries.X j) ^ 2) =
      MvPowerSeries.C (a i) * MvPowerSeries.X i *
        ((1 - MvPowerSeries.X i)⁻¹ ^ 2 * (1 - MvPowerSeries.X i) ^ 2) *
        ((∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (1 - MvPowerSeries.X j)⁻¹) *
          ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (1 - MvPowerSeries.X j) ^ 2) by ring,
      hi_inv, prod_inv_mul_prod_sq, mul_one]

/-! ### 2. Low-Dimensional Specializations (`n = 1, 2`) and Printed `P_2` Counterexample -/

/-- One-variable rational closed form `P_1(y_1; a_1; b) = (b - (b - a_1) y_1) (1 - y_1)⁻²` in
`MvPowerSeries (Fin 1) ℚ`. -/
theorem affineSeries_fin_one_weight (a : Fin 1 → ℚ) (b : ℚ) :
    affineSeries a b =
      (MvPowerSeries.C b - MvPowerSeries.C (b - a 0) * MvPowerSeries.X 0) *
        (1 - MvPowerSeries.X 0)⁻¹ ^ 2 := by
  have hlin := affineSeries_mul_prod_one_sub_sq_eq_linear a b
  have herase : ((Finset.univ : Finset (Fin 1)).erase 0) = ∅ := by ext j; simp [Fin.eq_zero j]
  rw [Fin.prod_univ_one, Fin.prod_univ_one, Fin.sum_univ_one, herase, Finset.prod_empty,
    mul_one] at hlin
  have hnum : MvPowerSeries.C b * (1 - MvPowerSeries.X (0 : Fin 1)) +
      MvPowerSeries.C (a 0) * MvPowerSeries.X 0 =
      MvPowerSeries.C b - MvPowerSeries.C (b - a 0) * MvPowerSeries.X 0 := by
    rw [map_sub]; ring
  rw [hnum] at hlin
  have hcancel := congrArg (· * (1 - MvPowerSeries.X (0 : Fin 1))⁻¹ ^ 2) hlin
  have hinv : (1 - MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) ℚ) ^ 2 *
      (1 - MvPowerSeries.X 0)⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, MvPowerSeries.mul_inv_cancel _ (by simp), one_pow]
  rwa [mul_assoc, hinv, mul_one] at hcancel

/-- One-variable unit-weight rational closed form
`P_1(y_1; 1; b) = (b - (b - 1) y_1) (1 - y_1)⁻²` in `MvPowerSeries (Fin 1) ℚ`. -/
theorem affineSeries_fin_one (b : ℚ) :
    affineSeries (fun _ : Fin 1 ↦ 1) b =
      (MvPowerSeries.C b - MvPowerSeries.C (b - 1) * MvPowerSeries.X 0) *
        (1 - MvPowerSeries.X 0)⁻¹ ^ 2 :=
  affineSeries_fin_one_weight (fun _ ↦ 1) b

/-- Singleton-subset rational closed form inside `MvPowerSeries (Fin n) ℚ`:
`affineSubseries {i} a b = (C b - C (b - a i) * X i) * (1 - X i)⁻¹ ^ 2`. -/
theorem affineSubseries_singleton_eq_inv {n : ℕ} (i : Fin n) (a : Fin n → ℚ) (b : ℚ) :
    affineSubseries ({i} : Finset (Fin n)) a b =
      (MvPowerSeries.C b - MvPowerSeries.C (b - a i) * MvPowerSeries.X i) *
        (1 - MvPowerSeries.X i)⁻¹ ^ 2 := by
  have hlin := congrArg (MvPowerSeries.rename (fun _ : Fin 1 ↦ i))
    (affineSeries_mul_prod_one_sub_sq_eq_linear (fun _ : Fin 1 ↦ a i) b)
  have herase : ((Finset.univ : Finset (Fin 1)).erase 0) = ∅ := by ext j; simp [Fin.eq_zero j]
  rw [Fin.prod_univ_one, Fin.prod_univ_one, Fin.sum_univ_one, herase, Finset.prod_empty,
    mul_one] at hlin
  simp only [map_mul, map_add, map_sub, map_one, map_pow, MvPowerSeries.rename_C,
    MvPowerSeries.rename_X] at hlin
  rw [← affineSubseries_singleton] at hlin
  have hnum : MvPowerSeries.C b * (1 - MvPowerSeries.X i) +
      MvPowerSeries.C (a i) * MvPowerSeries.X i =
      MvPowerSeries.C b - MvPowerSeries.C (b - a i) * MvPowerSeries.X i := by
    rw [map_sub]; ring
  rw [hnum] at hlin
  have hcancel := congrArg (· * (1 - MvPowerSeries.X i)⁻¹ ^ 2) hlin
  have hinv : (1 - MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ) ^ 2 *
      (1 - MvPowerSeries.X i)⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, MvPowerSeries.mul_inv_cancel _ (by simp), one_pow]
  rwa [mul_assoc, hinv, mul_one] at hcancel

/-- Two-variable unit-weight rational closed form
`P_2(y_1, y_2; 1, 1; b) = (b - (b - 1)(y_1 + y_2) + (b - 2) y_1 y_2) (1 - y_1)⁻² (1 - y_2)⁻²`
in `MvPowerSeries (Fin 2) ℚ`. -/
theorem affineSeries_fin_two (b : ℚ) :
    affineSeries (fun _ : Fin 2 ↦ 1) b =
      (MvPowerSeries.C b -
          MvPowerSeries.C (b - 1) * (MvPowerSeries.X 0 + MvPowerSeries.X 1) +
          MvPowerSeries.C (b - 2) * (MvPowerSeries.X 0 * MvPowerSeries.X 1)) *
        ((1 - MvPowerSeries.X 0)⁻¹ ^ 2 * (1 - MvPowerSeries.X 1)⁻¹ ^ 2) := by
  have hlin := affineSeries_mul_prod_one_sub_sq_eq_linear (fun _ : Fin 2 ↦ (1 : ℚ)) b
  have herase0 : ((Finset.univ : Finset (Fin 2)).erase 0) = {1} := by decide
  have herase1 : ((Finset.univ : Finset (Fin 2)).erase 1) = {0} := by decide
  rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.sum_univ_two, herase0, herase1,
    Finset.prod_singleton, Finset.prod_singleton, map_one, one_mul, one_mul] at hlin
  have hnum : MvPowerSeries.C b * ((1 - MvPowerSeries.X (0 : Fin 2)) * (1 - MvPowerSeries.X 1)) +
      (MvPowerSeries.X 0 * (1 - MvPowerSeries.X 1) +
        MvPowerSeries.X 1 * (1 - MvPowerSeries.X 0)) =
      MvPowerSeries.C b - MvPowerSeries.C (b - 1) * (MvPowerSeries.X 0 + MvPowerSeries.X 1) +
        MvPowerSeries.C (b - 2) * (MvPowerSeries.X 0 * MvPowerSeries.X 1) := by
    simp only [map_sub, map_one, map_ofNat]; ring
  rw [hnum] at hlin
  have hcancel := congrArg
    (· * ((1 - MvPowerSeries.X (0 : Fin 2))⁻¹ ^ 2 * (1 - MvPowerSeries.X 1)⁻¹ ^ 2)) hlin
  have hinv := prod_one_sub_sq_mul_prod_inv_sq (Finset.univ : Finset (Fin 2))
  rw [Fin.prod_univ_two, Fin.prod_univ_two] at hinv
  rwa [mul_assoc, hinv, mul_one] at hcancel

/-- The formal power series `∑_{i₁, i₂ ≥ 0} (i₁ + i₂ b) y₁^{i₁} y₂^{i₂}` in
`MvPowerSeries (Fin 2) ℚ` with coefficient `(α 0 : ℚ) + (α 1 : ℚ) * b`. -/
def printedP2Series (b : ℚ) : MvPowerSeries (Fin 2) ℚ :=
  fun α ↦ (α 0 : ℚ) + (α 1 : ℚ) * b

/-- Explicit function-level formula for `printedP2Series`. -/
theorem printedP2Series_def (b : ℚ) :
    printedP2Series b = fun α ↦ (α 0 : ℚ) + (α 1 : ℚ) * b := (rfl)

/-- The `α`-th coefficient of `printedP2Series b` is `(α 0 : ℚ) + (α 1 : ℚ) * b`. -/
@[simp, grind =]
theorem coeff_printedP2Series (b : ℚ) (α : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff α (printedP2Series b) = (α 0 : ℚ) + (α 1 : ℚ) * b := (rfl)

/-- At `b = 1`, `printedP2Series 1` does not equal the rational formal power series
`(1 - y_1 y_2) (1 - y_1)⁻² (1 - y_2)⁻²`, since their constant coefficients are `0` and `1`
respectively. -/
theorem printedP2Series_ne_affineSeries_fin_two :
    printedP2Series 1 ≠
      (MvPowerSeries.C 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) *
        ((1 - MvPowerSeries.X 0)⁻¹ ^ 2 * (1 - MvPowerSeries.X 1)⁻¹ ^ 2) := by
  intro h
  have hc := congrArg MvPowerSeries.constantCoeff h
  have hlhs : MvPowerSeries.constantCoeff (printedP2Series 1) = 0 := by
    simp [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hrhs : MvPowerSeries.constantCoeff
      ((MvPowerSeries.C (1 : ℚ) - MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X 1) *
        ((1 - MvPowerSeries.X 0)⁻¹ ^ 2 * (1 - MvPowerSeries.X 1)⁻¹ ^ 2)) = 1 := by simp
  rw [hlhs, hrhs] at hc
  exact zero_ne_one hc

/-- Whenever `b ≠ 0`, `printedP2Series b` differs from `affineSeries (fun _ : Fin 2 ↦ 1) b`. -/
theorem printedP2Series_ne_affineSeries {b : ℚ} (hb : b ≠ 0) :
    printedP2Series b ≠ affineSeries (fun _ : Fin 2 ↦ 1) b := by
  intro h
  have hc := congrArg MvPowerSeries.constantCoeff h
  have hlhs : MvPowerSeries.constantCoeff (printedP2Series b) = 0 := by
    simp [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [hlhs, constantCoeff_affineSeries] at hc
  exact hb hc.symm

end Papers.arxiv_0710_5415
