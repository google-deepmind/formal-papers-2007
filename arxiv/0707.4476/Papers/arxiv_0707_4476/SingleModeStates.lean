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

public import Papers.arxiv_0707_4476.MultipartiteEntropy

/-!
# Single-Particle Mode-Occupation Fock States

Formalization of the single-particle mode-occupation states and their reduced density matrices,
eigenvalues, purities, and bipartite and average linear entropies from M. Blasone, F. Dell'Anno,
S. De Siena, and F. Illuminati, *Entanglement in neutrino oscillations* (`arXiv:0707.4476v5`,
Europhys. Lett. 85, 50002, 2009), under standard Lean axioms.

## Main declarations

- **Single-particle mode-occupation Fock states**:
  `singleModeBitstring`, `singleModeKet`, `singleModeState`, `singleModeState_ofLp`,
  `singleModeState_ofLp_singleModeBitstring`, `singleModeState_ofLp_eq_zero`,
  `norm_sq_singleModeState`, `isNormalizedState_singleModeState_iff`,
  `isNormalizedState_singleModeState`, `reducedDensityMatrix_singleModeState_apply`,
  `reducedDensityMatrix_singleModeState_singleton`,
  `reducedDensityMatrix_singleModeState_singleton_eigenvalues`,
  `purity_reducedDensityMatrix_singleModeState`, `bipartiteLinearEntropy_singleModeState`,
  `bipartiteLinearEntropy_singleModeState_of_card_eq_one_or_pred`,
  `avgLinearEntropy_one_singleModeState`.
-/

public section

noncomputable section

namespace Papers.arxiv_0707_4476

open Matrix QuantumInformation
open scoped InnerProductSpace Matrix

/-! ### Section 3: Single-Particle Mode-Occupation Fock States -/

/-- The single-excitation bitstring `|0…1_i…0⟩` with `true` at mode `i` and `false` elsewhere. -/
def singleModeBitstring {N : ℕ} (i : Fin N) : Fin N → Bool :=
  fun j ↦ decide (j = i)

/-- Definitional expansion of `singleModeBitstring`. -/
theorem singleModeBitstring_def {N : ℕ} (i : Fin N) :
    singleModeBitstring i = fun j ↦ decide (j = i) :=
  by rfl

/-- Evaluation of `singleModeBitstring i` at mode `j`. -/
@[simp, grind =]
theorem singleModeBitstring_apply {N : ℕ} (i j : Fin N) :
    singleModeBitstring i j = decide (j = i) :=
  by rfl

/-- `singleModeBitstring i` takes the value `true` at index `i`. -/
theorem singleModeBitstring_self {N : ℕ} (i : Fin N) :
    singleModeBitstring i i = true := by
  simp

/-- `singleModeBitstring i` takes the value `false` at any index `j ≠ i`. -/
theorem singleModeBitstring_ne {N : ℕ} {i j : Fin N} (h : j ≠ i) :
    singleModeBitstring i j = false := by
  simp [h]

/-- `singleModeBitstring` is injective. -/
theorem singleModeBitstring_injective {N : ℕ} :
    Function.Injective (singleModeBitstring (N := N)) := by
  intro i j h
  have hi := congrFun h i
  simpa using hi.symm

/-- Equality of single-mode bitstrings reduces to equality of their mode indices. -/
@[simp]
theorem singleModeBitstring_eq_iff {N : ℕ} {i j : Fin N} :
    singleModeBitstring i = singleModeBitstring j ↔ i = j :=
  singleModeBitstring_injective.eq_iff

/-- The single-particle mode-occupation basis ket `|0…1_i…0⟩ ∈ QubitSpace N`. -/
def singleModeKet {N : ℕ} (i : Fin N) : QubitSpace N :=
  ket (singleModeBitstring i)

/-- Definitional expansion of `singleModeKet`. -/
theorem singleModeKet_def {N : ℕ} (i : Fin N) :
    singleModeKet i = ket (singleModeBitstring i) :=
  by rfl

/-- Coordinate evaluation of `singleModeKet i` at bitstring `x`. -/
@[simp, grind =]
theorem singleModeKet_ofLp {N : ℕ} (i : Fin N) (x : Fin N → Bool) :
    (singleModeKet i).ofLp x = if x = singleModeBitstring i then 1 else 0 := by
  simp [singleModeKet_def]

/-- Orthonormality of single-mode basis kets. -/
@[simp]
theorem inner_singleModeKet {N : ℕ} (i j : Fin N) :
    ⟪singleModeKet i, singleModeKet j⟫_ℂ = if i = j then 1 else 0 := by
  rw [singleModeKet_def, singleModeKet_def, inner_ket_left, ket_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h]

/-- The single-particle mode superposition `∑ i, c i • |0…1_i…0⟩ ∈ QubitSpace N`, covering
two-qubit Bell-like states and `N`-qubit `W`-like states. -/
def singleModeState {N : ℕ} (c : Fin N → ℂ) : QubitSpace N :=
  ∑ i, c i • singleModeKet i

/-- Definitional expansion of `singleModeState`. -/
theorem singleModeState_def {N : ℕ} (c : Fin N → ℂ) :
    singleModeState c = ∑ i, c i • singleModeKet i :=
  by rfl

private lemma qubitSpace_sum_ofLp {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → QubitSpace N) (x : Fin N → Bool) :
    (∑ i ∈ s, f i).ofLp x = ∑ i ∈ s, (f i).ofLp x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

/-- Coordinate evaluation of `singleModeState c` at an arbitrary bitstring `x`. -/
theorem singleModeState_ofLp {N : ℕ} (c : Fin N → ℂ) (x : Fin N → Bool) :
    (singleModeState c).ofLp x = ∑ i, if x = singleModeBitstring i then c i else 0 := by
  rw [singleModeState_def, qubitSpace_sum_ofLp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, singleModeKet_ofLp]
  split_ifs <;> simp

/-- Amplitude of `singleModeState c` at the single-mode bitstring `singleModeBitstring i`. -/
@[simp]
theorem singleModeState_ofLp_singleModeBitstring {N : ℕ} (c : Fin N → ℂ) (i : Fin N) :
    (singleModeState c).ofLp (singleModeBitstring i) = c i := by
  rw [singleModeState_ofLp]
  simp only [singleModeBitstring_eq_iff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- `singleModeState c` vanishes on every bitstring `x` outside the single-excitation subspace. -/
theorem singleModeState_ofLp_eq_zero {N : ℕ} (c : Fin N → ℂ) {x : Fin N → Bool}
    (hx : ∀ i : Fin N, x ≠ singleModeBitstring i) :
    (singleModeState c).ofLp x = 0 := by
  rw [singleModeState_ofLp]
  exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hx i)

/-- Squared norm of a single-particle mode state: `‖singleModeState c‖² = ∑ i, ‖c i‖²`. -/
theorem norm_sq_singleModeState {N : ℕ} (c : Fin N → ℂ) :
    ‖singleModeState c‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  let S : Finset (Fin N → Bool) := Finset.univ.image (singleModeBitstring (N := N))
  have hsub : S ⊆ Finset.univ := Finset.subset_univ S
  have hzero : ∀ x ∈ (Finset.univ : Finset (Fin N → Bool)), x ∉ S →
      ‖(singleModeState c).ofLp x‖ ^ 2 = 0 := by
    intro x _ hxS
    have hx : ∀ i : Fin N, x ≠ singleModeBitstring i := by
      intro i heq
      apply hxS
      rw [heq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    simp [singleModeState_ofLp_eq_zero c hx]
  rw [← Finset.sum_subset hsub hzero,
    Finset.sum_image (fun i _ j _ h ↦ singleModeBitstring_injective h)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [singleModeState_ofLp_singleModeBitstring]

/-- Normalization characterization of `singleModeState c`. -/
theorem isNormalizedState_singleModeState_iff {N : ℕ} (c : Fin N → ℂ) :
    IsNormalizedState (singleModeState c) ↔ ∑ i, ‖c i‖ ^ 2 = 1 := by
  rw [isNormalizedState_iff]
  constructor
  · intro h
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) h
    simpa [norm_sq_singleModeState] using hsq
  · intro hc
    have hsq : ‖singleModeState c‖ ^ 2 = 1 := by rw [norm_sq_singleModeState, hc]
    nlinarith [norm_nonneg (singleModeState c)]

/-- A coefficient family with `∑ i, ‖c i‖² = 1` yields a normalized `singleModeState`. -/
theorem isNormalizedState_singleModeState {N : ℕ} {c : Fin N → ℂ}
    (hc : ∑ i, ‖c i‖ ^ 2 = 1) :
    IsNormalizedState (singleModeState c) :=
  (isNormalizedState_singleModeState_iff c).mpr hc

private lemma bipartiteCfgEquiv_eq_singleModeBitstring_of_mem {N : ℕ} (A : Finset (Fin N))
    (σ : A → Bool) (ζ : ↥Aᶜ → Bool) {i : Fin N} (hi : i ∈ A) :
    bipartiteCfgEquiv A (σ, ζ) = singleModeBitstring i ↔
      σ = (fun a ↦ decide (a.1 = i)) ∧ ζ = (fun _ ↦ false) := by
  constructor
  · intro h
    constructor
    · ext a
      have ha := congrFun h a.1
      rwa [bipartiteCfgEquiv_apply_of_mem A (σ, ζ) a.2, singleModeBitstring_apply] at ha
    · ext k
      have hk := congrFun h k.1
      have hnot : k.1 ∉ A := Finset.mem_compl.mp k.2
      have hne : k.1 ≠ i := fun heq ↦ hnot (heq ▸ hi)
      rw [bipartiteCfgEquiv_apply_of_notMem A (σ, ζ) hnot, singleModeBitstring_ne hne] at hk
      exact hk
  · rintro ⟨rfl, rfl⟩
    ext x
    by_cases hx : x ∈ A
    · rw [bipartiteCfgEquiv_apply_of_mem _ _ hx, singleModeBitstring_apply]
    · have hne : x ≠ i := fun heq ↦ hx (heq ▸ hi)
      rw [bipartiteCfgEquiv_apply_of_notMem _ _ hx, singleModeBitstring_ne hne]

private lemma bipartiteCfgEquiv_eq_singleModeBitstring_of_notMem {N : ℕ} (A : Finset (Fin N))
    (σ : A → Bool) (ζ : ↥Aᶜ → Bool) {i : Fin N} (hi : i ∉ A) :
    bipartiteCfgEquiv A (σ, ζ) = singleModeBitstring i ↔
      σ = (fun _ ↦ false) ∧ ζ = (fun k ↦ decide (k.1 = i)) := by
  constructor
  · intro h
    constructor
    · ext a
      have ha := congrFun h a.1
      have hne : a.1 ≠ i := fun heq ↦ hi (heq ▸ a.2)
      rw [bipartiteCfgEquiv_apply_of_mem A (σ, ζ) a.2, singleModeBitstring_ne hne] at ha
      exact ha
    · ext k
      have hk := congrFun h k.1
      have hnot : k.1 ∉ A := Finset.mem_compl.mp k.2
      rwa [bipartiteCfgEquiv_apply_of_notMem A (σ, ζ) hnot, singleModeBitstring_apply] at hk
  · rintro ⟨rfl, rfl⟩
    ext x
    by_cases hx : x ∈ A
    · have hne : x ≠ i := fun heq ↦ hi (heq ▸ hx)
      rw [bipartiteCfgEquiv_apply_of_mem _ _ hx, singleModeBitstring_ne hne]
    · rw [bipartiteCfgEquiv_apply_of_notMem _ _ hx, singleModeBitstring_apply]

private lemma singleModeState_bipartite_eval {N : ℕ} (A : Finset (Fin N)) (c : Fin N → ℂ)
    (σ : A → Bool) (ζ : ↥Aᶜ → Bool) :
    (singleModeState c).ofLp (bipartiteCfgEquiv A (σ, ζ)) =
      (if ζ = (fun _ ↦ false) then
        ∑ i ∈ A, (if σ = (fun a ↦ decide (a.1 = i)) then c i else 0)
      else 0) +
      (if σ = (fun _ ↦ false) then
        ∑ j ∈ Aᶜ, (if ζ = (fun k ↦ decide (k.1 = j)) then c j else 0)
      else 0) := by
  rw [singleModeState_ofLp, ← Finset.sum_add_sum_compl A]
  congr 1
  · by_cases hζ : ζ = (fun _ ↦ false)
    · simp only [hζ, ↓reduceIte]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [bipartiteCfgEquiv_eq_singleModeBitstring_of_mem A σ _ hi]
    · simp only [hζ, ↓reduceIte]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp [bipartiteCfgEquiv_eq_singleModeBitstring_of_mem A σ ζ hi, hζ]
  · by_cases hσ : σ = (fun _ ↦ false)
    · simp only [hσ, ↓reduceIte]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [bipartiteCfgEquiv_eq_singleModeBitstring_of_notMem A _ ζ (Finset.mem_compl.mp hj)]
    · simp only [hσ, ↓reduceIte]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp [bipartiteCfgEquiv_eq_singleModeBitstring_of_notMem A σ ζ (Finset.mem_compl.mp hj), hσ]

private lemma sub_single_ne_zero {N : ℕ} (A : Finset (Fin N)) {i : Fin N} (hi : i ∈ A) :
    (fun a : A ↦ decide (a.1 = i)) ≠ (fun _ : A ↦ false) := by
  intro h
  have := congrFun h ⟨i, hi⟩
  simp at this

private lemma compl_single_ne_zero {N : ℕ} (A : Finset (Fin N)) {j : Fin N} (hj : j ∈ Aᶜ) :
    (fun k : ↥Aᶜ ↦ decide (k.1 = j)) ≠ (fun _ : ↥Aᶜ ↦ false) := by
  intro h
  have := congrFun h ⟨j, hj⟩
  simp at this

private lemma compl_single_eq_iff {N : ℕ} (A : Finset (Fin N)) {j₁ j₂ : Fin N}
    (hj₁ : j₁ ∈ Aᶜ) (hj₂ : j₂ ∈ Aᶜ) :
    (fun k : ↥Aᶜ ↦ decide (k.1 = j₁)) = (fun k : ↥Aᶜ ↦ decide (k.1 = j₂)) ↔ j₁ = j₂ := by
  constructor
  · intro h
    have := congrFun h ⟨j₁, hj₁⟩
    simpa using this.symm
  · rintro rfl; rfl

private lemma sub_single_eq_iff {N : ℕ} (A : Finset (Fin N)) {i₁ i₂ : Fin N}
    (hi₁ : i₁ ∈ A) (hi₂ : i₂ ∈ A) :
    (fun a : A ↦ decide (a.1 = i₁)) = (fun a : A ↦ decide (a.1 = i₂)) ↔ i₁ = i₂ := by
  constructor
  · intro h
    have := congrFun h ⟨i₁, hi₁⟩
    simpa using this.symm
  · rintro rfl; rfl

/-- Explicit entrywise formula for the reduced density matrix of a single-particle mode state
`singleModeState c` on an arbitrary subsystem `A : Finset (Fin N)`. -/
theorem reducedDensityMatrix_singleModeState_apply {N : ℕ} (A : Finset (Fin N))
    (c : Fin N → ℂ) (σ τ : A → Bool) :
    reducedDensityMatrix A (Matrix.pureStateDensity (singleModeState c)) σ τ =
      (if σ = (fun _ ↦ false) ∧ τ = (fun _ ↦ false) then
        ((∑ j ∈ Aᶜ, ‖c j‖ ^ 2 : ℝ) : ℂ)
      else 0) +
        ∑ i ∈ A, ∑ j ∈ A,
          if σ = (fun a ↦ decide (a.1 = i)) ∧ τ = (fun a ↦ decide (a.1 = j)) then
            c i * star (c j)
          else 0 := by
  let U : (A → Bool) → ℂ := fun ξ ↦
    ∑ i ∈ A, if ξ = (fun a ↦ decide (a.1 = i)) then c i else 0
  let V : (↥Aᶜ → Bool) → ℂ := fun ζ ↦
    ∑ j ∈ Aᶜ, if ζ = (fun k ↦ decide (k.1 = j)) then c j else 0
  have hV0 : V (fun _ ↦ false) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (compl_single_ne_zero A hj).symm
  have hp (ξ : A → Bool) (ζ : ↥Aᶜ → Bool) :
      (singleModeState c).ofLp (bipartiteCfgEquiv A (ξ, ζ)) =
        (if ζ = (fun _ ↦ false) then U ξ else 0) +
        (if ξ = (fun _ ↦ false) then V ζ else 0) :=
    singleModeState_bipartite_eval A c ξ ζ
  have hcross1 (ζ : ↥Aᶜ → Bool) :
      (if ζ = (fun _ ↦ false) then U σ else 0) *
        star (if τ = (fun _ ↦ false) then V ζ else 0) = 0 := by
    by_cases hζ : ζ = (fun _ ↦ false)
    · simp [hζ, hV0]
    · simp [hζ]
  have hcross2 (ζ : ↥Aᶜ → Bool) :
      (if σ = (fun _ ↦ false) then V ζ else 0) *
        star (if ζ = (fun _ ↦ false) then U τ else 0) = 0 := by
    by_cases hζ : ζ = (fun _ ↦ false)
    · simp [hζ, hV0]
    · simp [hζ]
  rw [reducedDensityMatrix_apply]
  have hterm (ζ : ↥Aᶜ → Bool) :
      Matrix.pureStateDensity (singleModeState c)
          (bipartiteCfgEquiv A (σ, ζ)) (bipartiteCfgEquiv A (τ, ζ)) =
        (if ζ = (fun _ ↦ false) then U σ * star (U τ) else 0) +
        (if σ = (fun _ ↦ false) ∧ τ = (fun _ ↦ false) then V ζ * star (V ζ) else 0) := by
    rw [Matrix.pureStateDensity_apply, hp σ ζ, hp τ ζ, star_add, add_mul, mul_add, mul_add,
      hcross1 ζ, hcross2 ζ, add_zero, zero_add]
    congr 1
    · by_cases hζ : ζ = (fun _ ↦ false) <;> simp [hζ]
    · by_cases hσ : σ = (fun _ ↦ false) <;> by_cases hτ : τ = (fun _ ↦ false) <;>
        simp [hσ, hτ]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · by_cases hst : σ = (fun _ ↦ false) ∧ τ = (fun _ ↦ false)
    · simp only [hst.1, hst.2, and_self, ↓reduceIte]
      have hVV (ζ : ↥Aᶜ → Bool) : V ζ * star (V ζ) =
          ∑ j ∈ Aᶜ,
            if ζ = (fun k : ↥Aᶜ ↦ decide (k.1 = j)) then ((‖c j‖ ^ 2 : ℝ) : ℂ) else 0 := by
        by_cases hζ : ∃ j₀ ∈ Aᶜ, ζ = (fun k : ↥Aᶜ ↦ decide (k.1 = j₀))
        · obtain ⟨j₀, hj₀, rfl⟩ := hζ
          have hVval : V (fun k : ↥Aᶜ ↦ decide (k.1 = j₀)) = c j₀ := by
            simp only [V]
            rw [Finset.sum_eq_single j₀]
            · simp
            · intro j hj hne
              exact ite_eq_right_iff.mpr fun heq ↦
                absurd ((compl_single_eq_iff A hj₀ hj).mp heq).symm hne
            · intro hnot
              exact absurd hj₀ hnot
          rw [hVval, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [Finset.sum_eq_single j₀]
          · simp
          · intro j hj hne
            exact ite_eq_right_iff.mpr fun heq ↦
              absurd ((compl_single_eq_iff A hj₀ hj).mp heq).symm hne
          · intro hnot
            exact absurd hj₀ hnot
        · have hV0' : V ζ = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hζ ⟨j, hj, heq⟩)
          rw [hV0', zero_mul]
          symm
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hζ ⟨j, hj, heq⟩)
      simp_rw [hVV]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.ofReal_sum]
    · simp [hst]
  · rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, U, star_sum]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : σ = (fun a ↦ decide (a.1 = i)) <;>
      by_cases hj : τ = (fun a ↦ decide (a.1 = j)) <;>
      simp [hi, hj]

/-- For a singleton subsystem `{i₀}`, the reduced density matrix of `singleModeState c` is
diagonal with entries `∑ j ∈ ({i₀})ᶜ, ‖c j‖²` (for `false`) and `‖c i₀‖²` (for `true`). -/
theorem reducedDensityMatrix_singleModeState_singleton {N : ℕ} (i₀ : Fin N)
    (c : Fin N → ℂ) :
    reducedDensityMatrix ({i₀} : Finset (Fin N)) (Matrix.pureStateDensity (singleModeState c)) =
      Matrix.diagonal (fun σ : ({i₀} : Finset (Fin N)) → Bool ↦
        if σ ⟨i₀, Finset.mem_singleton_self i₀⟩ then
          ((‖c i₀‖ ^ 2 : ℝ) : ℂ)
        else
          ((∑ j ∈ ({i₀} : Finset (Fin N))ᶜ, ‖c j‖ ^ 2 : ℝ) : ℂ)) := by
  ext σ τ
  rw [reducedDensityMatrix_singleModeState_apply, Finset.sum_singleton, Finset.sum_singleton]
  have hsingle (ξ : ({i₀} : Finset (Fin N)) → Bool) :
      (ξ = (fun a ↦ decide (a.1 = i₀)) ↔ ξ ⟨i₀, Finset.mem_singleton_self i₀⟩ = true) ∧
      (ξ = (fun _ ↦ false) ↔ ξ ⟨i₀, Finset.mem_singleton_self i₀⟩ = false) := by
    constructor <;> constructor <;> intro h
    · simpa using congrFun h ⟨i₀, Finset.mem_singleton_self i₀⟩
    · ext a
      obtain rfl : a = ⟨i₀, Finset.mem_singleton_self i₀⟩ :=
        Subtype.ext (Finset.mem_singleton.mp a.2)
      simpa using h
    · simpa using congrFun h ⟨i₀, Finset.mem_singleton_self i₀⟩
    · ext a
      obtain rfl : a = ⟨i₀, Finset.mem_singleton_self i₀⟩ :=
        Subtype.ext (Finset.mem_singleton.mp a.2)
      simpa using h
  cases hσ : σ ⟨i₀, Finset.mem_singleton_self i₀⟩ <;>
    cases hτ : τ ⟨i₀, Finset.mem_singleton_self i₀⟩
  · have hneq : σ = τ := by
      ext a
      obtain rfl : a = ⟨i₀, Finset.mem_singleton_self i₀⟩ :=
        Subtype.ext (Finset.mem_singleton.mp a.2)
      rw [hσ, hτ]
    simp [(hsingle τ).1, (hsingle τ).2, hτ, hneq]
  · have hneq : σ ≠ τ := fun heq ↦ by
      have := congrFun heq ⟨i₀, Finset.mem_singleton_self i₀⟩
      simp [hσ, hτ] at this
    simp [(hsingle σ).1, (hsingle τ).1, (hsingle σ).2, (hsingle τ).2, hσ, hτ, hneq]
  · have hneq : σ ≠ τ := fun heq ↦ by
      have := congrFun heq ⟨i₀, Finset.mem_singleton_self i₀⟩
      simp [hσ, hτ] at this
    simp [(hsingle σ).1, (hsingle τ).1, (hsingle σ).2, (hsingle τ).2, hσ, hτ, hneq]
  · have hneq : σ = τ := by
      ext a
      obtain rfl : a = ⟨i₀, Finset.mem_singleton_self i₀⟩ :=
        Subtype.ext (Finset.mem_singleton.mp a.2)
      rw [hσ, hτ]
    simp [(hsingle τ).1, (hsingle τ).2, hτ, hneq,
      RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Explicit eigenvalues of the single-mode reduced density matrix on a singleton subsystem
`{i₀}`: `{‖c i₀‖², ∑ j ∈ ({i₀})ᶜ, ‖c j‖²}`. -/
theorem reducedDensityMatrix_singleModeState_singleton_eigenvalues {N : ℕ} (i₀ : Fin N)
    (c : Fin N → ℂ)
    (hρ : (reducedDensityMatrix ({i₀} : Finset (Fin N))
      (Matrix.pureStateDensity (singleModeState c))).IsHermitian) :
    ∃ b₀ b₁ : ({i₀} : Finset (Fin N)) → Bool, b₀ ≠ b₁ ∧
      hρ.eigenvalues b₀ = ‖c i₀‖ ^ 2 ∧
      hρ.eigenvalues b₁ = ∑ j ∈ ({i₀} : Finset (Fin N))ᶜ, ‖c j‖ ^ 2 := by
  have hm : Fintype.card (({i₀} : Finset (Fin N)) → Bool) = 2 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_singleton, pow_one]
  let x₀ : ({i₀} : Finset (Fin N)) → Bool := fun _ ↦ true
  let x₁ : ({i₀} : Finset (Fin N)) → Bool := fun _ ↦ false
  have hx : x₀ ≠ x₁ := by
    intro h
    have := congrFun h ⟨i₀, Finset.mem_singleton_self i₀⟩
    simp [x₀, x₁] at this
  let d : (({i₀} : Finset (Fin N)) → Bool) → ℝ := fun σ ↦
    if σ ⟨i₀, Finset.mem_singleton_self i₀⟩ then
      ‖c i₀‖ ^ 2
    else
      ∑ j ∈ ({i₀} : Finset (Fin N))ᶜ, ‖c j‖ ^ 2
  have hρeq : reducedDensityMatrix ({i₀} : Finset (Fin N))
        (Matrix.pureStateDensity (singleModeState c)) =
      Matrix.diagonal (fun σ ↦ (d σ : ℂ)) := by
    rw [reducedDensityMatrix_singleModeState_singleton]
    congr 1
    ext σ
    by_cases h : σ ⟨i₀, Finset.mem_singleton_self i₀⟩ = true <;> simp [d, h]
  obtain ⟨b₀, b₁, hb, hb₀, hb₁⟩ :=
    exists_eigenvalues_of_eq_diagonal_of_card_eq_two hm hx d hρ hρeq
  refine ⟨b₀, b₁, hb, ?_, ?_⟩
  · simpa [d, x₀] using hb₀
  · simpa [d, x₁] using hb₁

/-- Purity of the reduced density matrix of a single-particle mode state on any subsystem `A`:
`Tr(ρ_A²) = (∑ i ∈ A, ‖c i‖²)² + (∑ j ∈ Aᶜ, ‖c j‖²)²`. -/
theorem purity_reducedDensityMatrix_singleModeState {N : ℕ} (A : Finset (Fin N))
    (c : Fin N → ℂ) :
    (reducedDensityMatrix A (Matrix.pureStateDensity (singleModeState c))).purity =
      (∑ i ∈ A, ‖c i‖ ^ 2) ^ 2 + (∑ j ∈ Aᶜ, ‖c j‖ ^ 2) ^ 2 := by
  let zeroA : A → Bool := fun _ ↦ false
  let eA : Fin N → (A → Bool) := fun i a ↦ decide (a.1 = i)
  let S : Finset (A → Bool) := A.image eA
  let M := reducedDensityMatrix A (Matrix.pureStateDensity (singleModeState c))
  have hzero_notMem : zeroA ∉ S := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
    exact sub_single_ne_zero A hi heq
  have hM_out : ∀ σ, σ ∉ insert zeroA S → ∀ τ, M σ τ = 0 := by
    intro σ hσ τ
    have hσ0 : σ ≠ zeroA := fun h ↦ hσ (h ▸ Finset.mem_insert_self zeroA S)
    have hσS : ∀ i ∈ A, σ ≠ eA i := fun i hi h ↦
      hσ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hi, h.symm⟩))
    simp only [M, reducedDensityMatrix_singleModeState_apply]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hσ0), zero_add]
    exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 (hσS i hi)
  have hM_zero (τ : A → Bool) :
      M zeroA τ = if τ = zeroA then ((∑ j ∈ Aᶜ, ‖c j‖ ^ 2 : ℝ) : ℂ) else 0 := by
    simp only [M, reducedDensityMatrix_singleModeState_apply]
    have hsum0 : (∑ i ∈ A, ∑ j ∈ A,
        if zeroA = eA i ∧ τ = eA j then c i * star (c j) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm (sub_single_ne_zero A hi)
    change (if zeroA = zeroA ∧ τ = zeroA then ((∑ j ∈ Aᶜ, ‖c j‖ ^ 2 : ℝ) : ℂ) else 0) +
        (∑ i ∈ A, ∑ j ∈ A, if zeroA = eA i ∧ τ = eA j then c i * star (c j) else 0) = _
    rw [hsum0, add_zero]
    by_cases hτ : τ = zeroA <;> simp [hτ]
  have hM_single {i : Fin N} (hi : i ∈ A) (τ : A → Bool) :
      M (eA i) τ = ∑ j ∈ A, if τ = eA j then c i * star (c j) else 0 := by
    simp only [M, reducedDensityMatrix_singleModeState_apply]
    change (if eA i = zeroA ∧ τ = zeroA then ((∑ j ∈ Aᶜ, ‖c j‖ ^ 2 : ℝ) : ℂ) else 0) +
        (∑ k ∈ A, ∑ j ∈ A, if eA i = eA k ∧ τ = eA j then c k * star (c j) else 0) = _
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (sub_single_ne_zero A hi)), zero_add,
      Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    · intro k hk hki
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ absurd ((sub_single_eq_iff A hi hk).mp h.1).symm hki
    · intro hnot
      exact absurd hi hnot
  have hM_tau_single {j : Fin N} (hj : j ∈ A) (τ : A → Bool) :
      M τ (eA j) = ∑ i ∈ A, if τ = eA i then c i * star (c j) else 0 := by
    simp only [M, reducedDensityMatrix_singleModeState_apply]
    change (if τ = zeroA ∧ eA j = zeroA then ((∑ k ∈ Aᶜ, ‖c k‖ ^ 2 : ℝ) : ℂ) else 0) +
        (∑ i ∈ A, ∑ k ∈ A, if τ = eA i ∧ eA j = eA k then c i * star (c k) else 0) = _
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (sub_single_ne_zero A hj)), zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro k hk hkj
      exact ite_eq_right_iff.mpr fun h ↦ absurd ((sub_single_eq_iff A hj hk).mp h.2).symm hkj
    · intro hnot
      exact absurd hj hnot
  have hM_zero_col (τ : A → Bool) :
      M τ zeroA = if τ = zeroA then ((∑ j ∈ Aᶜ, ‖c j‖ ^ 2 : ℝ) : ℂ) else 0 := by
    simp only [M, reducedDensityMatrix_singleModeState_apply]
    have hsum0 : (∑ i ∈ A, ∑ j ∈ A,
        if τ = eA i ∧ zeroA = eA j then c i * star (c j) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.symm (sub_single_ne_zero A hj)
    change (if τ = zeroA ∧ zeroA = zeroA then ((∑ j ∈ Aᶜ, ‖c j‖ ^ 2 : ℝ) : ℂ) else 0) +
        (∑ i ∈ A, ∑ j ∈ A, if τ = eA i ∧ zeroA = eA j then c i * star (c j) else 0) = _
    rw [hsum0, add_zero]
    by_cases hτ : τ = zeroA <;> simp [hτ]
  have htr : (M * M).trace =
      (((∑ i ∈ A, ‖c i‖ ^ 2) ^ 2 + (∑ j ∈ Aᶜ, ‖c j‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (insert zeroA S))]
    · rw [Finset.sum_insert hzero_notMem]
      have h0_term : (∑ τ : A → Bool, M zeroA τ * M τ zeroA) =
          (((∑ j ∈ Aᶜ, ‖c j‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
        simp_rw [hM_zero, hM_zero_col]
        rw [Finset.sum_eq_single zeroA]
        · simp [sq]
        · intro τ _ hτ
          simp [hτ]
        · intro hnot
          exact absurd (Finset.mem_univ zeroA) hnot
      have hS_term : (∑ σ ∈ S, ∑ τ : A → Bool, M σ τ * M τ σ) =
          (((∑ i ∈ A, ‖c i‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
        rw [Finset.sum_image (fun i hi j hj h ↦ (sub_single_eq_iff A hi hj).mp h)]
        have hrow (i : Fin N) (hi : i ∈ A) :
            (∑ τ : A → Bool, M (eA i) τ * M τ (eA i)) =
              ((‖c i‖ ^ 2 * ∑ j ∈ A, ‖c j‖ ^ 2 : ℝ) : ℂ) := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · rw [Finset.sum_image (fun a ha b hb h ↦ (sub_single_eq_iff A ha hb).mp h)]
            calc ∑ j ∈ A, M (eA i) (eA j) * M (eA j) (eA i)
                = ∑ j ∈ A, (c i * star (c j)) * (c j * star (c i)) := by
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  rw [hM_single hi (eA j), hM_tau_single hi (eA j)]
                  rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
                  · simp
                  · intro k hk hkj
                    exact ite_eq_right_iff.mpr fun h ↦
                      absurd ((sub_single_eq_iff A hj hk).mp h).symm hkj
                  · intro hnot; exact absurd hj hnot
                  · intro k hk hkj
                    exact ite_eq_right_iff.mpr fun h ↦
                      absurd ((sub_single_eq_iff A hj hk).mp h).symm hkj
                  · intro hnot; exact absurd hj hnot
              _ = ∑ j ∈ A, ((‖c i‖ ^ 2 * ‖c j‖ ^ 2 : ℝ) : ℂ) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  have hci : c i * star (c i) = ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
                    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
                  have hcj : c j * star (c j) = ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
                    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
                  calc (c i * star (c j)) * (c j * star (c i))
                      = (c i * star (c i)) * (c j * star (c j)) := by ring
                    _ = ((‖c i‖ ^ 2 * ‖c j‖ ^ 2 : ℝ) : ℂ) := by
                        rw [hci, hcj, ← Complex.ofReal_mul]
              _ = ((‖c i‖ ^ 2 * ∑ j ∈ A, ‖c j‖ ^ 2 : ℝ) : ℂ) := by
                  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
          · intro τ _ hτS
            have hτ : ∀ j ∈ A, τ ≠ eA j := fun j hj heq ↦
              hτS (Finset.mem_image.mpr ⟨j, hj, heq.symm⟩)
            rw [hM_single hi τ]
            have h0 : (∑ j ∈ A, if τ = eA j then c i * star (c j) else 0) = 0 :=
              Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hτ j hj)
            rw [h0, zero_mul]
        calc ∑ i ∈ A, ∑ τ : A → Bool, M (eA i) τ * M τ (eA i)
            = ∑ i ∈ A, ((‖c i‖ ^ 2 * ∑ j ∈ A, ‖c j‖ ^ 2 : ℝ) : ℂ) :=
              Finset.sum_congr rfl fun i hi ↦ hrow i hi
          _ = (((∑ i ∈ A, ‖c i‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
              simp only [Complex.ofReal_mul, Complex.ofReal_sum, ← Finset.sum_mul, ← sq]
              rw [← Complex.ofReal_sum, ← Complex.ofReal_pow]
      rw [h0_term, hS_term, ← Complex.ofReal_add]
      ring_nf
    · intro σ _ hσ
      exact Finset.sum_eq_zero fun τ _ ↦ by rw [hM_out σ hσ τ, zero_mul]
  rw [Matrix.purity_def, show (M * M).trace = _ from htr, RCLike.re_to_complex, Complex.ofReal_re]

/-- Normalized bipartite linear entropy of a normalized single-particle mode state
`singleModeState c` across an arbitrary bipartition `(A, Aᶜ)`:
`S_L^{(A;Aᶜ)} = (2d / (d - 1)) * (∑ i ∈ A, ‖c i‖²) * (∑ j ∈ Aᶜ, ‖c j‖²)`. -/
theorem bipartiteLinearEntropy_singleModeState {N : ℕ} (A : Finset (Fin N))
    {c : Fin N → ℂ} (hc : ∑ i, ‖c i‖ ^ 2 = 1) :
    bipartiteLinearEntropy A (Matrix.pureStateDensity (singleModeState c)) =
      (2 * (bipartitionDim N A.card : ℝ) / ((bipartitionDim N A.card : ℝ) - 1)) *
        (∑ i ∈ A, ‖c i‖ ^ 2) * (∑ j ∈ Aᶜ, ‖c j‖ ^ 2) := by
  have hsum : (∑ i ∈ A, ‖c i‖ ^ 2) + (∑ j ∈ Aᶜ, ‖c j‖ ^ 2) = 1 := by
    rw [Finset.sum_add_sum_compl A (fun i ↦ ‖c i‖ ^ 2), hc]
  have hlin :
      (reducedDensityMatrix A (Matrix.pureStateDensity (singleModeState c))).linearEntropy =
        2 * (∑ i ∈ A, ‖c i‖ ^ 2) * (∑ j ∈ Aᶜ, ‖c j‖ ^ 2) := by
    rw [Matrix.linearEntropy_def, purity_reducedDensityMatrix_singleModeState]
    nlinarith [sq (∑ i ∈ A, ‖c i‖ ^ 2), sq (∑ j ∈ Aᶜ, ‖c j‖ ^ 2)]
  rw [bipartiteLinearEntropy_def, hlin]
  ring

/-- When `1 < N` and `|A| = 1` or `|A| = N - 1`, the bipartite linear entropy of a normalized
single-particle mode state simplifies to `4 * (∑ i ∈ A, ‖c i‖²) * (1 - ∑ i ∈ A, ‖c i‖²)`. -/
theorem bipartiteLinearEntropy_singleModeState_of_card_eq_one_or_pred {N : ℕ}
    (hN : 1 < N) {A : Finset (Fin N)} (hA : A.card = 1 ∨ A.card = N - 1)
    {c : Fin N → ℂ} (hc : ∑ i, ‖c i‖ ^ 2 = 1) :
    bipartiteLinearEntropy A (Matrix.pureStateDensity (singleModeState c)) =
      4 * (∑ i ∈ A, ‖c i‖ ^ 2) * (1 - ∑ i ∈ A, ‖c i‖ ^ 2) := by
  have hd : bipartitionDim N A.card = 2 := bipartitionDim_eq_two_of_one_or_pred hN hA
  have hcompl : (∑ j ∈ Aᶜ, ‖c j‖ ^ 2) = 1 - ∑ i ∈ A, ‖c i‖ ^ 2 := by
    have hsum : (∑ i ∈ A, ‖c i‖ ^ 2) + (∑ j ∈ Aᶜ, ‖c j‖ ^ 2) = 1 := by
      rw [Finset.sum_add_sum_compl A (fun i ↦ ‖c i‖ ^ 2), hc]
    linarith
  rw [bipartiteLinearEntropy_singleModeState A hc, hd, hcompl]
  norm_num

/-- Average linear entropy `⟨S_L^{(1:N-1)}⟩` for a normalized single-particle mode state on
`N > 1` modes: `N⁻¹ * ∑ i, 4 * ‖c i‖² * (1 - ‖c i‖²)`. -/
theorem avgLinearEntropy_one_singleModeState {N : ℕ} (hN : 1 < N) {c : Fin N → ℂ}
    (hc : ∑ i, ‖c i‖ ^ 2 = 1) :
    avgLinearEntropy N 1 (Matrix.pureStateDensity (singleModeState c)) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, 4 * ‖c i‖ ^ 2 * (1 - ‖c i‖ ^ 2) := by
  rw [avgLinearEntropy_def, Nat.choose_one_right]
  have hpc : Finset.powersetCard 1 (Finset.univ : Finset (Fin N)) =
      Finset.univ.image (fun i : Fin N ↦ ({i} : Finset (Fin N))) := by
    ext A
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_image,
      Finset.mem_univ]
    constructor
    · intro hcard
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact Finset.card_singleton i
  rw [hpc, Finset.sum_image (fun i _ j _ h ↦ Finset.singleton_injective h)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcard : ({i} : Finset (Fin N)).card = 1 := Finset.card_singleton i
  rw [bipartiteLinearEntropy_singleModeState_of_card_eq_one_or_pred hN (Or.inl hcard) hc]
  simp

end Papers.arxiv_0707_4476
