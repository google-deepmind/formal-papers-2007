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

public import Papers.arxiv_0707_4476.Oscillation
public import Papers.arxiv_0707_4476.SingleModeStates

/-!
# Formalization Notes: Scaled Dimensionless Time and Two-Flavor Entanglement Extrema

This module formalizes two mathematical discrepancies in Blasone, Dell'Anno, De Siena, and
Illuminati, *Entanglement in neutrino oscillations* (`arXiv:0707.4476v5`, Europhys. Lett. 85,
50002, 2009), together with their sharp repairs, under standard Lean axioms.

## Source correspondence and formalization notes

1. **Scaled dimensionless time discrepancy** (`EntangOscillations.tex`, lines 415–416, 424, 470;
   Figures 1 and 2):
   The paper defines the scaled dimensionless time as `T = 2 E t / Δm₁₂²` (`printedScaledTime`),
   which is neither dimensionless nor scale-invariant under `(E, mᵢ, t) ↦ (λ E, λ mᵢ, t / λ)`
   (it rescales by `λ⁻²`, proved in `printedScaledTime_not_scaleInvariant`), and places the
   two-flavor phase `Δm₁₂² t / (4 E)` at `π / 8` and `π / 4` when `T = π` and `T = 2π` at
   `(E, Δm₁₂²) = (1, 1)` (`printedScaledTime_pi_phase_ne`). The sharp repair is
   `T = Δm₁₂² t / (2 E)` (`repairedScaledTime`), which is scale-invariant
   (`repairedScaledTime_scaleInvariant`), gives half-phase `T / 2` matching
   `ultraRelApproxPhase`, makes `scaledTwoFlavorProb` `2π`-periodic with peak at `T = π` and
   zeros at `0, 2π`, and is approximated by exact relativistic oscillation probabilities as
   `p → ∞` (`abs_twoFlavor_transitionProb_sub_scaledTwoFlavorProb_le` and
   `tendsto_twoFlavor_transitionProb_sub_scaledTwoFlavorProb`).

2. **Local versus global minimum at `T = π`** (`EntangOscillations.tex`, lines 425–426, 435–438;
   Figure 1):
   For `sin² θ = 0.314` (`314 / 1000`), `sin²(2θ) = 53851 / 62500 > 1/2` and the two-flavor
   linear entropy at `T = π` is `465757299 / 976562500 > 0`, so `T = π` is not a global minimum
   on `[0, 2π]` (`not_isMinOn_scaledTwoFlavorEntropy_pi_of_sin_sq_0314`). Moreover, when
   `0 < sin²(2θ) ≤ 1/2`, `T = π` is a global maximum on `[0, 2π]` and not a local minimum at all
   (`exists_max_scaledTwoFlavorEntropy_of_small_mixing`). The sharp repair proves that whenever
   `1/2 < sin²(2θ)`, `T = π` is a strict local minimum on `(Tₘ, 2π - Tₘ)` where
   `Tₘ ∈ (0, π)` is the maximal-mixing point `P = 1/2` (`IsLocalMin`), while the global minimum
   value `0` is attained at `T = 0` and `T = 2π`.
-/

public section

noncomputable section

namespace Papers.arxiv_0707_4476

open Matrix QuantumInformation
open scoped Matrix

/-! ### 1. Scaled Dimensionless Time Discrepancy -/

/-- The printed scaled time expression `2 * E * t / ΔmSq`. -/
def printedScaledTime (E ΔmSq t : ℝ) : ℝ :=
  2 * E * t / ΔmSq

/-- Definitional expansion of `printedScaledTime`. -/
theorem printedScaledTime_def (E ΔmSq t : ℝ) :
    printedScaledTime E ΔmSq t = 2 * E * t / ΔmSq := by
  rfl

/-- The repaired dimensionless scaled time `ΔmSq * t / (2 * E)`. -/
def repairedScaledTime (E ΔmSq t : ℝ) : ℝ :=
  ΔmSq * t / (2 * E)

/-- Definitional expansion of `repairedScaledTime`. -/
theorem repairedScaledTime_def (E ΔmSq t : ℝ) :
    repairedScaledTime E ΔmSq t = ΔmSq * t / (2 * E) := by
  rfl

/-- The ultra-relativistic oscillation phase `(m₁² - m₂²) * t / (4 * E)`. -/
def ultraRelApproxPhase (m₁ m₂ E t : ℝ) : ℝ :=
  (m₁ ^ 2 - m₂ ^ 2) * t / (4 * E)

/-- Definitional expansion of `ultraRelApproxPhase`. -/
theorem ultraRelApproxPhase_def (m₁ m₂ E t : ℝ) :
    ultraRelApproxPhase m₁ m₂ E t = (m₁ ^ 2 - m₂ ^ 2) * t / (4 * E) := by
  rfl

/-- The two-flavor transition probability as a function of mixing angle `θ` and scaled time `T`:
`sin²(2θ) sin²(T / 2)`. -/
def scaledTwoFlavorProb (θ T : ℝ) : ℝ :=
  Real.sin (2 * θ) ^ 2 * Real.sin (T / 2) ^ 2

/-- Definitional expansion of `scaledTwoFlavorProb`. -/
theorem scaledTwoFlavorProb_def (θ T : ℝ) :
    scaledTwoFlavorProb θ T = Real.sin (2 * θ) ^ 2 * Real.sin (T / 2) ^ 2 := by
  rfl

/-- The two-flavor bipartite linear entropy as a function of mixing angle `θ` and scaled time `T`:
`4 P (1 - P)`. -/
def scaledTwoFlavorEntropy (θ T : ℝ) : ℝ :=
  4 * scaledTwoFlavorProb θ T * (1 - scaledTwoFlavorProb θ T)

/-- Definitional expansion of `scaledTwoFlavorEntropy`. -/
theorem scaledTwoFlavorEntropy_def (θ T : ℝ) :
    scaledTwoFlavorEntropy θ T =
      4 * scaledTwoFlavorProb θ T * (1 - scaledTwoFlavorProb θ T) := by
  rfl

/-- Evaluation of `scaledTwoFlavorProb` at `(E 1 - E 0) * t` matches the exact two-flavor
transition probability `P_{ν_e → ν_μ}(t)`. -/
theorem scaledTwoFlavorProb_eq_transitionProb (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) :
    scaledTwoFlavorProb θ ((E 1 - E 0) * t) =
      transitionProb (twoFlavorUnitary θ) E t 0 1 := by
  rw [scaledTwoFlavorProb_def, twoFlavor_transitionProb_zero_one]

/-- Evaluation of `scaledTwoFlavorEntropy` at `(E 1 - E 0) * t` matches the bipartite linear
entropy of the time-evolved two-flavor single-particle neutrino state. -/
theorem scaledTwoFlavorEntropy_eq_bipartiteLinearEntropy (θ : ℝ) (E : Fin 2 → ℝ) (t : ℝ) :
    scaledTwoFlavorEntropy θ ((E 1 - E 0) * t) =
      bipartiteLinearEntropy ({0} : Finset (Fin 2))
        (pureStateDensity
          (singleModeState fun β ↦
            (flavorEvolution (twoFlavorUnitary θ) E t : Matrix (Fin 2) (Fin 2) ℂ) 0 β)) := by
  have hc : ∑ β : Fin 2,
      ‖(flavorEvolution (twoFlavorUnitary θ) E t : Matrix (Fin 2) (Fin 2) ℂ) 0 β‖ ^ 2 = 1 := by
    simpa [← transitionProb_eq_normSq_flavorEvolution] using
      sum_transitionProb_row (twoFlavorUnitary θ) E t 0
  have hsum : transitionProb (twoFlavorUnitary θ) E t 0 0 +
      transitionProb (twoFlavorUnitary θ) E t 0 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_transitionProb_row (twoFlavorUnitary θ) E t 0
  have h1 : 1 - transitionProb (twoFlavorUnitary θ) E t 0 0 =
      transitionProb (twoFlavorUnitary θ) E t 0 1 := by
    linarith
  rw [bipartiteLinearEntropy_singleModeState_of_card_eq_one_or_pred (by omega)
    (Or.inl (Finset.card_singleton 0)) hc, Finset.sum_singleton,
    ← transitionProb_eq_normSq_flavorEvolution, h1, scaledTwoFlavorEntropy_def,
    scaledTwoFlavorProb_eq_transitionProb]
  have h0 : transitionProb (twoFlavorUnitary θ) E t 0 0 =
      1 - transitionProb (twoFlavorUnitary θ) E t 0 1 := by
    linarith
  rw [h0]
  ring

/-- The repaired scaled time `Δm² t / (2 E)` is invariant under the natural-units scaling
`(E, m₁, m₂, t) ↦ (λ E, λ m₁, λ m₂, t / λ)` for any `λ ≠ 0`. -/
theorem repairedScaledTime_scaleInvariant {E m₁ m₂ t lam : ℝ} (hlam : lam ≠ 0) :
    repairedScaledTime (lam * E) ((lam * m₁) ^ 2 - (lam * m₂) ^ 2) (t / lam) =
      repairedScaledTime E (m₁ ^ 2 - m₂ ^ 2) t := by
  rw [repairedScaledTime_def, repairedScaledTime_def]
  by_cases hE : E = 0
  · subst hE
    simp
  · field_simp [hE, hlam]

/-- Under natural-units rescaling `(E, m₁, m₂, t) ↦ (λ E, λ m₁, λ m₂, t / λ)`, the printed
expression `2 E t / Δm²` acquires a factor `λ⁻²`, proving it is not dimensionless. -/
theorem printedScaledTime_scale {E m₁ m₂ t lam : ℝ} (hlam : lam ≠ 0) :
    printedScaledTime (lam * E) ((lam * m₁) ^ 2 - (lam * m₂) ^ 2) (t / lam) =
      lam ^ (-2 : ℤ) * printedScaledTime E (m₁ ^ 2 - m₂ ^ 2) t := by
  rw [printedScaledTime_def, printedScaledTime_def]
  by_cases hm : m₁ ^ 2 - m₂ ^ 2 = 0
  · have hm' : (lam * m₁) ^ 2 - (lam * m₂) ^ 2 = 0 := by linear_combination lam ^ 2 * hm
    rw [hm, hm']
    simp
  · rw [_root_.zpow_neg, zpow_two]
    have hm' : (lam * m₁) ^ 2 - (lam * m₂) ^ 2 ≠ 0 := by
      intro h0
      apply hm
      have hfac : lam ^ 2 * (m₁ ^ 2 - m₂ ^ 2) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp hfac with hlam2 | hzero
      · exact absurd (sq_eq_zero_iff.mp hlam2) hlam
      · exact hzero
    field_simp [hlam, hm, hm']

/-- Under all standing assumptions (`0 < E`, `0 < t`, `m₁² ≠ m₂²`, `0 < λ`, `λ ≠ 1`), the
printed scaled time `2 E t / Δm²` fails scale invariance. -/
theorem printedScaledTime_not_scaleInvariant {E m₁ m₂ t lam : ℝ} (hE : 0 < E)
    (hm : m₁ ^ 2 ≠ m₂ ^ 2) (ht : 0 < t) (hlam_pos : 0 < lam) (hlam_ne : lam ≠ 1) :
    printedScaledTime (lam * E) ((lam * m₁) ^ 2 - (lam * m₂) ^ 2) (t / lam) ≠
      printedScaledTime E (m₁ ^ 2 - m₂ ^ 2) t := by
  rw [printedScaledTime_scale hlam_pos.ne']
  intro heq
  have hden : m₁ ^ 2 - m₂ ^ 2 ≠ 0 := sub_ne_zero.mpr hm
  have hnz : printedScaledTime E (m₁ ^ 2 - m₂ ^ 2) t ≠ 0 := by
    rw [printedScaledTime_def]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hE.ne') ht.ne') hden
  have hpow : lam ^ (-2 : ℤ) = 1 := by
    have hmul : lam ^ (-2 : ℤ) * printedScaledTime E (m₁ ^ 2 - m₂ ^ 2) t =
        1 * printedScaledTime E (m₁ ^ 2 - m₂ ^ 2) t := by
      simpa using heq
    exact mul_right_cancel₀ hnz hmul
  rw [_root_.zpow_neg, zpow_two, inv_eq_one] at hpow
  have hsq : (lam - 1) * (lam + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hsq with h1 | h2
  · exact hlam_ne (sub_eq_zero.mp h1)
  · linarith

/-- At `(E, m₁² - m₂²) = (1, 1)`, solving `printedScaledTime 1 1 t = π` gives `t = π / 2` and
ultra-relativistic phase `π / 8` with `sin²(π / 8) < 1`, whereas `printedScaledTime 1 1 t = 2π`
gives `t = π` and phase `π / 4` with `sin²(π / 4) = 1 / 2 ≠ 0`. -/
theorem printedScaledTime_pi_phase_ne :
    printedScaledTime 1 1 (Real.pi / 2) = Real.pi ∧
    printedScaledTime 1 1 Real.pi = 2 * Real.pi ∧
    (∀ t : ℝ, printedScaledTime 1 1 t = Real.pi →
      t = Real.pi / 2 ∧
      ultraRelApproxPhase 1 0 1 t = Real.pi / 8 ∧
      Real.sin (ultraRelApproxPhase 1 0 1 t) ^ 2 < 1) ∧
    (∀ t : ℝ, printedScaledTime 1 1 t = 2 * Real.pi →
      t = Real.pi ∧
      ultraRelApproxPhase 1 0 1 t = Real.pi / 4 ∧
      Real.sin (ultraRelApproxPhase 1 0 1 t) ^ 2 = 1 / 2 ∧
      Real.sin (ultraRelApproxPhase 1 0 1 t) ^ 2 ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [printedScaledTime_def]; ring
  · rw [printedScaledTime_def]; ring
  · intro t ht
    rw [printedScaledTime_def] at ht
    have ht_eq : t = Real.pi / 2 := by linarith
    have hphase : ultraRelApproxPhase 1 0 1 t = Real.pi / 8 := by
      rw [ultraRelApproxPhase_def, ht_eq]; ring
    have hcos : 0 < Real.cos (Real.pi / 8) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsin_lt : Real.sin (Real.pi / 8) ^ 2 < 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 8), sq_pos_of_pos hcos]
    exact ⟨ht_eq, hphase, by simpa [hphase] using hsin_lt⟩
  · intro t ht
    rw [printedScaledTime_def] at ht
    have ht_eq : t = Real.pi := by linarith
    have hphase : ultraRelApproxPhase 1 0 1 t = Real.pi / 4 := by
      rw [ultraRelApproxPhase_def, ht_eq]; ring
    have hsin_eq : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact ⟨ht_eq, hphase, by simpa [hphase] using hsin_eq, by rw [hphase, hsin_eq]; norm_num⟩

/-- For `E ≠ 0`, the ultra-relativistic oscillation phase equals half the repaired scaled time
`repairedScaledTime E (m₁² - m₂²) t / 2`. -/
theorem ultraRelApproxPhase_eq_repairedScaledTime_div_two {m₁ m₂ E t : ℝ} (hE : E ≠ 0) :
    ultraRelApproxPhase m₁ m₂ E t = repairedScaledTime E (m₁ ^ 2 - m₂ ^ 2) t / 2 := by
  rw [ultraRelApproxPhase_def, repairedScaledTime_def]
  field_simp [hE]
  ring

/-- `2π`-periodicity of `scaledTwoFlavorProb` in the scaled time variable `T`. -/
theorem scaledTwoFlavorProb_periodic (θ T : ℝ) :
    scaledTwoFlavorProb θ (T + 2 * Real.pi) = scaledTwoFlavorProb θ T := by
  rw [scaledTwoFlavorProb_def, scaledTwoFlavorProb_def,
    show (T + 2 * Real.pi) / 2 = T / 2 + Real.pi by ring, Real.sin_add_pi, neg_sq]

/-- Value of `scaledTwoFlavorProb` at `T = 0`. -/
@[simp]
theorem scaledTwoFlavorProb_zero (θ : ℝ) :
    scaledTwoFlavorProb θ 0 = 0 := by
  simp [scaledTwoFlavorProb_def]

/-- Value of `scaledTwoFlavorProb` at `T = π`. -/
@[simp]
theorem scaledTwoFlavorProb_pi (θ : ℝ) :
    scaledTwoFlavorProb θ Real.pi = Real.sin (2 * θ) ^ 2 := by
  simp [scaledTwoFlavorProb_def]

/-- Value of `scaledTwoFlavorProb` at `T = 2π`. -/
@[simp]
theorem scaledTwoFlavorProb_two_pi (θ : ℝ) :
    scaledTwoFlavorProb θ (2 * Real.pi) = 0 := by
  rw [scaledTwoFlavorProb_def, show 2 * Real.pi / 2 = Real.pi by ring, Real.sin_pi]
  simp

private lemma abs_sin_sq_sub_sin_sq_le (x y : ℝ) :
    |Real.sin x ^ 2 - Real.sin y ^ 2| ≤ |x - y| := by
  have hid : Real.sin x ^ 2 - Real.sin y ^ 2 = Real.sin (x - y) * Real.sin (x + y) := by
    rw [Real.sin_sub, Real.sin_add]
    have hx := Real.cos_sq_add_sin_sq x
    have hy := Real.cos_sq_add_sin_sq y
    calc Real.sin x ^ 2 - Real.sin y ^ 2
        = Real.sin x ^ 2 * (Real.cos y ^ 2 + Real.sin y ^ 2) -
            (Real.cos x ^ 2 + Real.sin x ^ 2) * Real.sin y ^ 2 := by rw [hx, hy]; ring
      _ = (Real.sin x * Real.cos y - Real.cos x * Real.sin y) *
            (Real.sin x * Real.cos y + Real.cos x * Real.sin y) := by ring
  rw [hid, abs_mul]
  calc |Real.sin (x - y)| * |Real.sin (x + y)|
      ≤ |x - y| * 1 := mul_le_mul Real.abs_sin_le_abs (Real.abs_sin_le_one _)
        (abs_nonneg _) (abs_nonneg _)
    _ = |x - y| := mul_one _

/-- Quantitative high-momentum error bound between the exact relativistic two-flavor transition
probability and `scaledTwoFlavorProb` evaluated at the repaired scaled time. -/
theorem abs_twoFlavor_transitionProb_sub_scaledTwoFlavorProb_le (θ : ℝ) (m : Fin 2 → ℝ)
    {p : ℝ} (hp : 0 < p) (t : ℝ) :
    |transitionProb (twoFlavorUnitary θ) (fun j ↦ relEnergy (m j) p) t 0 1 -
        scaledTwoFlavorProb θ (repairedScaledTime p (m 1 ^ 2 - m 0 ^ 2) t)| ≤
      Real.sin (2 * θ) ^ 2 *
        (|m 1 ^ 2 - m 0 ^ 2| * (m 1 ^ 2 + m 0 ^ 2) * |t| / (16 * p ^ 3)) := by
  rw [twoFlavor_transitionProb_zero_one, scaledTwoFlavorProb_def, repairedScaledTime_def,
    ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hbd := abs_relEnergy_diff_sub_approx_le (m₁ := m 1) (m₂ := m 0) hp
  set x : ℝ := (relEnergy (m 1) p - relEnergy (m 0) p) * t / 2
  set y : ℝ := (m 1 ^ 2 - m 0 ^ 2) * t / (2 * p) / 2
  have hxy : x - y =
      (relEnergy (m 1) p - relEnergy (m 0) p - (m 1 ^ 2 - m 0 ^ 2) / (2 * p)) * (t / 2) := by
    simp only [x, y]
    ring
  have hle : |x - y| ≤ |m 1 ^ 2 - m 0 ^ 2| * (m 1 ^ 2 + m 0 ^ 2) * |t| / (16 * p ^ 3) := by
    rw [hxy, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |relEnergy (m 1) p - relEnergy (m 0) p - (m 1 ^ 2 - m 0 ^ 2) / (2 * p)| * (|t| / 2)
        ≤ (|m 1 ^ 2 - m 0 ^ 2| * (m 1 ^ 2 + m 0 ^ 2) / (8 * p ^ 3)) * (|t| / 2) :=
          mul_le_mul_of_nonneg_right hbd (div_nonneg (abs_nonneg _) (by norm_num))
      _ = |m 1 ^ 2 - m 0 ^ 2| * (m 1 ^ 2 + m 0 ^ 2) * |t| / (16 * p ^ 3) := by ring
  exact mul_le_mul_of_nonneg_left ((abs_sin_sq_sub_sin_sq_le x y).trans hle) (sq_nonneg _)

/-- High-momentum convergence of the exact relativistic two-flavor transition probability to
`scaledTwoFlavorProb` evaluated at the repaired scaled time as `p → ∞`. -/
theorem tendsto_twoFlavor_transitionProb_sub_scaledTwoFlavorProb (θ : ℝ) (m : Fin 2 → ℝ)
    (t : ℝ) :
    Filter.Tendsto
      (fun p : ℝ ↦
        transitionProb (twoFlavorUnitary θ) (fun j ↦ relEnergy (m j) p) t 0 1 -
          scaledTwoFlavorProb θ (repairedScaledTime p (m 1 ^ 2 - m 0 ^ 2) t))
      Filter.atTop (nhds 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set C : ℝ := Real.sin (2 * θ) ^ 2 * (|m 1 ^ 2 - m 0 ^ 2| * (m 1 ^ 2 + m 0 ^ 2) * |t| / 16)
  have hg : Filter.Tendsto (fun p : ℝ ↦ C * (p ^ 3)⁻¹) Filter.atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero.pow 3)
    simp only [inv_pow, zero_pow (by norm_num : 3 ≠ 0), mul_zero] at h
    exact h
  refine squeeze_zero'
    (f := fun p : ℝ ↦
      ‖transitionProb (twoFlavorUnitary θ) (fun j ↦ relEnergy (m j) p) t 0 1 -
          scaledTwoFlavorProb θ (repairedScaledTime p (m 1 ^ 2 - m 0 ^ 2) t) - 0‖)
    (g := fun p : ℝ ↦ C * (p ^ 3)⁻¹)
    (Filter.eventually_atTop.mpr ⟨1, fun p _ ↦ norm_nonneg _⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩) hg
  have hp0 : 0 < p := by linarith
  rw [sub_zero, Real.norm_eq_abs]
  calc |transitionProb (twoFlavorUnitary θ) (fun j ↦ relEnergy (m j) p) t 0 1 -
          scaledTwoFlavorProb θ (repairedScaledTime p (m 1 ^ 2 - m 0 ^ 2) t)|
      ≤ Real.sin (2 * θ) ^ 2 *
          (|m 1 ^ 2 - m 0 ^ 2| * (m 1 ^ 2 + m 0 ^ 2) * |t| / (16 * p ^ 3)) :=
        abs_twoFlavor_transitionProb_sub_scaledTwoFlavorProb_le θ m hp0 t
    _ = C * (p ^ 3)⁻¹ := by simp only [C]; ring

/-- Non-vacuity witness satisfying all standing physical hypotheses for the scaled-time
discrepancy (`0 < E`, `0 ≤ m₁, m₂`, `m₁ ≠ m₂`, `0 < t`, `0 < λ`, `λ ≠ 1`). -/
theorem exists_erratum_scaledTime_witness :
    ∃ (E m₁ m₂ t lam : ℝ),
      0 < E ∧ 0 ≤ m₁ ∧ 0 ≤ m₂ ∧ m₁ ≠ m₂ ∧ m₁ ^ 2 ≠ m₂ ^ 2 ∧
      0 < t ∧ 0 < lam ∧ lam ≠ 1 ∧
      repairedScaledTime (lam * E) ((lam * m₁) ^ 2 - (lam * m₂) ^ 2) (t / lam) =
        repairedScaledTime E (m₁ ^ 2 - m₂ ^ 2) t ∧
      printedScaledTime (lam * E) ((lam * m₁) ^ 2 - (lam * m₂) ^ 2) (t / lam) ≠
        printedScaledTime E (m₁ ^ 2 - m₂ ^ 2) t := by
  refine ⟨1, 1, 0, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · exact repairedScaledTime_scaleInvariant (by norm_num : (2 : ℝ) ≠ 0)
  · exact printedScaledTime_not_scaleInvariant (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

/-! ### 2. Local vs. Global Minimum at `T = π` -/

/-- Exact value `sin²(2θ) = 53851 / 62500` when `sin² θ = 314 / 1000`. -/
theorem sin_two_mul_sq_of_sin_sq_0314 {θ : ℝ} (hθ : Real.sin θ ^ 2 = 314 / 1000) :
    Real.sin (2 * θ) ^ 2 = 53851 / 62500 := by
  have hcos : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [Real.sin_two_mul, mul_pow, mul_pow, hcos, hθ]
  norm_num

/-- At `sin² θ = 314 / 1000`, `1 / 2 < sin²(2θ)`. -/
theorem half_lt_sin_two_mul_sq_of_sin_sq_0314 {θ : ℝ} (hθ : Real.sin θ ^ 2 = 314 / 1000) :
    1 / 2 < Real.sin (2 * θ) ^ 2 := by
  rw [sin_two_mul_sq_of_sin_sq_0314 hθ]
  norm_num

/-- Exact value of the two-flavor linear entropy at `T = π` when `sin² θ = 314 / 1000`:
`S_L(π) = 465757299 / 976562500 > 0`. -/
theorem scaledTwoFlavorEntropy_pi_of_sin_sq_0314 {θ : ℝ} (hθ : Real.sin θ ^ 2 = 314 / 1000) :
    scaledTwoFlavorEntropy θ Real.pi = 465757299 / 976562500 := by
  rw [scaledTwoFlavorEntropy_def, scaledTwoFlavorProb_pi, sin_two_mul_sq_of_sin_sq_0314 hθ]
  norm_num

/-- Nonnegativity of `scaledTwoFlavorEntropy` for all `θ` and `T`. -/
theorem scaledTwoFlavorEntropy_nonneg (θ T : ℝ) :
    0 ≤ scaledTwoFlavorEntropy θ T := by
  rw [scaledTwoFlavorEntropy_def, scaledTwoFlavorProb_def]
  have hp0 : 0 ≤ Real.sin (2 * θ) ^ 2 * Real.sin (T / 2) ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hp1 : Real.sin (2 * θ) ^ 2 * Real.sin (T / 2) ^ 2 ≤ 1 := by
    calc Real.sin (2 * θ) ^ 2 * Real.sin (T / 2) ^ 2
        ≤ 1 * 1 := mul_le_mul (Real.sin_sq_le_one _) (Real.sin_sq_le_one _)
          (sq_nonneg _) (by norm_num)
      _ = 1 := one_mul 1
  nlinarith

/-- At `T = 0`, the two-flavor linear entropy vanishes. -/
@[simp]
theorem scaledTwoFlavorEntropy_zero (θ : ℝ) :
    scaledTwoFlavorEntropy θ 0 = 0 := by
  simp [scaledTwoFlavorEntropy_def]

/-- At `T = 2π`, the two-flavor linear entropy vanishes. -/
@[simp]
theorem scaledTwoFlavorEntropy_two_pi (θ : ℝ) :
    scaledTwoFlavorEntropy θ (2 * Real.pi) = 0 := by
  simp [scaledTwoFlavorEntropy_def]

/-- At `sin² θ = 314 / 1000`, `T = π` is not a global minimum of `scaledTwoFlavorEntropy θ` on
`[0, 2π]`, since `S_L(0) = 0 < S_L(π)`. -/
theorem not_isMinOn_scaledTwoFlavorEntropy_pi_of_sin_sq_0314 {θ : ℝ}
    (hθ : Real.sin θ ^ 2 = 314 / 1000) :
    ¬ IsMinOn (scaledTwoFlavorEntropy θ) (Set.Icc 0 (2 * Real.pi)) Real.pi := by
  intro hmin
  have hmem : (0 : ℝ) ∈ Set.Icc 0 (2 * Real.pi) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hle := isMinOn_iff.mp hmin 0 hmem
  rw [scaledTwoFlavorEntropy_zero, scaledTwoFlavorEntropy_pi_of_sin_sq_0314 hθ] at hle
  norm_num at hle

private lemma sin_sq_half_lt_one_of_mem_Ioo {T : ℝ}
    (hT : T ∈ Set.Ioo 0 (2 * Real.pi)) (hTne : T ≠ Real.pi) :
    Real.sin (T / 2) ^ 2 < 1 := by
  have hcos_ne : Real.cos (T / 2) ≠ 0 := by
    rcases lt_or_gt_of_ne hTne with hlt | hgt
    · have hpos : 0 < Real.cos (T / 2) := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hT.1, Real.pi_pos], by linarith⟩
      exact hpos.ne'
    · have hpos : 0 < Real.cos (Real.pi - T / 2) := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hT.2, Real.pi_pos], by linarith⟩
      rw [Real.cos_pi_sub] at hpos
      linarith
  nlinarith [Real.sin_sq_add_cos_sq (T / 2), sq_pos_of_ne_zero hcos_ne]

private lemma scaledTwoFlavorProb_symm (θ T : ℝ) :
    scaledTwoFlavorProb θ (2 * Real.pi - T) = scaledTwoFlavorProb θ T := by
  rw [scaledTwoFlavorProb_def, scaledTwoFlavorProb_def,
    show (2 * Real.pi - T) / 2 = Real.pi - T / 2 by ring, Real.sin_pi_sub]

/-- When `0 < sin²(2θ) ≤ 1/2`, `T = π` is a global maximum of `scaledTwoFlavorEntropy θ` on
`[0, 2π]` and is not a local minimum. -/
theorem exists_max_scaledTwoFlavorEntropy_of_small_mixing {θ : ℝ}
    (hpos : 0 < Real.sin (2 * θ) ^ 2) (hle : Real.sin (2 * θ) ^ 2 ≤ 1 / 2) :
    IsMaxOn (scaledTwoFlavorEntropy θ) (Set.Icc 0 (2 * Real.pi)) Real.pi ∧
      ¬ IsLocalMin (scaledTwoFlavorEntropy θ) Real.pi := by
  have hlt (T : ℝ) (hT : T ∈ Set.Ioo 0 (2 * Real.pi)) (hTne : T ≠ Real.pi) :
      scaledTwoFlavorEntropy θ T < scaledTwoFlavorEntropy θ Real.pi := by
    have hsin_lt := sin_sq_half_lt_one_of_mem_Ioo hT hTne
    have hp_lt : scaledTwoFlavorProb θ T < scaledTwoFlavorProb θ Real.pi := by
      rw [scaledTwoFlavorProb_pi, scaledTwoFlavorProb_def]
      exact mul_lt_of_lt_one_right hpos hsin_lt
    have hp_nonneg : 0 ≤ scaledTwoFlavorProb θ T := by
      rw [scaledTwoFlavorProb_def]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hdiff :
        scaledTwoFlavorEntropy θ Real.pi - scaledTwoFlavorEntropy θ T =
          4 * (scaledTwoFlavorProb θ Real.pi - scaledTwoFlavorProb θ T) *
            (1 - scaledTwoFlavorProb θ Real.pi - scaledTwoFlavorProb θ T) := by
      rw [scaledTwoFlavorEntropy_def, scaledTwoFlavorEntropy_def]
      ring
    have hfac1 : 0 < scaledTwoFlavorProb θ Real.pi - scaledTwoFlavorProb θ T := by linarith
    have hfac2 : 0 < 1 - scaledTwoFlavorProb θ Real.pi - scaledTwoFlavorProb θ T := by
      rw [scaledTwoFlavorProb_pi] at hp_lt ⊢
      linarith
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hfac1) hfac2]
  constructor
  · rw [isMaxOn_iff]
    intro T hT
    have hpi_nonneg : 0 ≤ scaledTwoFlavorEntropy θ Real.pi :=
      scaledTwoFlavorEntropy_nonneg θ Real.pi
    rcases eq_or_lt_of_le hT.1 with rfl | hT0
    · simpa [scaledTwoFlavorEntropy_zero] using hpi_nonneg
    · rcases eq_or_lt_of_le hT.2 with rfl | hT2pi
      · simpa [scaledTwoFlavorEntropy_two_pi] using hpi_nonneg
      · by_cases hTpi : T = Real.pi
        · rw [hTpi]
        · exact (hlt T ⟨hT0, hT2pi⟩ hTpi).le
  · intro hmin
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmin
    let δ : ℝ := min (ε / 2) (Real.pi / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos Real.pi_pos)
    have hmem_ball : Real.pi + δ ∈ Metric.ball Real.pi ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hmem_Ioo : Real.pi + δ ∈ Set.Ioo 0 (2 * Real.pi) :=
      ⟨by linarith [Real.pi_pos],
       by linarith [min_le_right (ε / 2) (Real.pi / 2), Real.pi_pos]⟩
    have hle_min : scaledTwoFlavorEntropy θ Real.pi ≤ scaledTwoFlavorEntropy θ (Real.pi + δ) :=
      hball hmem_ball
    have hlt_min := hlt (Real.pi + δ) hmem_Ioo (by linarith)
    linarith

/-- Whenever `1 / 2 < sin²(2θ)`, there exists a maximal-mixing scaled time `Tₘ ∈ (0, π)` with
`scaledTwoFlavorProb θ Tₘ = 1 / 2`, `scaledTwoFlavorEntropy θ Tₘ = 1`, and
`1 / 2 < scaledTwoFlavorProb θ T` on the entire interval `(Tₘ, 2π - Tₘ)`. -/
theorem exists_maximal_mixing_time_of_half_lt_sin_two_mul_sq {θ : ℝ}
    (hθ : 1 / 2 < Real.sin (2 * θ) ^ 2) :
    ∃ Tₘ ∈ Set.Ioo 0 Real.pi,
      scaledTwoFlavorProb θ Tₘ = 1 / 2 ∧
      scaledTwoFlavorEntropy θ Tₘ = 1 ∧
      ∀ T ∈ Set.Ioo Tₘ (2 * Real.pi - Tₘ), 1 / 2 < scaledTwoFlavorProb θ T := by
  have hfn : scaledTwoFlavorProb θ = fun T ↦ Real.sin (2 * θ) ^ 2 * Real.sin (T / 2) ^ 2 :=
    funext (scaledTwoFlavorProb_def θ)
  have hcont : Continuous (scaledTwoFlavorProb θ) := by
    rw [hfn]
    exact continuous_const.mul ((Real.continuous_sin.comp (continuous_id.div_const 2)).pow 2)
  have hivt : (1 / 2 : ℝ) ∈ Set.Ioo (scaledTwoFlavorProb θ 0) (scaledTwoFlavorProb θ Real.pi) := by
    rw [scaledTwoFlavorProb_zero, scaledTwoFlavorProb_pi]
    exact ⟨by norm_num, hθ⟩
  obtain ⟨Tₘ, hTₘ, hprob⟩ := intermediate_value_Ioo Real.pi_pos.le hcont.continuousOn hivt
  have hent : scaledTwoFlavorEntropy θ Tₘ = 1 := by
    rw [scaledTwoFlavorEntropy_def, hprob]
    norm_num
  refine ⟨Tₘ, hTₘ, hprob, hent, ?_⟩
  have hlt_pi : ∀ T : ℝ, Tₘ < T → T ≤ Real.pi → 1 / 2 < scaledTwoFlavorProb θ T := by
    intro T h1 h2
    have hsin_lt : Real.sin (Tₘ / 2) < Real.sin (T / 2) :=
      Real.strictMonoOn_sin
        ⟨by linarith [hTₘ.1, Real.pi_pos], by linarith [hTₘ.2]⟩
        ⟨by linarith [hTₘ.1, Real.pi_pos], by linarith⟩
        (by linarith)
    have hsin_nonneg : 0 ≤ Real.sin (Tₘ / 2) :=
      Real.sin_nonneg_of_mem_Icc ⟨by linarith [hTₘ.1], by linarith [hTₘ.2, Real.pi_pos]⟩
    have hsq_lt : Real.sin (Tₘ / 2) ^ 2 < Real.sin (T / 2) ^ 2 := by
      nlinarith
    have hpos : 0 < Real.sin (2 * θ) ^ 2 := by linarith
    rw [← hprob, scaledTwoFlavorProb_def, scaledTwoFlavorProb_def]
    exact mul_lt_mul_of_pos_left hsq_lt hpos
  intro T hT
  rcases le_or_gt T Real.pi with hle | hgt
  · exact hlt_pi T hT.1 hle
  · rw [← scaledTwoFlavorProb_symm]
    exact hlt_pi (2 * Real.pi - T) (by linarith [hT.2]) (by linarith)

/-- Whenever `1 / 2 < sin²(2θ)` and `Tₘ ∈ (0, π)` satisfies `1 / 2 < scaledTwoFlavorProb θ T` on
`(Tₘ, 2π - Tₘ)`, `T = π` is the unique strict minimum of `scaledTwoFlavorEntropy θ` on
`(Tₘ, 2π - Tₘ)`. -/
theorem scaledTwoFlavorEntropy_pi_lt_of_mem_Ioo {θ Tₘ : ℝ}
    (hθ : 1 / 2 < Real.sin (2 * θ) ^ 2) (hTₘ : Tₘ ∈ Set.Ioo 0 Real.pi)
    (hprob : ∀ T ∈ Set.Ioo Tₘ (2 * Real.pi - Tₘ), 1 / 2 < scaledTwoFlavorProb θ T)
    {T : ℝ} (hT : T ∈ Set.Ioo Tₘ (2 * Real.pi - Tₘ)) (hTne : T ≠ Real.pi) :
    scaledTwoFlavorEntropy θ Real.pi < scaledTwoFlavorEntropy θ T := by
  have hT02pi : T ∈ Set.Ioo 0 (2 * Real.pi) :=
    ⟨lt_trans hTₘ.1 hT.1, lt_trans hT.2 (by linarith [hTₘ.1])⟩
  have hsin_lt := sin_sq_half_lt_one_of_mem_Ioo hT02pi hTne
  have hpos : 0 < Real.sin (2 * θ) ^ 2 := by linarith
  have hp_lt : scaledTwoFlavorProb θ T < scaledTwoFlavorProb θ Real.pi := by
    rw [scaledTwoFlavorProb_pi, scaledTwoFlavorProb_def]
    exact mul_lt_of_lt_one_right hpos hsin_lt
  have hhalf_T : 1 / 2 < scaledTwoFlavorProb θ T := hprob T hT
  have hhalf_pi : 1 / 2 < scaledTwoFlavorProb θ Real.pi := by
    rw [scaledTwoFlavorProb_pi]
    exact hθ
  have hdiff :
      scaledTwoFlavorEntropy θ Real.pi - scaledTwoFlavorEntropy θ T =
        4 * (scaledTwoFlavorProb θ Real.pi - scaledTwoFlavorProb θ T) *
          (1 - scaledTwoFlavorProb θ Real.pi - scaledTwoFlavorProb θ T) := by
    rw [scaledTwoFlavorEntropy_def, scaledTwoFlavorEntropy_def]
    ring
  have hfac1 : 0 < scaledTwoFlavorProb θ Real.pi - scaledTwoFlavorProb θ T := by linarith
  have hfac2 : scaledTwoFlavorProb θ Real.pi + scaledTwoFlavorProb θ T > 1 := by linarith
  have hneg : 4 * (scaledTwoFlavorProb θ Real.pi - scaledTwoFlavorProb θ T) *
      (1 - scaledTwoFlavorProb θ Real.pi - scaledTwoFlavorProb θ T) < 0 := by
    nlinarith
  linarith

/-- Sharp repair: whenever `1 / 2 < sin²(2θ)`, `T = π` is a strict local minimum of
`scaledTwoFlavorEntropy θ`. -/
theorem isLocalMin_scaledTwoFlavorEntropy_at_pi {θ : ℝ} (hθ : 1 / 2 < Real.sin (2 * θ) ^ 2) :
    IsLocalMin (scaledTwoFlavorEntropy θ) Real.pi := by
  obtain ⟨Tₘ, hTₘ, _, _, hprob⟩ := exists_maximal_mixing_time_of_half_lt_sin_two_mul_sq hθ
  have hmem : Set.Ioo Tₘ (2 * Real.pi - Tₘ) ∈ nhds Real.pi :=
    Ioo_mem_nhds hTₘ.2 (by linarith [hTₘ.2])
  refine Filter.eventually_of_mem hmem fun T hT ↦ ?_
  by_cases hTne : T = Real.pi
  · rw [hTne]
  · exact (scaledTwoFlavorEntropy_pi_lt_of_mem_Ioo hθ hTₘ hprob hT hTne).le

/-- Corollary for the experimental angle `sin² θ = 314 / 1000`: `T = π` is a local minimum of
`scaledTwoFlavorEntropy θ`. -/
theorem isLocalMin_scaledTwoFlavorEntropy_at_pi_of_sin_sq_0314 {θ : ℝ}
    (hθ : Real.sin θ ^ 2 = 314 / 1000) :
    IsLocalMin (scaledTwoFlavorEntropy θ) Real.pi :=
  isLocalMin_scaledTwoFlavorEntropy_at_pi (half_lt_sin_two_mul_sq_of_sin_sq_0314 hθ)

/-- The global minimum of `scaledTwoFlavorEntropy θ` is `0`, attained at `T = 0` and
`T = 2π`. -/
theorem isMinOn_scaledTwoFlavorEntropy_zero_and_two_pi (θ : ℝ) :
    IsMinOn (scaledTwoFlavorEntropy θ) Set.univ 0 ∧
      IsMinOn (scaledTwoFlavorEntropy θ) Set.univ (2 * Real.pi) := by
  constructor <;> rw [isMinOn_iff] <;> intro T _
  · rw [scaledTwoFlavorEntropy_zero]
    exact scaledTwoFlavorEntropy_nonneg θ T
  · rw [scaledTwoFlavorEntropy_two_pi]
    exact scaledTwoFlavorEntropy_nonneg θ T

/-- Non-vacuity witness showing existence of a mixing angle `θ ∈ (0, π / 2)` with
`sin² θ = 314 / 1000`. -/
theorem exists_sinSq_0314_angle :
    ∃ θ ∈ Set.Ioo 0 (Real.pi / 2), Real.sin θ ^ 2 = 314 / 1000 := by
  have hy : Real.sqrt (314 / 1000) ∈ Set.Ioo (Real.sin 0) (Real.sin (Real.pi / 2)) := by
    rw [Real.sin_zero, Real.sin_pi_div_two]
    refine ⟨Real.sqrt_pos.mpr (by norm_num), ?_⟩
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  obtain ⟨θ, hθ, hsin⟩ := intermediate_value_Ioo (by linarith [Real.pi_pos] : 0 ≤ Real.pi / 2)
    Real.continuous_sin.continuousOn hy
  refine ⟨θ, hθ, ?_⟩
  rw [hsin, Real.sq_sqrt (by norm_num)]

end Papers.arxiv_0707_4476
