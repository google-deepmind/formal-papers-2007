/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source attribution: Johan Håstad and Avi Wigderson, "The Randomized Communication Complexity of
Set Disjointness", Theory of Computing, Vol. 3 (2007), pp. 211-219,
DOI 10.4086/toc.2007.v003a011, licensed under CC-BY-ND-2.0.
-/
module

public import Papers.toc_v003a011.LasVegasBounds

/-!
# Non-Disjoint Expected Cost and Theorem 1.5

Completes the non-disjoint expected communication bound (`O(k + log n)`) for `lvTree` and
packages **Theorem 1.5** from Håstad and Wigderson (2007), Section 5.
-/

public section

namespace Papers.toc_v003a011

open CommunicationComplexity

private lemma avg_round_not_disjoint_heavy
    {p_miss p_heavy p_shrink p_c q_hit stayExp shrinkExp rho K : ℝ} {s t W fuel' : ℕ}
    (ht1 : 1 ≤ t) (hst : s ≤ t) (hW_pos : 1 ≤ W)
    (hp_miss_nn : 0 ≤ p_miss) (hp_heavy_nn : 0 ≤ p_heavy) (hp_shrink_nn : 0 ≤ p_shrink)
    (hp_sum1 : p_miss + p_heavy + p_shrink = 1) (hp_hv_ge : 4 / 5 ≤ p_heavy)
    (hp_c_nn : 0 ≤ p_c) (hp_c_W : p_c * (W : ℝ) = ((min t W : ℕ) : ℝ))
    (hp_c_lb : 1 / (W : ℝ) ≤ p_c) (hq_ge : (1 / 10 : ℝ) ≤ q_hit)
    (hstay_nn : 0 ≤ stayExp) (hrho_pow_nn : 0 ≤ rho ^ fuel') (hK_nn : 0 ≤ K)
    (hrho_def : rho = 1 - 1 / (40 * (W : ℝ)))
    (hstay_def : stayExp = 2000 * ((s + t : ℕ) : ℝ) + 200 * (W : ℝ) +
      (rho ^ fuel') * ((2 : ℝ) ^ (s + t)) * K)
    (hshrink_def : shrinkExp = 2000 * ((7 / 8 : ℝ) * ((s + t : ℕ) : ℝ)) + 200 * (W : ℝ) +
      (rho ^ fuel') * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (s + t))) * K) :
    6 * ((s + t : ℕ) : ℝ) + p_heavy * ((min t W : ℕ) : ℝ) + p_shrink * shrinkExp +
      p_miss * stayExp + p_heavy * ((1 - p_c * q_hit) * stayExp) ≤
      2000 * ((s + t : ℕ) : ℝ) + 200 * (W : ℝ) +
        (rho ^ (fuel' + 1)) * ((2 : ℝ) ^ (s + t)) * K := by
  have h1pq_le : 1 - p_c * q_hit ≤ 1 - p_c / 10 := by
    have : p_c / 10 ≤ p_c * q_hit := by
      calc p_c / 10 = p_c * (1 / 10) := by ring
        _ ≤ p_c * q_hit := mul_le_mul_of_nonneg_left hq_ge hp_c_nn
    linarith
  have hE_fac : p_miss + p_shrink * (1 / 2 : ℝ) + p_heavy * (1 - p_c / 10) ≤ rho := by
    have h1 : p_miss + p_shrink * (1 / 2 : ℝ) + p_heavy * (1 - p_c / 10) =
        1 - p_shrink / 2 - p_heavy * p_c / 10 := by
      rw [show p_miss = 1 - p_heavy - p_shrink by linarith]; ring
    have h2 : (1 : ℝ) / (40 * (W : ℝ)) ≤ p_heavy * p_c / 10 := by
      have h3 : (4 / 5 : ℝ) * (1 / (W : ℝ)) ≤ p_heavy * p_c :=
        mul_le_mul hp_hv_ge hp_c_lb (div_nonneg zero_le_one (Nat.cast_nonneg W)) hp_heavy_nn
      have hW_pos_r : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
      have h40 : (1 : ℝ) / (40 * (W : ℝ)) ≤ (4 / 5 : ℝ) * (1 / (W : ℝ)) / 10 := by
        rw [show (4 / 5 : ℝ) * (1 / (W : ℝ)) / 10 = 2 / (25 * (W : ℝ)) by ring]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [hW_pos_r]
      linarith only [h3, h40]
    rw [hrho_def]; linarith
  have hlin_cost :
      6 * ((s + t : ℕ) : ℝ) + p_heavy * ((min t W : ℕ) : ℝ) ≤
        p_heavy * (p_c / 10) * (2000 * ((s + t : ℕ) : ℝ) + 200 * (W : ℝ)) := by
    by_cases htW : t ≤ W
    · have hmin_eq : ((min t W : ℕ) : ℝ) = (t : ℝ) := by exact_mod_cast min_eq_left htW
      have hpc_W' : p_c * (W : ℝ) = (t : ℝ) := by rw [hp_c_W, hmin_eq]
      have hst_t : ((s + t : ℕ) : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast (by omega : s + t ≤ 2 * t)
      have h1 : p_heavy * (p_c / 10) * (200 * (W : ℝ)) = 20 * p_heavy * (t : ℝ) := by
        calc p_heavy * (p_c / 10) * (200 * (W : ℝ))
            = 20 * p_heavy * (p_c * (W : ℝ)) := by ring
          _ = 20 * p_heavy * (t : ℝ) := by rw [hpc_W']
      have h2 : 0 ≤ p_heavy * (p_c / 10) * (2000 * ((s + t : ℕ) : ℝ)) := by positivity
      have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
      have h_19 : (19 : ℝ) * ((4 / 5 : ℝ) * (t : ℝ)) ≤ 19 * (p_heavy * (t : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hp_hv_ge ht_nn
        linarith
      have h3 : 6 * ((s + t : ℕ) : ℝ) + p_heavy * (t : ℝ) ≤ 20 * p_heavy * (t : ℝ) := by
        linarith
      rw [hmin_eq]; linarith
    · have hWt : W ≤ t := by omega
      have hmin_eq : ((min t W : ℕ) : ℝ) = (W : ℝ) := by exact_mod_cast min_eq_right hWt
      have hW_pos_r : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
      have hpc1 : p_c = 1 := by
        have : p_c * (W : ℝ) = 1 * (W : ℝ) := by rw [hp_c_W, hmin_eq, one_mul]
        exact mul_right_cancel₀ hW_pos_r.ne' this
      have hW_st : (W : ℝ) ≤ ((s + t : ℕ) : ℝ) := by exact_mod_cast (by omega : W ≤ s + t)
      have h1 : p_heavy * (p_c / 10) * (2000 * ((s + t : ℕ) : ℝ)) =
          200 * p_heavy * ((s + t : ℕ) : ℝ) := by rw [hpc1]; ring
      have h2 : 0 ≤ p_heavy * (p_c / 10) * (200 * (W : ℝ)) := by positivity
      have hst_nn : (0 : ℝ) ≤ ((s + t : ℕ) : ℝ) := Nat.cast_nonneg _
      have h_160 : (160 : ℝ) * ((s + t : ℕ) : ℝ) ≤ 200 * (p_heavy * ((s + t : ℕ) : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hp_hv_ge hst_nn
        linarith
      have hph_W : p_heavy * (W : ℝ) ≤ p_heavy * ((s + t : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hW_st hp_heavy_nn
      have hp_le1 : p_heavy ≤ 1 := by linarith
      have hph_st : p_heavy * ((s + t : ℕ) : ℝ) ≤ ((s + t : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_right hp_le1 hst_nn
        linarith
      have h3 : 6 * ((s + t : ℕ) : ℝ) + p_heavy * (W : ℝ) ≤
          200 * p_heavy * ((s + t : ℕ) : ℝ) := by
        linarith
      rw [hmin_eq]; linarith
  have hpow_eq : rho ^ (fuel' + 1) = rho * rho ^ fuel' := by rw [pow_succ']
  have h1pcq_stay : (1 - p_c * q_hit) * stayExp ≤ (1 - p_c / 10) * stayExp :=
    mul_le_mul_of_nonneg_right h1pq_le hstay_nn
  have hshrink_le_stay' : p_shrink * shrinkExp ≤
      p_shrink * (2000 * ((s + t : ℕ) : ℝ) + 200 * (W : ℝ)) +
        p_shrink * ((1 / 2 : ℝ) * ((rho ^ fuel') * ((2 : ℝ) ^ (s + t)) * K)) := by
    rw [hshrink_def]
    have h1 : (7 / 8 : ℝ) * ((s + t : ℕ) : ℝ) ≤ ((s + t : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ ((s + t : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have h2 : 2000 * ((7 / 8 : ℝ) * ((s + t : ℕ) : ℝ)) + 200 * (W : ℝ) +
        (rho ^ fuel') * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (s + t))) * K ≤
        (2000 * ((s + t : ℕ) : ℝ) + 200 * (W : ℝ)) +
          (1 / 2 : ℝ) * ((rho ^ fuel') * ((2 : ℝ) ^ (s + t)) * K) := by
      linarith
    calc p_shrink * (2000 * ((7 / 8 : ℝ) * ((s + t : ℕ) : ℝ)) + 200 * (W : ℝ) +
            (rho ^ fuel') * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (s + t))) * K)
        ≤ p_shrink * ((2000 * ((s + t : ℕ) : ℝ) + 200 * (W : ℝ)) +
            (1 / 2 : ℝ) * ((rho ^ fuel') * ((2 : ℝ) ^ (s + t)) * K)) :=
          mul_le_mul_of_nonneg_left h2 hp_shrink_nn
      _ = _ := by ring
  have hmain_split :
      p_shrink * shrinkExp + p_miss * stayExp + p_heavy * ((1 - p_c * q_hit) * stayExp) ≤
        (1 - p_heavy * (p_c / 10)) * (2000 * ((s + t : ℕ) : ℝ) + 200 * (W : ℝ)) +
          (p_miss + p_shrink * (1 / 2 : ℝ) + p_heavy * (1 - p_c / 10)) *
            ((rho ^ fuel') * ((2 : ℝ) ^ (s + t)) * K) := by
    have hsum_lin :
        p_shrink * (2000 * ((s + t : ℕ) : ℝ) + 200 * (W : ℝ)) +
          p_miss * (2000 * ((s + t : ℕ) : ℝ) + 200 * (W : ℝ)) +
          p_heavy * ((1 - p_c / 10) * (2000 * ((s + t : ℕ) : ℝ) + 200 * (W : ℝ))) =
        (1 - p_heavy * (p_c / 10)) * (2000 * ((s + t : ℕ) : ℝ) + 200 * (W : ℝ)) := by
      calc _ = (p_shrink + p_miss + p_heavy - p_heavy * (p_c / 10)) *
            (2000 * ((s + t : ℕ) : ℝ) + 200 * (W : ℝ)) := by ring
        _ = _ := by rw [show p_shrink + p_miss + p_heavy = 1 by linarith]
    have hstay_exp : stayExp = (2000 * ((s + t : ℕ) : ℝ) + 200 * (W : ℝ)) +
        ((rho ^ fuel') * ((2 : ℝ) ^ (s + t)) * K) := hstay_def
    have hheavy_part : p_heavy * ((1 - p_c * q_hit) * stayExp) ≤
        p_heavy * ((1 - p_c / 10) * (2000 * ((s + t : ℕ) : ℝ) + 200 * (W : ℝ))) +
          p_heavy * (1 - p_c / 10) * ((rho ^ fuel') * ((2 : ℝ) ^ (s + t)) * K) := by
      have h1 := mul_le_mul_of_nonneg_left h1pcq_stay hp_heavy_nn
      have h_eq : p_heavy * ((1 - p_c / 10) * stayExp) =
          p_heavy * ((1 - p_c / 10) * (2000 * ((s + t : ℕ) : ℝ) + 200 * (W : ℝ))) +
            p_heavy * (1 - p_c / 10) * ((rho ^ fuel') * ((2 : ℝ) ^ (s + t)) * K) := by
        rw [hstay_exp]; ring
      exact h1.trans_eq h_eq
    have hmiss_part : p_miss * stayExp =
        p_miss * (2000 * ((s + t : ℕ) : ℝ) + 200 * (W : ℝ)) +
          p_miss * ((rho ^ fuel') * ((2 : ℝ) ^ (s + t)) * K) := by
      rw [hstay_exp]; ring
    linarith
  have hE_nn : 0 ≤ (rho ^ fuel') * ((2 : ℝ) ^ (s + t)) * K := by positivity
  calc 6 * ((s + t : ℕ) : ℝ) + p_heavy * ((min t W : ℕ) : ℝ) + p_shrink * shrinkExp +
        p_miss * stayExp + p_heavy * ((1 - p_c * q_hit) * stayExp)
      ≤ 6 * ((s + t : ℕ) : ℝ) + p_heavy * ((min t W : ℕ) : ℝ) +
          (1 - p_heavy * (p_c / 10)) * (2000 * ((s + t : ℕ) : ℝ) + 200 * (W : ℝ)) +
          (p_miss + p_shrink * (1 / 2 : ℝ) + p_heavy * (1 - p_c / 10)) *
            ((rho ^ fuel') * ((2 : ℝ) ^ (s + t)) * K) := by linarith
    _ ≤ 2000 * ((s + t : ℕ) : ℝ) + 200 * (W : ℝ) +
          rho * ((rho ^ fuel') * ((2 : ℝ) ^ (s + t)) * K) := by
        have hE_le : (p_miss + p_shrink * (1 / 2 : ℝ) + p_heavy * (1 - p_c / 10)) *
            ((rho ^ fuel') * ((2 : ℝ) ^ (s + t)) * K) ≤
            rho * ((rho ^ fuel') * ((2 : ℝ) ^ (s + t)) * K) :=
          mul_le_mul_of_nonneg_right hE_fac hE_nn
        linarith
    _ = 2000 * ((s + t : ℕ) : ℝ) + 200 * (W : ℝ) +
          (rho ^ (fuel' + 1)) * ((2 : ℝ) ^ (s + t)) * K := by
        rw [hpow_eq]; ring

private lemma avg_round_not_disjoint_light
    {p_miss p_heavy p_shrink p_c q_hit stayExp shrinkExp rho K : ℝ} {s t W fuel' : ℕ}
    (hst1 : 2 ≤ s + t) (hW_pos : 1 ≤ W)
    (hp_miss_le : p_miss ≤ 1 / 100) (hp_heavy_lt : p_heavy < 4 / 5)
    (hp_heavy_nn : 0 ≤ p_heavy) (hp_sum1 : p_miss + p_heavy + p_shrink = 1)
    (hp_c_nn : 0 ≤ p_c) (hq_hit_nn : 0 ≤ q_hit)
    (hstay_nn : 0 ≤ stayExp) (hshrink_le_stay : shrinkExp ≤ stayExp)
    (_hrho_pow_nn : 0 ≤ rho ^ fuel') (hK_nn : 0 ≤ K)
    (hrho_def : rho = 1 - 1 / (40 * (W : ℝ)))
    (hstay_def : stayExp = 2000 * ((s + t : ℕ) : ℝ) + 200 * (W : ℝ) +
      (rho ^ fuel') * ((2 : ℝ) ^ (s + t)) * K)
    (hshrink_def : shrinkExp = 2000 * ((7 / 8 : ℝ) * ((s + t : ℕ) : ℝ)) + 200 * (W : ℝ) +
      (rho ^ fuel') * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (s + t))) * K) :
    6 * ((s + t : ℕ) : ℝ) + p_heavy * ((min t W : ℕ) : ℝ) + p_shrink * shrinkExp +
      p_miss * stayExp + p_heavy * ((1 - p_c * q_hit) * stayExp) ≤
      2000 * ((s + t : ℕ) : ℝ) + 200 * (W : ℝ) +
        (rho ^ (fuel' + 1)) * ((2 : ℝ) ^ (s + t)) * K := by
  have hW_real : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW_pos
  have hshrink_lb : 19 / 100 ≤ p_shrink := by linarith
  have hpcq_le : (1 - p_c * q_hit) * stayExp ≤ stayExp := by
    have hpcq_nn : 0 ≤ p_c * q_hit := mul_nonneg hp_c_nn hq_hit_nn
    nlinarith
  have hmin_le : ((min t W : ℕ) : ℝ) ≤ ((s + t : ℕ) : ℝ) := by
    exact_mod_cast (min_le_left t W).trans (Nat.le_add_left t s)
  have hst_real : (2 : ℝ) ≤ ((s + t : ℕ) : ℝ) := by exact_mod_cast hst1
  have hrho_ge : (905 / 1000 : ℝ) ≤ rho := by
    rw [hrho_def]
    have h40 : (1 : ℝ) / (40 * (W : ℝ)) ≤ 1 / 40 := by gcongr; nlinarith
    linarith
  have hpow_eq : rho ^ (fuel' + 1) = rho * rho ^ fuel' := by rw [pow_succ']
  calc 6 * ((s + t : ℕ) : ℝ) + p_heavy * ((min t W : ℕ) : ℝ) + p_shrink * shrinkExp +
        p_miss * stayExp + p_heavy * ((1 - p_c * q_hit) * stayExp)
      ≤ 6 * ((s + t : ℕ) : ℝ) + p_heavy * ((s + t : ℕ) : ℝ) + p_shrink * shrinkExp +
          (p_miss + p_heavy) * stayExp := by
        have h1 : p_heavy * ((min t W : ℕ) : ℝ) ≤ p_heavy * ((s + t : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hmin_le hp_heavy_nn
        have h2 : p_heavy * ((1 - p_c * q_hit) * stayExp) ≤ p_heavy * stayExp :=
          mul_le_mul_of_nonneg_left hpcq_le hp_heavy_nn
        linarith
    _ = 6 * ((s + t : ℕ) : ℝ) + p_heavy * ((s + t : ℕ) : ℝ) +
          (1 - p_shrink) * stayExp + p_shrink * shrinkExp := by
        rw [show p_miss + p_heavy = 1 - p_shrink by linarith]; ring
    _ ≤ 6 * ((s + t : ℕ) : ℝ) + (4 / 5 : ℝ) * ((s + t : ℕ) : ℝ) +
          (81 / 100 : ℝ) * stayExp + (19 / 100 : ℝ) * shrinkExp := by
        have h1 : p_heavy * ((s + t : ℕ) : ℝ) ≤ (4 / 5 : ℝ) * ((s + t : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hp_heavy_lt.le (Nat.cast_nonneg _)
        have h2 : (1 - p_shrink) * stayExp + p_shrink * shrinkExp ≤
            (81 / 100 : ℝ) * stayExp + (19 / 100 : ℝ) * shrinkExp := by
          have hd : 0 ≤ stayExp - shrinkExp := sub_nonneg.mpr hshrink_le_stay
          have h2_mul : (19 / 100 : ℝ) * (stayExp - shrinkExp) ≤
              p_shrink * (stayExp - shrinkExp) :=
            mul_le_mul_of_nonneg_right hshrink_lb hd
          linarith
        linarith
    _ ≤ 2000 * ((s + t : ℕ) : ℝ) + 200 * (W : ℝ) +
          (rho ^ (fuel' + 1)) * ((2 : ℝ) ^ (s + t)) * K := by
        rw [hstay_def, hshrink_def, hpow_eq]
        have h1 : (81 / 100 : ℝ) * (2000 * ((s + t : ℕ) : ℝ)) +
            (19 / 100 : ℝ) * (2000 * ((7 / 8 : ℝ) * ((s + t : ℕ) : ℝ))) +
            (6 * ((s + t : ℕ) : ℝ) + (4 / 5 : ℝ) * ((s + t : ℕ) : ℝ)) ≤
            2000 * ((s + t : ℕ) : ℝ) := by linarith
        have h2 : ((81 / 100 : ℝ) + (19 / 100 : ℝ) * (1 / 2 : ℝ)) *
            ((rho ^ fuel') * ((2 : ℝ) ^ (s + t)) * K) ≤
            rho * ((rho ^ fuel') * ((2 : ℝ) ^ (s + t)) * K) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith

private lemma heq_heavy_lemma {n M t : ℕ} (S_cur T_cur : Finset (Fin n))
    (ht : T_cur.card = t) :
    (∑ Z : Fin M → (Fin n → Bool),
      let Z' : ℕ → Fin n → Bool := fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false
      let a := firstSubsetIndex M Z' S_cur
      if a < M ∧ 3 * t < 4 * (T_cur.filter fun y ↦ Z' a y = true).card then (1 : ℝ) else 0) =
    ((Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦
      let Z' : ℕ → Fin n → Bool := fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false
      let a := firstSubsetIndex M Z' S_cur
      a < M ∧ 3 * T_cur.card < 4 * (T_cur.filter fun y ↦ Z' a y = true).card).card : ℝ) := by
  rw [Finset.card_filter, ht, Nat.cast_sum]
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  dsimp only
  split_ifs <;> simp

private lemma avg_round_not_disjoint_core (n k fuel' s t : ℕ)
    (S_cur T_cur : Finset (Fin n)) (hs : S_cur.card = s) (ht : T_cur.card = t)
    (hs1 : 1 ≤ s) (ht1 : 1 ≤ t) (hsk : s ≤ k) (htk : t ≤ k) (_hst : s ≤ t)
    (_hnot_disj : ¬ Disjoint S_cur T_cur) (costFn : LVStepRand n k → ℝ)
    (hcost : ∀ step : LVStepRand n k,
      let M := (s + t + 4) * 2 ^ s
      let hM : M ≤ (2 * k + 4) * 2 ^ k :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hsk)
      let Zs : ℕ → (Fin n → Bool) := fun i ↦
        if hi : i < M then step.1 ⟨i, lt_of_lt_of_le hi hM⟩ else fun _ ↦ false
      let a := firstSubsetIndex M Zs S_cur
      let T' := T_cur.filter fun z ↦ Zs a z = true
      let W := Nat.clog 2 (n + 2) + 1
      let K : ℝ := ((k * W + 1 : ℕ) : ℝ)
      let rho : ℝ := 1 - 1 / (40 * (W : ℝ))
      let stayExp : ℝ := 2000 * ((s + t : ℕ) : ℝ) + 200 * (W : ℝ) +
        (rho ^ fuel') * ((2 : ℝ) ^ (s + t)) * K
      let shrinkExp : ℝ := 2000 * ((7 / 8 : ℝ) * ((s + t : ℕ) : ℝ)) + 200 * (W : ℝ) +
        (rho ^ fuel') * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (s + t))) * K
      costFn step ≤ 6 * ((s + t : ℕ) : ℝ) +
        (if a < M ∧ 3 * t < 4 * T'.card ∧ step.2.1.1 < t then (W : ℝ) else 0) +
        (if a < M ∧ 4 * T'.card ≤ 3 * t then shrinkExp
         else if a < M ∧ 3 * t < 4 * T'.card ∧ step.2.1.1 < t ∧
             ∃ hj : pickFromFinset T_cur step.2.2 < n,
               ⟨pickFromFinset T_cur step.2.2, hj⟩ ∈ S_cur then 0
         else stayExp)) :
    (∑ step : LVStepRand n k, costFn step) / (Fintype.card (LVStepRand n k) : ℝ) ≤
      2000 * ((s + t : ℕ) : ℝ) + 200 * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) +
        ((1 - 1 / (40 * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ))) ^ (fuel' + 1)) *
          ((2 : ℝ) ^ (s + t)) * ((k * (Nat.clog 2 (n + 2) + 1) + 1 : ℕ) : ℝ) := by
  let M := (s + t + 4) * 2 ^ s
  have hM : M ≤ (2 * k + 4) * 2 ^ k :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hsk)
  let W := Nat.clog 2 (n + 2) + 1
  let K : ℝ := ((k * W + 1 : ℕ) : ℝ)
  have hW_pos : 1 ≤ W := Nat.succ_le_succ (Nat.zero_le _)
  have hW_real : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW_pos
  let rho : ℝ := 1 - 1 / (40 * (W : ℝ))
  have hrho_nn : 0 ≤ rho := by
    dsimp [rho]
    have h40 : (1 : ℝ) / (40 * (W : ℝ)) ≤ 1 / 40 := by
      gcongr; nlinarith
    linarith
  have hrho_pow_nn : 0 ≤ rho ^ fuel' := pow_nonneg hrho_nn _
  let stayExp : ℝ := 2000 * ((s + t : ℕ) : ℝ) + 200 * (W : ℝ) +
    (rho ^ fuel') * ((2 : ℝ) ^ (s + t)) * K
  let shrinkExp : ℝ := 2000 * ((7 / 8 : ℝ) * ((s + t : ℕ) : ℝ)) + 200 * (W : ℝ) +
    (rho ^ fuel') * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (s + t))) * K
  have hstay_nn : 0 ≤ stayExp := by positivity
  have hshrink_le_stay : shrinkExp ≤ stayExp := by
    dsimp [shrinkExp, stayExp]
    have h1 : (7 / 8 : ℝ) * ((s + t : ℕ) : ℝ) ≤ ((s + t : ℕ) : ℝ) := by
      linarith [show (0 : ℝ) ≤ ((s + t : ℕ) : ℝ) from Nat.cast_nonneg _]
    have h2 : (1 / 2 : ℝ) * ((2 : ℝ) ^ (s + t)) ≤ (2 : ℝ) ^ (s + t) := by
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (s + t) from by positivity]
    nlinarith [show (0 : ℝ) ≤ (rho ^ fuel') * K from by positivity]
  let q_hit : ℝ :=
    ((Finset.univ.filter fun jIdx : Fin (k + 1) ↦
      ∃ hj : pickFromFinset T_cur jIdx < n,
        ⟨pickFromFinset T_cur jIdx, hj⟩ ∈ S_cur).card : ℝ) / ((k + 1 : ℕ) : ℝ)
  have hq_hit_nn : 0 ≤ q_hit := by positivity
  have hq_hit_le1 : q_hit ≤ 1 := by
    dsimp [q_hit]
    rw [div_le_one (by positivity)]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hq_hit_lb : ((S_cur ∩ T_cur).card : ℝ) / (2 * (t : ℝ)) ≤ q_hit := by
    have hcnt := count_pickFromFinset_mem S_cur T_cur (k := k) (by omega) (by omega)
    rw [ht] at hcnt
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [Nat.cast_add, Nat.cast_one]
    rw [mul_comm (2 * (t : ℝ))] at hcnt
    exact hcnt
  let p_c : ℝ := ((min t W : ℕ) : ℝ) / (W : ℝ)
  have hp_c_nn : 0 ≤ p_c := by positivity
  have hp_c_le1 : p_c ≤ 1 := by
    dsimp [p_c]; rw [div_le_one (by positivity)]
    exact_mod_cast min_le_right t W
  have hp_c_W : p_c * (W : ℝ) = ((min t W : ℕ) : ℝ) :=
    div_mul_cancel₀ _ (by positivity)
  rw [avg_lvStepRand]
  have hZ_step : ∀ Z : Fin ((2 * k + 4) * 2 ^ k) → (Fin n → Bool),
      let Zs : ℕ → (Fin n → Bool) := fun i ↦
        if hi : i < M then Z ⟨i, lt_of_lt_of_le hi hM⟩ else fun _ ↦ false
      let a := firstSubsetIndex M Zs S_cur
      let T' := T_cur.filter fun z ↦ Zs a z = true
      (∑ c : Fin W, (∑ jIdx : Fin (k + 1), costFn (Z, c, jIdx)) / ((k + 1 : ℕ) : ℝ)) /
          (W : ℝ) ≤
        6 * ((s + t : ℕ) : ℝ) +
        (if a < M ∧ 3 * t < 4 * T'.card then ((min t W : ℕ) : ℝ) else 0) +
        (if a < M ∧ 4 * T'.card ≤ 3 * t then shrinkExp
         else if a < M ∧ 3 * t < 4 * T'.card then (1 - p_c * q_hit) * stayExp
         else stayExp) := by
    intro Z Zs a T'
    have hcost' : ∀ c : Fin W, ∀ jIdx : Fin (k + 1),
        costFn (Z, c, jIdx) ≤ 6 * ((s + t : ℕ) : ℝ) +
          (if a < M ∧ 3 * t < 4 * T'.card ∧ c.1 < t then (W : ℝ) else 0) +
          (if a < M ∧ 4 * T'.card ≤ 3 * t then shrinkExp
           else if a < M ∧ 3 * t < 4 * T'.card ∧ c.1 < t ∧
               ∃ hj : pickFromFinset T_cur jIdx < n,
                 ⟨pickFromFinset T_cur jIdx, hj⟩ ∈ S_cur then 0
           else stayExp) := fun c jIdx ↦ hcost (Z, c, jIdx)
    have hj_avg : ∀ c : Fin W,
        (∑ jIdx : Fin (k + 1), costFn (Z, c, jIdx)) / ((k + 1 : ℕ) : ℝ) ≤
          6 * ((s + t : ℕ) : ℝ) +
          (if a < M ∧ 3 * t < 4 * T'.card ∧ c.1 < t then (W : ℝ) else 0) +
          (if a < M ∧ 4 * T'.card ≤ 3 * t then shrinkExp
           else if a < M ∧ 3 * t < 4 * T'.card ∧ c.1 < t then (1 - q_hit) * stayExp
           else stayExp) := by
      intro c
      by_cases hsh : a < M ∧ 4 * T'.card ≤ 3 * t
      · calc _ ≤ (∑ _jIdx : Fin (k + 1), (6 * ((s + t : ℕ) : ℝ) + shrinkExp)) /
                ((k + 1 : ℕ) : ℝ) := by
              refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun jIdx _ ↦ ?_) (by positivity)
              have hc := hcost' c jIdx
              split_ifs at hc <;> first | omega | linarith [hc]
          _ = 6 * ((s + t : ℕ) : ℝ) + shrinkExp := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                mul_div_cancel_left₀ _ (by positivity)]
          _ = _ := by
              split_ifs <;> first | omega | ring
      · by_cases hhc : a < M ∧ 3 * t < 4 * T'.card ∧ c.1 < t
        · calc _ ≤ (∑ jIdx : Fin (k + 1), (6 * ((s + t : ℕ) : ℝ) + (W : ℝ) +
                  (if ∃ hj : pickFromFinset T_cur jIdx < n,
                      ⟨pickFromFinset T_cur jIdx, hj⟩ ∈ S_cur then 0 else stayExp))) /
                  ((k + 1 : ℕ) : ℝ) := by
                refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun jIdx _ ↦ ?_)
                  (by positivity)
                have hc := hcost' c jIdx
                have hsh' : ¬ (4 * T'.card ≤ 3 * t) := fun h ↦ hsh ⟨hhc.1, h⟩
                by_cases hj : ∃ hj : pickFromFinset T_cur jIdx < n,
                    ⟨pickFromFinset T_cur jIdx, hj⟩ ∈ S_cur
                · simp only [hj, ↓reduceIte]
                  simp only [hhc.1, hhc.2.1, hhc.2.2, hsh', hj, and_self, ↓reduceIte] at hc
                  exact hc
                · simp only [hj, ↓reduceIte]
                  simp only [hhc.1, hhc.2.1, hhc.2.2, hsh', hj, and_false, ↓reduceIte] at hc
                  exact hc
            _ = 6 * ((s + t : ℕ) : ℝ) + (W : ℝ) + (1 - q_hit) * stayExp := by
                have hsum_j :
                    (∑ jIdx : Fin (k + 1),
                      (if ∃ hj : pickFromFinset T_cur jIdx < n,
                          ⟨pickFromFinset T_cur jIdx, hj⟩ ∈ S_cur then (0 : ℝ) else stayExp)) =
                      (((k + 1 : ℕ) : ℝ) -
                        ((Finset.univ.filter fun jIdx : Fin (k + 1) ↦
                          ∃ hj : pickFromFinset T_cur jIdx < n,
                            ⟨pickFromFinset T_cur jIdx, hj⟩ ∈ S_cur).card : ℝ)) * stayExp := by
                  have hpt : ∀ jIdx : Fin (k + 1),
                      (if ∃ hj : pickFromFinset T_cur jIdx < n,
                          ⟨pickFromFinset T_cur jIdx, hj⟩ ∈ S_cur then (0 : ℝ) else stayExp) =
                        (1 - if ∃ hj : pickFromFinset T_cur jIdx < n,
                            ⟨pickFromFinset T_cur jIdx, hj⟩ ∈ S_cur then (1 : ℝ) else 0) *
                          stayExp := by
                    intro jIdx; split_ifs <;> ring
                  simp only [hpt, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
                    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
                    Finset.card_filter, Nat.cast_add, Nat.cast_one]
                  push_cast
                  rfl
                simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _
                  (show ((k + 1 : ℕ) : ℝ) ≠ 0 from by positivity), hsum_j]
                dsimp [q_hit]
                field_simp
            _ = _ := by
                (split_ifs; first | omega | ring)
        · calc _ ≤ (∑ _jIdx : Fin (k + 1), (6 * ((s + t : ℕ) : ℝ) + stayExp)) /
                  ((k + 1 : ℕ) : ℝ) := by
                refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun jIdx _ ↦ ?_)
                  (by positivity)
                have hc := hcost' c jIdx
                split_ifs at hc ⊢ <;> first | omega | linarith [hc]
            _ = 6 * ((s + t : ℕ) : ℝ) + stayExp := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  mul_div_cancel_left₀ _ (by positivity)]
            _ = _ := by
                (split_ifs; first | omega | ring)
    calc _ ≤ (∑ c : Fin W, (6 * ((s + t : ℕ) : ℝ) +
            (if a < M ∧ 3 * t < 4 * T'.card ∧ c.1 < t then (W : ℝ) else 0) +
            (if a < M ∧ 4 * T'.card ≤ 3 * t then shrinkExp
             else if a < M ∧ 3 * t < 4 * T'.card ∧ c.1 < t then (1 - q_hit) * stayExp
             else stayExp))) / (W : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ ↦ hj_avg c) (by positivity)
      _ = _ := by
          by_cases hsh : a < M ∧ 4 * T'.card ≤ 3 * t
          · have hsum_eq : ∀ c : Fin W,
                6 * ((s + t : ℕ) : ℝ) +
                  (if a < M ∧ 3 * t < 4 * T'.card ∧ c.1 < t then (W : ℝ) else 0) +
                  (if a < M ∧ 4 * T'.card ≤ 3 * t then shrinkExp
                   else if a < M ∧ 3 * t < 4 * T'.card ∧ c.1 < t then (1 - q_hit) * stayExp
                   else stayExp) =
                6 * ((s + t : ℕ) : ℝ) + shrinkExp := by
              intro c; split_ifs <;> first | omega | ring
            simp_rw [hsum_eq]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_div_cancel_left₀ _ (by positivity)]
            split_ifs <;> first | omega | ring
          · by_cases hhv : a < M ∧ 3 * t < 4 * T'.card
            · have hsum_c : ∀ c : Fin W,
                  6 * ((s + t : ℕ) : ℝ) +
                    (if a < M ∧ 3 * t < 4 * T'.card ∧ c.1 < t then (W : ℝ) else 0) +
                    (if a < M ∧ 4 * T'.card ≤ 3 * t then shrinkExp
                     else if a < M ∧ 3 * t < 4 * T'.card ∧ c.1 < t then (1 - q_hit) * stayExp
                     else stayExp) =
                  6 * ((s + t : ℕ) : ℝ) + (if c.1 < t then (W : ℝ) else 0) +
                    (stayExp - (if c.1 < t then q_hit * stayExp else 0)) := by
                intro c; split_ifs <;> first | omega | ring
              simp_rw [hsum_c, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_div, sub_div]
              have h1 : (∑ c : Fin W, if c.1 < t then (W : ℝ) else 0) / (W : ℝ) =
                  ((min t W : ℕ) : ℝ) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
                  mul_div_cancel_right₀ _ (by positivity), fin_pred_avg_eq_min]
                simp only [Nat.cast_min]
              have h2 : (∑ c : Fin W, if c.1 < t then q_hit * stayExp else 0) / (W : ℝ) =
                  p_c * q_hit * stayExp := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, fin_pred_avg_eq_min]
                dsimp only [p_c]
                simp only [Nat.cast_min]
                ring
              rw [h1, h2]
              rw [mul_div_cancel_left₀ _ (show (W : ℝ) ≠ 0 from by positivity),
                mul_div_cancel_left₀ _ (show (W : ℝ) ≠ 0 from by positivity)]
              (split_ifs; first | omega | ring)
            · have hsum_eq : ∀ c : Fin W,
                  6 * ((s + t : ℕ) : ℝ) +
                    (if a < M ∧ 3 * t < 4 * T'.card ∧ c.1 < t then (W : ℝ) else 0) +
                    (if a < M ∧ 4 * T'.card ≤ 3 * t then shrinkExp
                     else if a < M ∧ 3 * t < 4 * T'.card ∧ c.1 < t then (1 - q_hit) * stayExp
                     else stayExp) =
                  6 * ((s + t : ℕ) : ℝ) + stayExp := by
                intro c; split_ifs <;> first | omega | ring
              simp_rw [hsum_eq]
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                mul_div_cancel_left₀ _ (by positivity)]
              (split_ifs; first | omega | ring)
  let fM : (Fin M → (Fin n → Bool)) → ℝ := fun Z ↦
    let Z' : ℕ → Fin n → Bool := fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false
    let a := firstSubsetIndex M Z' S_cur
    let T' := T_cur.filter fun z ↦ Z' a z = true
    6 * ((s + t : ℕ) : ℝ) +
      (if a < M ∧ 3 * t < 4 * T'.card then ((min t W : ℕ) : ℝ) else 0) +
      (if a < M ∧ 4 * T'.card ≤ 3 * t then shrinkExp
       else if a < M ∧ 3 * t < 4 * T'.card then (1 - p_c * q_hit) * stayExp
       else stayExp)
  have hstep1' :
      (∑ Z : Fin ((2 * k + 4) * 2 ^ k) → (Fin n → Bool),
        (∑ c : Fin W, (∑ jIdx : Fin (k + 1), costFn (Z, c, jIdx)) / ((k + 1 : ℕ) : ℝ)) /
          (W : ℝ)) /
        (Fintype.card (Fin ((2 * k + 4) * 2 ^ k) → (Fin n → Bool)) : ℝ) ≤
      (∑ Z : Fin ((2 * k + 4) * 2 ^ k) → (Fin n → Bool),
        fM (fun i ↦ Z ⟨i.1, lt_of_lt_of_le i.2 hM⟩)) /
        (Fintype.card (Fin ((2 * k + 4) * 2 ^ k) → (Fin n → Bool)) : ℝ) := by
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun Z _ ↦ ?_) (by positivity)
    exact hZ_step Z
  dsimp only [W] at hstep1'
  refine hstep1'.trans ((avg_restrict_prefix hM fM).le.trans ?_)
  have hR_pos : (0 : ℝ) < (Fintype.card (Fin M → (Fin n → Bool)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  let p_miss : ℝ := (∑ Z : Fin M → (Fin n → Bool),
    if firstSubsetIndex M (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false) S_cur < M
    then (0 : ℝ) else 1) / (Fintype.card (Fin M → (Fin n → Bool)) : ℝ)
  let p_heavy : ℝ := (∑ Z : Fin M → (Fin n → Bool),
    let Z' : ℕ → Fin n → Bool := fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false
    let a := firstSubsetIndex M Z' S_cur
    if a < M ∧ 3 * t < 4 * (T_cur.filter fun z ↦ Z' a z = true).card then (1 : ℝ) else 0) /
    (Fintype.card (Fin M → (Fin n → Bool)) : ℝ)
  let p_shrink : ℝ := (∑ Z : Fin M → (Fin n → Bool),
    let Z' : ℕ → Fin n → Bool := fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false
    let a := firstSubsetIndex M Z' S_cur
    if a < M ∧ 4 * (T_cur.filter fun z ↦ Z' a z = true).card ≤ 3 * t then (1 : ℝ) else 0) /
    (Fintype.card (Fin M → (Fin n → Bool)) : ℝ)
  have hp_miss_nn : 0 ≤ p_miss := by dsimp [p_miss]; positivity
  have hp_heavy_nn : 0 ≤ p_heavy := by dsimp [p_heavy]; positivity
  have hp_shrink_nn : 0 ≤ p_shrink := by dsimp [p_shrink]; positivity
  have hp_sum1 : p_miss + p_heavy + p_shrink = 1 := by
    dsimp [p_miss, p_heavy, p_shrink]
    rw [← add_div, ← add_div, div_eq_one_iff_eq hR_pos.ne']
    simp only [← Finset.sum_add_distrib]
    have hpt1 : ∀ Z : Fin M → (Fin n → Bool),
        (if firstSubsetIndex M (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
            S_cur < M then (0 : ℝ) else 1) +
        (if firstSubsetIndex M (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
            S_cur < M ∧
          3 * t < 4 * (T_cur.filter fun z ↦
            (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
            (firstSubsetIndex M (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
              S_cur) z = true).card then (1 : ℝ) else 0) +
        (if firstSubsetIndex M (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
            S_cur < M ∧
          4 * (T_cur.filter fun z ↦
            (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
            (firstSubsetIndex M (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
              S_cur) z = true).card ≤ 3 * t then (1 : ℝ) else 0) = 1 := by
      intro Z
      split_ifs <;> first | omega | norm_num
    simp_rw [hpt1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hMiss : p_miss ≤ 1 / 100 := by
    dsimp [p_miss]
    have heq_miss : (∑ Z : Fin M → (Fin n → Bool),
        if firstSubsetIndex M (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
            S_cur < M then (0 : ℝ) else 1) =
        ((Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦
          ¬ (∃ a : Fin M, ∀ x ∈ S_cur, Z a x = true)).card : ℝ) := by
      have hpt : ∀ Z : Fin M → (Fin n → Bool),
          (if firstSubsetIndex M (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
              S_cur < M then (0 : ℝ) else (1 : ℝ)) =
            if ¬ (∃ a : Fin M, ∀ x ∈ S_cur, Z a x = true) then (1 : ℝ) else 0 := by
        intro Z
        have hiff : firstSubsetIndex M
            (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false) S_cur < M ↔
            ∃ a : Fin M, ∀ x ∈ S_cur, Z a x = true := by
          rw [firstSubsetIndex_lt_iff]
          constructor
          · rintro ⟨a, haM, hS⟩
            exact ⟨⟨a, haM⟩, fun x hx ↦ by simpa [haM] using hS x hx⟩
          · rintro ⟨a, hS⟩
            exact ⟨a.1, a.2, fun x hx ↦ by simpa [a.2] using hS x hx⟩
        by_cases h : firstSubsetIndex M
            (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false) S_cur < M
        · simp [h, hiff.mp h]
        · simp [h, hiff.not.mp h]
      simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcardM : (Fintype.card (Fin M → (Fin n → Bool)) : ℝ) = ((2 : ℝ) ^ n) ^ M := by
      simp [Fintype.card_bool, Fintype.card_fin]
    rw [heq_miss, hcardM]
    have hM_def : M = (s + t + 4) * 2 ^ s := rfl
    have hM_ge : (s + t + 4) * 2 ^ s ≥ 6 * 2 ^ s := by
      exact Nat.mul_le_mul_right (2 ^ s) (by omega)
    have hmiss := phase_miss_prob_le (M := M) (s := s) S_cur hs.le
    have hexp : Real.exp (-(↑M * (2 : ℝ) ^ (-(s : ℤ)))) ≤ 1 / 100 := by
      have harg : (6 : ℝ) ≤ (↑M : ℝ) * (2 : ℝ) ^ (-(s : ℤ)) := by
        have hM_real : (6 : ℝ) * (2 : ℝ) ^ (s : ℤ) ≤ (M : ℝ) := by
          simpa [zpow_natCast] using
            (show (6 : ℝ) * (2 : ℝ) ^ s ≤ (M : ℝ) from by exact_mod_cast hM_ge)
        have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ (s : ℤ) := by positivity
        rw [zpow_neg, ← div_eq_mul_inv, le_div_iff₀ h2s_pos]
        exact hM_real
      exact (Real.exp_le_exp.mpr
        (show -(↑M * (2 : ℝ) ^ (-(s : ℤ))) ≤ -6 by linarith only [harg])).trans exp_neg_six_le
    exact hmiss.trans (by simpa using hexp)
  have hfM_avg :
      (∑ Z : Fin M → (Fin n → Bool), fM Z) / (Fintype.card (Fin M → (Fin n → Bool)) : ℝ) =
        6 * ((s + t : ℕ) : ℝ) + p_heavy * ((min t W : ℕ) : ℝ) + p_shrink * shrinkExp +
          p_miss * stayExp + p_heavy * ((1 - p_c * q_hit) * stayExp) := by
    have hpt : ∀ Z : Fin M → (Fin n → Bool),
        fM Z = 6 * ((s + t : ℕ) : ℝ) +
          ((min t W : ℕ) : ℝ) * (if firstSubsetIndex M
              (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false) S_cur < M ∧
            3 * t < 4 * (T_cur.filter fun z ↦
              (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
              (firstSubsetIndex M (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
                S_cur) z = true).card then (1 : ℝ) else 0) +
          shrinkExp * (if firstSubsetIndex M
              (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false) S_cur < M ∧
            4 * (T_cur.filter fun z ↦
              (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
              (firstSubsetIndex M (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
                S_cur) z = true).card ≤ 3 * t then (1 : ℝ) else 0) +
          stayExp * (if firstSubsetIndex M
              (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false) S_cur < M then (0 : ℝ)
            else 1) +
          ((1 - p_c * q_hit) * stayExp) * (if firstSubsetIndex M
              (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false) S_cur < M ∧
            3 * t < 4 * (T_cur.filter fun z ↦
              (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
              (firstSubsetIndex M (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
                S_cur) z = true).card then (1 : ℝ) else 0) := by
      intro Z
      dsimp only [fM]
      split_ifs <;> first | omega | ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, add_div, mul_div_assoc, mul_div_cancel_left₀ _ hR_pos.ne']
    dsimp only [p_heavy, p_shrink, p_miss]
    ring
  rw [hfM_avg]
  by_cases hp_hv : p_heavy < 4 / 5
  · exact @avg_round_not_disjoint_light p_miss p_heavy p_shrink p_c q_hit stayExp shrinkExp
      rho K s t W fuel' (by omega) hW_pos hMiss hp_hv hp_heavy_nn hp_sum1 hp_c_nn hq_hit_nn
      hstay_nn hshrink_le_stay hrho_pow_nn (Nat.cast_nonneg _) rfl rfl rfl
  · have hp_hv_ge : 4 / 5 ≤ p_heavy := not_lt.mp hp_hv
    have hheavy_le_bad : p_heavy ≤
        ((Finset.univ.filter fun z : { y : Fin n // y ∈ T_cur \ S_cur } → Bool ↦
          3 * T_cur.card < 4 * ((S_cur ∩ T_cur).card +
            (Finset.univ.filter fun y ↦ z y = true).card)).card : ℝ) /
          (2 : ℝ) ^ (T_cur \ S_cur).card := by
      have heq_heavy : (∑ Z : Fin M → (Fin n → Bool),
          let Z' : ℕ → Fin n → Bool := fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false
          let a := firstSubsetIndex M Z' S_cur
          if a < M ∧ 3 * t < 4 * (T_cur.filter fun y ↦ Z' a y = true).card then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦
            let Z' : ℕ → Fin n → Bool := fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false
            let a := firstSubsetIndex M Z' S_cur
            a < M ∧ 3 * T_cur.card < 4 * (T_cur.filter fun y ↦ Z' a y = true).card).card :
              ℝ) := heq_heavy_lemma S_cur T_cur ht
      have hcardM : (Fintype.card (Fin M → (Fin n → Bool)) : ℝ) = ((2 : ℝ) ^ n) ^ M := by
        simp [Fintype.card_bool, Fintype.card_fin]
      dsimp [p_heavy]
      rw [heq_heavy, hcardM]
      exact firstSubsetIndex_heavy_prob_le S_cur T_cur
    have hbad_ge : 4 * (2 ^ (T_cur \ S_cur).card : ℝ) / 5 ≤
        ((Finset.univ.filter fun z : { y : Fin n // y ∈ T_cur \ S_cur } → Bool ↦
          3 * T_cur.card < 4 * ((S_cur ∩ T_cur).card +
            (Finset.univ.filter fun y ↦ z y = true).card)).card : ℝ) := by
      have h1 := hp_hv_ge.trans hheavy_le_bad
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (T_cur \ S_cur).card := pow_pos zero_lt_two _
      rw [le_div_iff₀ hpow_pos] at h1
      linarith only [h1]
    have hI_le : t ≤ 5 * (S_cur ∩ T_cur).card := by
      have hm := markov_intersect_size S_cur T_cur hbad_ge
      rwa [ht] at hm
    have hq_ge : (1 / 10 : ℝ) ≤ q_hit := by
      have hI_real : (t : ℝ) ≤ 5 * ((S_cur ∩ T_cur).card : ℝ) := by exact_mod_cast hI_le
      have h1 : (1 / 10 : ℝ) ≤ ((S_cur ∩ T_cur).card : ℝ) / (2 * (t : ℝ)) := by
        have ht2_pos : (0 : ℝ) < 2 * (t : ℝ) := mul_pos zero_lt_two (Nat.cast_pos.mpr ht1)
        rw [le_div_iff₀ ht2_pos, show (1 / 10 : ℝ) * (2 * (t : ℝ)) = (t : ℝ) / 5 by ring,
          div_le_iff₀ (by norm_num : (0 : ℝ) < 5)]
        exact hI_real.trans_eq (mul_comm 5 _)
      exact h1.trans hq_hit_lb
    have hp_c_lb : 1 / (W : ℝ) ≤ p_c := by
      dsimp only [p_c]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg W)
      exact_mod_cast (le_min ht1 hW_pos)
    exact @avg_round_not_disjoint_heavy p_miss p_heavy p_shrink p_c q_hit stayExp shrinkExp
      rho K s t W fuel' ht1 _hst hW_pos hp_miss_nn hp_heavy_nn hp_shrink_nn
      hp_sum1 hp_hv_ge hp_c_nn hp_c_W hp_c_lb hq_ge hstay_nn hrho_pow_nn (Nat.cast_nonneg _)
      rfl rfl rfl

private lemma lvTree_expectedCost_not_disjoint (n k fuel : ℕ) :
    ∀ (mask : Fin n → Bool) (s t : ℕ) (x y : KSubset n k),
      (x.1.filter fun z ↦ mask z = true).card = s →
      (y.1.filter fun z ↦ mask z = true).card = t →
      s ≤ k → t ≤ k → ¬ Disjoint (x.1.filter fun z ↦ mask z = true)
        (y.1.filter fun z ↦ mask z = true) →
      (∑ r : Fin fuel → LVStepRand n k,
        ((lvTree n k fuel r mask s t).cost x y : ℝ)) /
          (Fintype.card (Fin fuel → LVStepRand n k) : ℝ) ≤
        2000 * ((s + t : ℕ) : ℝ) + 200 * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) +
          ((1 - 1 / (40 * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ))) ^ fuel) *
            ((2 : ℝ) ^ (s + t)) * ((k * (Nat.clog 2 (n + 2) + 1) + 1 : ℕ) : ℝ) := by
  induction fuel with
  | zero =>
    intro mask s t x y _hs _ht hsk htk _hnd
    have hcard : Fintype.card (Fin 0 → LVStepRand n k) = 1 := by simp
    have hdet : ∀ r : Fin 0 → LVStepRand n k,
        ((lvTree n k 0 r mask s t).cost x y : ℝ) ≤
          ((k * (Nat.clog 2 (n + 2) + 1) + 1 : ℕ) : ℝ) := by
      intro r
      unfold lvTree
      split_ifs <;>
        first
        | (simp only [CommTree.cost_leaf, CharP.cast_eq_zero]; positivity)
        | exact Nat.cast_le.mpr
            ((CommTree.cost_le_depth (detDisjTree n k) x y).trans (detDisjTree_depth_le n k))
    calc (∑ r : Fin 0 → LVStepRand n k, ((lvTree n k 0 r mask s t).cost x y : ℝ)) /
            (Fintype.card (Fin 0 → LVStepRand n k) : ℝ)
      _ ≤ (∑ _r : Fin 0 → LVStepRand n k,
            ((k * (Nat.clog 2 (n + 2) + 1) + 1 : ℕ) : ℝ)) /
            (Fintype.card (Fin 0 → LVStepRand n k) : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ ↦ hdet r) (by positivity)
      _ = ((k * (Nat.clog 2 (n + 2) + 1) + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, hcard, one_smul, Nat.cast_one, div_one]
      _ ≤ _ := by
          have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (s + t) :=
            one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          have hlin : (0 : ℝ) ≤ 2000 * ((s + t : ℕ) : ℝ) +
              200 * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by positivity
          have hK : (0 : ℝ) ≤ ((k * (Nat.clog 2 (n + 2) + 1) + 1 : ℕ) : ℝ) := by positivity
          nlinarith [show (1 - 1 / (40 * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ))) ^ 0 = 1 from
            pow_zero _]
  | succ fuel' ih =>
    intro mask s t x y hs ht hsk htk hnd
    have hs1 : 1 ≤ s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      rw [hs0, Finset.card_eq_zero] at hs
      apply hnd; rw [hs]; exact Finset.disjoint_empty_left _
    have ht1 : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      rw [ht0, Finset.card_eq_zero] at ht
      apply hnd; rw [ht]; exact Finset.disjoint_empty_right _
    let S_cur := x.1.filter fun z ↦ mask z = true
    let T_cur := y.1.filter fun z ↦ mask z = true
    let W := Nat.clog 2 (n + 2) + 1
    let K : ℝ := ((k * W + 1 : ℕ) : ℝ)
    let rho : ℝ := 1 - 1 / (40 * (W : ℝ))
    have hW_pos : 1 ≤ W := Nat.succ_le_succ (Nat.zero_le _)
    have hW_real : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW_pos
    have hrho_nn : 0 ≤ rho := by
      dsimp [rho]; have : (1 : ℝ) / (40 * (W : ℝ)) ≤ 1 / 40 := by gcongr; nlinarith
      linarith
    let g : (Fin (fuel' + 1) → LVStepRand n k) → ℝ := fun r ↦
      ((lvTree n k (fuel' + 1) r mask s t).cost x y : ℝ)
    let f : LVStepRand n k → (Fin fuel' → LVStepRand n k) → ℝ := fun step r' ↦
      g (Fin.cons step r')
    change (∑ r : Fin (fuel' + 1) → LVStepRand n k, g r) /
        (Fintype.card (Fin (fuel' + 1) → LVStepRand n k) : ℝ) ≤ _
    rw [avg_fin_cons (g := g)]
    by_cases hst : s ≤ t
    · refine avg_round_not_disjoint_core n k fuel' s t S_cur T_cur hs ht hs1 ht1 hsk htk hst hnd
        (fun step ↦ (∑ r' : Fin fuel' → LVStepRand n k, f step r') /
          (Fintype.card (Fin fuel' → LVStepRand n k) : ℝ)) fun step ↦ ?_
      let M := (s + t + 4) * 2 ^ s
      have hM : M ≤ (2 * k + 4) * 2 ^ k :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hsk)
      let Zs : ℕ → (Fin n → Bool) := fun i ↦
        if hi : i < M then step.1 ⟨i, lt_of_lt_of_le hi hM⟩ else fun _ ↦ false
      let a := firstSubsetIndex M Zs S_cur
      let T' := T_cur.filter fun z ↦ Zs a z = true
      let stayExp : ℝ := 2000 * ((s + t : ℕ) : ℝ) + 200 * (W : ℝ) +
        (rho ^ fuel') * ((2 : ℝ) ^ (s + t)) * K
      let shrinkExp : ℝ := 2000 * ((7 / 8 : ℝ) * ((s + t : ℕ) : ℝ)) + 200 * (W : ℝ) +
        (rho ^ fuel') * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (s + t))) * K
      have hstay_nn : 0 ≤ stayExp := by positivity
      have hshrink_nn : 0 ≤ shrinkExp := by positivity
      change (∑ r' : Fin fuel' → LVStepRand n k, f step r') /
          (Fintype.card (Fin fuel' → LVStepRand n k) : ℝ) ≤
        6 * ((s + t : ℕ) : ℝ) +
          (if a < M ∧ 3 * t < 4 * T'.card ∧ step.2.1.1 < t then (W : ℝ) else 0) +
          (if a < M ∧ 4 * T'.card ≤ 3 * t then shrinkExp
           else if a < M ∧ 3 * t < 4 * T'.card ∧ step.2.1.1 < t ∧
               ∃ hj : pickFromFinset T_cur step.2.2 < n,
                 ⟨pickFromFinset T_cur step.2.2, hj⟩ ∈ S_cur then 0
           else stayExp)
      have hsum_step : (∑ r' : Fin fuel' → LVStepRand n k, f step r') /
          (Fintype.card (Fin fuel' → LVStepRand n k) : ℝ) ≤
          (∑ r' : Fin fuel' → LVStepRand n k,
            (6 * ((s + t : ℕ) : ℝ) +
              if ha : a < M then
                if T'.card = 0 then 0
                else if 4 * T'.card ≤ 3 * t then
                  ((lvTree n k fuel' r' (fun z ↦ mask z && Zs a z) s T'.card).cost x y : ℝ)
                else
                  (if step.2.1.1 < t then (W : ℝ) else 0) +
                  (if step.2.1.1 < t ∧ ∃ hj : pickFromFinset T_cur step.2.2 < n,
                      ⟨pickFromFinset T_cur step.2.2, hj⟩ ∈ S_cur then 0
                   else ((lvTree n k fuel' r' mask s t).cost x y : ℝ))
              else ((lvTree n k fuel' r' mask s t).cost x y : ℝ))) /
            (Fintype.card (Fin fuel' → LVStepRand n k) : ℝ) :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun r' _ ↦
            cost_one_round_le step r' mask s t x y hs ht hs1 ht1 hsk htk hst)
          (by positivity)
      refine hsum_step.trans ?_
      have hR'_pos : (0 : ℝ) < (Fintype.card (Fin fuel' → LVStepRand n k) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      by_cases ha : a < M
      · simp only [ha, ↓reduceDIte, true_and]
        have hS_sub : ∀ z ∈ S_cur, Zs a z = true := firstSubsetIndex_spec ha
        have hT'_ne : T'.card ≠ 0 := by
          intro hT'0
          rw [Finset.card_eq_zero] at hT'0
          apply hnd
          rw [Finset.disjoint_left]
          intro z hzS hzT
          have hzT' : z ∈ T' := Finset.mem_filter.mpr ⟨hzT, hS_sub z hzS⟩
          rw [hT'0] at hzT'; exact Finset.notMem_empty z hzT'
        simp only [hT'_ne, ↓reduceIte]
        by_cases hshrink : 4 * T'.card ≤ 3 * t
        · simp only [hshrink, ↓reduceIte,
            show ¬ (3 * t < 4 * T'.card) from by omega, false_and, add_zero]
          have hS_next : (x.1.filter fun z ↦ (mask z && Zs a z) = true).card = s := by
            rw [← hs]; congr 1; ext z
            simp only [Finset.mem_filter, Bool.and_eq_true]
            exact ⟨fun ⟨hx, hm, _⟩ ↦ ⟨hx, hm⟩, fun ⟨hx, hm⟩ ↦
              ⟨hx, hm, hS_sub z (Finset.mem_filter.mpr ⟨hx, hm⟩)⟩⟩
          have hT_next : (y.1.filter fun z ↦ (mask z && Zs a z) = true).card = T'.card := by
            congr 1; ext z
            simp only [T', T_cur, Finset.mem_filter, Bool.and_eq_true, and_assoc]
          have hnd_next : ¬ Disjoint (x.1.filter fun z ↦ (mask z && Zs a z) = true)
              (y.1.filter fun z ↦ (mask z && Zs a z) = true) := by
            rw [Finset.disjoint_left]
            intro hD; apply hnd; rw [Finset.disjoint_left]; intro z hzS hzT
            exact hD (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzS).1, by
              simp [(Finset.mem_filter.mp hzS).2, hS_sub z hzS]⟩)
              (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzT).1, by
              simp [(Finset.mem_filter.mp hzT).2, hS_sub z hzS]⟩)
          have ht'_le : T'.card ≤ t := by
            rw [← ht]; exact Finset.card_filter_le _ _
          have hih := ih (fun z ↦ mask z && Zs a z) s T'.card x y hS_next hT_next
            hsk (ht'_le.trans htk) hnd_next
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            add_div, mul_div_cancel_left₀ _ hR'_pos.ne']
          have hlin_le : ((s + T'.card : ℕ) : ℝ) ≤ (7 / 8 : ℝ) * ((s + t : ℕ) : ℝ) := by
            have h8 : 8 * (s + T'.card) ≤ 7 * (s + t) := by omega
            have h8r : (8 : ℝ) * ((s + T'.card : ℕ) : ℝ) ≤ 7 * ((s + t : ℕ) : ℝ) := by
              exact_mod_cast h8
            linarith
          have hexp_le : (2 : ℝ) ^ (s + T'.card) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (s + t) := by
            have ht'_succ : s + T'.card + 1 ≤ s + t := by omega
            have hpow : (2 : ℝ) ^ (s + T'.card + 1) ≤ (2 : ℝ) ^ (s + t) :=
              pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ht'_succ
            rw [pow_succ] at hpow
            linarith
          have hK_nn : 0 ≤ (rho ^ fuel') * K := by positivity
          calc 6 * ((s + t : ℕ) : ℝ) +
                (∑ r' : Fin fuel' → LVStepRand n k,
                  ((lvTree n k fuel' r' (fun z ↦ mask z && Zs a z) s T'.card).cost x y : ℝ)) /
                  (Fintype.card (Fin fuel' → LVStepRand n k) : ℝ)
            _ ≤ 6 * ((s + t : ℕ) : ℝ) +
                  (2000 * ((s + T'.card : ℕ) : ℝ) + 200 * (W : ℝ) +
                    (rho ^ fuel') * ((2 : ℝ) ^ (s + T'.card)) * K) := by
                gcongr
            _ ≤ 6 * ((s + t : ℕ) : ℝ) + shrinkExp := by
                dsimp only [shrinkExp, K, W, rho]
                nlinarith
        · simp only [hshrink, ↓reduceIte,
            show 3 * t < 4 * T'.card from by omega, true_and]
          by_cases hhit : step.2.1.1 < t ∧ ∃ hj : pickFromFinset T_cur step.2.2 < n,
              ⟨pickFromFinset T_cur step.2.2, hj⟩ ∈ S_cur
          · simp only [hhit, true_and, ↓reduceIte]
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              mul_div_cancel_left₀ _ hR'_pos.ne']
            linarith
          · simp only [hhit, ↓reduceIte]
            have hih := ih mask s t x y hs ht hsk htk hnd
            dsimp only [stayExp, K, W, rho] at *
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              add_div, mul_div_cancel_left₀ _ hR'_pos.ne']
            linarith [hih]
      · simp only [ha, ↓reduceDIte, false_and, ↓reduceIte, add_zero]
        have hih := ih mask s t x y hs ht hsk htk hnd
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          add_div, mul_div_cancel_left₀ _ hR'_pos.ne']
        exact add_le_add le_rfl hih
    · have hts : t ≤ s := by omega
      rw [show s + t = t + s from add_comm s t]
      refine avg_round_not_disjoint_core n k fuel' t s T_cur S_cur ht hs ht1 hs1 htk hsk hts
        (fun hD ↦ hnd hD.symm)
        (fun step ↦ (∑ r' : Fin fuel' → LVStepRand n k, f step r') /
          (Fintype.card (Fin fuel' → LVStepRand n k) : ℝ)) fun step ↦ ?_
      let M := (t + s + 4) * 2 ^ t
      have hM : M ≤ (2 * k + 4) * 2 ^ k :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) htk)
      let Zt : ℕ → (Fin n → Bool) := fun i ↦
        if hi : i < M then step.1 ⟨i, lt_of_lt_of_le hi hM⟩ else fun _ ↦ false
      let a := firstSubsetIndex M Zt T_cur
      let S' := S_cur.filter fun z ↦ Zt a z = true
      let stayExp : ℝ := 2000 * ((t + s : ℕ) : ℝ) + 200 * (W : ℝ) +
        (rho ^ fuel') * ((2 : ℝ) ^ (t + s)) * K
      let shrinkExp : ℝ := 2000 * ((7 / 8 : ℝ) * ((t + s : ℕ) : ℝ)) + 200 * (W : ℝ) +
        (rho ^ fuel') * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (t + s))) * K
      have hstay_nn : 0 ≤ stayExp := by positivity
      have hshrink_nn : 0 ≤ shrinkExp := by positivity
      change (∑ r' : Fin fuel' → LVStepRand n k, f step r') /
          (Fintype.card (Fin fuel' → LVStepRand n k) : ℝ) ≤
        6 * ((t + s : ℕ) : ℝ) +
          (if a < M ∧ 3 * s < 4 * S'.card ∧ step.2.1.1 < s then (W : ℝ) else 0) +
          (if a < M ∧ 4 * S'.card ≤ 3 * s then shrinkExp
           else if a < M ∧ 3 * s < 4 * S'.card ∧ step.2.1.1 < s ∧
               ∃ hj : pickFromFinset S_cur step.2.2 < n,
                 ⟨pickFromFinset S_cur step.2.2, hj⟩ ∈ T_cur then 0
           else stayExp)
      have hsum_step : (∑ r' : Fin fuel' → LVStepRand n k, f step r') /
          (Fintype.card (Fin fuel' → LVStepRand n k) : ℝ) ≤
          (∑ r' : Fin fuel' → LVStepRand n k,
            (6 * ((t + s : ℕ) : ℝ) +
              if ha : a < M then
                if S'.card = 0 then 0
                else if 4 * S'.card ≤ 3 * s then
                  ((lvTree n k fuel' r' (fun z ↦ mask z && Zt a z) S'.card t).cost x y : ℝ)
                else
                  (if step.2.1.1 < s then (W : ℝ) else 0) +
                  (if step.2.1.1 < s ∧ ∃ hj : pickFromFinset S_cur step.2.2 < n,
                      ⟨pickFromFinset S_cur step.2.2, hj⟩ ∈ T_cur then 0
                   else ((lvTree n k fuel' r' mask s t).cost x y : ℝ))
              else ((lvTree n k fuel' r' mask s t).cost x y : ℝ))) /
            (Fintype.card (Fin fuel' → LVStepRand n k) : ℝ) := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r' _ ↦ ?_) (by positivity)
        have h1 := cost_one_round_le_symm step r' mask s t x y hs ht hs1 ht1 hsk htk hst
        rw [show s + t = t + s from add_comm s t] at h1
        exact h1
      refine hsum_step.trans ?_
      have hR'_pos : (0 : ℝ) < (Fintype.card (Fin fuel' → LVStepRand n k) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      by_cases ha : a < M
      · simp only [ha, ↓reduceDIte, true_and]
        have hT_sub : ∀ z ∈ T_cur, Zt a z = true := firstSubsetIndex_spec ha
        have hS'_ne : S'.card ≠ 0 := by
          intro hS'0
          rw [Finset.card_eq_zero] at hS'0
          apply hnd
          rw [Finset.disjoint_left]
          intro z hzS hzT
          have hzS' : z ∈ S' := Finset.mem_filter.mpr ⟨hzS, hT_sub z hzT⟩
          rw [hS'0] at hzS'; exact Finset.notMem_empty z hzS'
        simp only [hS'_ne, ↓reduceIte]
        by_cases hshrink : 4 * S'.card ≤ 3 * s
        · simp only [hshrink, ↓reduceIte,
            show ¬ (3 * s < 4 * S'.card) from by omega, false_and, add_zero]
          have hT_next : (y.1.filter fun z ↦ (mask z && Zt a z) = true).card = t := by
            rw [← ht]; congr 1; ext z
            simp only [Finset.mem_filter, Bool.and_eq_true]
            exact ⟨fun ⟨hy, hm, _⟩ ↦ ⟨hy, hm⟩, fun ⟨hy, hm⟩ ↦
              ⟨hy, hm, hT_sub z (Finset.mem_filter.mpr ⟨hy, hm⟩)⟩⟩
          have hS_next : (x.1.filter fun z ↦ (mask z && Zt a z) = true).card = S'.card := by
            congr 1; ext z
            simp only [S', S_cur, Finset.mem_filter, Bool.and_eq_true, and_assoc]
          have hnd_next : ¬ Disjoint (x.1.filter fun z ↦ (mask z && Zt a z) = true)
              (y.1.filter fun z ↦ (mask z && Zt a z) = true) := by
            rw [Finset.disjoint_left]
            intro hD; apply hnd; rw [Finset.disjoint_left]; intro z hzS hzT
            exact hD (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzS).1, by
              simp [(Finset.mem_filter.mp hzS).2, hT_sub z hzT]⟩)
              (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzT).1, by
              simp [(Finset.mem_filter.mp hzT).2, hT_sub z hzT]⟩)
          have hs'_le : S'.card ≤ s := by
            rw [← hs]; exact Finset.card_filter_le _ _
          have hih := ih (fun z ↦ mask z && Zt a z) S'.card t x y hS_next hT_next
            (hs'_le.trans hsk) htk hnd_next
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            add_div, mul_div_cancel_left₀ _ hR'_pos.ne']
          have hlin_le : ((S'.card + t : ℕ) : ℝ) ≤ (7 / 8 : ℝ) * ((t + s : ℕ) : ℝ) := by
            have h8 : 8 * (S'.card + t) ≤ 7 * (t + s) := by omega
            have h8r : (8 : ℝ) * ((S'.card + t : ℕ) : ℝ) ≤ 7 * ((t + s : ℕ) : ℝ) := by
              exact_mod_cast h8
            linarith
          have hexp_le : (2 : ℝ) ^ (S'.card + t) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (t + s) := by
            have hs'_succ : S'.card + t + 1 ≤ t + s := by omega
            have hpow : (2 : ℝ) ^ (S'.card + t + 1) ≤ (2 : ℝ) ^ (t + s) :=
              pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hs'_succ
            rw [pow_succ] at hpow
            linarith
          have hK_nn : 0 ≤ (rho ^ fuel') * K := by positivity
          calc 6 * ((t + s : ℕ) : ℝ) +
                (∑ r' : Fin fuel' → LVStepRand n k,
                  ((lvTree n k fuel' r' (fun z ↦ mask z && Zt a z) S'.card t).cost x y : ℝ)) /
                  (Fintype.card (Fin fuel' → LVStepRand n k) : ℝ)
            _ ≤ 6 * ((t + s : ℕ) : ℝ) +
                  (2000 * ((S'.card + t : ℕ) : ℝ) + 200 * (W : ℝ) +
                    (rho ^ fuel') * ((2 : ℝ) ^ (S'.card + t)) * K) := by
                gcongr
            _ ≤ 6 * ((t + s : ℕ) : ℝ) + shrinkExp := by
                dsimp only [shrinkExp, K, W, rho]
                nlinarith
        · simp only [hshrink, ↓reduceIte,
            show 3 * s < 4 * S'.card from by omega, true_and]
          by_cases hhit : step.2.1.1 < s ∧ ∃ hj : pickFromFinset S_cur step.2.2 < n,
              ⟨pickFromFinset S_cur step.2.2, hj⟩ ∈ T_cur
          · simp only [hhit, true_and, ↓reduceIte]
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              mul_div_cancel_left₀ _ hR'_pos.ne']
            linarith
          · simp only [hhit, ↓reduceIte]
            have hih := ih mask s t x y hs ht hsk htk hnd
            rw [show s + t = t + s from add_comm s t] at hih
            dsimp only [stayExp, K, W, rho] at *
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              add_div, mul_div_cancel_left₀ _ hR'_pos.ne']
            linarith [hih]
      · simp only [ha, ↓reduceDIte, false_and, ↓reduceIte, add_zero]
        have hih := ih mask s t x y hs ht hsk htk hnd
        rw [show s + t = t + s from add_comm s t] at hih
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          add_div, mul_div_cancel_left₀ _ hR'_pos.ne']
        exact add_le_add le_rfl hih

private lemma exp24_fuel_le (k W m fuel : ℕ) (hfuel : 25 * m ≤ fuel)
    (hm : 2 * k + Nat.clog 2 (k * W + 2) + 2 ≤ m) :
    (24 / 25 : ℝ) ^ fuel * ((2 : ℝ) ^ (k + k)) * ((k * W + 1 : ℕ) : ℝ) ≤ 1 := by
  have h24 : (24 / 25 : ℝ) ≤ Real.exp (-(1 / 25 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 25 : ℝ))]
  have hpow1 : (24 / 25 : ℝ) ^ fuel ≤ Real.exp (-(fuel : ℝ) / 25) := by
    calc (24 / 25 : ℝ) ^ fuel
        ≤ (Real.exp (-(1 / 25 : ℝ))) ^ fuel := pow_le_pow_left₀ (by norm_num) h24 fuel
      _ = Real.exp (-(fuel : ℝ) / 25) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hK_lt : ((k * W + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (k * W + 2) := by
    exact_mod_cast (Nat.le_succ (k * W + 1)).trans (Nat.le_pow_clog (by norm_num) (k * W + 2))
  have h2k : (2 : ℝ) ^ (k + k) * ((k * W + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
    calc (2 : ℝ) ^ (k + k) * ((k * W + 1 : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ (k + k) * (2 : ℝ) ^ Nat.clog 2 (k * W + 2) := by gcongr
      _ = (2 : ℝ) ^ (k + k + Nat.clog 2 (k * W + 2)) := by rw [← pow_add]
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have h2_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2m_exp : (2 : ℝ) ^ m ≤ Real.exp (m : ℝ) := by
    calc (2 : ℝ) ^ m
        ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) h2_exp m
      _ = Real.exp (m : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have hfuel_ge : (m : ℝ) ≤ (fuel : ℝ) / 25 := by
    have : (25 : ℝ) * (m : ℝ) ≤ (fuel : ℝ) := by exact_mod_cast hfuel
    linarith
  calc (24 / 25 : ℝ) ^ fuel * ((2 : ℝ) ^ (k + k)) * ((k * W + 1 : ℕ) : ℝ)
      = (24 / 25 : ℝ) ^ fuel * ((2 : ℝ) ^ (k + k) * ((k * W + 1 : ℕ) : ℝ)) := by ring
    _ ≤ Real.exp (-(fuel : ℝ) / 25) * Real.exp (m : ℝ) :=
        mul_le_mul hpow1 (h2k.trans h2m_exp) (by positivity) (by positivity)
    _ = Real.exp (-(fuel : ℝ) / 25 + (m : ℝ)) := by rw [← Real.exp_add]
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

private lemma expW_fuel_le (k W m fuel : ℕ) (hW : 1 ≤ W) (hfuel : fuel = 40 * W * m)
    (hm : 2 * k + Nat.clog 2 (k * W + 2) + 2 ≤ m) :
    (1 - 1 / (40 * (W : ℝ))) ^ fuel * ((2 : ℝ) ^ (k + k)) * ((k * W + 1 : ℕ) : ℝ) ≤ 1 := by
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have h1 : (1 - 1 / (40 * (W : ℝ))) ≤ Real.exp (-(1 / (40 * (W : ℝ)))) := by
    linarith [Real.add_one_le_exp (-(1 / (40 * (W : ℝ))))]
  have hrho_nn : 0 ≤ 1 - 1 / (40 * (W : ℝ)) := by
    have h40 : (40 : ℝ) ≤ 40 * (W : ℝ) := by
      have : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
      linarith
    have : (1 : ℝ) / (40 * (W : ℝ)) ≤ 1 / 40 :=
      one_div_le_one_div_of_le (by norm_num) h40
    linarith
  have hpow1 : (1 - 1 / (40 * (W : ℝ))) ^ fuel ≤ Real.exp (-(m : ℝ)) := by
    calc (1 - 1 / (40 * (W : ℝ))) ^ fuel
        ≤ (Real.exp (-(1 / (40 * (W : ℝ))))) ^ fuel := pow_le_pow_left₀ hrho_nn h1 fuel
      _ = Real.exp ((fuel : ℝ) * -(1 / (40 * (W : ℝ)))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-(m : ℝ)) := by
          congr 1; rw [hfuel]; push_cast; field_simp
  have hK_lt : ((k * W + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (k * W + 2) := by
    exact_mod_cast (Nat.le_succ (k * W + 1)).trans (Nat.le_pow_clog (by norm_num) (k * W + 2))
  have h2k : (2 : ℝ) ^ (k + k) * ((k * W + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
    calc (2 : ℝ) ^ (k + k) * ((k * W + 1 : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ (k + k) * (2 : ℝ) ^ Nat.clog 2 (k * W + 2) := by gcongr
      _ = (2 : ℝ) ^ (k + k + Nat.clog 2 (k * W + 2)) := by rw [← pow_add]
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have h2_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2m_exp : (2 : ℝ) ^ m ≤ Real.exp (m : ℝ) := by
    calc (2 : ℝ) ^ m
        ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) h2_exp m
      _ = Real.exp (m : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  calc (1 - 1 / (40 * (W : ℝ))) ^ fuel * ((2 : ℝ) ^ (k + k)) * ((k * W + 1 : ℕ) : ℝ)
      = (1 - 1 / (40 * (W : ℝ))) ^ fuel * ((2 : ℝ) ^ (k + k) * ((k * W + 1 : ℕ) : ℝ)) := by ring
    _ ≤ Real.exp (-(m : ℝ)) * Real.exp (m : ℝ) :=
        mul_le_mul hpow1 (h2k.trans h2m_exp) (by positivity) (by positivity)
    _ = Real.exp (-(m : ℝ) + (m : ℝ)) := by rw [← Real.exp_add]
    _ = Real.exp 0 := by ring_nf
    _ = 1 := Real.exp_zero

/-- **Theorem 1.5 (Håstad–Wigderson 2007).**
In the public-coin model, the Las Vegas communication complexity of `DISJ^n_k` is `O(k)`
for disjoint sets and `O(k + log n)` for non-disjoint sets. -/
public theorem thm_1_5 (n k : ℕ) (_hk : 1 ≤ k) :
    ∃ (P : LasVegasProtocol (KSubset n k) (KSubset n k) Bool (disjK n k)),
      (∀ x y : KSubset n k, Disjoint x.1 y.1 → P.expectedCost x y ≤ 4000 * (k : ℝ) + 1) ∧
      (∀ x y : KSubset n k, ¬ Disjoint x.1 y.1 →
        P.expectedCost x y ≤
          4000 * (k : ℝ) + 200 * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) + 1) := by
  let W := Nat.clog 2 (n + 2) + 1
  let m : ℕ := 2 * k + Nat.clog 2 (k * W + 2) + 2
  let fuel : ℕ := 40 * W * m
  let P : LasVegasProtocol (KSubset n k) (KSubset n k) Bool (disjK n k) :=
    { R := Fin fuel → LVStepRand n k
      tree := fun r ↦ lvTree n k fuel r (fun _ ↦ true) k k
      always_correct := fun x y r ↦ by
        have hx : (x.1.filter fun z ↦ (fun _ : Fin n ↦ true) z = true).card = k := by
          simpa using x.2
        have hy : (y.1.filter fun z ↦ (fun _ : Fin n ↦ true) z = true).card = k := by
          simpa using y.2
        have hdisj : Disjoint (x.1.filter fun z ↦ (fun _ : Fin n ↦ true) z = true)
            (y.1.filter fun z ↦ (fun _ : Fin n ↦ true) z = true) ↔ Disjoint x.1 y.1 := by
          simp
        exact lvTree_reachLabel n k fuel r (fun _ ↦ true) k k x y hx hy hdisj }
  refine ⟨P, ?_, ?_⟩
  · have hW1 : 1 ≤ W := Nat.succ_le_succ (Nat.zero_le _)
    have hrho_le : (24 / 25 : ℝ) ^ fuel * ((2 : ℝ) ^ (k + k)) * ((k * W + 1 : ℕ) : ℝ) ≤ 1 :=
      exp24_fuel_le k W m fuel (by dsimp [fuel]; nlinarith) le_rfl
    intro x y hdisj
    have hx : (x.1.filter fun z ↦ (fun _ : Fin n ↦ true) z = true).card = k := by
      simpa using x.2
    have hy : (y.1.filter fun z ↦ (fun _ : Fin n ↦ true) z = true).card = k := by
      simpa using y.2
    have hbd := lvTree_expectedCost_disjoint n k fuel (fun _ ↦ true) k k x y hx hy le_rfl le_rfl
      hdisj
    have hlin : 2000 * ((k + k : ℕ) : ℝ) = 4000 * (k : ℝ) := by push_cast; ring
    have hbd' : P.expectedCost x y ≤ 4000 * (k : ℝ) +
        (24 / 25 : ℝ) ^ fuel * ((2 : ℝ) ^ (k + k)) * ((k * W + 1 : ℕ) : ℝ) := by
      dsimp only [LasVegasProtocol.expectedCost, P]
      rw [hlin] at hbd
      exact hbd
    exact hbd'.trans (add_le_add le_rfl hrho_le)
  · have hW1 : 1 ≤ W := Nat.succ_le_succ (Nat.zero_le _)
    have hrho_le : (1 - 1 / (40 * (W : ℝ))) ^ fuel * ((2 : ℝ) ^ (k + k)) *
        ((k * W + 1 : ℕ) : ℝ) ≤ 1 :=
      expW_fuel_le k W m fuel hW1 rfl le_rfl
    intro x y hnot_disj
    have hx : (x.1.filter fun z ↦ (fun _ : Fin n ↦ true) z = true).card = k := by
      simpa using x.2
    have hy : (y.1.filter fun z ↦ (fun _ : Fin n ↦ true) z = true).card = k := by
      simpa using y.2
    have hnd : ¬ Disjoint (x.1.filter fun z ↦ (fun _ : Fin n ↦ true) z = true)
        (y.1.filter fun z ↦ (fun _ : Fin n ↦ true) z = true) := by
      simpa using hnot_disj
    have hbd := lvTree_expectedCost_not_disjoint n k fuel (fun _ ↦ true) k k x y hx hy
      le_rfl le_rfl hnd
    have hlin : 2000 * ((k + k : ℕ) : ℝ) = 4000 * (k : ℝ) := by push_cast; ring
    have hbd' : P.expectedCost x y ≤ 4000 * (k : ℝ) + 200 * (W : ℝ) +
        (1 - 1 / (40 * (W : ℝ))) ^ fuel * ((2 : ℝ) ^ (k + k)) * ((k * W + 1 : ℕ) : ℝ) := by
      dsimp only [LasVegasProtocol.expectedCost, P]
      rw [hlin] at hbd
      exact hbd
    exact hbd'.trans (add_le_add le_rfl hrho_le)

end Papers.toc_v003a011
