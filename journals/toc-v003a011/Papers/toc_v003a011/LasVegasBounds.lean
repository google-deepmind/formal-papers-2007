/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source attribution: Johan Håstad and Avi Wigderson, "The Randomized Communication Complexity of
Set Disjointness", Theory of Computing, Vol. 3 (2007), pp. 211-219,
DOI 10.4086/toc.2007.v003a011, licensed under CC-BY-ND-2.0.
-/
module

public import Papers.toc_v003a011.LasVegas

/-!
# Expected Cost Bounds and Theorem 1.5 for the Section 5 Las Vegas Protocol

Completes the proof of **Theorem 1.5** from Håstad and Wigderson (2007), Section 5:
`lvTree` has expected communication `O(k)` on disjoint inputs and `O(k + log n)` on
non-disjoint inputs.
-/

public section

namespace Papers.toc_v003a011

open CommunicationComplexity

lemma fin_pred_avg_le {W : ℕ} (_hW : 1 ≤ W) (t : ℕ) :
    ((Finset.univ.filter fun c : Fin W ↦ c.1 < t).card : ℝ) / (W : ℝ) ≤ (t : ℝ) / (W : ℝ) := by
  have hle : (Finset.univ.filter fun c : Fin W ↦ c.1 < t).card ≤ t := by
    calc (Finset.univ.filter fun c : Fin W ↦ c.1 < t).card
        ≤ (Finset.image (Fin.val) (Finset.univ.filter fun c : Fin W ↦ c.1 < t)).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).ge
      _ ≤ (Finset.range t).card := by
          refine Finset.card_le_card fun m hm ↦ ?_
          rcases Finset.mem_image.mp hm with ⟨c, hc, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hc).2
      _ = t := Finset.card_range t
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)

lemma fin_pred_avg_eq_min {W : ℕ} (t : ℕ) :
    ((Finset.univ.filter fun c : Fin W ↦ c.1 < t).card : ℝ) = (min t W : ℝ) := by
  have hcard : (Finset.univ.filter fun c : Fin W ↦ c.1 < t).card = min t W := by
    let f : Fin (min t W) → Fin W := fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 (min_le_right t W)⟩
    have hf : Function.Injective f := fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin W → ℕ) h)
    have him : Finset.univ.filter (fun c : Fin W ↦ c.1 < t) = Finset.univ.image f := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hct
        exact ⟨⟨c.1, lt_min hct c.2⟩, Fin.ext rfl⟩
      · rintro ⟨i, rfl⟩
        exact lt_of_lt_of_le i.2 (min_le_left t W)
    rw [him, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast hcard

lemma cost_one_round_le {n k fuel' : ℕ} (step : LVStepRand n k)
    (r' : Fin fuel' → LVStepRand n k) (mask : Fin n → Bool) (s t : ℕ)
    (x y : KSubset n k) (_hs : (x.1.filter fun z ↦ mask z = true).card = s)
    (ht : (y.1.filter fun z ↦ mask z = true).card = t)
    (hs1 : 1 ≤ s) (ht1 : 1 ≤ t) (hsk : s ≤ k) (htk : t ≤ k) (hst : s ≤ t) :
    let M := (s + t + 4) * 2 ^ s
    let hM : M ≤ (2 * k + 4) * 2 ^ k :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hsk)
    let Zs : ℕ → (Fin n → Bool) := fun i ↦
      if hi : i < M then step.1 ⟨i, lt_of_lt_of_le hi hM⟩ else fun _ ↦ false
    let S_cur := x.1.filter fun z ↦ mask z = true
    let T_cur := y.1.filter fun z ↦ mask z = true
    let a := firstSubsetIndex M Zs S_cur
    let T' := T_cur.filter fun z ↦ Zs a z = true
    let W := Nat.clog 2 (n + 2) + 1
    ((lvTree n k (fuel' + 1) (Fin.cons step r') mask s t).cost x y : ℝ) ≤
      6 * ((s + t : ℕ) : ℝ) +
      if _ha : a < M then
        if T'.card = 0 then 0
        else if 4 * T'.card ≤ 3 * t then
          ((lvTree n k fuel' r' (fun z ↦ mask z && Zs a z) s T'.card).cost x y : ℝ)
        else
          (if step.2.1.1 < t then (W : ℝ) else 0) +
          (if step.2.1.1 < t ∧ ∃ hj : pickFromFinset T_cur step.2.2 < n,
              ⟨pickFromFinset T_cur step.2.2, hj⟩ ∈ S_cur then 0
           else ((lvTree n k fuel' r' mask s t).cost x y : ℝ))
      else ((lvTree n k fuel' r' mask s t).cost x y : ℝ) := by
  intro M hM Zs S_cur T_cur a T' W
  have hs0 : ¬ (s = 0 ∨ t = 0) := by omega
  have hnk : ¬ (¬ (s ≤ k ∧ t ≤ k)) := not_not.mpr ⟨hsk, htk⟩
  have hclog : Nat.clog 2 ((s + t + 4) * 2 ^ s + 1) + Nat.clog 2 (t + 1) ≤ 6 * (s + t) :=
    clog_step_bound s t hs1 ht1
  suffices hnat :
      (lvTree n k (fuel' + 1) (Fin.cons step r') mask s t).cost x y ≤
        6 * (s + t) +
        if ha : a < M then
          if T'.card = 0 then 0
          else if 4 * T'.card ≤ 3 * t then
            (lvTree n k fuel' r' (fun z ↦ mask z && Zs a z) s T'.card).cost x y
          else
            (if step.2.1.1 < t then W else 0) +
            (if step.2.1.1 < t ∧ ∃ hj : pickFromFinset T_cur step.2.2 < n,
                ⟨pickFromFinset T_cur step.2.2, hj⟩ ∈ S_cur then 0
             else (lvTree n k fuel' r' mask s t).cost x y)
        else (lvTree n k fuel' r' mask s t).cost x y by
    have hreal : ((lvTree n k (fuel' + 1) (Fin.cons step r') mask s t).cost x y : ℝ) ≤
        ((6 * (s + t) +
          if ha : a < M then
            if T'.card = 0 then 0
            else if 4 * T'.card ≤ 3 * t then
              (lvTree n k fuel' r' (fun z ↦ mask z && Zs a z) s T'.card).cost x y
            else
              (if step.2.1.1 < t then W else 0) +
              (if step.2.1.1 < t ∧ ∃ hj : pickFromFinset T_cur step.2.2 < n,
                  ⟨pickFromFinset T_cur step.2.2, hj⟩ ∈ S_cur then 0
               else (lvTree n k fuel' r' mask s t).cost x y)
          else (lvTree n k fuel' r' mask s t).cost x y : ℕ) : ℝ) := by
      exact_mod_cast hnat
    refine hreal.trans_eq ?_
    split_ifs <;> simp
  conv_lhs => unfold lvTree
  simp only [hs0, hnk, hst, ↓reduceDIte]
  rw [cost_ofAliceBits]
  have hcons0 : (Fin.cons step r' : Fin (fuel' + 1) → LVStepRand n k) 0 = step := rfl
  have hcons_tail :
      (fun i : Fin fuel' ↦ (Fin.cons step r' : Fin (fuel' + 1) → LVStepRand n k) i.succ) = r' := by
    funext i; exact Fin.cons_succ _ _ _
  simp only [hcons0, hcons_tail]
  have ha_le : a ≤ M := firstSubsetIndex_le Zs S_cur
  have ha_lt : a < 2 ^ Nat.clog 2 (M + 1) :=
    lt_of_le_of_lt ha_le
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self M) (Nat.le_pow_clog (by norm_num) (M + 1)))
  have hbitsA : bitsToNat (natToBits (Nat.clog 2 (M + 1)) a) = a := bitsToNat_natToBits ha_lt
  by_cases ha : a < M
  · rw [dite_eq_left_of_eq_true (eq_true (by rwa [hbitsA]))]
    rw [cost_ofBobBits]
    have hT'_eq : (T_cur.filter fun z ↦
        (if h : bitsToNat (natToBits (Nat.clog 2 (M + 1)) a) < M then
          step.1 ⟨bitsToNat (natToBits (Nat.clog 2 (M + 1)) a), lt_of_lt_of_le h hM⟩
        else fun _ ↦ false) z = true) = T' := by
      ext z; simp [T', Zs, ha, hbitsA]
    have ht'_le : T'.card ≤ t := by rw [← ht]; exact Finset.card_filter_le _ _
    have ht'_lt : T'.card < 2 ^ Nat.clog 2 (t + 1) :=
      lt_of_le_of_lt ht'_le
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (Nat.le_pow_clog (by norm_num) (t + 1)))
    have hbitsB : bitsToNat (natToBits (Nat.clog 2 (t + 1)) T'.card) = T'.card :=
      bitsToNat_natToBits ht'_lt
    rw [hT'_eq]
    simp only [ha, ↓reduceDIte]
    by_cases ht0 : T'.card = 0
    · rw [dite_eq_left_of_eq_true (eq_true (by rwa [hbitsB]))]
      simp only [ht0, ↓reduceIte, CommTree.cost_leaf, add_zero]
      omega
    · rw [dite_eq_right_of_eq_false (eq_false (by rwa [hbitsB]))]
      simp only [ht0, ↓reduceIte]
      by_cases hshrink : 4 * T'.card ≤ 3 * t
      · rw [dite_eq_left_of_eq_true (eq_true (by rwa [hbitsB]))]
        simp only [hshrink, ↓reduceIte]
        have hcost_eq :
            (lvTree n k fuel' r' (fun z ↦ mask z &&
              (if h : bitsToNat (natToBits (Nat.clog 2 (M + 1)) a) < M then
                step.1 ⟨bitsToNat (natToBits (Nat.clog 2 (M + 1)) a), lt_of_lt_of_le h hM⟩
              else fun _ ↦ false) z) s
              (bitsToNat (natToBits (Nat.clog 2 (t + 1)) T'.card))).cost x y =
            (lvTree n k fuel' r' (fun z ↦ mask z && Zs a z) s T'.card).cost x y := by
          congr 2
          ext z; simp [Zs, ha, hbitsA]
        rw [hcost_eq]
        omega
      · rw [dite_eq_right_of_eq_false (eq_false (by rwa [hbitsB]))]
        simp only [hshrink, ↓reduceIte]
        by_cases hc : step.2.1.1 < t
        · simp only [hc, ↓reduceDIte, cost_ofBobBits]
          have hTne : T_cur.Nonempty := Finset.card_pos.mp (by dsimp [T_cur]; rw [ht]; omega)
          have hj_lt_n : pickFromFinset T_cur step.2.2 < n :=
            pickFromFinset_lt hTne step.2.2
          have hj_lt_pow :
              pickFromFinset (y.1.filter fun z ↦ mask z = true) step.2.2 <
                2 ^ Nat.clog 2 (n + 2) :=
            lt_of_lt_of_le hj_lt_n (Nat.le_trans (Nat.le_add_right n 2)
              (Nat.le_pow_clog (by norm_num) (n + 2)))
          rw [bitsToNat_natToBits hj_lt_pow]
          rw [dite_eq_left_of_eq_true (eq_true hj_lt_n)]
          rw [CommTree.cost_def]; simp only [CommTree.cost_leaf]
          dsimp only [S_cur, T_cur] at ⊢
          by_cases hjS : ⟨pickFromFinset (y.1.filter fun z ↦ mask z = true) step.2.2, hj_lt_n⟩ ∈
              (x.1.filter fun z ↦ mask z = true)
          · simp only [hjS, decide_true, ↓reduceIte]
            split_ifs
            · dsimp only [W] at ⊢; omega
            · dsimp only [T_cur] at hj_lt_n; omega
          · simp only [hjS, decide_false, Bool.false_eq_true, ↓reduceIte]
            split_ifs
            · simp_all
            · dsimp only [W] at ⊢; omega
        · simp only [hc, false_and, ↓reduceIte, ↓reduceDIte, zero_add]
          omega
  · rw [dite_eq_right_of_eq_false (eq_false (by rwa [hbitsA]))]
    simp only [ha, ↓reduceDIte]
    omega

lemma cost_one_round_le_symm {n k fuel' : ℕ} (step : LVStepRand n k)
    (r' : Fin fuel' → LVStepRand n k) (mask : Fin n → Bool) (s t : ℕ)
    (x y : KSubset n k) (hs : (x.1.filter fun z ↦ mask z = true).card = s)
    (_ht : (y.1.filter fun z ↦ mask z = true).card = t)
    (hs1 : 1 ≤ s) (ht1 : 1 ≤ t) (hsk : s ≤ k) (htk : t ≤ k) (hts : ¬ s ≤ t) :
    let M := (t + s + 4) * 2 ^ t
    let hM : M ≤ (2 * k + 4) * 2 ^ k :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) htk)
    let Zt : ℕ → (Fin n → Bool) := fun i ↦
      if hi : i < M then step.1 ⟨i, lt_of_lt_of_le hi hM⟩ else fun _ ↦ false
    let S_cur := x.1.filter fun z ↦ mask z = true
    let T_cur := y.1.filter fun z ↦ mask z = true
    let a := firstSubsetIndex M Zt T_cur
    let S' := S_cur.filter fun z ↦ Zt a z = true
    let W := Nat.clog 2 (n + 2) + 1
    ((lvTree n k (fuel' + 1) (Fin.cons step r') mask s t).cost x y : ℝ) ≤
      6 * ((s + t : ℕ) : ℝ) +
      if _ha : a < M then
        if S'.card = 0 then 0
        else if 4 * S'.card ≤ 3 * s then
          ((lvTree n k fuel' r' (fun z ↦ mask z && Zt a z) S'.card t).cost x y : ℝ)
        else
          (if step.2.1.1 < s then (W : ℝ) else 0) +
          (if step.2.1.1 < s ∧ ∃ hj : pickFromFinset S_cur step.2.2 < n,
              ⟨pickFromFinset S_cur step.2.2, hj⟩ ∈ T_cur then 0
           else ((lvTree n k fuel' r' mask s t).cost x y : ℝ))
      else ((lvTree n k fuel' r' mask s t).cost x y : ℝ) := by
  intro M hM Zt S_cur T_cur a S' W
  have hs0 : ¬ (s = 0 ∨ t = 0) := by omega
  have hnk : ¬ (¬ (s ≤ k ∧ t ≤ k)) := not_not.mpr ⟨hsk, htk⟩
  have hclog : Nat.clog 2 ((t + s + 4) * 2 ^ t + 1) + Nat.clog 2 (s + 1) ≤ 6 * (s + t) :=
    (clog_step_bound t s ht1 hs1).trans_eq (by ring)
  suffices hnat :
      (lvTree n k (fuel' + 1) (Fin.cons step r') mask s t).cost x y ≤
        6 * (s + t) +
        if ha : a < M then
          if S'.card = 0 then 0
          else if 4 * S'.card ≤ 3 * s then
            (lvTree n k fuel' r' (fun z ↦ mask z && Zt a z) S'.card t).cost x y
          else
            (if step.2.1.1 < s then W else 0) +
            (if step.2.1.1 < s ∧ ∃ hj : pickFromFinset S_cur step.2.2 < n,
                ⟨pickFromFinset S_cur step.2.2, hj⟩ ∈ T_cur then 0
             else (lvTree n k fuel' r' mask s t).cost x y)
        else (lvTree n k fuel' r' mask s t).cost x y by
    have hreal : ((lvTree n k (fuel' + 1) (Fin.cons step r') mask s t).cost x y : ℝ) ≤
        ((6 * (s + t) +
          if ha : a < M then
            if S'.card = 0 then 0
            else if 4 * S'.card ≤ 3 * s then
              (lvTree n k fuel' r' (fun z ↦ mask z && Zt a z) S'.card t).cost x y
            else
              (if step.2.1.1 < s then W else 0) +
              (if step.2.1.1 < s ∧ ∃ hj : pickFromFinset S_cur step.2.2 < n,
                  ⟨pickFromFinset S_cur step.2.2, hj⟩ ∈ T_cur then 0
               else (lvTree n k fuel' r' mask s t).cost x y)
          else (lvTree n k fuel' r' mask s t).cost x y : ℕ) : ℝ) := by
      exact_mod_cast hnat
    refine hreal.trans_eq ?_
    split_ifs <;> simp
  conv_lhs => unfold lvTree
  simp only [hs0, hnk, hts, ↓reduceDIte]
  rw [cost_ofBobBits]
  have hcons0 : (Fin.cons step r' : Fin (fuel' + 1) → LVStepRand n k) 0 = step := rfl
  have hcons_tail :
      (fun i : Fin fuel' ↦ (Fin.cons step r' : Fin (fuel' + 1) → LVStepRand n k) i.succ) = r' := by
    funext i; exact Fin.cons_succ _ _ _
  simp only [hcons0, hcons_tail]
  have ha_le : a ≤ M := firstSubsetIndex_le Zt T_cur
  have ha_lt : a < 2 ^ Nat.clog 2 (M + 1) :=
    lt_of_le_of_lt ha_le
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self M) (Nat.le_pow_clog (by norm_num) (M + 1)))
  have hbitsB : bitsToNat (natToBits (Nat.clog 2 (M + 1)) a) = a := bitsToNat_natToBits ha_lt
  by_cases ha : a < M
  · rw [dite_eq_left_of_eq_true (eq_true (by rwa [hbitsB]))]
    rw [cost_ofAliceBits]
    have hS'_eq : (S_cur.filter fun z ↦
        (if h : bitsToNat (natToBits (Nat.clog 2 (M + 1)) a) < M then
          step.1 ⟨bitsToNat (natToBits (Nat.clog 2 (M + 1)) a), lt_of_lt_of_le h hM⟩
        else fun _ ↦ false) z = true) = S' := by
      ext z; simp [S', Zt, ha, hbitsB]
    have hs'_le : S'.card ≤ s := by rw [← hs]; exact Finset.card_filter_le _ _
    have hs'_lt : S'.card < 2 ^ Nat.clog 2 (s + 1) :=
      lt_of_le_of_lt hs'_le
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (Nat.le_pow_clog (by norm_num) (s + 1)))
    have hbitsA : bitsToNat (natToBits (Nat.clog 2 (s + 1)) S'.card) = S'.card :=
      bitsToNat_natToBits hs'_lt
    rw [hS'_eq]
    simp only [ha, ↓reduceDIte]
    by_cases hs0' : S'.card = 0
    · rw [dite_eq_left_of_eq_true (eq_true (by rwa [hbitsA]))]
      simp only [hs0', ↓reduceIte, CommTree.cost_leaf, add_zero]
      omega
    · rw [dite_eq_right_of_eq_false (eq_false (by rwa [hbitsA]))]
      simp only [hs0', ↓reduceIte]
      by_cases hshrink : 4 * S'.card ≤ 3 * s
      · rw [dite_eq_left_of_eq_true (eq_true (by rwa [hbitsA]))]
        simp only [hshrink, ↓reduceIte]
        have hcost_eq :
            (lvTree n k fuel' r' (fun z ↦ mask z &&
              (if h : bitsToNat (natToBits (Nat.clog 2 (M + 1)) a) < M then
                step.1 ⟨bitsToNat (natToBits (Nat.clog 2 (M + 1)) a), lt_of_lt_of_le h hM⟩
              else fun _ ↦ false) z)
              (bitsToNat (natToBits (Nat.clog 2 (s + 1)) S'.card)) t).cost x y =
            (lvTree n k fuel' r' (fun z ↦ mask z && Zt a z) S'.card t).cost x y := by
          congr 2
          ext z; simp [Zt, ha, hbitsB]
        rw [hcost_eq]
        omega
      · rw [dite_eq_right_of_eq_false (eq_false (by rwa [hbitsA]))]
        simp only [hshrink, ↓reduceIte]
        by_cases hc : step.2.1.1 < s
        · simp only [hc, ↓reduceDIte, cost_ofAliceBits]
          have hSne : S_cur.Nonempty := Finset.card_pos.mp (by dsimp [S_cur]; rw [hs]; omega)
          have hj_lt_n : pickFromFinset S_cur step.2.2 < n :=
            pickFromFinset_lt hSne step.2.2
          have hj_lt_pow :
              pickFromFinset (x.1.filter fun z ↦ mask z = true) step.2.2 <
                2 ^ Nat.clog 2 (n + 2) :=
            lt_of_lt_of_le hj_lt_n (Nat.le_trans (Nat.le_add_right n 2)
              (Nat.le_pow_clog (by norm_num) (n + 2)))
          rw [bitsToNat_natToBits hj_lt_pow]
          rw [dite_eq_left_of_eq_true (eq_true hj_lt_n)]
          rw [CommTree.cost_def]; simp only [CommTree.cost_leaf]
          dsimp only [S_cur, T_cur] at ⊢
          by_cases hjT : ⟨pickFromFinset (x.1.filter fun z ↦ mask z = true) step.2.2, hj_lt_n⟩ ∈
              (y.1.filter fun z ↦ mask z = true)
          · simp only [hjT, decide_true, ↓reduceIte]
            split_ifs
            · dsimp only [W] at ⊢; omega
            · dsimp only [S_cur] at hj_lt_n; omega
          · simp only [hjT, decide_false, Bool.false_eq_true, ↓reduceIte]
            split_ifs
            · simp_all
            · dsimp only [W] at ⊢; omega
        · simp only [hc, false_and, ↓reduceIte, ↓reduceDIte, zero_add]
          omega
  · rw [dite_eq_right_of_eq_false (eq_false (by rwa [hbitsB]))]
    simp only [ha, ↓reduceDIte]
    omega

/-! ### Expected Cost Inductions and Theorem 1.5 -/

lemma avg_lvStepRand (n k : ℕ) (g : LVStepRand n k → ℝ) :
    (∑ step : LVStepRand n k, g step) / (Fintype.card (LVStepRand n k) : ℝ) =
      (∑ Z : Fin ((2 * k + 4) * 2 ^ k) → (Fin n → Bool),
        (∑ c : Fin (Nat.clog 2 (n + 2) + 1),
          (∑ jIdx : Fin (k + 1), g (Z, c, jIdx)) / ((k + 1 : ℕ) : ℝ)) /
            ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)) /
        (Fintype.card (Fin ((2 * k + 4) * 2 ^ k) → (Fin n → Bool)) : ℝ) := by
  have hsum : (∑ step : LVStepRand n k, g step) =
      ∑ Z : Fin ((2 * k + 4) * 2 ^ k) → (Fin n → Bool),
        ∑ c : Fin (Nat.clog 2 (n + 2) + 1), ∑ jIdx : Fin (k + 1), g (Z, c, jIdx) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun Z _ ↦ ?_
    rw [Fintype.sum_prod_type]
  have hcard : (Fintype.card (LVStepRand n k) : ℝ) =
      (Fintype.card (Fin ((2 * k + 4) * 2 ^ k) → (Fin n → Bool)) : ℝ) *
        ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
    simp [LVStepRand, Fintype.card_prod, Fintype.card_fin, mul_assoc]
  rw [hsum, hcard]
  simp_rw [← Finset.sum_div]
  ring

private lemma avg_round_disjoint_core (n k fuel' s t : ℕ)
    (S_cur T_cur : Finset (Fin n)) (hs : S_cur.card = s) (ht : T_cur.card = t)
    (hs1 : 1 ≤ s) (ht1 : 1 ≤ t) (hsk : s ≤ k) (htk : t ≤ k) (_hst : s ≤ t)
    (hdisj : Disjoint S_cur T_cur) (costFn : LVStepRand n k → ℝ)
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
      let stayExp : ℝ := 2000 * ((s + t : ℕ) : ℝ) +
        ((24 / 25 : ℝ) ^ fuel') * ((2 : ℝ) ^ (s + t)) * K
      let shrinkExp : ℝ := 2000 * ((7 / 8 : ℝ) * ((s + t : ℕ) : ℝ)) +
        ((24 / 25 : ℝ) ^ fuel') * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (s + t))) * K
      costFn step ≤ 6 * ((s + t : ℕ) : ℝ) +
        (if a < M ∧ 3 * t < 4 * T'.card ∧ step.2.1.1 < t then (W : ℝ) else 0) +
        (if a < M ∧ 4 * T'.card ≤ 3 * t then shrinkExp else stayExp)) :
    (∑ step : LVStepRand n k, costFn step) / (Fintype.card (LVStepRand n k) : ℝ) ≤
      2000 * ((s + t : ℕ) : ℝ) +
        ((24 / 25 : ℝ) ^ (fuel' + 1)) * ((2 : ℝ) ^ (s + t)) *
          ((k * (Nat.clog 2 (n + 2) + 1) + 1 : ℕ) : ℝ) := by
  let M := (s + t + 4) * 2 ^ s
  have hM : M ≤ (2 * k + 4) * 2 ^ k :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hsk)
  let W := Nat.clog 2 (n + 2) + 1
  let K : ℝ := ((k * W + 1 : ℕ) : ℝ)
  have hW_pos : 1 ≤ W := Nat.succ_le_succ (Nat.zero_le _)
  let stayExp : ℝ := 2000 * ((s + t : ℕ) : ℝ) +
    ((24 / 25 : ℝ) ^ fuel') * ((2 : ℝ) ^ (s + t)) * K
  let shrinkExp : ℝ := 2000 * ((7 / 8 : ℝ) * ((s + t : ℕ) : ℝ)) +
    ((24 / 25 : ℝ) ^ fuel') * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (s + t))) * K
  have hshrink_le_stay : shrinkExp ≤ stayExp := by
    dsimp [shrinkExp, stayExp]
    have h1 : (7 / 8 : ℝ) * ((s + t : ℕ) : ℝ) ≤ ((s + t : ℕ) : ℝ) := by
      linarith [show (0 : ℝ) ≤ ((s + t : ℕ) : ℝ) from Nat.cast_nonneg _]
    have h2 : (1 / 2 : ℝ) * ((2 : ℝ) ^ (s + t)) ≤ (2 : ℝ) ^ (s + t) := by
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (s + t) from by positivity]
    nlinarith [show (0 : ℝ) ≤ (24 / 25 : ℝ) ^ fuel' * K from by positivity]
  rw [avg_lvStepRand]
  have hZ_step : ∀ Z : Fin ((2 * k + 4) * 2 ^ k) → (Fin n → Bool),
      let Zs : ℕ → (Fin n → Bool) := fun i ↦
        if hi : i < M then Z ⟨i, lt_of_lt_of_le hi hM⟩ else fun _ ↦ false
      let a := firstSubsetIndex M Zs S_cur
      let T' := T_cur.filter fun z ↦ Zs a z = true
      (∑ c : Fin W, (∑ jIdx : Fin (k + 1), costFn (Z, c, jIdx)) / ((k + 1 : ℕ) : ℝ)) /
          (W : ℝ) ≤
        6 * ((s + t : ℕ) : ℝ) +
        (if a < M ∧ 3 * t < 4 * T'.card then (t : ℝ) else 0) +
        (if a < M ∧ 4 * T'.card ≤ 3 * t then shrinkExp else stayExp) := by
    intro Z Zs a T'
    have hj_avg : ∀ c : Fin W,
        (∑ jIdx : Fin (k + 1), costFn (Z, c, jIdx)) / ((k + 1 : ℕ) : ℝ) ≤
          6 * ((s + t : ℕ) : ℝ) +
          (if a < M ∧ 3 * t < 4 * T'.card ∧ c.1 < t then (W : ℝ) else 0) +
          (if a < M ∧ 4 * T'.card ≤ 3 * t then shrinkExp else stayExp) := by
      intro c
      calc _ ≤ (∑ _jIdx : Fin (k + 1), (6 * ((s + t : ℕ) : ℝ) +
              (if a < M ∧ 3 * t < 4 * T'.card ∧ c.1 < t then (W : ℝ) else 0) +
              (if a < M ∧ 4 * T'.card ≤ 3 * t then shrinkExp else stayExp))) /
                ((k + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right
              (Finset.sum_le_sum fun jIdx _ ↦ hcost (Z, c, jIdx)) (by positivity)
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_div_cancel_left₀ _ (by positivity)]
    calc _ ≤ (∑ c : Fin W, (6 * ((s + t : ℕ) : ℝ) +
            (if a < M ∧ 3 * t < 4 * T'.card ∧ c.1 < t then (W : ℝ) else 0) +
            (if a < M ∧ 4 * T'.card ≤ 3 * t then shrinkExp else stayExp))) / (W : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ ↦ hj_avg c) (by positivity)
      _ = 6 * ((s + t : ℕ) : ℝ) +
            ((∑ c : Fin W, if a < M ∧ 3 * t < 4 * T'.card ∧ c.1 < t then (W : ℝ) else 0) /
              (W : ℝ)) +
            (if a < M ∧ 4 * T'.card ≤ 3 * t then shrinkExp else stayExp) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, add_div]
          rw [mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hW_pos).ne',
            mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hW_pos).ne']
      _ ≤ _ := by
          refine add_le_add (add_le_add le_rfl ?_) le_rfl
          by_cases hcond : a < M ∧ 3 * t < 4 * T'.card
          · simp only [hcond, true_and, ↓reduceIte]
            have hsum_c : (∑ c : Fin W, if c.1 < t then (W : ℝ) else 0) =
                ((Finset.univ.filter fun c : Fin W ↦ c.1 < t).card : ℝ) * (W : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            rw [hsum_c, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hW_pos).ne']
            have hle := fin_pred_avg_le hW_pos t
            rw [div_le_div_iff₀ (Nat.cast_pos.mpr hW_pos) (Nat.cast_pos.mpr hW_pos)] at hle
            exact le_of_mul_le_mul_right hle (Nat.cast_pos.mpr hW_pos)
          · have h0 : ∀ c : Fin W,
                (if a < M ∧ 3 * t < 4 * T'.card ∧ c.1 < t then (W : ℝ) else 0) = 0 :=
              fun c ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hcond
            simp_rw [h0]
            simp only [Finset.sum_const_zero, zero_div]
            positivity
  have hMiss :
      (∑ Z : Fin M → (Fin n → Bool),
        if firstSubsetIndex M (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
            S_cur < M then (0 : ℝ) else 1) /
        (Fintype.card (Fin M → (Fin n → Bool)) : ℝ) ≤ 1 / 100 := by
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
          · rintro ⟨a, haM, ha⟩; exact ⟨⟨a, haM⟩, fun x hx ↦ by simpa [haM] using ha x hx⟩
          · rintro ⟨a, ha⟩; exact ⟨a.1, a.2, fun x hx ↦ by simpa [a.2] using ha x hx⟩
        by_cases hc : ∃ a : Fin M, ∀ x ∈ S_cur, Z a x = true
        · simp [hiff.mpr hc, hc]
        · simp [mt hiff.mp hc, hc]
      simp_rw [hpt]
      have hsb : (∑ _Z ∈ Finset.univ.filter (fun Z : Fin M → Fin n → Bool ↦
            ¬ (∃ a : Fin M, ∀ x ∈ S_cur, Z a x = true)), (1 : ℝ)) =
          ((Finset.univ.filter fun Z : Fin M → Fin n → Bool ↦
            ¬ (∃ a : Fin M, ∀ x ∈ S_cur, Z a x = true)).card : ℝ) := by
        simp [Finset.sum_const]
      rw [← hsb, ← Finset.sum_filter]
    have hcardM : (Fintype.card (Fin M → (Fin n → Bool)) : ℝ) = ((2 : ℝ) ^ n) ^ M := by
      simp [Fintype.card_bool, Fintype.card_fin]
    rw [heq_miss, hcardM]
    refine (phase_miss_prob_le (M := M) S_cur hs.le).trans ?_
    have hexp_le : -((M : ℝ) * (2 : ℝ) ^ (-(s : ℤ))) ≤ -6 := by
      have hM_real : (M : ℝ) = ((s + t + 4 : ℕ) : ℝ) * (2 : ℝ) ^ s := by
        dsimp [M]; push_cast; rfl
      rw [hM_real, mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity), mul_one]
      have hst6 : (6 : ℝ) ≤ ((s + t + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ s + t + 4)
      linarith
    exact (Real.exp_le_exp.mpr hexp_le).trans exp_neg_six_le
  have hHeavy :
      (∑ Z : Fin M → (Fin n → Bool),
        let Z' : ℕ → Fin n → Bool := fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false
        let a := firstSubsetIndex M Z' S_cur
        if a < M ∧ 3 * t < 4 * (T_cur.filter fun y ↦ Z' a y = true).card then (1 : ℝ) else 0) /
        (Fintype.card (Fin M → (Fin n → Bool)) : ℝ) ≤
        ((16 : ℝ) / 27) ^ (3 * (t : ℝ) / 16) := by
    have heq_heavy : (∑ Z : Fin M → (Fin n → Bool),
        let Z' : ℕ → Fin n → Bool := fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false
        let a := firstSubsetIndex M Z' S_cur
        if a < M ∧ 3 * t < 4 * (T_cur.filter fun y ↦ Z' a y = true).card then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦
          let Z' : ℕ → Fin n → Bool := fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false
          let a := firstSubsetIndex M Z' S_cur
          a < M ∧ 3 * T_cur.card < 4 * (T_cur.filter fun y ↦ Z' a y = true).card).card : ℝ) := by
      rw [Finset.card_filter]; simp [ht]
    have hcardM : (Fintype.card (Fin M → (Fin n → Bool)) : ℝ) = ((2 : ℝ) ^ n) ^ M := by
      simp [Fintype.card_bool, Fintype.card_fin]
    have hheq : (Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦
        let Z' : ℕ → Fin n → Bool := fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false
        let a := firstSubsetIndex M Z' S_cur
        a < M ∧ 3 * T_cur.card < 4 * (T_cur.filter fun y ↦ Z' a y = true).card) =
        (Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦
          ∃ a : Fin M, (∀ x ∈ S_cur, Z a x = true) ∧
            (∀ b : Fin M, b < a → ¬ ∀ x ∈ S_cur, Z b x = true) ∧
            3 * T_cur.card < 4 * (T_cur.filter fun y ↦ Z a y = true).card) := by
      ext Z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨haM, hgt⟩
        let Z' : ℕ → Fin n → Bool := fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false
        let a : Fin M := ⟨firstSubsetIndex M Z' S_cur, haM⟩
        have hex := (firstSubsetIndex_lt_iff Z' S_cur).mp haM
        refine ⟨a, fun x hx ↦ by simpa [Z', a, haM] using firstSubsetIndex_spec haM x hx, ?_,
          by simpa [Z', a, haM] using hgt⟩
        intro b hb hS
        have hfind : Nat.find hex = a.1 := by simp [a, firstSubsetIndex, hex]
        exact Nat.find_min hex (m := b.1) (by rw [hfind]; exact hb)
          ⟨b.2, fun x hx ↦ by simpa [Z', b.2] using hS x hx⟩
      · rintro ⟨a, haS, haMin, hgt⟩
        let Z' : ℕ → Fin n → Bool := fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false
        have hex : ∃ a' < M, ∀ x ∈ S_cur, Z' a' x = true :=
          ⟨a.1, a.2, fun x hx ↦ by simpa [Z', a.2] using haS x hx⟩
        have ha_eq : firstSubsetIndex M Z' S_cur = a.1 := by
          have hle : Nat.find hex ≤ a.1 := Nat.find_min' hex ⟨a.2, fun x hx ↦ by
            simpa [Z', a.2] using haS x hx⟩
          have hge : a.1 ≤ Nat.find hex := by
            by_contra hlt
            have hlt' := not_le.mp hlt
            have hspec := Nat.find_spec hex
            exact haMin ⟨Nat.find hex, hspec.1⟩ hlt' fun x hx ↦ by
              simpa [Z', hspec.1] using hspec.2 x hx
          simp only [firstSubsetIndex, hex, ↓reduceDIte]
          omega
        refine ⟨by rw [ha_eq]; exact a.2, ?_⟩
        simpa [Z', ha_eq, a.2] using hgt
    rw [heq_heavy, hheq, hcardM]
    have h3 : T_cur.card ≤ t := ht.le
    simpa [ht] using phase_heavy_prob_le (M := M) (t := t) S_cur T_cur h3 hdisj
  let fM : (Fin M → (Fin n → Bool)) → ℝ := fun Z ↦
    let Z' : ℕ → Fin n → Bool := fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false
    let a := firstSubsetIndex M Z' S_cur
    let T' := T_cur.filter fun z ↦ Z' a z = true
    6 * ((s + t : ℕ) : ℝ) +
      (if a < M ∧ 3 * t < 4 * T'.card then (t : ℝ) else 0) +
      (if a < M ∧ 4 * T'.card ≤ 3 * t then shrinkExp else stayExp)
  have hfM_le : ∀ Z : Fin M → (Fin n → Bool),
      fM Z ≤ 6 * ((s + t : ℕ) : ℝ) +
        (t : ℝ) * (if firstSubsetIndex M
            (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false) S_cur < M ∧
          3 * t < 4 * (T_cur.filter fun z ↦
            (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
            (firstSubsetIndex M (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
              S_cur) z = true).card then (1 : ℝ) else 0) +
        shrinkExp + (stayExp - shrinkExp) *
          ((if firstSubsetIndex M (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
              S_cur < M then (0 : ℝ) else 1) +
           (if firstSubsetIndex M (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
              S_cur < M ∧
            3 * t < 4 * (T_cur.filter fun z ↦
              (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
              (firstSubsetIndex M (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
                S_cur) z = true).card then (1 : ℝ) else 0)) := by
    intro Z
    dsimp only [fM]
    split_ifs <;> first | linarith [hshrink_le_stay] | omega
  have hR_pos : (0 : ℝ) < (Fintype.card (Fin M → (Fin n → Bool)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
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
  calc (∑ Z : Fin M → (Fin n → Bool), fM Z) /
          (Fintype.card (Fin M → (Fin n → Bool)) : ℝ)
    _ ≤ 6 * ((s + t : ℕ) : ℝ) +
          (t : ℝ) * ((16 : ℝ) / 27) ^ (3 * (t : ℝ) / 16) +
          shrinkExp + (stayExp - shrinkExp) * (1 / 100 + ((16 : ℝ) / 27) ^ (3 * (t : ℝ) / 16)) := by
        have hsum_le :
            (∑ Z : Fin M → (Fin n → Bool), fM Z) / (Fintype.card (Fin M → (Fin n → Bool)) : ℝ) ≤
              (∑ Z : Fin M → (Fin n → Bool),
                (6 * ((s + t : ℕ) : ℝ) +
                  (t : ℝ) * (if firstSubsetIndex M
                      (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false) S_cur < M ∧
                    3 * t < 4 * (T_cur.filter fun z ↦
                      (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
                      (firstSubsetIndex M
                        (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
                        S_cur) z = true).card then (1 : ℝ) else 0) +
                  shrinkExp + (stayExp - shrinkExp) *
                    ((if firstSubsetIndex M
                        (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
                        S_cur < M then (0 : ℝ) else 1) +
                     (if firstSubsetIndex M
                        (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
                        S_cur < M ∧
                      3 * t < 4 * (T_cur.filter fun z ↦
                        (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
                        (firstSubsetIndex M
                          (fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false)
                          S_cur) z = true).card then (1 : ℝ) else 0)))) /
                (Fintype.card (Fin M → (Fin n → Bool)) : ℝ) := by
          gcongr with Z _
          exact hfM_le Z
        refine hsum_le.trans ?_
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum, add_div, mul_div_assoc, mul_div_cancel_left₀ _ hR_pos.ne']
        have hdiff : 0 ≤ stayExp - shrinkExp := sub_nonneg.mpr hshrink_le_stay
        gcongr
        · rw [show 3 * ((t : ℝ) / 16) = 3 * (t : ℝ) / 16 by ring]
          exact hHeavy
        · rw [show 3 * ((t : ℝ) / 16) = 3 * (t : ℝ) / 16 by ring]
          exact hHeavy
    _ ≤ 6 * ((s + t : ℕ) : ℝ) + 10 + shrinkExp + (stayExp - shrinkExp) * (92 / 100) := by
        have hm1 := rpow_16_27_mul_t_le t
        have hm2 := rpow_16_27_bound t ht1
        have hdiff : 0 ≤ stayExp - shrinkExp := sub_nonneg.mpr hshrink_le_stay
        nlinarith
    _ = 6 * ((s + t : ℕ) : ℝ) + 10 + (92 / 100) * stayExp + (8 / 100) * shrinkExp := by ring
    _ ≤ 2000 * ((s + t : ℕ) : ℝ) + ((24 / 25 : ℝ) ^ (fuel' + 1)) * ((2 : ℝ) ^ (s + t)) * K := by
        dsimp [stayExp, shrinkExp]
        have hst_real : (2 : ℝ) ≤ ((s + t : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ s + t)
        have hpow_eq : (24 / 25 : ℝ) ^ (fuel' + 1) = (24 / 25 : ℝ) * (24 / 25 : ℝ) ^ fuel' := by
          rw [pow_succ']
        rw [hpow_eq]
        nlinarith [show (0 : ℝ) ≤ (24 / 25 : ℝ) ^ fuel' * (2 : ℝ) ^ (s + t) * K from by positivity]

lemma lvTree_expectedCost_disjoint (n k fuel : ℕ) :
    ∀ (mask : Fin n → Bool) (s t : ℕ) (x y : KSubset n k),
      (x.1.filter fun z ↦ mask z = true).card = s →
      (y.1.filter fun z ↦ mask z = true).card = t →
      s ≤ k → t ≤ k → Disjoint x.1 y.1 →
      (∑ r : Fin fuel → LVStepRand n k,
        ((lvTree n k fuel r mask s t).cost x y : ℝ)) /
          (Fintype.card (Fin fuel → LVStepRand n k) : ℝ) ≤
        2000 * ((s + t : ℕ) : ℝ) +
          ((24 / 25 : ℝ) ^ fuel) * ((2 : ℝ) ^ (s + t)) *
            ((k * (Nat.clog 2 (n + 2) + 1) + 1 : ℕ) : ℝ) := by
  induction fuel with
  | zero =>
    intro mask s t x y _hs _ht hsk htk _hdisj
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
      _ ≤ 2000 * ((s + t : ℕ) : ℝ) +
            ((24 / 25 : ℝ) ^ 0) * ((2 : ℝ) ^ (s + t)) *
              ((k * (Nat.clog 2 (n + 2) + 1) + 1 : ℕ) : ℝ) := by
          have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (s + t) :=
            one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          have hlin : (0 : ℝ) ≤ 2000 * ((s + t : ℕ) : ℝ) := by positivity
          have hK : (0 : ℝ) ≤ ((k * (Nat.clog 2 (n + 2) + 1) + 1 : ℕ) : ℝ) := by positivity
          nlinarith [show (24 / 25 : ℝ) ^ 0 = 1 from pow_zero _]
  | succ fuel' ih =>
    intro mask s t x y hs ht hsk htk hdisj
    by_cases hs0 : s = 0 ∨ t = 0
    · have hzero : ∀ r : Fin (fuel' + 1) → LVStepRand n k,
          ((lvTree n k (fuel' + 1) r mask s t).cost x y : ℝ) = 0 := by
        intro r; unfold lvTree; simp [hs0, CommTree.cost_leaf]
      simp_rw [hzero, Finset.sum_const_zero, zero_div]
      positivity
    · have hs1 : 1 ≤ s := by omega
      have ht1 : 1 ≤ t := by omega
      let S_cur := x.1.filter fun z ↦ mask z = true
      let T_cur := y.1.filter fun z ↦ mask z = true
      have hdisjST : Disjoint S_cur T_cur :=
        hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      let W := Nat.clog 2 (n + 2) + 1
      let K : ℝ := ((k * W + 1 : ℕ) : ℝ)
      let g : (Fin (fuel' + 1) → LVStepRand n k) → ℝ := fun r ↦
        ((lvTree n k (fuel' + 1) r mask s t).cost x y : ℝ)
      let f : LVStepRand n k → (Fin fuel' → LVStepRand n k) → ℝ := fun step r' ↦
        g (Fin.cons step r')
      change (∑ r : Fin (fuel' + 1) → LVStepRand n k, g r) /
          (Fintype.card (Fin (fuel' + 1) → LVStepRand n k) : ℝ) ≤ _
      rw [avg_fin_cons (g := g)]
      by_cases hst : s ≤ t
      · refine avg_round_disjoint_core n k fuel' s t S_cur T_cur hs ht hs1 ht1 hsk htk hst hdisjST
          (fun step ↦ (∑ r' : Fin fuel' → LVStepRand n k, f step r') /
            (Fintype.card (Fin fuel' → LVStepRand n k) : ℝ)) fun step ↦ ?_
        let M := (s + t + 4) * 2 ^ s
        have hM : M ≤ (2 * k + 4) * 2 ^ k :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hsk)
        let Zs : ℕ → (Fin n → Bool) := fun i ↦
          if hi : i < M then step.1 ⟨i, lt_of_lt_of_le hi hM⟩ else fun _ ↦ false
        let a := firstSubsetIndex M Zs S_cur
        let T' := T_cur.filter fun z ↦ Zs a z = true
        let stayExp : ℝ := 2000 * ((s + t : ℕ) : ℝ) +
          ((24 / 25 : ℝ) ^ fuel') * ((2 : ℝ) ^ (s + t)) * K
        let shrinkExp : ℝ := 2000 * ((7 / 8 : ℝ) * ((s + t : ℕ) : ℝ)) +
          ((24 / 25 : ℝ) ^ fuel') * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (s + t))) * K
        have hstay_nn : 0 ≤ stayExp := by positivity
        have hshrink_nn : 0 ≤ shrinkExp := by positivity
        change (∑ r' : Fin fuel' → LVStepRand n k, f step r') /
            (Fintype.card (Fin fuel' → LVStepRand n k) : ℝ) ≤
          (6 * ((s + t : ℕ) : ℝ) +
            (if a < M ∧ 3 * t < 4 * T'.card ∧ step.2.1.1 < t then (W : ℝ) else 0)) +
          (if a < M ∧ 4 * T'.card ≤ 3 * t then shrinkExp else stayExp)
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
          by_cases ht0 : T'.card = 0
          · simp only [ht0, ↓reduceIte, Nat.zero_le, mul_zero,
              show ¬ (3 * t < 0) from by omega, false_and, add_zero]
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              mul_div_cancel_left₀ _ hR'_pos.ne']
            linarith
          · simp only [ht0, ↓reduceIte]
            by_cases hshrink : 4 * T'.card ≤ 3 * t
            · simp only [hshrink, ↓reduceIte,
                show ¬ (3 * t < 4 * T'.card) from by omega, false_and, add_zero]
              have hS_next : (x.1.filter fun z ↦ (mask z && Zs a z) = true).card = s := by
                rw [← hs]; congr 1; ext z
                simp only [Finset.mem_filter, Bool.and_eq_true]
                exact ⟨fun ⟨hx, hm, _⟩ ↦ ⟨hx, hm⟩, fun ⟨hx, hm⟩ ↦
                  ⟨hx, hm, firstSubsetIndex_spec ha z (Finset.mem_filter.mpr ⟨hx, hm⟩)⟩⟩
              have hT_next : (y.1.filter fun z ↦ (mask z && Zs a z) = true).card = T'.card := by
                congr 1; ext z
                simp only [T', T_cur, Finset.mem_filter, Bool.and_eq_true, and_assoc]
              have ht'_le : T'.card ≤ t := by
                rw [← ht]; exact Finset.card_filter_le _ _
              have hih := ih (fun z ↦ mask z && Zs a z) s T'.card x y hS_next hT_next
                hsk (ht'_le.trans htk) hdisj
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
              have hK_nn : 0 ≤ ((24 / 25 : ℝ) ^ fuel') * K := by positivity
              calc 6 * ((s + t : ℕ) : ℝ) +
                    (∑ r' : Fin fuel' → LVStepRand n k,
                      ((lvTree n k fuel' r' (fun z ↦ mask z && Zs a z) s T'.card).cost x y : ℝ)) /
                      (Fintype.card (Fin fuel' → LVStepRand n k) : ℝ)
                _ ≤ 6 * ((s + t : ℕ) : ℝ) +
                      (2000 * ((s + T'.card : ℕ) : ℝ) +
                        ((24 / 25 : ℝ) ^ fuel') * ((2 : ℝ) ^ (s + T'.card)) * K) := by
                    gcongr
                _ ≤ 6 * ((s + t : ℕ) : ℝ) + shrinkExp := by
                    dsimp only [shrinkExp, K, W]
                    nlinarith
            · simp only [hshrink, ↓reduceIte,
                show 3 * t < 4 * T'.card from by omega, true_and]
              have hih := ih mask s t x y hs ht hsk htk hdisj
              have hcost_le : ∀ r' : Fin fuel' → LVStepRand n k,
                  (if step.2.1.1 < t then (W : ℝ) else 0) +
                  (if step.2.1.1 < t ∧ ∃ hj : pickFromFinset T_cur step.2.2 < n,
                      ⟨pickFromFinset T_cur step.2.2, hj⟩ ∈ S_cur then 0
                   else ((lvTree n k fuel' r' mask s t).cost x y : ℝ)) ≤
                  (if step.2.1.1 < t then (W : ℝ) else 0) +
                    ((lvTree n k fuel' r' mask s t).cost x y : ℝ) := by
                intro r'; split_ifs <;> linarith [show (0 : ℝ) ≤
                  ((lvTree n k fuel' r' mask s t).cost x y : ℝ) from Nat.cast_nonneg _]
              calc (∑ r' : Fin fuel' → LVStepRand n k, (6 * ((s + t : ℕ) : ℝ) +
                      ((if step.2.1.1 < t then (W : ℝ) else 0) +
                        if step.2.1.1 < t ∧ ∃ hj : pickFromFinset T_cur step.2.2 < n,
                            ⟨pickFromFinset T_cur step.2.2, hj⟩ ∈ S_cur then 0
                        else ((lvTree n k fuel' r' mask s t).cost x y : ℝ)))) /
                      (Fintype.card (Fin fuel' → LVStepRand n k) : ℝ)
                _ ≤ (∑ r' : Fin fuel' → LVStepRand n k, (6 * ((s + t : ℕ) : ℝ) +
                      ((if step.2.1.1 < t then (W : ℝ) else 0) +
                        ((lvTree n k fuel' r' mask s t).cost x y : ℝ)))) /
                      (Fintype.card (Fin fuel' → LVStepRand n k) : ℝ) :=
                    div_le_div_of_nonneg_right
                      (Finset.sum_le_sum fun r' _ ↦ add_le_add le_rfl (hcost_le r')) (by positivity)
                _ = 6 * ((s + t : ℕ) : ℝ) + (if step.2.1.1 < t then (W : ℝ) else 0) +
                      (∑ r' : Fin fuel' → LVStepRand n k,
                        ((lvTree n k fuel' r' mask s t).cost x y : ℝ)) /
                        (Fintype.card (Fin fuel' → LVStepRand n k) : ℝ) := by
                    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                      nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hR'_pos.ne', add_assoc]
                _ ≤ _ := add_le_add le_rfl hih
        · simp only [ha, ↓reduceDIte, false_and, ↓reduceIte, add_zero]
          have hih := ih mask s t x y hs ht hsk htk hdisj
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            add_div, mul_div_cancel_left₀ _ hR'_pos.ne']
          exact add_le_add le_rfl hih
      · have hts : t ≤ s := by omega
        rw [show s + t = t + s from add_comm s t]
        refine avg_round_disjoint_core n k fuel' t s T_cur S_cur ht hs ht1 hs1 htk hsk hts
          hdisjST.symm
          (fun step ↦ (∑ r' : Fin fuel' → LVStepRand n k, f step r') /
            (Fintype.card (Fin fuel' → LVStepRand n k) : ℝ)) fun step ↦ ?_
        let M := (t + s + 4) * 2 ^ t
        have hM : M ≤ (2 * k + 4) * 2 ^ k :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) htk)
        let Zt : ℕ → (Fin n → Bool) := fun i ↦
          if hi : i < M then step.1 ⟨i, lt_of_lt_of_le hi hM⟩ else fun _ ↦ false
        let a := firstSubsetIndex M Zt T_cur
        let S' := S_cur.filter fun z ↦ Zt a z = true
        let stayExp : ℝ := 2000 * ((t + s : ℕ) : ℝ) +
          ((24 / 25 : ℝ) ^ fuel') * ((2 : ℝ) ^ (t + s)) * K
        let shrinkExp : ℝ := 2000 * ((7 / 8 : ℝ) * ((t + s : ℕ) : ℝ)) +
          ((24 / 25 : ℝ) ^ fuel') * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (t + s))) * K
        have hstay_nn : 0 ≤ stayExp := by positivity
        have hshrink_nn : 0 ≤ shrinkExp := by positivity
        change (∑ r' : Fin fuel' → LVStepRand n k, f step r') /
            (Fintype.card (Fin fuel' → LVStepRand n k) : ℝ) ≤
          (6 * ((t + s : ℕ) : ℝ) +
            (if a < M ∧ 3 * s < 4 * S'.card ∧ step.2.1.1 < s then (W : ℝ) else 0)) +
          (if a < M ∧ 4 * S'.card ≤ 3 * s then shrinkExp else stayExp)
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
          by_cases hs0' : S'.card = 0
          · simp only [hs0', ↓reduceIte, Nat.zero_le, mul_zero,
              show ¬ (3 * s < 0) from by omega, false_and, add_zero]
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              mul_div_cancel_left₀ _ hR'_pos.ne']
            linarith
          · simp only [hs0', ↓reduceIte]
            by_cases hshrink : 4 * S'.card ≤ 3 * s
            · simp only [hshrink, ↓reduceIte,
                show ¬ (3 * s < 4 * S'.card) from by omega, false_and, add_zero]
              have hT_next : (y.1.filter fun z ↦ (mask z && Zt a z) = true).card = t := by
                rw [← ht]; congr 1; ext z
                simp only [Finset.mem_filter, Bool.and_eq_true]
                exact ⟨fun ⟨hy, hm, _⟩ ↦ ⟨hy, hm⟩, fun ⟨hy, hm⟩ ↦
                  ⟨hy, hm, firstSubsetIndex_spec ha z (Finset.mem_filter.mpr ⟨hy, hm⟩)⟩⟩
              have hS_next : (x.1.filter fun z ↦ (mask z && Zt a z) = true).card = S'.card := by
                congr 1; ext z
                simp only [S', S_cur, Finset.mem_filter, Bool.and_eq_true, and_assoc]
              have hs'_le : S'.card ≤ s := by
                rw [← hs]; exact Finset.card_filter_le _ _
              have hih := ih (fun z ↦ mask z && Zt a z) S'.card t x y hS_next hT_next
                (hs'_le.trans hsk) htk hdisj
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
              have hK_nn : 0 ≤ ((24 / 25 : ℝ) ^ fuel') * K := by positivity
              calc 6 * ((t + s : ℕ) : ℝ) +
                    (∑ r' : Fin fuel' → LVStepRand n k,
                      ((lvTree n k fuel' r' (fun z ↦ mask z && Zt a z) S'.card t).cost x y : ℝ)) /
                      (Fintype.card (Fin fuel' → LVStepRand n k) : ℝ)
                _ ≤ 6 * ((t + s : ℕ) : ℝ) +
                      (2000 * ((S'.card + t : ℕ) : ℝ) +
                        ((24 / 25 : ℝ) ^ fuel') * ((2 : ℝ) ^ (S'.card + t)) * K) := by
                    gcongr
                _ ≤ 6 * ((t + s : ℕ) : ℝ) + shrinkExp := by
                    dsimp only [shrinkExp, K, W]
                    nlinarith
            · simp only [hshrink, ↓reduceIte,
                show 3 * s < 4 * S'.card from by omega, true_and]
              have hih := ih mask s t x y hs ht hsk htk hdisj
              rw [show s + t = t + s from add_comm s t] at hih
              have hcost_le : ∀ r' : Fin fuel' → LVStepRand n k,
                  (if step.2.1.1 < s then (W : ℝ) else 0) +
                  (if step.2.1.1 < s ∧ ∃ hj : pickFromFinset S_cur step.2.2 < n,
                      ⟨pickFromFinset S_cur step.2.2, hj⟩ ∈ T_cur then 0
                   else ((lvTree n k fuel' r' mask s t).cost x y : ℝ)) ≤
                  (if step.2.1.1 < s then (W : ℝ) else 0) +
                    ((lvTree n k fuel' r' mask s t).cost x y : ℝ) := by
                intro r'; split_ifs <;> linarith [show (0 : ℝ) ≤
                  ((lvTree n k fuel' r' mask s t).cost x y : ℝ) from Nat.cast_nonneg _]
              calc (∑ r' : Fin fuel' → LVStepRand n k, (6 * ((t + s : ℕ) : ℝ) +
                      ((if step.2.1.1 < s then (W : ℝ) else 0) +
                        if step.2.1.1 < s ∧ ∃ hj : pickFromFinset S_cur step.2.2 < n,
                            ⟨pickFromFinset S_cur step.2.2, hj⟩ ∈ T_cur then 0
                        else ((lvTree n k fuel' r' mask s t).cost x y : ℝ)))) /
                      (Fintype.card (Fin fuel' → LVStepRand n k) : ℝ)
                _ ≤ (∑ r' : Fin fuel' → LVStepRand n k, (6 * ((t + s : ℕ) : ℝ) +
                      ((if step.2.1.1 < s then (W : ℝ) else 0) +
                        ((lvTree n k fuel' r' mask s t).cost x y : ℝ)))) /
                      (Fintype.card (Fin fuel' → LVStepRand n k) : ℝ) :=
                    div_le_div_of_nonneg_right
                      (Finset.sum_le_sum fun r' _ ↦ add_le_add le_rfl (hcost_le r')) (by positivity)
                _ = 6 * ((t + s : ℕ) : ℝ) + (if step.2.1.1 < s then (W : ℝ) else 0) +
                      (∑ r' : Fin fuel' → LVStepRand n k,
                        ((lvTree n k fuel' r' mask s t).cost x y : ℝ)) /
                        (Fintype.card (Fin fuel' → LVStepRand n k) : ℝ) := by
                    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                      nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hR'_pos.ne', add_assoc]
                _ ≤ _ := add_le_add le_rfl hih
        · simp only [ha, ↓reduceDIte, false_and, ↓reduceIte, add_zero]
          have hih := ih mask s t x y hs ht hsk htk hdisj
          rw [show s + t = t + s from add_comm s t] at hih
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            add_div, mul_div_cancel_left₀ _ hR'_pos.ne']
          exact add_le_add le_rfl hih

end Papers.toc_v003a011
