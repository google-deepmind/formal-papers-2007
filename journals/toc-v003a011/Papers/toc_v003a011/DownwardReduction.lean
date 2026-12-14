/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors

Formalization of:
  Johan Håstad and Avi Wigderson, "The Randomized Communication Complexity of Set Disjointness",
  Theory of Computing, Vol. 3 (2007), pp. 211–219, doi:10.4086/toc.2007.v003a011.
Source license: CC BY-ND 2.0 (https://creativecommons.org/licenses/by-nd/2.0/).
-/
module

public import Papers.toc_v003a011.ChernoffAndPhase
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Section 4: Downward Self-Reduction Protocol and Theorem 1.3

Composes the Section 4 phases (`ChernoffAndPhase`) with the Section 3 base-case simultaneous
protocol to prove **Theorem 1.3**: $R(\mathrm{DISJ}^n_k) = O(k)$ in the common randomness model.
-/

public section

namespace Papers.toc_v003a011

open CommunicationComplexity

/-- Random tape for the Section 4 downward self-reduction: `2 * k + 1` phase tapes plus one
base-case simultaneous protocol tape of length `t_sim = 2 * 2 ^ 64`. -/
abbrev DownwardRand (n k : ℕ) : Type :=
  (Fin (2 * k + 1) → Fin ((2 * k + 4) * 2 ^ (2 * k)) → (Fin n → Bool)) ×
    (Fin (2 * 2 ^ 64) → (Fin n → Bool))

/-- Base-case simultaneous tree on masked subsets `S ∩ mask` and `T ∩ mask` using
`t_sim = 2 * 2 ^ 64` random subsets. -/
@[expose] def baseSimTree (n k : ℕ) (Z : Fin (2 * 2 ^ 64) → (Fin n → Bool))
    (mask : Fin n → Bool) : CommTree (KSubset n k) (KSubset n k) Bool :=
  let tSim := 2 * 2 ^ 64
  CommTree.ofAliceBits tSim
    (fun S i ↦ decide (∀ x ∈ S.1.filter (fun z ↦ mask z = true), Z i x = true))
    fun a ↦ CommTree.ofBobBits tSim
      (fun T i ↦ decide (∀ y ∈ T.1.filter (fun z ↦ mask z = true), Z i y = false))
      fun b ↦ CommTree.leaf (decide (∃ i : Fin tSim, a i = true ∧ b i = true))

/-- Extract the `idx`-th phase random sequence `ℕ → Fin n → Bool` from `DownwardRand n k`. -/
@[expose] def phaseTape (n k : ℕ) (r : DownwardRand n k) (idx : ℕ) (hidx : idx ≤ 2 * k) :
    ℕ → (Fin n → Bool) :=
  fun a ↦ if ha : a < (2 * k + 4) * 2 ^ (2 * k) then
    r.1 ⟨idx, Nat.lt_succ_of_le hidx⟩ ⟨a, ha⟩
  else fun _ ↦ false

/-- Recursive downward self-reduction tree starting at size bounds `(s, t)`, phase index `idx`,
and active mask `mask`. Stops when `s + t < 64` or `2 * k < idx` and runs `baseSimTree`. -/
@[expose] def downwardTree (n k : ℕ) (r : DownwardRand n k) (s t idx : ℕ)
    (mask : Fin n → Bool) : CommTree (KSubset n k) (KSubset n k) Bool :=
  if hrun : 64 ≤ s + t ∧ idx ≤ 2 * k then
    phaseTree (fun S ↦ S.1) (fun T ↦ T.1) s t (phaseTape n k r idx hrun.2) mask
      fun s' t' mask' ↦
        if _hlt : s' + t' < s + t then
          downwardTree n k r s' t' (idx + 1) mask'
        else
          CommTree.leaf false
  else
    baseSimTree n k r.2 mask
termination_by s + t

/-- Depth of `baseSimTree` is at most `4 * 2 ^ 64`. -/
lemma baseSimTree_depth_le (n k : ℕ) (Z : Fin (2 * 2 ^ 64) → (Fin n → Bool))
    (mask : Fin n → Bool) : (baseSimTree n k Z mask).depth ≤ 4 * 2 ^ 64 := by
  unfold baseSimTree
  refine (depth_ofAliceBits_le _ _ _ (2 * 2 ^ 64) fun _ ↦ ?_).trans (by omega)
  exact depth_ofBobBits_le _ _ _ 0 fun _ ↦ by simp [CommTree.depth]

/-- Depth of `downwardTree` is at most `22 * (s + t) + 4 * 2 ^ 64`. -/
lemma downwardTree_depth_le (n k : ℕ) (r : DownwardRand n k) (s t idx : ℕ)
    (mask : Fin n → Bool) :
    (downwardTree n k r s t idx mask).depth ≤ 22 * (s + t) + 4 * 2 ^ 64 := by
  induction hsum : s + t using Nat.strong_induction_on generalizing s t idx mask with
  | ind m ih =>
    unfold downwardTree
    split_ifs with hrun
    · refine lemma_4_1_structure _ _ s t _ mask _ (22 * (7 * (s + t) / 8) + 4 * 2 ^ 64)
        (fun s' t' mask' h8 ↦ ?_) |>.trans ?_
      · split_ifs with hlt
        · have hm' : s' + t' < m := hsum ▸ hlt
          have hrec := ih (s' + t') hm' s' t' (idx + 1) mask' rfl
          have hdiv : s' + t' ≤ 7 * (s + t) / 8 := Nat.le_div_iff_mul_le (by norm_num) |>.mpr
            (by linarith)
          omega
        · simp [CommTree.depth]
      · have hle : 8 * (7 * (s + t) / 8) ≤ 7 * (s + t) := Nat.mul_div_le _ _
        have hm64 : 64 ≤ s + t := hrun.1
        omega
    · exact (baseSimTree_depth_le n k r.2 mask).trans (by omega)

/-- If `S ∩ mask` and `T ∩ mask` are not disjoint, `downwardTree` always outputs `false`. -/
lemma downwardTree_reachLabel_of_not_disjoint (n k : ℕ) (r : DownwardRand n k) (s t idx : ℕ)
    (mask : Fin n → Bool) (S T : KSubset n k)
    (hnot : ¬ Disjoint (S.1.filter fun z ↦ mask z = true)
      (T.1.filter fun z ↦ mask z = true)) :
    (downwardTree n k r s t idx mask).reachLabel S T = false := by
  induction hsum : s + t using Nat.strong_induction_on generalizing s t idx mask with
  | ind m ih =>
    unfold downwardTree
    split_ifs with hrun
    · by_cases hst : s ≤ t
      · rw [phaseTree_reachLabel_of_le _ _ hst]
        dsimp only
        split_ifs with ha hT' hlt
        · refine ih (_ + _) (hsum ▸ hlt) _ _ _ _ ?_ rfl
          rw [Finset.not_disjoint_iff] at hnot ⊢
          rcases hnot with ⟨x, hxS, hxT⟩
          simp only [Finset.mem_filter] at hxS hxT
          have haSpec := firstSubsetIndex_spec ha x (Finset.mem_filter.mpr hxS)
          exact ⟨x, Finset.mem_filter.mpr ⟨hxS.1, by simp [hxS.2, haSpec]⟩,
            Finset.mem_filter.mpr ⟨hxT.1, by simp [hxT.2, haSpec]⟩⟩
        · simp
        · rfl
        · rfl
      · have hts : t < s := not_le.mp hst
        rw [phaseTree_reachLabel_of_gt _ _ hts]
        dsimp only
        split_ifs with ha hS' hlt
        · refine ih (_ + _) (hsum ▸ hlt) _ _ _ _ ?_ rfl
          rw [Finset.not_disjoint_iff] at hnot ⊢
          rcases hnot with ⟨x, hxS, hxT⟩
          simp only [Finset.mem_filter] at hxS hxT
          have haSpec := firstSubsetIndex_spec ha x (Finset.mem_filter.mpr hxT)
          exact ⟨x, Finset.mem_filter.mpr ⟨hxS.1, by simp [hxS.2, haSpec]⟩,
            Finset.mem_filter.mpr ⟨hxT.1, by simp [hxT.2, haSpec]⟩⟩
        · simp
        · rfl
        · rfl
    · unfold baseSimTree
      rw [CommTree.reachLabel_ofAliceBits, CommTree.reachLabel_ofBobBits]
      simp only [CommTree.reachLabel_leaf, decide_eq_false_iff_not, not_exists]
      intro i
      rw [Finset.not_disjoint_iff] at hnot
      rcases hnot with ⟨x, hxS, hxT⟩
      simp only [decide_eq_true_eq, not_and]
      intro hS hx
      have h1 := hS x hxS
      have h2 := hx x hxT
      simp_all

/-- Error bound for `baseSimTree`: when `Disjoint S_cur T_cur` and `S_cur.card + T_cur.card ≤ 64`,
the fraction of `Z : Fin (2 * 2 ^ 64) → Fin n → Bool` where `baseSimTree` returns `false` is
at most `Real.exp (-2)`. -/
private lemma baseSimTree_errorProb_le (n k : ℕ) (mask : Fin n → Bool) (S T : KSubset n k)
    (hdisj : Disjoint (S.1.filter fun z ↦ mask z = true)
      (T.1.filter fun z ↦ mask z = true))
    (hcard : (S.1.filter fun z ↦ mask z = true).card +
      (T.1.filter fun z ↦ mask z = true).card ≤ 64) :
    ((Finset.univ.filter fun Z : Fin (2 * 2 ^ 64) → (Fin n → Bool) ↦
      (baseSimTree n k Z mask).reachLabel S T ≠ true).card : ℝ) /
      ((2 : ℝ) ^ n) ^ (2 * 2 ^ 64) ≤ Real.exp (-2) := by
  let S' := S.1.filter fun z ↦ mask z = true
  let T' := T.1.filter fun z ↦ mask z = true
  let goodSingle : Finset (Fin n → Bool) := Finset.univ.filter fun z ↦
    (∀ x ∈ S', z x = true) ∧ (∀ y ∈ T', z y = false)
  have hgoodCard : goodSingle.card = 2 ^ (n - (S'.card + T'.card)) := by
    let U : Finset (Fin n) := Finset.univ \ (S' ∪ T')
    have hU : U.card = n - (S'.card + T'.card) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint hdisj]
    have heq : goodSingle = (Finset.univ : Finset (U → Bool)).image (fun g (x : Fin n) ↦
        if hx : x ∈ U then g ⟨x, hx⟩ else decide (x ∈ S')) := by
      ext z
      simp only [goodSingle, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hS, hT⟩
        refine ⟨fun u ↦ z u.1, ?_⟩
        ext x
        by_cases hxU : x ∈ U
        · simp [hxU]
        · simp only [hxU, ↓reduceDIte]
          have hxST : x ∈ S' ∪ T' := by
            have : x ∈ Finset.univ ∧ x ∉ S' ∪ T' → False :=
              fun h ↦ hxU (Finset.mem_sdiff.mpr h)
            exact not_not.mp fun hn ↦ this ⟨Finset.mem_univ x, hn⟩
          rcases Finset.mem_union.mp hxST with hxS | hxT
          · simp [hxS, (hS x hxS).symm]
          · have hxnS : x ∉ S' := Finset.disjoint_right.mp hdisj hxT
            simp [hxnS, (hT x hxT).symm]
      · rintro ⟨g, rfl⟩
        refine ⟨fun x hxS ↦ ?_, fun y hyT ↦ ?_⟩
        · have hxnU : x ∉ U := by simp [U, hxS]
          simp [hxnU, hxS]
        · have hynU : y ∉ U := by simp [U, hyT]
          have hynS : y ∉ S' := Finset.disjoint_right.mp hdisj hyT
          simp [hynU, hynS]
    rw [heq, Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
      change 2 ^ U.card = 2 ^ (n - (S'.card + T'.card))
      rw [hU]
    · intro g₁ g₂ h
      ext ⟨x, hx⟩
      have := congr_fun h x
      simpa [hx] using this
  let badSingle : Finset (Fin n → Bool) := Finset.univ.filter fun z ↦
    ¬ ((∀ x ∈ S', z x = true) ∧ (∀ y ∈ T', z y = false))
  have hbadCard : badSingle.card = 2 ^ n - 2 ^ (n - (S'.card + T'.card)) := by
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n → Bool)))
      (p := fun z ↦ (∀ x ∈ S', z x = true) ∧ (∀ y ∈ T', z y = false))
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hcomp
    change goodSingle.card + badSingle.card = 2 ^ n at hcomp
    rw [hgoodCard] at hcomp
    omega
  have hfilt : (Finset.univ.filter fun Z : Fin (2 * 2 ^ 64) → (Fin n → Bool) ↦
      (baseSimTree n k Z mask).reachLabel S T ≠ true) =
      (Fintype.piFinset fun _ : Fin (2 * 2 ^ 64) ↦ badSingle) := by
    ext Z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, badSingle,
      baseSimTree, CommTree.reachLabel_ofAliceBits, CommTree.reachLabel_ofBobBits,
      CommTree.reachLabel_leaf, ne_eq, decide_eq_true_eq, not_exists, not_and]
    constructor
    · intro h i hS hT
      exact h i (fun x hx ↦ hS x (Finset.mem_filter.mpr hx))
        (fun y hy ↦ hT y (Finset.mem_filter.mpr hy))
    · intro h i hS hT
      exact h i (fun x hx ↦ hS x (Finset.mem_filter.mp hx))
        (fun y hy ↦ hT y (Finset.mem_filter.mp hy))
  rw [hfilt, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    hbadCard, Nat.cast_pow, ← div_pow]
  have hSTn : S'.card + T'.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (S' ∪ T').card_le_univ.trans_eq (Fintype.card_fin n)
  have hle : 2 ^ (n - (S'.card + T'.card)) ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hbase : ((2 ^ n - 2 ^ (n - (S'.card + T'.card)) : ℕ) : ℝ) / (2 : ℝ) ^ n ≤
      1 - (2 : ℝ) ^ (-(64 : ℤ)) := by
    rw [Nat.cast_sub hle, sub_div]
    push_cast
    rw [div_self (by positivity)]
    have hpow : (2 : ℝ) ^ (n - (S'.card + T'.card)) / (2 : ℝ) ^ n =
        (2 : ℝ) ^ (-((S'.card + T'.card : ℕ) : ℤ)) := by
      rw [← zpow_natCast (2 : ℝ) (n - (S'.card + T'.card)), ← zpow_natCast (2 : ℝ) n,
        ← zpow_sub₀ (by norm_num)]
      congr 1; omega
    rw [hpow]
    have hcard' : S'.card + T'.card ≤ 64 := hcard
    have hmon : (2 : ℝ) ^ (-(64 : ℤ)) ≤ (2 : ℝ) ^ (-((S'.card + T'.card : ℕ) : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  calc (((2 ^ n - 2 ^ (n - (S'.card + T'.card)) : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (2 * 2 ^ 64)
      ≤ (1 - (2 : ℝ) ^ (-(64 : ℤ))) ^ (2 * 2 ^ 64) :=
        pow_le_pow_left₀ (by positivity) hbase _
    _ ≤ (Real.exp (-((2 : ℝ) ^ (-(64 : ℤ))))) ^ (2 * 2 ^ 64) := by
        refine pow_le_pow_left₀ ?_ ?_ _
        · have : (2 : ℝ) ^ (-(64 : ℤ)) ≤ 1 := by
            rw [zpow_neg, inv_le_one₀ (by positivity)]
            exact one_le_zpow₀ (by norm_num) (by omega)
          linarith
        · linarith [Real.add_one_le_exp (-((2 : ℝ) ^ (-(64 : ℤ))))]
    _ = Real.exp (-2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        norm_num

/-- Geometric tail bound for the error probability of `downwardTree` starting at `m = s + t`. -/
private noncomputable def tailErr (m : ℕ) : ℝ :=
  if m < 64 then Real.exp (-2)
  else Real.exp (-2) + ∑ j ∈ Finset.range ((m - 64) / 8 + 1),
    (Real.exp (-((68 + 8 * j : ℕ) : ℝ)) + ((16 : ℝ) / 27) ^ (6 + 3 * (j : ℝ) / 4))

private lemma exp_neg_two_le : Real.exp (-2 : ℝ) ≤ 1 / 6 := by
  have hexp1 : (5 : ℝ) / 2 ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_ofNat, div_one] at hsum
    norm_num at hsum
    linarith
  have hexp2 : (6 : ℝ) ≤ Real.exp 2 := by
    have hmul : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ (by norm_num) (by linarith)

private lemma tailErr_lt_third (m : ℕ) : tailErr m ≤ 1 / 3 := by
  unfold tailErr
  split_ifs with hm
  · exact exp_neg_two_le.trans (by norm_num)
  · set N := (m - 64) / 8 + 1
    have hexp_sum : ∑ j ∈ Finset.range N, Real.exp (-((68 + 8 * j : ℕ) : ℝ)) ≤
        Real.exp (-68 : ℝ) * (1 / (1 - Real.exp (-8 : ℝ))) := by
      have hterm : ∀ j, Real.exp (-((68 + 8 * j : ℕ) : ℝ)) =
          Real.exp (-68 : ℝ) * (Real.exp (-8 : ℝ)) ^ j := by
        intro j
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; push_cast; ring
      simp_rw [hterm, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hq0 : 0 ≤ Real.exp (-8 : ℝ) := (Real.exp_pos _).le
      have hq1 : Real.exp (-8 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      rw [geom_sum_eq hq1.ne]
      calc (Real.exp (-8 : ℝ) ^ N - 1) / (Real.exp (-8 : ℝ) - 1)
          = (1 - Real.exp (-8 : ℝ) ^ N) / (1 - Real.exp (-8 : ℝ)) := by
            rw [← neg_div_neg_eq, neg_sub, neg_sub]
        _ ≤ 1 / (1 - Real.exp (-8 : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 N]) (by linarith)
    have hpow_sum : ∑ j ∈ Finset.range N, ((16 : ℝ) / 27) ^ (6 + 3 * (j : ℝ) / 4) ≤
        ((16 : ℝ) / 27) ^ (6 : ℕ) * (10 / 3) := by
      have hterm : ∀ j : ℕ, ((16 : ℝ) / 27) ^ (6 + 3 * (j : ℝ) / 4) =
          ((16 : ℝ) / 27) ^ (6 : ℕ) * (((16 : ℝ) / 27) ^ ((3 : ℝ) / 4)) ^ j := by
        intro j
        rw [Real.rpow_add (by norm_num)]
        congr 1
        · norm_num
        · rw [← Real.rpow_natCast _ j, ← Real.rpow_mul (by norm_num)]
          congr 1; ring
      simp_rw [hterm, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      set q : ℝ := ((16 : ℝ) / 27) ^ ((3 : ℝ) / 4)
      have hq0 : 0 ≤ q := by positivity
      have hq4 : q ^ 4 ≤ (7 / 10 : ℝ) ^ 4 := by
        have hq4_eq : q ^ 4 = ((16 : ℝ) / 27) ^ 3 := by
          dsimp [q]
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [hq4_eq]
        norm_num
      have hq_le : q ≤ 7 / 10 := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hq4
      have hq1 : q < 1 := lt_of_le_of_lt hq_le (by norm_num)
      rw [geom_sum_eq hq1.ne]
      calc (q ^ N - 1) / (q - 1)
          = (1 - q ^ N) / (1 - q) := by
            rw [← neg_div_neg_eq, neg_sub, neg_sub]
        _ ≤ 1 / (1 - q) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 N]) (by linarith)
        _ ≤ 1 / (1 - 7 / 10) := one_div_le_one_div_of_le (by norm_num) (by linarith)
        _ = 10 / 3 := by norm_num
    have hexp68 : Real.exp (-68 : ℝ) ≤ (1 : ℝ) / 100 := by
      have : (100 : ℝ) ≤ Real.exp 68 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h2 : (2 : ℝ) ^ 68 ≤ (Real.exp 1) ^ 68 := pow_le_pow_left₀ (by norm_num) h1 68
        rw [← Real.exp_nat_mul] at h2
        norm_num at h2
        linarith
      rw [Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hexp8 : Real.exp (-8 : ℝ) ≤ 1 / 2 := by
      have : (2 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
      rw [Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hterm1 : Real.exp (-68 : ℝ) * (1 / (1 - Real.exp (-8 : ℝ))) ≤ (1 / 100) * 2 := by
      refine mul_le_mul hexp68 ?_ (div_nonneg (by norm_num) (by linarith [hexp8])) (by norm_num)
      calc 1 / (1 - Real.exp (-8 : ℝ)) ≤ 1 / (1 - 1 / 2) :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
        _ = 2 := by norm_num
    have hterm2 : ((16 : ℝ) / 27) ^ (6 : ℕ) * (10 / 3) ≤ 145 / 1000 := by norm_num
    rw [Finset.sum_add_distrib]
    linarith [exp_neg_two_le]

private lemma tailErr_step {m m' : ℕ} (hm : 64 ≤ m) (h8 : 8 * m' ≤ 7 * m) :
    tailErr m' + Real.exp (-((m + 4 : ℕ) : ℝ)) +
      ((16 : ℝ) / 27) ^ (3 * ((m : ℝ) / 2) / 16) ≤ tailErr m := by
  have hm_diff : m' + 8 ≤ m := by omega
  set jTop := (m - 64) / 8
  have hterm_mono :
      Real.exp (-((m + 4 : ℕ) : ℝ)) + ((16 : ℝ) / 27) ^ (3 * ((m : ℝ) / 2) / 16) ≤
        Real.exp (-((68 + 8 * jTop : ℕ) : ℝ)) + ((16 : ℝ) / 27) ^ (6 + 3 * (jTop : ℝ) / 4) := by
    have hj : 64 + 8 * jTop ≤ m := by
      have := Nat.div_mul_le_self (m - 64) 8
      omega
    have hjR : (64 : ℝ) + 8 * (jTop : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj
    refine add_le_add ?_ ?_
    · exact Real.exp_le_exp.mpr (by push_cast; linarith)
    · refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
      linarith
  have hprefix : tailErr m' ≤ Real.exp (-2) + ∑ j ∈ Finset.range jTop,
      (Real.exp (-((68 + 8 * j : ℕ) : ℝ)) + ((16 : ℝ) / 27) ^ (6 + 3 * (j : ℝ) / 4)) := by
    unfold tailErr
    split_ifs with hm'
    · have : 0 ≤ ∑ j ∈ Finset.range jTop,
          (Real.exp (-((68 + 8 * j : ℕ) : ℝ)) + ((16 : ℝ) / 27) ^ (6 + 3 * (j : ℝ) / 4)) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    · have hlt_j : (m' - 64) / 8 + 1 ≤ jTop := by
        have : (m' - 64) + 8 ≤ m - 64 := by omega
        omega
      exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hlt_j) fun _ _ _ ↦ by positivity)
  calc tailErr m' + Real.exp (-((m + 4 : ℕ) : ℝ)) +
        ((16 : ℝ) / 27) ^ (3 * ((m : ℝ) / 2) / 16)
      ≤ (Real.exp (-2) + ∑ j ∈ Finset.range jTop,
          (Real.exp (-((68 + 8 * j : ℕ) : ℝ)) + ((16 : ℝ) / 27) ^ (6 + 3 * (j : ℝ) / 4))) +
        (Real.exp (-((68 + 8 * jTop : ℕ) : ℝ)) + ((16 : ℝ) / 27) ^ (6 + 3 * (jTop : ℝ) / 4)) := by
          linarith [hprefix, hterm_mono]
    _ = Real.exp (-2) + ∑ j ∈ Finset.range (jTop + 1),
          (Real.exp (-((68 + 8 * j : ℕ) : ℝ)) + ((16 : ℝ) / 27) ^ (6 + 3 * (j : ℝ) / 4)) := by
          rw [Finset.sum_range_succ]; ring
    _ = tailErr m := by
          unfold tailErr
          simp only [show ¬ m < 64 by omega, ↓reduceIte]
          rfl

private lemma downwardTree_eq_of_eq_ge (n k : ℕ) (r₁ r₂ : DownwardRand n k) (s t idx : ℕ)
    (mask : Fin n → Bool) (h1 : ∀ j : Fin (2 * k + 1), idx ≤ j.1 → r₁.1 j = r₂.1 j)
    (h2 : r₁.2 = r₂.2) :
    downwardTree n k r₁ s t idx mask = downwardTree n k r₂ s t idx mask := by
  induction hsum : s + t using Nat.strong_induction_on generalizing s t idx mask with
  | ind m ih =>
    unfold downwardTree
    split_ifs with hrun
    · have hpt : phaseTape n k r₁ idx hrun.2 = phaseTape n k r₂ idx hrun.2 := by
        ext a x
        simp only [phaseTape]
        split_ifs with ha
        · exact congr_fun (congr_fun (h1 ⟨idx, Nat.lt_succ_of_le hrun.2⟩ (le_refl idx)) ⟨a, ha⟩) x
        · rfl
      rw [hpt]
      congr 1
      ext s' t' mask'
      split_ifs with hlt
      · exact ih (s' + t') (hsum ▸ hlt) s' t' (idx + 1) mask'
          (fun j hj ↦ h1 j (by omega)) rfl
      · rfl
    · rw [h2]

/-- Error probability of `downwardTree` on disjoint `(S, T)` is at most `tailErr (s + t)`. -/
private lemma downwardTree_errorProb_le (n k : ℕ) (s t idx : ℕ) (mask : Fin n → Bool)
    (S T : KSubset n k)
    (hdisj : Disjoint (S.1.filter fun z ↦ mask z = true)
      (T.1.filter fun z ↦ mask z = true))
    (hS : (S.1.filter fun z ↦ mask z = true).card ≤ s)
    (hT : (T.1.filter fun z ↦ mask z = true).card ≤ t)
    (hinv : s + t + 8 * idx ≤ 2 * k) :
    ((Finset.univ.filter fun r : DownwardRand n k ↦
      (downwardTree n k r s t idx mask).reachLabel S T ≠ true).card : ℝ) /
      (Fintype.card (DownwardRand n k) : ℝ) ≤ tailErr (s + t) := by
  induction hsum : s + t using Nat.strong_induction_on generalizing s t idx mask with
  | ind m ih =>
    by_cases hm64 : s + t < 64
    · have hrun_not : ¬ (64 ≤ s + t ∧ idx ≤ 2 * k) := fun h ↦ absurd h.1 (not_le_of_gt hm64)
      have htree : ∀ r : DownwardRand n k,
          downwardTree n k r s t idx mask = baseSimTree n k r.2 mask := by
        intro r
        rw [downwardTree]
        simp [hrun_not]
      simp_rw [htree]
      have hfilt : (Finset.univ.filter fun r : DownwardRand n k ↦
          (baseSimTree n k r.2 mask).reachLabel S T ≠ true) =
          (Finset.univ : Finset (Fin (2 * k + 1) → Fin ((2 * k + 4) * 2 ^ (2 * k)) →
            (Fin n → Bool))) ×ˢ
          (Finset.univ.filter fun Z : Fin (2 * 2 ^ 64) → (Fin n → Bool) ↦
            (baseSimTree n k Z mask).reachLabel S T ≠ true) := by
        ext ⟨r1, r2⟩
        simp [Finset.mem_product]
      rw [hfilt, Finset.card_product]
      have hcardR : Fintype.card (DownwardRand n k) =
          (Finset.univ : Finset (Fin (2 * k + 1) → Fin ((2 * k + 4) * 2 ^ (2 * k)) →
            (Fin n → Bool))).card * 2 ^ (n * (2 * 2 ^ 64)) := by
        rw [Finset.card_univ]
        simp [DownwardRand, Fintype.card_prod, Fintype.card_bool,
          Fintype.card_fin, ← pow_mul, mul_comm n]
      rw [hcardR, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (by positivity)]
      have hbase := baseSimTree_errorProb_le n k mask S T hdisj (by omega)
      have hpow : ((2 : ℝ) ^ n) ^ (2 * 2 ^ 64) = ((2 ^ (n * (2 * 2 ^ 64)) : ℕ) : ℝ) := by
        push_cast; rw [← pow_mul]
      rw [← hpow]
      calc _ ≤ Real.exp (-2) := hbase
        _ = tailErr (s + t) := by unfold tailErr; simp [hm64]
        _ = tailErr m := by rw [hsum]
    · have hm_ge : 64 ≤ s + t := not_lt.mp hm64
      have hidx_le : idx ≤ 2 * k := by omega
      have hrun : 64 ≤ s + t ∧ idx ≤ 2 * k := ⟨hm_ge, hidx_le⟩
      let idxFin : Fin (2 * k + 1) := ⟨idx, Nat.lt_succ_of_le hidx_le⟩
      let Mmax := (2 * k + 4) * 2 ^ (2 * k)
      let M := (s + t + 4) * 2 ^ (min s t)
      have hM_le : M ≤ Mmax := by
        have hmin_le : min s t ≤ 2 * k := (min_le_left s t).trans (by omega)
        exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hmin_le)
      -- Split `DownwardRand n k` into `(Z_prefix : Fin M → Fin n → Bool) × Rest`.
      let Rest := (Fin Mmax → Fin n → Bool) -- placeholder? No, split `Fin Mmax` and `idxFin`!
      -- Map `DownwardRand` bijectively to `(Fin M → Fin n → Bool) × RestType`.
      let RestType := ({ a : Fin Mmax // M ≤ a.1 } → (Fin n → Bool)) ×
        ({ j : Fin (2 * k + 1) // j ≠ idxFin } → Fin Mmax → (Fin n → Bool)) ×
        (Fin (2 * 2 ^ 64) → (Fin n → Bool))
      let splitR : DownwardRand n k ≃ (Fin M → (Fin n → Bool)) × RestType :=
        { toFun := fun r ↦
            (fun a ↦ r.1 idxFin ⟨a.1, lt_of_lt_of_le a.2 hM_le⟩,
             fun a ↦ r.1 idxFin a.1,
             fun j ↦ r.1 j.1,
             r.2)
          invFun := fun p ↦
            (fun j a ↦
              if hj : j = idxFin then
                if ha : a.1 < M then p.1 ⟨a.1, ha⟩
                else p.2.1 ⟨a, not_lt.mp ha⟩
              else p.2.2.1 ⟨j, hj⟩ a,
             p.2.2.2)
          left_inv := fun r ↦ by
            ext j a x
            · by_cases hj : j = idxFin
              · subst hj
                by_cases ha : a.1 < M <;> simp [ha]
              · simp [hj]
            · rfl
          right_inv := fun ⟨p1, p21, p221, p222⟩ ↦ by
            refine Prod.ext (funext fun a ↦ ?_)
              (Prod.ext (funext fun a ↦ ?_) (Prod.ext (funext fun j ↦ ?_) rfl))
            · simp
            · have hnot : ¬ (a.1 : ℕ) < M := not_lt.mpr a.2
              simp [hnot]
            · simp [j.2] }
      have hcard_eq : Fintype.card (DownwardRand n k) =
          Fintype.card (Fin M → (Fin n → Bool)) * Fintype.card RestType := by
        rw [Fintype.card_congr splitR, Fintype.card_prod]
      let S_cur := S.1.filter fun z ↦ mask z = true
      let T_cur := T.1.filter fun z ↦ mask z = true
      -- Define `badZ : Finset (Fin M → Fin n → Bool)` (phase fails).
      let badZ : Finset (Fin M → (Fin n → Bool)) := Finset.univ.filter fun Z ↦
        if s ≤ t then
          (¬ ∃ a : Fin M, ∀ x ∈ S_cur, Z a x = true) ∨
          (∃ a : Fin M, (∀ x ∈ S_cur, Z a x = true) ∧
            (∀ b : Fin M, b < a → ¬ ∀ x ∈ S_cur, Z b x = true) ∧
            3 * t < 4 * (T_cur.filter (fun y ↦ Z a y = true)).card)
        else
          (¬ ∃ a : Fin M, ∀ y ∈ T_cur, Z a y = true) ∨
          (∃ a : Fin M, (∀ y ∈ T_cur, Z a y = true) ∧
            (∀ b : Fin M, b < a → ¬ ∀ y ∈ T_cur, Z b y = true) ∧
            3 * s < 4 * (S_cur.filter (fun x ↦ Z a x = true)).card)
      have hbadZ_prob : (badZ.card : ℝ) / ((2 : ℝ) ^ n) ^ M ≤
          Real.exp (-((s + t + 4 : ℕ) : ℝ)) +
            ((16 : ℝ) / 27) ^ (3 * ((s + t : ℝ) / 2) / 16) := by
        by_cases hst : s ≤ t
        · have hM_val : M = (s + t + 4) * 2 ^ s := by simp [M, min_eq_left hst]
          have hsub : badZ ⊆
              (Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦
                ¬ ∃ a : Fin M, ∀ x ∈ S_cur, Z a x = true) ∪
              (Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦
                ∃ a : Fin M, (∀ x ∈ S_cur, Z a x = true) ∧
                  (∀ b : Fin M, b < a → ¬ ∀ x ∈ S_cur, Z b x = true) ∧
                  3 * t < 4 * (T_cur.filter (fun y ↦ Z a y = true)).card) := by
            intro Z hZ
            simp only [badZ, Finset.mem_filter, Finset.mem_univ, true_and, hst, ↓reduceIte] at hZ
            simpa [Finset.mem_union, Finset.mem_filter] using hZ
          have hcard_u : (badZ.card : ℝ) ≤
              ((Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦
                ¬ ∃ a : Fin M, ∀ x ∈ S_cur, Z a x = true).card : ℝ) +
              ((Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦
                ∃ a : Fin M, (∀ x ∈ S_cur, Z a x = true) ∧
                  (∀ b : Fin M, b < a → ¬ ∀ x ∈ S_cur, Z b x = true) ∧
                  3 * t < 4 * (T_cur.filter (fun y ↦ Z a y = true)).card).card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hm1 := phase_miss_prob_le S_cur hS (M := M)
          have hm2 := phase_heavy_prob_le S_cur T_cur hT hdisj (M := M)
          have hexp_eq : -((M : ℝ) * (2 : ℝ) ^ (-(s : ℤ))) = -((s + t + 4 : ℕ) : ℝ) := by
            rw [hM_val, zpow_neg]
            push_cast
            have : (2 : ℝ) ^ s ≠ 0 := by positivity
            change -(((s : ℝ) + (t : ℝ) + 4) * (2 : ℝ) ^ s * ((2 : ℝ) ^ (s : ℤ))⁻¹) = _
            rw [zpow_natCast]
            field_simp
          have hmon : ((16 : ℝ) / 27) ^ (3 * (t : ℝ) / 16) ≤
              ((16 : ℝ) / 27) ^ (3 * ((s + t : ℝ) / 2) / 16) := by
            refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
            have : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
            linarith
          rw [add_div]
          calc (badZ.card : ℝ) / ((2 : ℝ) ^ n) ^ M
              ≤ (_ + _) / ((2 : ℝ) ^ n) ^ M :=
                div_le_div_of_nonneg_right hcard_u (by positivity)
            _ = _ / ((2 : ℝ) ^ n) ^ M + _ / ((2 : ℝ) ^ n) ^ M := add_div _ _ _
            _ ≤ Real.exp (-((M : ℝ) * (2 : ℝ) ^ (-(s : ℤ)))) +
                ((16 : ℝ) / 27) ^ (3 * (t : ℝ) / 16) := add_le_add hm1 hm2
            _ ≤ Real.exp (-((s + t + 4 : ℕ) : ℝ)) +
                ((16 : ℝ) / 27) ^ (3 * ((s + t : ℝ) / 2) / 16) :=
                add_le_add (by rw [hexp_eq]) hmon
            _ = Real.exp (-((s + t + 4 : ℕ) : ℝ)) +
                ((16 : ℝ) / 27) ^ (3 * ((s : ℝ) / 2 + (t : ℝ) / 2) / 16) := by
                rw [add_div]
        · have hts : t < s := not_le.mp hst
          have hM_val : M = (s + t + 4) * 2 ^ t := by simp [M, min_eq_right hts.le]
          have hsub : badZ ⊆
              (Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦
                ¬ ∃ a : Fin M, ∀ y ∈ T_cur, Z a y = true) ∪
              (Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦
                ∃ a : Fin M, (∀ y ∈ T_cur, Z a y = true) ∧
                  (∀ b : Fin M, b < a → ¬ ∀ y ∈ T_cur, Z b y = true) ∧
                  3 * s < 4 * (S_cur.filter (fun x ↦ Z a x = true)).card) := by
            intro Z hZ
            simp only [badZ, Finset.mem_filter, Finset.mem_univ, true_and, hst, ↓reduceIte] at hZ
            simpa [Finset.mem_union, Finset.mem_filter] using hZ
          have hcard_u : (badZ.card : ℝ) ≤
              ((Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦
                ¬ ∃ a : Fin M, ∀ y ∈ T_cur, Z a y = true).card : ℝ) +
              ((Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦
                ∃ a : Fin M, (∀ y ∈ T_cur, Z a y = true) ∧
                  (∀ b : Fin M, b < a → ¬ ∀ y ∈ T_cur, Z b y = true) ∧
                  3 * s < 4 * (S_cur.filter (fun x ↦ Z a x = true)).card).card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hm1 := phase_miss_prob_le T_cur hT (M := M)
          have hm2 := phase_heavy_prob_le T_cur S_cur hS hdisj.symm (M := M)
          have hexp_eq : -((M : ℝ) * (2 : ℝ) ^ (-(t : ℤ))) = -((s + t + 4 : ℕ) : ℝ) := by
            rw [hM_val, zpow_neg]
            push_cast
            have : (2 : ℝ) ^ t ≠ 0 := by positivity
            change -(((s : ℝ) + (t : ℝ) + 4) * (2 : ℝ) ^ t * ((2 : ℝ) ^ (t : ℤ))⁻¹) = _
            rw [zpow_natCast]
            field_simp
          have hmon : ((16 : ℝ) / 27) ^ (3 * (s : ℝ) / 16) ≤
              ((16 : ℝ) / 27) ^ (3 * ((s + t : ℝ) / 2) / 16) := by
            refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
            have : (t : ℝ) < (s : ℝ) := by exact_mod_cast hts
            linarith
          calc (badZ.card : ℝ) / ((2 : ℝ) ^ n) ^ M
              ≤ (_ + _) / ((2 : ℝ) ^ n) ^ M :=
                div_le_div_of_nonneg_right hcard_u (by positivity)
            _ = _ / ((2 : ℝ) ^ n) ^ M + _ / ((2 : ℝ) ^ n) ^ M := add_div _ _ _
            _ ≤ Real.exp (-((M : ℝ) * (2 : ℝ) ^ (-(t : ℤ)))) +
                ((16 : ℝ) / 27) ^ (3 * (s : ℝ) / 16) := add_le_add hm1 hm2
            _ ≤ Real.exp (-((s + t + 4 : ℕ) : ℝ)) +
                ((16 : ℝ) / 27) ^ (3 * ((s + t : ℝ) / 2) / 16) :=
                add_le_add (by rw [hexp_eq]) hmon
      -- Map bad `r : DownwardRand n k` via `splitR` into `(Fin M → Fin n → Bool) × RestType`.
      let _ := Classical.decEq ((Fin M → (Fin n → Bool)) × RestType)
      let badR := Finset.univ.filter fun r : DownwardRand n k ↦
        (downwardTree n k r s t idx mask).reachLabel S T ≠ true
      have hbadR_eq : badR.card = ∑ Z : Fin M → (Fin n → Bool),
          (Finset.univ.filter fun rest : RestType ↦
            (downwardTree n k (splitR.symm (Z, rest)) s t idx mask).reachLabel S T ≠
              true).card := by
        have hmap : badR.card = (Finset.univ.filter fun p : (Fin M → (Fin n → Bool)) × RestType ↦
            (downwardTree n k (splitR.symm p) s t idx mask).reachLabel S T ≠ true).card := by
          refine Finset.card_bij (fun r _ ↦ splitR r) ?_ ?_ ?_
          · intro r hr
            simp only [badR, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            rwa [splitR.symm_apply_apply]
          · intro r₁ _ r₂ _ h; exact splitR.injective h
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            refine ⟨splitR.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              splitR.apply_symm_apply p⟩
            simpa [badR] using hp
        have hbi : (Finset.univ.filter fun p : (Fin M → (Fin n → Bool)) × RestType ↦
            (downwardTree n k (splitR.symm p) s t idx mask).reachLabel S T ≠ true) =
            (Finset.univ : Finset (Fin M → (Fin n → Bool))).biUnion fun Z ↦
              (Finset.univ.filter fun rest : RestType ↦
                (downwardTree n k (splitR.symm (Z, rest)) s t idx mask).reachLabel S T ≠ true).map
                ⟨fun rest ↦ (Z, rest), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := by
          ext ⟨Z, rest⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_map]
          constructor
          · intro h
            exact ⟨Z, rest, h, rfl⟩
          · rintro ⟨a, a1, h1, h2⟩
            cases h2
            exact h1
        rw [hmap, hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun Z _ ↦ ?_
          rw [Finset.card_map]
        · intro Z₁ _ Z₂ _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          rintro ⟨_, _⟩ h1 h2
          simp only [Finset.mem_map] at h1 h2
          rcases h1 with ⟨_, _, h1e⟩
          rcases h2 with ⟨_, _, h2e⟩
          exact hne ((Prod.ext_iff.mp (h1e.trans h2e.symm)).1)
      have hbadR_eq' : badR.card = ∑ Z : Fin M → (Fin n → Bool),
          (Finset.univ.filter fun rest : RestType ↦
            (downwardTree n k (splitR.symm (Z, rest)) s t idx mask).reachLabel S T ≠ true).card :=
        hbadR_eq
      clear hbadR_eq
      have hterm_good : ∀ Z : Fin M → (Fin n → Bool), Z ∉ badZ →
          ((Finset.univ.filter fun rest : RestType ↦
            (downwardTree n k (splitR.symm (Z, rest)) s t idx mask).reachLabel S T ≠
              true).card : ℝ) ≤
            (tailErr (s + t) - (Real.exp (-((s + t + 4 : ℕ) : ℝ)) +
              ((16 : ℝ) / 27) ^ (3 * ((s + t : ℝ) / 2) / 16))) *
              (Fintype.card RestType : ℝ) := by
        intro Z hZnot
        let extZ : ℕ → (Fin n → Bool) := fun a ↦
          if ha : a < M then Z ⟨a, ha⟩ else fun _ ↦ false
        have hphase_eq : ∀ (rest : RestType) (a : ℕ) (ha : a < M),
            phaseTape n k (splitR.symm (Z, rest)) idx hidx_le a = Z ⟨a, ha⟩ := by
          intro rest a ha
          have ha_max : a < Mmax := lt_of_lt_of_le ha hM_le
          dsimp only [phaseTape]
          split_ifs with ha'
          · change (splitR.symm (Z, rest)).1 idxFin ⟨a, ha_max⟩ = Z ⟨a, ha⟩
            dsimp [splitR]
            simp [ha]
          · exact absurd ha_max ha'
        have hrec_step : ∃ s' t' mask', 8 * (s' + t') ≤ 7 * (s + t) ∧
            Disjoint (S.1.filter fun z ↦ mask' z = true)
              (T.1.filter fun z ↦ mask' z = true) ∧
            (S.1.filter fun z ↦ mask' z = true).card ≤ s' ∧
            (T.1.filter fun z ↦ mask' z = true).card ≤ t' ∧
            (∀ rest : RestType,
              (downwardTree n k (splitR.symm (Z, rest)) s t idx mask).reachLabel S T =
              (downwardTree n k (splitR.symm (Z, rest)) s' t' (idx + 1) mask').reachLabel S T) := by
          by_cases hst : s ≤ t
          · have hnot_bad : ¬ ((¬ ∃ a : Fin M, ∀ x ∈ S_cur, Z a x = true) ∨
                (∃ a : Fin M, (∀ x ∈ S_cur, Z a x = true) ∧
                  (∀ b : Fin M, b < a → ¬ ∀ x ∈ S_cur, Z b x = true) ∧
                  3 * t < 4 * (T_cur.filter (fun y ↦ Z a y = true)).card)) := by
              simpa [badZ, hst] using hZnot
            push Not at hnot_bad
            rcases hnot_bad.1 with ⟨a0, ha0⟩
            have ha_lt : firstSubsetIndex M extZ S_cur < M := by
              rw [firstSubsetIndex_lt_iff]
              exact ⟨a0.1, a0.2, fun x hx ↦ by simpa [extZ, a0.2] using ha0 x hx⟩
            let aIdx : Fin M := ⟨firstSubsetIndex M extZ S_cur, ha_lt⟩
            have haMin : ∀ b : Fin M, b < aIdx → ¬ ∀ x ∈ S_cur, Z b x = true := by
              intro b hb hbx
              have hex := (firstSubsetIndex_lt_iff extZ S_cur).mp ha_lt
              have hfe : firstSubsetIndex M extZ S_cur = Nat.find hex := by
                simp [firstSubsetIndex, hex]
              have hlt_find : b.1 < Nat.find hex := hfe ▸ hb
              exact Nat.find_min hex hlt_find ⟨b.2, fun x hx ↦ by simpa [extZ, b.2] using hbx x hx⟩
            have haSpec : ∀ x ∈ S_cur, Z aIdx x = true := fun x hx ↦ by
              simpa [extZ, ha_lt] using firstSubsetIndex_spec ha_lt x hx
            have hT'_le : 4 * (T_cur.filter (fun y ↦ Z aIdx y = true)).card ≤ 3 * t :=
              hnot_bad.2 aIdx haSpec (fun b hb ↦ by simpa using haMin b hb)
            set T' := T_cur.filter (fun y ↦ Z aIdx y = true)
            let mask' : Fin n → Bool := fun z ↦ mask z && Z aIdx z
            refine ⟨s, T'.card, mask', by omega, ?_, ?_, ?_, fun rest ↦ ?_⟩
            · exact Disjoint.mono
                (fun z hz ↦ by
                  simp only [Finset.mem_filter] at hz ⊢
                  exact ⟨hz.1, (Bool.and_eq_true _ _ |>.mp hz.2).1⟩)
                (fun z hz ↦ by
                  simp only [Finset.mem_filter] at hz ⊢
                  exact ⟨hz.1, (Bool.and_eq_true _ _ |>.mp hz.2).1⟩)
                hdisj
            · refine (Finset.card_le_card fun z hz ↦ ?_).trans hS
              simp only [Finset.mem_filter] at hz ⊢
              exact ⟨hz.1, (Bool.and_eq_true _ _ |>.mp hz.2).1⟩
            · refine le_of_eq ?_
              congr 1; ext y
              simp only [T', T_cur, mask', Finset.mem_filter, Bool.and_eq_true]
              tauto
            · rw [downwardTree]
              simp only [hrun, and_self, ↓reduceDIte, phaseTree_reachLabel_of_le _ _ hst]
              have hfsi : firstSubsetIndex M
                  (phaseTape n k (splitR.symm (Z, rest)) idx hidx_le) S_cur =
                  firstSubsetIndex M extZ S_cur := by
                have hex1 : ∃ a < M, ∀ x ∈ S_cur,
                    phaseTape n k (splitR.symm (Z, rest)) idx hidx_le a x = true :=
                  ⟨a0.1, a0.2, fun x hx ↦ by rw [hphase_eq rest a0.1 a0.2]; exact ha0 x hx⟩
                have hex2 : ∃ a < M, ∀ x ∈ S_cur, extZ a x = true :=
                  ⟨a0.1, a0.2, fun x hx ↦ by simpa [extZ, a0.2] using ha0 x hx⟩
                simp only [firstSubsetIndex, hex1, hex2, ↓reduceDIte]
                congr 1; ext a
                by_cases ha' : a < M
                · simp [ha', extZ, hphase_eq rest a ha']
                · simp [ha']
              have hM_val : (s + t + 4) * 2 ^ s = M := by simp [M, min_eq_left hst]
              rw [hM_val]
              change (if firstSubsetIndex M
                  (phaseTape n k (splitR.symm (Z, rest)) idx hidx_le) S_cur <
                    M then _ else false) = _
              rw [hfsi]
              simp only [ha_lt, ↓reduceIte]
              have hZ_a : phaseTape n k (splitR.symm (Z, rest)) idx hidx_le
                  (firstSubsetIndex M extZ S_cur) = Z aIdx :=
                hphase_eq rest _ ha_lt
              rw [hZ_a]
              have hT'_lt : s + T'.card < s + t := by omega
              change (if 4 * T'.card ≤ 3 * t then
                (if s + T'.card < s + t then
                  downwardTree n k (splitR.symm (Z, rest)) s T'.card (idx + 1) mask'
                else CommTree.leaf false).reachLabel S T else false) = _
              simp only [hT'_le, hT'_lt, ↓reduceIte]
          · have hts : t < s := not_le.mp hst
            have hnot_bad : ¬ ((¬ ∃ a : Fin M, ∀ y ∈ T_cur, Z a y = true) ∨
                (∃ a : Fin M, (∀ y ∈ T_cur, Z a y = true) ∧
                  (∀ b : Fin M, b < a → ¬ ∀ y ∈ T_cur, Z b y = true) ∧
                  3 * s < 4 * (S_cur.filter (fun x ↦ Z a x = true)).card)) := by
              simpa [badZ, hst] using hZnot
            push Not at hnot_bad
            rcases hnot_bad.1 with ⟨a0, ha0⟩
            have ha_lt : firstSubsetIndex M extZ T_cur < M := by
              rw [firstSubsetIndex_lt_iff]
              exact ⟨a0.1, a0.2, fun y hy ↦ by simpa [extZ, a0.2] using ha0 y hy⟩
            let aIdx : Fin M := ⟨firstSubsetIndex M extZ T_cur, ha_lt⟩
            have haMin : ∀ b : Fin M, b < aIdx → ¬ ∀ y ∈ T_cur, Z b y = true := by
              intro b hb hby
              have hex := (firstSubsetIndex_lt_iff extZ T_cur).mp ha_lt
              have hfe : firstSubsetIndex M extZ T_cur = Nat.find hex := by
                simp [firstSubsetIndex, hex]
              have hlt_find : b.1 < Nat.find hex := hfe ▸ hb
              exact Nat.find_min hex hlt_find ⟨b.2, fun y hy ↦ by simpa [extZ, b.2] using hby y hy⟩
            have haSpec : ∀ y ∈ T_cur, Z aIdx y = true := fun y hy ↦ by
              simpa [extZ, ha_lt] using firstSubsetIndex_spec ha_lt y hy
            have hS'_le : 4 * (S_cur.filter (fun x ↦ Z aIdx x = true)).card ≤ 3 * s :=
              hnot_bad.2 aIdx haSpec (fun b hb ↦ by simpa using haMin b hb)
            set S' := S_cur.filter (fun x ↦ Z aIdx x = true)
            let mask' : Fin n → Bool := fun z ↦ mask z && Z aIdx z
            refine ⟨S'.card, t, mask', by omega, ?_, ?_, ?_, fun rest ↦ ?_⟩
            · exact Disjoint.mono
                (fun z hz ↦ by
                  simp only [Finset.mem_filter] at hz ⊢
                  exact ⟨hz.1, (Bool.and_eq_true _ _ |>.mp hz.2).1⟩)
                (fun z hz ↦ by
                  simp only [Finset.mem_filter] at hz ⊢
                  exact ⟨hz.1, (Bool.and_eq_true _ _ |>.mp hz.2).1⟩)
                hdisj
            · refine le_of_eq ?_
              congr 1; ext x
              simp only [S', S_cur, mask', Finset.mem_filter, Bool.and_eq_true]
              tauto
            · refine (Finset.card_le_card fun z hz ↦ ?_).trans hT
              simp only [Finset.mem_filter] at hz ⊢
              exact ⟨hz.1, (Bool.and_eq_true _ _ |>.mp hz.2).1⟩
            · rw [downwardTree]
              simp only [hrun, and_self, ↓reduceDIte, phaseTree_reachLabel_of_gt _ _ hts]
              have hfsi : firstSubsetIndex M
                  (phaseTape n k (splitR.symm (Z, rest)) idx hidx_le) T_cur =
                  firstSubsetIndex M extZ T_cur := by
                have hex1 : ∃ a < M, ∀ y ∈ T_cur,
                    phaseTape n k (splitR.symm (Z, rest)) idx hidx_le a y = true :=
                  ⟨a0.1, a0.2, fun y hy ↦ by rw [hphase_eq rest a0.1 a0.2]; exact ha0 y hy⟩
                have hex2 : ∃ a < M, ∀ y ∈ T_cur, extZ a y = true :=
                  ⟨a0.1, a0.2, fun y hy ↦ by simpa [extZ, a0.2] using ha0 y hy⟩
                simp only [firstSubsetIndex, hex1, hex2, ↓reduceDIte]
                congr 1; ext a
                by_cases ha' : a < M
                · simp [ha', extZ, hphase_eq rest a ha']
                · simp [ha']
              have hM_val : (s + t + 4) * 2 ^ t = M := by simp [M, min_eq_right hts.le]
              rw [hM_val]
              change (if firstSubsetIndex M
                  (phaseTape n k (splitR.symm (Z, rest)) idx hidx_le) T_cur <
                    M then _ else false) = _
              rw [hfsi]
              simp only [ha_lt, ↓reduceIte]
              have hZ_a : phaseTape n k (splitR.symm (Z, rest)) idx hidx_le
                  (firstSubsetIndex M extZ T_cur) = Z aIdx :=
                hphase_eq rest _ ha_lt
              rw [hZ_a]
              have hS'_lt : S'.card + t < s + t := by omega
              change (if 4 * S'.card ≤ 3 * s then
                (if S'.card + t < s + t then
                  downwardTree n k (splitR.symm (Z, rest)) S'.card t (idx + 1) mask'
                else CommTree.leaf false).reachLabel S T else false) = _
              simp only [hS'_le, hS'_lt, ↓reduceIte]
        rcases hrec_step with ⟨s', t', mask', h8, hdisj', hS', hT', hreach⟩
        have hm' : s' + t' < m := by omega
        have hinv' : s' + t' + 8 * (idx + 1) ≤ 2 * k := by omega
        have hih := ih (s' + t') hm' s' t' (idx + 1) mask' hdisj' hS' hT' hinv' rfl
        -- Relate `RestType` error filter to `DownwardRand n k` error filter.
        have hindep : ∀ Z' : Fin M → (Fin n → Bool), ∀ rest : RestType,
            downwardTree n k (splitR.symm (Z', rest)) s' t' (idx + 1) mask' =
            downwardTree n k (splitR.symm (Z, rest)) s' t' (idx + 1) mask' := by
          intro Z' rest
          refine downwardTree_eq_of_eq_ge n k _ _ s' t' (idx + 1) mask' (fun j hj ↦ ?_) rfl
          have hj_ne : j ≠ idxFin := fun heq ↦ by
            have := congr_arg Fin.val heq
            dsimp [idxFin] at this
            omega
          simp [splitR, hj_ne]
        have hprod_eq : (Finset.univ.filter fun r : DownwardRand n k ↦
            (downwardTree n k r s' t' (idx + 1) mask').reachLabel S T ≠ true).card =
            Fintype.card (Fin M → (Fin n → Bool)) *
              (Finset.univ.filter fun rest : RestType ↦
                (downwardTree n k (splitR.symm (Z, rest)) s' t' (idx + 1) mask').reachLabel S T ≠
                  true).card := by
          have h1 : (Finset.univ.filter fun r : DownwardRand n k ↦
              (downwardTree n k r s' t' (idx + 1) mask').reachLabel S T ≠ true).card =
              (Finset.univ.filter fun p : (Fin M → (Fin n → Bool)) × RestType ↦
                (downwardTree n k (splitR.symm (Z, p.2)) s' t' (idx + 1) mask').reachLabel S T ≠
                  true).card := by
            refine Finset.card_bij (fun r _ ↦ splitR r) ?_ ?_ ?_
            · intro r hr
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
              rw [← hindep (splitR r).1 (splitR r).2, splitR.symm_apply_apply]
              exact hr
            · intro r₁ _ r₂ _ h; exact splitR.injective h
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              refine ⟨splitR.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                splitR.apply_symm_apply p⟩
              simpa [hindep p.1 p.2] using hp
          rw [h1]
          have h2 : (Finset.univ.filter fun p : (Fin M → (Fin n → Bool)) × RestType ↦
              (downwardTree n k (splitR.symm (Z, p.2)) s' t' (idx + 1) mask').reachLabel S T ≠
                true) =
              (Finset.univ : Finset (Fin M → (Fin n → Bool))) ×ˢ
                (Finset.univ.filter fun rest : RestType ↦
                  (downwardTree n k (splitR.symm (Z, rest)) s' t' (idx + 1) mask').reachLabel S T ≠
                    true) := by
            ext ⟨_, _⟩; simp
          rw [h2, Finset.card_product, Finset.card_univ]
        have hrest_le : ((Finset.univ.filter fun rest : RestType ↦
            (downwardTree n k (splitR.symm (Z, rest)) s' t' (idx + 1) mask').reachLabel S T ≠
              true).card : ℝ) ≤ tailErr (s' + t') * (Fintype.card RestType : ℝ) := by
          rw [hprod_eq, hcard_eq, Nat.cast_mul, Nat.cast_mul,
            mul_div_mul_left _ _ (by positivity)] at hih
          exact (div_le_iff₀ (by positivity)).mp hih
        have hfilt_eq : (Finset.univ.filter fun rest : RestType ↦
            (downwardTree n k (splitR.symm (Z, rest)) s t idx mask).reachLabel S T ≠ true) =
            (Finset.univ.filter fun rest : RestType ↦
              (downwardTree n k (splitR.symm (Z, rest)) s' t' (idx + 1) mask').reachLabel S T ≠
                true) := by
          ext rest; simp [hreach rest]
        rw [hfilt_eq]
        have hstep := tailErr_step hm_ge h8
        push_cast at hstep ⊢
        exact hrest_le.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
      -- Combine bad Z and good Z sums!
      have hbadR_le : (badR.card : ℝ) ≤
          (badZ.card : ℝ) * (Fintype.card RestType : ℝ) +
          ((Fintype.card (Fin M → (Fin n → Bool)) : ℝ) - (badZ.card : ℝ)) *
            ((tailErr (s + t) - (Real.exp (-((s + t + 4 : ℕ) : ℝ)) +
              ((16 : ℝ) / 27) ^ (3 * ((s + t : ℝ) / 2) / 16))) *
              (Fintype.card RestType : ℝ)) := by
        rw [hbadR_eq',
          ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun Z ↦ Z ∈ badZ),
          Nat.cast_add]
        refine add_le_add ?_ ?_
        · rw [Nat.cast_sum]
          have hb_eq : (Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦ Z ∈ badZ) = badZ := by
            ext Z; simp
          rw [hb_eq]
          have h1 : ∑ Z ∈ badZ,
              ((Finset.univ.filter fun rest : RestType ↦
                (downwardTree n k (splitR.symm (Z, rest)) s t idx mask).reachLabel S T ≠
                  true).card : ℝ) ≤
              ∑ _Z ∈ badZ, (Fintype.card RestType : ℝ) := by
            refine Finset.sum_le_sum fun Z _ ↦ ?_
            exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)
          rw [Finset.sum_const, nsmul_eq_mul] at h1
          exact h1
        · rw [Nat.cast_sum]
          have h2 : ∑ Z ∈ Finset.univ.filter (fun Z ↦ ¬ Z ∈ badZ),
              ((Finset.univ.filter fun rest : RestType ↦
                (downwardTree n k (splitR.symm (Z, rest)) s t idx mask).reachLabel S T ≠
                  true).card : ℝ) ≤
              ∑ _Z ∈ Finset.univ.filter (fun Z ↦ ¬ Z ∈ badZ),
                ((tailErr (s + t) - (Real.exp (-((s + t + 4 : ℕ) : ℝ)) +
                  ((16 : ℝ) / 27) ^ (3 * ((s + t : ℝ) / 2) / 16))) *
                  (Fintype.card RestType : ℝ)) :=
            Finset.sum_le_sum fun Z hZ ↦ hterm_good Z (Finset.mem_filter.mp hZ).2
          rw [Finset.sum_const, nsmul_eq_mul] at h2
          have hc : (Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦ ¬ Z ∈ badZ).card =
              Fintype.card (Fin M → (Fin n → Bool)) - badZ.card := by
            have := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin M → (Fin n → Bool)))) (p := fun Z ↦ Z ∈ badZ)
            rw [Finset.card_univ] at this
            have hb : (Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦ Z ∈ badZ) = badZ := by
              ext Z; simp
            rw [hb] at this
            omega
          rw [hc, Nat.cast_sub (by
            calc badZ.card ≤ (Finset.univ : Finset (Fin M → (Fin n → Bool))).card :=
                  Finset.card_le_univ _
              _ = Fintype.card (Fin M → (Fin n → Bool)) := Finset.card_univ)] at h2
          exact h2
      have hcardM : (Fintype.card (Fin M → (Fin n → Bool)) : ℝ) = ((2 : ℝ) ^ n) ^ M := by
        simp [Fintype.card_bool, Fintype.card_fin]
      have hsub_nonneg : 0 ≤ tailErr (s + t) - (Real.exp (-((s + t + 4 : ℕ) : ℝ)) +
          ((16 : ℝ) / 27) ^ (3 * ((s + t : ℝ) / 2) / 16)) := by
        have hstep := tailErr_step hm_ge (by omega : 8 * 0 ≤ 7 * (s + t))
        push_cast at hstep ⊢
        have h0 : 0 ≤ tailErr 0 := by
          unfold tailErr; simp only [Nat.ofNat_pos, ↓reduceIte]; positivity
        linarith
      have hbadZ_le : (badZ.card : ℝ) ≤
          (Real.exp (-((s + t + 4 : ℕ) : ℝ)) +
            ((16 : ℝ) / 27) ^ (3 * ((s + t : ℝ) / 2) / 16)) * ((2 : ℝ) ^ n) ^ M := by
        rw [← div_le_iff₀ (by positivity)]
        exact hbadZ_prob
      have hfinal : (badR.card : ℝ) ≤
          tailErr (s + t) * (((2 : ℝ) ^ n) ^ M * (Fintype.card RestType : ℝ)) := by
        set b : ℝ := (badZ.card : ℝ)
        set N : ℝ := ((2 : ℝ) ^ n) ^ M
        set Rcard : ℝ := (Fintype.card RestType : ℝ)
        set p : ℝ := Real.exp (-((s + t + 4 : ℕ) : ℝ)) +
          ((16 : ℝ) / 27) ^ (3 * ((s + t : ℝ) / 2) / 16)
        set Tval : ℝ := tailErr (s + t)
        have hR0 : 0 ≤ Rcard := Nat.cast_nonneg _
        have hN0 : 0 ≤ N := by positivity
        have hp0 : 0 ≤ p := by positivity
        have hT1 : Tval ≤ 1 := (tailErr_lt_third (s + t)).trans (by norm_num)
        have hle1 : (badR.card : ℝ) ≤ b * Rcard + (N - b) * ((Tval - p) * Rcard) := by
          simpa [hcardM] using hbadR_le
        have hle2 : b * (1 - (Tval - p)) ≤ p * N * (1 - (Tval - p)) :=
          mul_le_mul_of_nonneg_right hbadZ_le (by linarith)
        have hsq : 0 ≤ p * (Tval - p) := mul_nonneg hp0 hsub_nonneg
        nlinarith [mul_nonneg hN0 hR0]
      rw [hsum] at hfinal
      change (badR.card : ℝ) / (Fintype.card (DownwardRand n k) : ℝ) ≤ tailErr m
      rw [hcard_eq, Nat.cast_mul, hcardM]
      exact (div_le_iff₀ (by positivity)).mpr hfinal

/-- Public-coin protocol for `disjK n k` achieving `O(k)` worst-case communication and
error at most `1 / 3` (**Theorem 1.3**). -/
@[expose] def downwardProtocol (n k : ℕ) :
    PublicCoinProtocol (KSubset n k) (KSubset n k) Bool where
  R := DownwardRand n k
  tree r := downwardTree n k r k k 0 (fun _ ↦ true)

/-- **Theorem 1.3** (Håstad–Wigderson 2007): In the model of common randomness,
$R(\mathrm{DISJ}^n_k) = O(k)$ for all $n, k$. -/
theorem thm_1_3 : ∃ C : ℕ, ∀ n k : ℕ,
    ∃ P : PublicCoinProtocol (KSubset n k) (KSubset n k) Bool,
      P.worstCost ≤ C * (k + 1) ∧ P.ComputesWithError (disjK n k) (1 / 3) := by
  refine ⟨44 + 4 * 2 ^ 64, fun n k ↦ ⟨downwardProtocol n k, ?_, ?_⟩⟩
  · unfold PublicCoinProtocol.worstCost downwardProtocol
    refine Finset.sup_le fun r _ ↦ ?_
    exact (downwardTree_depth_le n k r k k 0 _).trans (by omega)
  · intro S T
    by_cases hdisj : Disjoint S.1 T.1
    · have hprob := downwardTree_errorProb_le n k k k 0 (fun _ ↦ true) S T
        (by simpa using hdisj) (by simp [S.2]) (by simp [T.2]) (by omega)
      unfold PublicCoinProtocol.errorProb PublicCoinProtocol.errorCount downwardProtocol
      have htrue : disjK n k (S, T) = true := (disjK_eq_true_iff n k S T).mpr hdisj
      rw [htrue]
      exact hprob.trans (tailErr_lt_third (k + k))
    · unfold PublicCoinProtocol.errorProb PublicCoinProtocol.errorCount downwardProtocol
      have h0 : (Finset.univ.filter fun r : DownwardRand n k ↦
          (downwardTree n k r k k 0 (fun _ ↦ true)).reachLabel S T ≠
            disjK n k (S, T)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r _
        simp only [ne_eq, not_not]
        rw [downwardTree_reachLabel_of_not_disjoint n k r k k 0 _ S T (by simpa using hdisj)]
        simp [disjK, hdisj]
      rw [h0, Nat.cast_zero, zero_div]
      norm_num

end Papers.toc_v003a011
