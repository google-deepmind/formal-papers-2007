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

public import Papers.toc_v003a011.Model
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Section 3: Simultaneous Public-Coin Protocol for `DISJ^n_k`

Formalizes **Theorem 3.1** of Håstad and Wigderson (2007): a simultaneous public-coin protocol
for $\mathrm{DISJ}^n_k$ with communication cost $O(2^{2k})$ and error probability at most $1/3$.
-/

public section

namespace Papers.toc_v003a011

open CommunicationComplexity

/-! ### Simultaneous Protocol Construction -/

/-- Simultaneous public-coin protocol for `disjK n k` using `t` independent random subsets
`Z : Fin t → Fin n → Bool`: Alice sends `a_i = decide (∀ x ∈ S, Z i x = true)`, Bob sends
`b_i = decide (∀ y ∈ T, Z i y = false)`, and the referee outputs `true` iff `∃ i, a_i ∧ b_i`. -/
@[expose] def simultaneousDisjProtocol (n k t : ℕ) :
    SimultaneousProtocol (KSubset n k) (KSubset n k) Bool where
  R := Fin t → (Fin n → Bool)
  cA := t
  cB := t
  aliceMsg S Z i := decide (∀ x ∈ S.1, Z i x = true)
  bobMsg T Z i := decide (∀ y ∈ T.1, Z i y = false)
  referee a b := decide (∃ i : Fin t, a i = true ∧ b i = true)

lemma simultaneousDisjProtocol_run (n k t : ℕ) (S T : KSubset n k)
    (Z : Fin t → (Fin n → Bool)) :
    (simultaneousDisjProtocol n k t).run S T Z =
      decide (∃ i : Fin t, (∀ x ∈ S.1, Z i x = true) ∧ (∀ y ∈ T.1, Z i y = false)) := by
  simp [SimultaneousProtocol.run, simultaneousDisjProtocol]

lemma simultaneousDisjProtocol_toPublicCoin_reachLabel (n k t : ℕ) (S T : KSubset n k)
    (Z : Fin t → (Fin n → Bool)) :
    ((simultaneousDisjProtocol n k t).toPublicCoin.tree Z).reachLabel S T =
      (simultaneousDisjProtocol n k t).run S T Z := by
  simp [SimultaneousProtocol.toPublicCoin, CommTree.reachLabel_ofAliceBits,
    CommTree.reachLabel_ofBobBits, SimultaneousProtocol.run]

lemma simultaneousDisjProtocol_worstCost (n k t : ℕ) :
    (simultaneousDisjProtocol n k t).toPublicCoin.worstCost ≤ 2 * t := by
  unfold PublicCoinProtocol.worstCost
  refine Finset.sup_le fun Z _ ↦ ?_
  have h1 : ∀ (m : ℕ) (f : KSubset n k → Fin m → Bool)
      (cont : (Fin m → Bool) → CommTree (KSubset n k) (KSubset n k) Bool),
      (∀ bs, (cont bs).depth ≤ t) → (CommTree.ofAliceBits m f cont).depth ≤ m + t := by
    intro m
    induction m with
    | zero =>
      intro f cont hcont
      simpa using hcont Fin.elim0
    | succ m ih =>
      intro f cont hcont
      simp only [CommTree.ofAliceBits_succ, CommTree.depth]
      have h0 := ih (fun x ↦ Fin.tail (f x)) (fun bs ↦ cont (Fin.cons false bs))
        (fun bs ↦ hcont _)
      have h1 := ih (fun x ↦ Fin.tail (f x)) (fun bs ↦ cont (Fin.cons true bs))
        (fun bs ↦ hcont _)
      omega
  have h2 : ∀ (m : ℕ) (g : KSubset n k → Fin m → Bool)
      (cont : (Fin m → Bool) → CommTree (KSubset n k) (KSubset n k) Bool),
      (∀ bs, (cont bs).depth = 0) → (CommTree.ofBobBits m g cont).depth ≤ m := by
    intro m
    induction m with
    | zero =>
      intro g cont hcont
      simp [hcont]
    | succ m ih =>
      intro g cont hcont
      simp only [CommTree.ofBobBits_succ, CommTree.depth]
      have h0 := ih (fun y ↦ Fin.tail (g y)) (fun bs ↦ cont (Fin.cons false bs))
        (fun bs ↦ hcont _)
      have h1 := ih (fun y ↦ Fin.tail (g y)) (fun bs ↦ cont (Fin.cons true bs))
        (fun bs ↦ hcont _)
      omega
  have halice := h1 t (fun S ↦ (simultaneousDisjProtocol n k t).aliceMsg S Z)
    (fun a ↦ CommTree.ofBobBits t (fun T ↦ (simultaneousDisjProtocol n k t).bobMsg T Z)
      fun b ↦ CommTree.leaf ((simultaneousDisjProtocol n k t).referee a b))
    (fun a ↦ h2 t _ _ (fun _ ↦ rfl))
  dsimp [SimultaneousProtocol.toPublicCoin] at *
  change (CommTree.ofAliceBits t (fun S ↦ (simultaneousDisjProtocol n k t).aliceMsg S Z)
    fun a ↦ CommTree.ofBobBits t (fun T ↦ (simultaneousDisjProtocol n k t).bobMsg T Z)
      fun b ↦ CommTree.leaf ((simultaneousDisjProtocol n k t).referee a b)).depth ≤ 2 * t
  omega

/-! ### Error Analysis for Theorem 3.1 -/

/-- When `S` and `T` intersect, the simultaneous protocol never errs. -/
lemma simultaneousDisjProtocol_errorCount_of_not_disjoint (n k t : ℕ) (S T : KSubset n k)
    (h : ¬ Disjoint S.1 T.1) :
    (simultaneousDisjProtocol n k t).toPublicCoin.errorCount (disjK n k) S T = 0 := by
  unfold PublicCoinProtocol.errorCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro Z _
  simp only [ne_eq, not_not]
  let Z' : Fin t → (Fin n → Bool) := Z
  change ((simultaneousDisjProtocol n k t).toPublicCoin.tree Z').reachLabel S T = disjK n k (S, T)
  rw [simultaneousDisjProtocol_toPublicCoin_reachLabel, simultaneousDisjProtocol_run, disjK]
  rw [decide_eq_false h, decide_eq_false_iff_not]
  rintro ⟨i, hS, hT⟩
  rw [Finset.not_disjoint_iff] at h
  rcases h with ⟨x, hxS, hxT⟩
  have h1 := hS x hxS
  have h2 := hT x hxT
  simp_all

/-- Counting single-coordinate witnesses: for disjoint `S, T ⊆ Fin n` with `|S| = |T| = k`,
the number of `z : Fin n → Bool` with `∀ x ∈ S, z x = true` and `∀ y ∈ T, z y = false` is
`2 ^ (n - 2 * k)`. -/
private lemma card_good_subset (n k : ℕ) (S T : KSubset n k) (hdisj : Disjoint S.1 T.1) :
    (Finset.univ.filter fun z : Fin n → Bool ↦
      (∀ x ∈ S.1, z x = true) ∧ (∀ y ∈ T.1, z y = false)).card = 2 ^ (n - 2 * k) := by
  have h2k : S.1.card + T.1.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (S.1 ∪ T.1).card_le_univ.trans_eq (Fintype.card_fin n)
  have hcard : (Finset.univ \ (S.1 ∪ T.1)).card = n - 2 * k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisj, S.2, T.2]
    omega
  let U : Finset (Fin n) := Finset.univ \ (S.1 ∪ T.1)
  have heq : (Finset.univ.filter fun z : Fin n → Bool ↦
      (∀ x ∈ S.1, z x = true) ∧ (∀ y ∈ T.1, z y = false)) =
      (Finset.univ : Finset (U → Bool)).image (fun g (x : Fin n) ↦
        if hx : x ∈ U then g ⟨x, hx⟩ else decide (x ∈ S.1)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hS, hT⟩
      refine ⟨fun u ↦ z u.1, ?_⟩
      ext x
      by_cases hxU : x ∈ U
      · simp [hxU]
      · simp only [hxU, ↓reduceDIte]
        have hxST : x ∈ S.1 ∪ T.1 := by
          have : x ∈ Finset.univ ∧ x ∉ S.1 ∪ T.1 → False := fun h ↦ hxU (Finset.mem_sdiff.mpr h)
          exact not_not.mp fun hnot ↦ this ⟨Finset.mem_univ x, hnot⟩
        rcases Finset.mem_union.mp hxST with hxS | hxT
        · simp [hxS, hS x hxS]
        · have hxnS : x ∉ S.1 := Finset.disjoint_right.mp hdisj hxT
          simp [hxnS, hT x hxT]
    · rintro ⟨g, rfl⟩
      refine ⟨fun x hxS ↦ ?_, fun y hyT ↦ ?_⟩
      · have hxnU : x ∉ U := by simp [U, hxS]
        simp [hxnU, hxS]
      · have hynU : y ∉ U := by simp [U, hyT]
        have hynS : y ∉ S.1 := Finset.disjoint_right.mp hdisj hyT
        simp [hynU, hynS]
  rw [heq, Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    change 2 ^ U.card = 2 ^ (n - 2 * k)
    rw [hcard]
  · intro g₁ g₂ h
    ext ⟨x, hx⟩
    have := congr_fun h x
    simpa [hx] using this

/-- When `S` and `T` are disjoint, the error probability is at most `(1 - 2 ^ (-2k)) ^ t`. -/
lemma simultaneousDisjProtocol_errorProb_of_disjoint (n k t : ℕ) (S T : KSubset n k)
    (hdisj : Disjoint S.1 T.1) :
    (simultaneousDisjProtocol n k t).toPublicCoin.errorProb (disjK n k) S T ≤
      (1 - (2 : ℝ) ^ (-(2 * k : ℤ))) ^ t := by
  have h2k : 2 * k ≤ n := by
    have := (S.1 ∪ T.1).card_le_univ.trans_eq (Fintype.card_fin n)
    rw [Finset.card_union_of_disjoint hdisj, S.2, T.2] at this
    omega
  let badSingle : Finset (Fin n → Bool) :=
    Finset.univ.filter fun z ↦ ¬ ((∀ x ∈ S.1, z x = true) ∧ (∀ y ∈ T.1, z y = false))
  have hbadCard : badSingle.card = 2 ^ n - 2 ^ (n - 2 * k) := by
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n → Bool)))
      (p := fun z ↦ (∀ x ∈ S.1, z x = true) ∧ (∀ y ∈ T.1, z y = false))
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      card_good_subset n k S T hdisj] at hcomp
    have : badSingle.card = (Finset.univ.filter fun z : Fin n → Bool ↦
        ¬ ((∀ x ∈ S.1, z x = true) ∧ (∀ y ∈ T.1, z y = false))).card := rfl
    omega
  have herrEq : (simultaneousDisjProtocol n k t).toPublicCoin.errorCount (disjK n k) S T =
      badSingle.card ^ t := by
    unfold PublicCoinProtocol.errorCount
    have hfilt : (Finset.univ.filter fun Z : Fin t → (Fin n → Bool) ↦
        ((simultaneousDisjProtocol n k t).toPublicCoin.tree Z).reachLabel S T ≠
          disjK n k (S, T)) =
        (Fintype.piFinset fun _ : Fin t ↦ badSingle) := by
      ext Z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, badSingle,
        simultaneousDisjProtocol_toPublicCoin_reachLabel, simultaneousDisjProtocol_run, disjK,
        decide_eq_true hdisj, ne_eq, decide_eq_true_eq, not_exists]
    change (Finset.univ.filter fun Z : Fin t → (Fin n → Bool) ↦
        ((simultaneousDisjProtocol n k t).toPublicCoin.tree Z).reachLabel S T ≠
          disjK n k (S, T)).card = badSingle.card ^ t
    rw [hfilt, Fintype.card_piFinset]
    simp
  unfold PublicCoinProtocol.errorProb
  rw [herrEq, hbadCard]
  have hcardR : (Fintype.card (simultaneousDisjProtocol n k t).toPublicCoin.R : ℝ) =
      ((2 : ℝ) ^ n) ^ t := by
    change (Fintype.card (Fin t → (Fin n → Bool)) : ℝ) = ((2 : ℝ) ^ n) ^ t
    simp [Fintype.card_bool, Fintype.card_fin]
  rw [hcardR, Nat.cast_pow, ← div_pow]
  refine pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (by positivity)) ?_ t
  have hle : 2 ^ (n - 2 * k) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [Nat.cast_sub hle, sub_div]
  push_cast
  rw [div_self (by positivity)]
  have hpow : ((2 : ℝ) ^ (n - 2 * k)) / (2 : ℝ) ^ n = (2 : ℝ) ^ (-(2 * k : ℤ)) := by
    have hn : (n : ℤ) - (2 * k : ℤ) = ((n - 2 * k : ℕ) : ℤ) := by omega
    rw [← zpow_natCast (2 : ℝ) (n - 2 * k), ← zpow_natCast (2 : ℝ) n, ← zpow_sub₀ (by norm_num)]
    congr 1
    omega
  rw [hpow]

/-- **Theorem 3.1** (Håstad–Wigderson 2007): In the common randomness model, there is a
simultaneous protocol for `DISJ^n_k` with communication cost at most `4 * 2 ^ (2 * k)` (i.e.
`O(2 ^ (2 * k))`) and error probability at most `1 / 3` on every pair of `k`-subsets. -/
theorem thm_3_1 (n k : ℕ) :
    ∃ P : SimultaneousProtocol (KSubset n k) (KSubset n k) Bool,
      P.cA + P.cB ≤ 4 * 2 ^ (2 * k) ∧
        P.toPublicCoin.worstCost ≤ 4 * 2 ^ (2 * k) ∧
        P.toPublicCoin.ComputesWithError (disjK n k) (1 / 3) := by
  let t : ℕ := 2 * 2 ^ (2 * k)
  refine ⟨simultaneousDisjProtocol n k t, ?_, ?_, ?_⟩
  · dsimp [simultaneousDisjProtocol, t]; omega
  · exact (simultaneousDisjProtocol_worstCost n k t).trans (by dsimp [t]; omega)
  · unfold PublicCoinProtocol.ComputesWithError
    intro S T
    by_cases hdisj : Disjoint S.1 T.1
    · have h1 := simultaneousDisjProtocol_errorProb_of_disjoint n k t S T hdisj
      have h2 : (1 - (2 : ℝ) ^ (-(2 * k : ℤ))) ^ t ≤
          Real.exp (-((2 : ℝ) ^ (-(2 * k : ℤ))) * (t : ℝ)) := by
        have hstep : 1 - (2 : ℝ) ^ (-(2 * k : ℤ)) ≤ Real.exp (-((2 : ℝ) ^ (-(2 * k : ℤ)))) := by
          linarith [Real.add_one_le_exp (-((2 : ℝ) ^ (-(2 * k : ℤ))))]
        have hnonneg : 0 ≤ 1 - (2 : ℝ) ^ (-(2 * k : ℤ)) := by
          have : (2 : ℝ) ^ (-(2 * k : ℤ)) ≤ 1 := by
            rw [zpow_neg, inv_le_one₀ (by positivity)]
            exact one_le_zpow₀ (by norm_num) (by omega)
          linarith
        calc (1 - (2 : ℝ) ^ (-(2 * k : ℤ))) ^ t
            ≤ (Real.exp (-((2 : ℝ) ^ (-(2 * k : ℤ))))) ^ t := pow_le_pow_left₀ hnonneg hstep t
          _ = Real.exp (-((2 : ℝ) ^ (-(2 * k : ℤ))) * (t : ℝ)) := by
            rw [← Real.exp_nat_mul]; ring_nf
      have h3 : -((2 : ℝ) ^ (-(2 * k : ℤ))) * (t : ℝ) = -2 := by
        have hz : (2 : ℝ) ^ (-(2 * k : ℤ)) = ((2 : ℝ) ^ (2 * k))⁻¹ := by
          rw [zpow_neg]
          norm_cast
        rw [hz]
        dsimp [t]
        push_cast
        field_simp
      have hexp : Real.exp (-2 : ℝ) ≤ 1 / 3 := by
        have h1e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h2e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        have hgt : (3 : ℝ) < Real.exp 2 := by nlinarith
        rw [Real.exp_neg]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
      exact h1.trans (h2.trans (by rw [h3]; exact hexp))
    · have herr0 := simultaneousDisjProtocol_errorCount_of_not_disjoint n k t S T hdisj
      unfold PublicCoinProtocol.errorProb
      rw [herr0]
      norm_num

end Papers.toc_v003a011
