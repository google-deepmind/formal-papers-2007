/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source attribution: Johan Håstad and Avi Wigderson, "The Randomized Communication Complexity of
Set Disjointness", Theory of Computing, Vol. 3 (2007), pp. 211-219,
DOI 10.4086/toc.2007.v003a011, licensed under CC-BY-ND-2.0.
-/
module

public import Papers.toc_v003a011.Model
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Deterministic Bounds and Self-Reduction (Theorems 1.1 and 1.2)

Formalizes the deterministic communication complexity bounds for full-universe and $k$-subset
set disjointness (**Theorem 1.1**) via fooling sets and the full-rank disjointness matrix,
together with the padding self-reduction from full-universe disjointness to $k$-subset
disjointness (**Theorem 1.2**).
-/

public section

namespace Papers.toc_v003a011

open CommunicationComplexity

/-- Full-universe set disjointness on `{0, ..., n - 1}`: returns `true` iff `x` and `y` have no
common coordinate set to `true`. -/
@[expose] def disjFull (n : ℕ) (p : (Fin n → Bool) × (Fin n → Bool)) : Bool :=
  decide (∀ i : Fin n, ¬ (p.1 i = true ∧ p.2 i = true))

/-- A finset `F ⊆ X × Y` is a fooling set with value `out` for a communication tree `T` if
every pair in `F` reaches `out`, while for any distinct `p, q ∈ F`, at least one cross-pair
`(p.1, q.2)` or `(q.1, p.2)` reaches a label other than `out`. -/
@[expose] def IsFoolingSet {X Y Z : Type*} (T : CommTree X Y Z) (out : Z)
    (F : Finset (X × Y)) : Prop :=
  (∀ p ∈ F, T.reachLabel p.1 p.2 = out) ∧
  (∀ p ∈ F, ∀ q ∈ F, p ≠ q →
    T.reachLabel p.1 q.2 ≠ out ∨ T.reachLabel q.1 p.2 ≠ out)

private lemma add_le_two_pow_succ_max {a b d₁ d₂ : ℕ} (ha : a ≤ 2 ^ d₁) (hb : b ≤ 2 ^ d₂) :
    a + b ≤ 2 ^ (1 + max d₁ d₂) := by
  have h1 : a ≤ 2 ^ max d₁ d₂ := ha.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have h2 : b ≤ 2 ^ max d₁ d₂ := hb.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  calc a + b ≤ 2 ^ max d₁ d₂ + 2 ^ max d₁ d₂ := add_le_add h1 h2
    _ = 2 ^ (1 + max d₁ d₂) := by rw [Nat.add_comm 1, Nat.pow_succ]; ring

/-- Any fooling set for a communication tree `T` has cardinality at most `2 ^ T.depth`. -/
theorem commTree_fooling_set_le {X Y Z : Type*}
    (T : CommTree X Y Z) (out : Z) (F : Finset (X × Y)) (hF : IsFoolingSet T out F) :
    F.card ≤ 2 ^ T.depth := by
  classical
  induction T generalizing F with
  | leaf l =>
    rw [CommTree.depth_leaf, pow_zero]
    rw [Finset.card_le_one]
    intro p hp q hq
    by_contra hpq
    rcases hF.2 p hp q hq hpq with h | h <;> exact h (by simpa using hF.1 p hp)
  | alice d z o ihz iho =>
    let F₀ := F.filter fun p ↦ d p.1 = false
    let F₁ := F.filter fun p ↦ d p.1 = true
    have hF₀ : IsFoolingSet z out F₀ := by
      refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_⟩
      · have hp' := Finset.mem_filter.mp hp
        simpa [hp'.2] using hF.1 p hp'.1
      · have hp' := Finset.mem_filter.mp hp
        have hq' := Finset.mem_filter.mp hq
        simpa [hp'.2, hq'.2] using hF.2 p hp'.1 q hq'.1 hpq
    have hF₁ : IsFoolingSet o out F₁ := by
      refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_⟩
      · have hp' := Finset.mem_filter.mp hp
        simpa [hp'.2] using hF.1 p hp'.1
      · have hp' := Finset.mem_filter.mp hp
        have hq' := Finset.mem_filter.mp hq
        simpa [hp'.2, hq'.2] using hF.2 p hp'.1 q hq'.1 hpq
    have hpart : F.card = F₀.card + F₁.card := by
      have h := Finset.card_filter_add_card_filter_not (s := F) (fun p ↦ d p.1 = true)
      have hF₀_eq : F₀ = F.filter (fun p ↦ ¬ d p.1 = true) := by
        ext p; simp [F₀]
      rw [← hF₀_eq] at h
      rw [← h, Nat.add_comm]
    rw [hpart, CommTree.depth_alice]
    exact add_le_two_pow_succ_max (ihz F₀ hF₀) (iho F₁ hF₁)
  | bob d z o ihz iho =>
    let F₀ := F.filter fun p ↦ d p.2 = false
    let F₁ := F.filter fun p ↦ d p.2 = true
    have hF₀ : IsFoolingSet z out F₀ := by
      refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_⟩
      · have hp' := Finset.mem_filter.mp hp
        simpa [hp'.2] using hF.1 p hp'.1
      · have hp' := Finset.mem_filter.mp hp
        have hq' := Finset.mem_filter.mp hq
        simpa [hp'.2, hq'.2] using hF.2 p hp'.1 q hq'.1 hpq
    have hF₁ : IsFoolingSet o out F₁ := by
      refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_⟩
      · have hp' := Finset.mem_filter.mp hp
        simpa [hp'.2] using hF.1 p hp'.1
      · have hp' := Finset.mem_filter.mp hp
        have hq' := Finset.mem_filter.mp hq
        simpa [hp'.2, hq'.2] using hF.2 p hp'.1 q hq'.1 hpq
    have hpart : F.card = F₀.card + F₁.card := by
      have h := Finset.card_filter_add_card_filter_not (s := F) (fun p ↦ d p.2 = true)
      have hF₀_eq : F₀ = F.filter (fun p ↦ ¬ d p.2 = true) := by
        ext p; simp [F₀]
      rw [← hF₀_eq] at h
      rw [← h, Nat.add_comm]
    rw [hpart, CommTree.depth_bob]
    exact add_le_two_pow_succ_max (ihz F₀ hF₀) (iho F₁ hF₁)

/-- **Theorem 1.1(1) (Upper Bound)**: There is a deterministic communication protocol for
full-universe set disjointness on `n` elements with communication cost at most `n + 1`. -/
theorem thm_1_1_full_upper (n : ℕ) :
    ∃ T : CommTree (Fin n → Bool) (Fin n → Bool) Bool,
      T.Computes (disjFull n) ∧ T.depth ≤ n + 1 := by
  refine ⟨CommTree.ofAliceBits n (fun x i ↦ x i) fun bs ↦
    CommTree.bob (fun y ↦ decide (∀ i : Fin n, ¬ (bs i = true ∧ y i = true)))
      (.leaf false) (.leaf true), ?_, ?_⟩
  · intro x y
    simp [CommTree.runGlobal, disjFull]
  · refine CommTree.depth_ofAliceBits_le fun _ ↦ ?_
    simp

/-- **Theorem 1.1(1) (Lower Bound)**: Every deterministic communication protocol computing
full-universe set disjointness on `n` elements has depth at least `n`. -/
theorem thm_1_1_full_lower (n : ℕ)
    (T : CommTree (Fin n → Bool) (Fin n → Bool) Bool)
    (hT : T.Computes (disjFull n)) :
    n ≤ T.depth := by
  let f : (Fin n → Bool) → (Fin n → Bool) × (Fin n → Bool) := fun x ↦ (x, fun i ↦ !(x i))
  let F : Finset ((Fin n → Bool) × (Fin n → Bool)) := Finset.univ.image f
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ h
    exact (Prod.ext_iff.mp h).1
  have hF_card : F.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hF_fool : IsFoolingSet T true F := by
    refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_⟩
    · rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
      rw [show T.reachLabel x (fun i ↦ !(x i)) = disjFull n (x, fun i ↦ !(x i)) from
        hT x (fun i ↦ !(x i))]
      simp [disjFull]
    · rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨y, _, rfl⟩
      have hxy : x ≠ y := fun h ↦ hpq (by subst h; rfl)
      have hex : ∃ i : Fin n, x i ≠ y i := by
        by_contra hall
        push Not at hall
        exact hxy (funext hall)
      rcases hex with ⟨i, hi⟩
      cases hx : x i <;> cases hy : y i
      · exact False.elim (hi (hx.trans hy.symm))
      · right
        rw [show T.reachLabel y (fun j ↦ !(x j)) = disjFull n (y, fun j ↦ !(x j)) from
          hT y (fun j ↦ !(x j))]
        simp only [disjFull, ne_eq, decide_eq_true_eq, not_forall, not_not]
        exact ⟨i, hy, by simp [hx]⟩
      · left
        rw [show T.reachLabel x (fun j ↦ !(y j)) = disjFull n (x, fun j ↦ !(y j)) from
          hT x (fun j ↦ !(y j))]
        simp only [disjFull, ne_eq, decide_eq_true_eq, not_forall, not_not]
        exact ⟨i, hx, by simp [hy]⟩
      · exact False.elim (hi (hx.trans hy.symm))
  have hpow : 2 ^ n ≤ 2 ^ T.depth := by
    rw [← hF_card]
    exact commTree_fooling_set_le T true F hF_fool
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow

/-- The cardinality of `KSubset n k` equals `Nat.choose n k`. -/
theorem fintype_card_kSubset (n k : ℕ) :
    Fintype.card (KSubset n k) = Nat.choose n k := by
  have hset : (Finset.univ : Finset (KSubset n k)).card =
      ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    refine Finset.card_bij (fun S _ ↦ S.1) (fun S _ ↦ ?_) (fun S₁ _ S₂ _ h ↦ ?_)
      (fun S hS ↦ ?_)
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩
    · exact Subtype.ext h
    · exact ⟨⟨S, (Finset.mem_powersetCard.mp hS).2⟩, Finset.mem_univ _, rfl⟩
  rw [← Finset.card_univ, hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Theorem 1.1(2) (Upper Bound)**: There is a deterministic communication protocol for
$k$-subset disjointness with depth at most $\lceil \log_2 \binom{n}{k} \rceil + 1$. -/
theorem thm_1_1_k_upper (n k : ℕ) :
    ∃ T : CommTree (KSubset n k) (KSubset n k) Bool,
      T.Computes (disjK n k) ∧ T.depth ≤ Nat.clog 2 (Nat.choose n k) + 1 := by
  by_cases hkn : k ≤ n
  · have hpos : 0 < Fintype.card (KSubset n k) := by
      rw [fintype_card_kSubset]
      exact Nat.choose_pos hkn
    have : Nonempty (KSubset n k) := Fintype.card_pos_iff.mp hpos
    let A : CommTree (KSubset n k) (KSubset n k) (KSubset n k) :=
      CommTree.ofAliceFun id
    let T : CommTree (KSubset n k) (KSubset n k) Bool :=
      A.bind fun x ↦ CommTree.bob (fun y ↦ disjK n k (x, y)) (.leaf false) (.leaf true)
    refine ⟨T, ?_, ?_⟩
    · intro x y
      dsimp [T, A, CommTree.runGlobal]
      rw [CommTree.reachLabel_bind, CommTree.reachLabel_ofAliceFun]
      by_cases hd : Disjoint x.1 y.1 <;> simp [disjK, hd]
    · have hd : T.depth ≤ A.depth + 1 :=
        CommTree.depth_bind_le _ _ fun _ ↦ by simp
      have hd2 : A.depth ≤ Nat.clog 2 (Nat.choose n k) := by
        simpa [A, fintype_card_kSubset] using
          (CommTree.depth_ofAliceFun_le (X := KSubset n k) (Y := KSubset n k)
            (id : KSubset n k → KSubset n k))
      omega
  · refine ⟨.leaf false, fun x _ ↦ ?_, by simp⟩
    exact False.elim
      (hkn (by rw [← x.2]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)))

private lemma sum_powerset_neg_one {α : Type*} [DecidableEq α] (U : Finset α) :
    ∑ I ∈ U.powerset, (-1 : ℝ) ^ I.card = if U = ∅ then 1 else 0 := by
  induction U using Finset.induction with
  | empty => simp
  | insert a U ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hne : insert a U ≠ ∅ := Finset.insert_ne_empty a U
      have hsum : ∑ I ∈ U.powerset.image (insert a), (-1 : ℝ) ^ I.card =
          - ∑ I ∈ U.powerset, (-1 : ℝ) ^ I.card := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun I hI ↦ ?_
          have haI : a ∉ I := fun h ↦ ha (Finset.mem_powerset.mp hI h)
          rw [Finset.card_insert_of_notMem haI, pow_succ', neg_one_mul]
        · intro I₁ hI₁ I₂ hI₂ heq
          have ha₁ : a ∉ I₁ := fun h ↦ ha (Finset.mem_powerset.mp hI₁ h)
          have ha₂ : a ∉ I₂ := fun h ↦ ha (Finset.mem_powerset.mp hI₂ h)
          have h1 := congrArg (fun s ↦ Finset.erase s a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using h1
      rw [hsum, ih]
      simp [hne]
    · rw [Finset.disjoint_left]
      intro I hI₁ hI₂
      rcases Finset.mem_image.mp hI₂ with ⟨J, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hI₁ (Finset.mem_insert_self a J))

private lemma subset_indicator_eq_sum_disjoint {n : ℕ} (R S : Finset (Fin n)) :
    (if R ⊆ S then (1 : ℝ) else 0) =
      ∑ I ∈ R.powerset, (-1 : ℝ) ^ I.card * (if Disjoint S I then 1 else 0) := by
  have h1 : ∑ I ∈ R.powerset, (-1 : ℝ) ^ I.card * (if Disjoint S I then 1 else 0) =
      ∑ I ∈ (R \ S).powerset, (-1 : ℝ) ^ I.card := by
    simp_rw [mul_boole]
    rw [← Finset.sum_filter]
    have hflt : R.powerset.filter (fun I ↦ Disjoint S I) = (R \ S).powerset := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
      constructor
      · rintro ⟨hIR, hSI⟩
        exact ⟨hIR, hSI.symm⟩
      · rintro ⟨hIR, hIS⟩
        exact ⟨hIR, hIS.symm⟩
    rw [hflt]
  rw [h1, sum_powerset_neg_one]
  simp only [Finset.sdiff_eq_empty_iff_subset]

private lemma card_superset_disjoint_kSubset (n k : ℕ) (S : KSubset n k) (R : Finset (Fin n))
    (hRk : R.card ≤ k) (hdisj : Disjoint S.1 R) :
    (Finset.univ.filter fun T : KSubset n k ↦ R ⊆ T.1 ∧ Disjoint S.1 T.1).card =
      Nat.choose (n - k - R.card) (k - R.card) := by
  let U : Finset (Fin n) := Finset.univ \ (S.1 ∪ R)
  have hU_card : U.card = n - k - R.card := by
    have hsub : S.1 ∪ R ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisj, S.2, Nat.sub_add_eq]
  rw [← hU_card, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun T _ ↦ T.1 \ R) (fun T hT ↦ ?_) (fun T₁ hT₁ T₂ hT₂ heq ↦ ?_)
    (fun A hA ↦ ?_)
  · have hT' := (Finset.mem_filter.mp hT).2
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_sdiff] at hx
      rw [Finset.mem_sdiff, Finset.mem_union]
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro (hxS | hxR)
      · exact Finset.disjoint_right.mp hT'.2 hx.1 hxS
      · exact hx.2 hxR
    · rw [Finset.card_sdiff_of_subset hT'.1, T.2]
  · have hT₁' := (Finset.mem_filter.mp hT₁).2
    have hT₂' := (Finset.mem_filter.mp hT₂).2
    apply Subtype.ext
    rw [← Finset.sdiff_union_of_subset hT₁'.1, ← Finset.sdiff_union_of_subset hT₂'.1, heq]
  · rw [Finset.mem_powersetCard] at hA
    have hAR : Disjoint A R := by
      rw [Finset.disjoint_left]
      intro x hxA hxR
      have hxU := hA.1 hxA
      simp [U, hxR] at hxU
    have hAS : Disjoint S.1 A := by
      rw [Finset.disjoint_left]
      intro x hxS hxA
      have hxU := hA.1 hxA
      simp [U, hxS] at hxU
    have hcard : (A ∪ R).card = k := by
      rw [Finset.card_union_of_disjoint hAR, hA.2, Nat.sub_add_cancel hRk]
    refine ⟨⟨A ∪ R, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · exact Finset.subset_union_right
    · exact Finset.disjoint_union_right.mpr ⟨hAS, hdisj⟩
    · exact Finset.union_sdiff_cancel_right hAR

private lemma disj_matrix_full_rank (n k : ℕ) (hk : 2 * k ≤ n) (v : KSubset n k → ℝ)
    (hv : ∀ T : KSubset n k,
      ∑ S : KSubset n k, (if Disjoint S.1 T.1 then (1 : ℝ) else 0) * v S = 0) :
    ∀ B : KSubset n k, v B = 0 := by
  have hdisj_sum : ∀ R : Finset (Fin n), R.card ≤ k →
      ∑ S : KSubset n k, (if Disjoint S.1 R then v S else 0) = 0 := by
    intro R hRk
    have hsumT : ∑ T ∈ Finset.univ.filter (fun T : KSubset n k ↦ R ⊆ T.1),
        ∑ S : KSubset n k, (if Disjoint S.1 T.1 then (1 : ℝ) else 0) * v S = 0 := by
      simp_rw [hv, Finset.sum_const_zero]
    rw [Finset.sum_comm] at hsumT
    have hswap : ∑ S : KSubset n k,
        (∑ T ∈ Finset.univ.filter (fun T : KSubset n k ↦ R ⊆ T.1),
          (if Disjoint S.1 T.1 then (1 : ℝ) else 0) * v S) =
        ((Nat.choose (n - k - R.card) (k - R.card) : ℕ) : ℝ) *
          ∑ S : KSubset n k, (if Disjoint S.1 R then v S else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hflt_eq : (Finset.univ.filter fun T : KSubset n k ↦ R ⊆ T.1).filter
          (fun T : KSubset n k ↦ Disjoint S.1 T.1) =
          Finset.univ.filter (fun T : KSubset n k ↦ R ⊆ T.1 ∧ Disjoint S.1 T.1) := by
        ext T; simp [and_comm]
      rw [hflt_eq]
      by_cases hSR : Disjoint S.1 R
      · simp only [hSR, ↓reduceIte, card_superset_disjoint_kSubset n k S R hRk hSR, mul_comm]
      · simp only [hSR, ↓reduceIte, mul_zero]
        have hemp : (Finset.univ.filter fun T : KSubset n k ↦ R ⊆ T.1 ∧ Disjoint S.1 T.1) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro T hT
          have hT' := (Finset.mem_filter.mp hT).2
          exact hSR (Finset.disjoint_of_subset_right hT'.1 hT'.2)
        simp [hemp]
    rw [hswap] at hsumT
    have hchoose_pos : 0 < Nat.choose (n - k - R.card) (k - R.card) :=
      Nat.choose_pos (by omega)
    exact (mul_eq_zero.mp hsumT).resolve_left (Nat.cast_ne_zero.mpr hchoose_pos.ne')
  have hsub_sum : ∀ R : Finset (Fin n), R.card ≤ k →
      ∑ S : KSubset n k, (if R ⊆ S.1 then v S else 0) = 0 := by
    intro R hRk
    have h1 : ∀ S : KSubset n k,
        (if R ⊆ S.1 then v S else 0) =
          ∑ I ∈ R.powerset, (-1 : ℝ) ^ I.card * (if Disjoint S.1 I then v S else 0) := by
      intro S
      have hind := subset_indicator_eq_sum_disjoint R S.1
      have hmul := congrArg (· * v S) hind
      rw [ite_mul, one_mul, zero_mul] at hmul
      rw [hmul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun I hI ↦ ?_
    rw [← Finset.mul_sum,
      hdisj_sum I ((Finset.card_le_card (Finset.mem_powerset.mp hI)).trans hRk), mul_zero]
  intro B
  have hB := hsub_sum B.1 B.2.le
  have hsingleton : ∑ S : KSubset n k, (if B.1 ⊆ S.1 then v S else 0) = v B := by
    refine (Finset.sum_eq_single B (fun S _ hSB ↦ ?_)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))).trans (by simp)
    have hnsub : ¬ B.1 ⊆ S.1 := by
      intro hsub
      exact hSB (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [S.2, B.2])).symm)
    simp [hnsub]
  rwa [hsingleton] at hB

private lemma commTree_reachLabel_eq_true_rank {X Y : Type*} (T : CommTree X Y Bool) :
    ∃ (m : ℕ) (a : Fin m → X → ℝ) (b : Fin m → Y → ℝ),
      m ≤ T.numLeaves ∧
      ∀ x y, (if T.reachLabel x y = true then (1 : ℝ) else 0) = ∑ i : Fin m, a i x * b i y := by
  induction T with
  | leaf l =>
    cases l
    · refine ⟨0, Fin.elim0, Fin.elim0, by simp, fun x y ↦ by simp⟩
    · refine ⟨1, fun _ _ ↦ 1, fun _ _ ↦ 1, by simp, fun x y ↦ by simp⟩
  | alice d z o ihz iho =>
    rcases ihz with ⟨mz, az, bz, hmz, hrz⟩
    rcases iho with ⟨mo, ao, bo, hmo, hro⟩
    refine ⟨mz + mo,
      Fin.append (fun i x ↦ if d x = false then az i x else 0)
        (fun j x ↦ if d x = true then ao j x else 0),
      Fin.append bz bo, ?_, fun x y ↦ ?_⟩
    · rw [CommTree.numLeaves_alice]; omega
    · rw [Fin.sum_univ_add, CommTree.reachLabel_alice]
      simp only [Fin.append_left, Fin.append_right]
      cases hx : d x
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
        simpa using hrz x y
      · simp only [↓reduceIte, Bool.true_eq_false, zero_mul, Finset.sum_const_zero, zero_add]
        simpa using hro x y
  | bob d z o ihz iho =>
    rcases ihz with ⟨mz, az, bz, hmz, hrz⟩
    rcases iho with ⟨mo, ao, bo, hmo, hro⟩
    refine ⟨mz + mo,
      Fin.append az ao,
      Fin.append (fun i y ↦ if d y = false then bz i y else 0)
        (fun j y ↦ if d y = true then bo j y else 0), ?_, fun x y ↦ ?_⟩
    · rw [CommTree.numLeaves_bob]; omega
    · rw [Fin.sum_univ_add, CommTree.reachLabel_bob]
      simp only [Fin.append_left, Fin.append_right]
      cases hy : d y
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
        simpa using hrz x y
      · simp only [↓reduceIte, Bool.true_eq_false, mul_zero, Finset.sum_const_zero, zero_add]
        simpa using hro x y

/-- **Theorem 1.1(2) (Lower Bound)**: When `2 * k ≤ n`, every deterministic communication
protocol for $k$-subset disjointness has depth at least $\lceil \log_2 \binom{n}{k} \rceil$. -/
theorem thm_1_1_k_lower (n k : ℕ) (hk : 2 * k ≤ n)
    (T : CommTree (KSubset n k) (KSubset n k) Bool)
    (hT : T.Computes (disjK n k)) :
    Nat.clog 2 (Nat.choose n k) ≤ T.depth := by
  rcases commTree_reachLabel_eq_true_rank T with ⟨m, a, b, hm_leaves, hdecomp⟩
  have hchoose_le : Nat.choose n k ≤ m := by
    by_contra hlt
    have hm_lt : m < Fintype.card (KSubset n k) := by
      rw [fintype_card_kSubset]; omega
    let L : (KSubset n k → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
      { toFun := fun v i ↦ ∑ S : KSubset n k, a i S * v S
        map_add' := fun u v ↦ by
          ext i; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by
          ext i; simp [Finset.mul_sum, mul_left_comm] }
    have hfinrank : Module.finrank ℝ (Fin m → ℝ) < Module.finrank ℝ (KSubset n k → ℝ) := by
      simpa [Module.finrank_pi, fintype_card_kSubset] using hm_lt
    have hnot_inj : ¬ Function.Injective L := by
      intro hinj
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      omega
    rw [injective_iff_map_eq_zero L] at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨v, hv_ker, hv_ne⟩
    have hv_sum : ∀ T' : KSubset n k,
        ∑ S : KSubset n k, (if Disjoint S.1 T'.1 then (1 : ℝ) else 0) * v S = 0 := by
      intro T'
      have hdisj_eq : ∀ S : KSubset n k,
          (if Disjoint S.1 T'.1 then (1 : ℝ) else 0) = ∑ i : Fin m, a i S * b i T' := by
        intro S
        have hreach : T.reachLabel S T' = disjK n k (S, T') := hT S T'
        have hd := hdecomp S T'
        rw [hreach] at hd
        simpa [disjK] using hd
      calc ∑ S : KSubset n k, (if Disjoint S.1 T'.1 then (1 : ℝ) else 0) * v S
          = ∑ S : KSubset n k, (∑ i : Fin m, a i S * b i T') * v S := by
              refine Finset.sum_congr rfl fun S _ ↦ by rw [hdisj_eq S]
        _ = ∑ i : Fin m, b i T' * (∑ S : KSubset n k, a i S * v S) := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun S _ ↦ by ring
        _ = 0 := by
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              have hi : (L v) i = 0 := congrFun hv_ker i
              dsimp [L] at hi
              rw [hi, mul_zero]
    have hv0 := disj_matrix_full_rank n k hk v hv_sum
    exact hv_ne (funext hv0)
  have hpow : Nat.choose n k ≤ 2 ^ T.depth :=
    hchoose_le.trans (hm_leaves.trans T.numLeaves_le_two_pow)
  exact Nat.clog_le_of_le_pow hpow

private noncomputable def padSubset (n k n₀ start : ℕ) (hn₀_le : start + k ≤ n)
    (U : Finset (Fin n)) (hU_sub : ∀ i ∈ U, i.1 < n₀) (hU_card : U.card ≤ k)
    (hdisj : n₀ ≤ start) : KSubset n k :=
  let need := k - U.card
  let pad : Finset (Fin n) :=
    (Finset.univ : Finset (Fin need)).image fun j ↦ ⟨start + j.1, by omega⟩
  ⟨U ∪ pad, by
    have hdisj_pad : Disjoint U pad := by
      rw [Finset.disjoint_left]
      intro z hzU hzpad
      have hzlt := hU_sub z hzU
      rcases Finset.mem_image.mp hzpad with ⟨j, _, rfl⟩
      dsimp only at hzlt
      omega
    have hpad_card : pad.card = need := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro j₁ j₂ heq
        exact Fin.ext (by have := congrArg (Fin.val : Fin n → ℕ) heq; dsimp only at this; omega)
    rw [Finset.card_union_of_disjoint hdisj_pad, hpad_card]
    omega⟩

/-- **Theorem 1.2 (Self-Reduction from Full Disjointness to $k$-Subset Disjointness)**:
Whenever $n_0 \le k$ and $n_0 + 2k \le n$, any public-coin randomized protocol for $k$-subset
disjointness on universe $n$ with error $\varepsilon$ pulls back to a public-coin randomized
protocol for full-universe disjointness on $n_0$ coordinates with at most the same worst-case
communication cost and error at most $\varepsilon$. Consequently, any $\Omega(n_0)$ lower bound
on $R_\varepsilon(\mathrm{DISJ}^{n_0})$ yields the same lower bound on
$R_\varepsilon(\mathrm{DISJ}^n_k)$ (e.g. taking $n_0 = k$ when $3k \le n$). -/
theorem thm_1_2_reduction (n k n₀ : ℕ) (hn₀k : n₀ ≤ k) (hn₀n : n₀ + 2 * k ≤ n)
    (P : PublicCoinProtocol (KSubset n k) (KSubset n k) Bool) (ε : ℝ)
    (hP : P.ComputesWithError (disjK n k) ε) :
    ∃ Q : PublicCoinProtocol (Fin n₀ → Bool) (Fin n₀ → Bool) Bool,
      Q.worstCost ≤ P.worstCost ∧ Q.ComputesWithError (disjFull n₀) ε := by
  let embedA : (Fin n₀ → Bool) → KSubset n k := fun x ↦
    let U := Finset.univ.filter fun i : Fin n ↦ ∃ hi : i.1 < n₀, x ⟨i.1, hi⟩ = true
    have hU_sub : ∀ i ∈ U, i.1 < n₀ := fun i hi ↦ (Finset.mem_filter.mp hi).2.choose
    have hU_card : U.card ≤ k := by
      have hsub : U ⊆ Finset.univ.filter fun i : Fin n ↦ i.1 < n₀ := by
        intro i hi
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hU_sub i hi⟩
      have hcard_flt : (Finset.univ.filter fun i : Fin n ↦ i.1 < n₀).card ≤ n₀ := by
        have hbij : (Finset.univ.filter fun i : Fin n ↦ i.1 < n₀).card =
            (Finset.univ : Finset (Fin n₀)).card := by
          refine Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n₀ → ℕ) h))
            (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
        simpa using hbij.le
      exact (Finset.card_le_card hsub).trans (hcard_flt.trans hn₀k)
    padSubset n k n₀ n₀ (by omega) U hU_sub hU_card le_rfl
  let embedB : (Fin n₀ → Bool) → KSubset n k := fun y ↦
    let U := Finset.univ.filter fun i : Fin n ↦ ∃ hi : i.1 < n₀, y ⟨i.1, hi⟩ = true
    have hU_sub : ∀ i ∈ U, i.1 < n₀ := fun i hi ↦ (Finset.mem_filter.mp hi).2.choose
    have hU_card : U.card ≤ k := by
      have hsub : U ⊆ Finset.univ.filter fun i : Fin n ↦ i.1 < n₀ := by
        intro i hi
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hU_sub i hi⟩
      have hcard_flt : (Finset.univ.filter fun i : Fin n ↦ i.1 < n₀).card ≤ n₀ := by
        have hbij : (Finset.univ.filter fun i : Fin n ↦ i.1 < n₀).card =
            (Finset.univ : Finset (Fin n₀)).card := by
          refine Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n₀ → ℕ) h))
            (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
        simpa using hbij.le
      exact (Finset.card_le_card hsub).trans (hcard_flt.trans hn₀k)
    padSubset n k n₀ (n₀ + k) (by omega) U hU_sub hU_card (by omega)
  have hdisj_equiv : ∀ x y : Fin n₀ → Bool,
      disjK n k (embedA x, embedB y) = disjFull n₀ (x, y) := by
    intro x y
    simp only [disjK, disjFull, decide_eq_decide, Finset.disjoint_left]
    constructor
    · intro h i ⟨hxi, hyi⟩
      have hi_n : i.1 < n := by omega
      have ha_mem : (⟨i.1, hi_n⟩ : Fin n) ∈ (embedA x).1 := by
        dsimp [embedA, padSubset]
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i.2, hxi⟩⟩)
      have hb_mem : (⟨i.1, hi_n⟩ : Fin n) ∈ (embedB y).1 := by
        dsimp [embedB, padSubset]
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i.2, hyi⟩⟩)
      exact h ha_mem hb_mem
    · intro h z hzA hzB
      dsimp [embedA, padSubset] at hzA
      dsimp [embedB, padSubset] at hzB
      rcases Finset.mem_union.mp hzA with hzA | hzA
      · rcases Finset.mem_union.mp hzB with hzB | hzB
        · rcases (Finset.mem_filter.mp hzA).2 with ⟨hiA, hx⟩
          rcases (Finset.mem_filter.mp hzB).2 with ⟨hiB, hy⟩
          exact h ⟨z.1, hiA⟩ ⟨hx, by simpa using hy⟩
        · rcases (Finset.mem_filter.mp hzA).2 with ⟨hiA, _⟩
          rcases Finset.mem_image.mp hzB with ⟨j, _, hj⟩
          have := congrArg Fin.val hj
          dsimp only at this
          omega
      · rcases Finset.mem_image.mp hzA with ⟨j₁, hj₁, hj₁_eq⟩
        rcases Finset.mem_union.mp hzB with hzB | hzB
        · rcases (Finset.mem_filter.mp hzB).2 with ⟨hiB, _⟩
          have := congrArg Fin.val hj₁_eq
          dsimp only at this
          omega
        · rcases Finset.mem_image.mp hzB with ⟨j₂, hj₂, hj₂_eq⟩
          have hj₁_lt : j₁.1 < k := j₁.2.trans_le (Nat.sub_le _ _)
          have hv := (congrArg Fin.val hj₁_eq).trans (congrArg Fin.val hj₂_eq).symm
          dsimp only at hv
          omega
  let Q : PublicCoinProtocol (Fin n₀ → Bool) (Fin n₀ → Bool) Bool :=
    { R := P.R
      fintypeR := P.fintypeR
      nonemptyR := P.nonemptyR
      tree := fun r ↦ (P.tree r).restrict embedA embedB }
  refine ⟨Q, ?_, ?_⟩
  · refine Finset.sup_le fun r _ ↦ ?_
    exact (CommTree.depth_restrict (P.tree r) embedA embedB).le.trans
      (Finset.le_sup (f := fun r ↦ (P.tree r).depth) (Finset.mem_univ r))
  · intro x y
    have hcount : Q.errorCount (disjFull n₀) x y =
        P.errorCount (disjK n k) (embedA x) (embedB y) := by
      dsimp [PublicCoinProtocol.errorCount, Q]
      congr 1
      ext r
      simp [CommTree.reachLabel_restrict, hdisj_equiv x y]
    simpa [PublicCoinProtocol.errorProb, hcount] using hP (embedA x) (embedB y)

end Papers.toc_v003a011
