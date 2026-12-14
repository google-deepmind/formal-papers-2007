/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source attribution: Johan Håstad and Avi Wigderson, "The Randomized Communication Complexity of
Set Disjointness", Theory of Computing, Vol. 3 (2007), pp. 211-219,
DOI 10.4086/toc.2007.v003a011, licensed under CC-BY-ND-2.0.
-/
module

public import Papers.toc_v003a011.ChernoffAndPhase
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Section 5: Las Vegas Communication Complexity of Set Disjointness

This file formalizes **Lemma 5.1** and **Theorem 1.5** of Håstad and Wigderson (2007), Section 5:

- `Papers.toc_v003a011.lemma_5_1`: any Las Vegas protocol for `DISJ^n_1` (`k = 1`) requires
  expected communication at least `log₂ n` on some input `(x, x)`.
- `Papers.toc_v003a011.thm_1_5`: there is a Las Vegas protocol for `DISJ^n_k` with expected
  communication `O(k)` on disjoint inputs and `O(k + log n)` on non-disjoint inputs.
-/

public section

namespace Papers.toc_v003a011

open CommunicationComplexity

/-! ### Lemma 5.1: $\Omega(\log n)$ Las Vegas Lower Bound for `k = 1` -/

/-- Kraft's inequality on the diagonal for any deterministic communication tree computing
`decide (x ≠ y)` on `S × S`. -/
private lemma kraft_diag_ne {X : Type*} [DecidableEq X] (t : CommTree X X Bool) (S : Finset X)
    (ht : ∀ x ∈ S, ∀ y ∈ S, t.reachLabel x y = decide (x ≠ y)) :
    ∑ x ∈ S, ((1 / 2 : ℝ) ^ (t.cost x x)) ≤ 1 := by
  induction t generalizing S with
  | leaf z =>
    by_cases hcard : S.card ≤ 1
    · calc ∑ x ∈ S, ((1 / 2 : ℝ) ^ (CommTree.cost (.leaf z) x x))
          = ∑ _x ∈ S, (1 : ℝ) := by simp [CommTree.cost_def]
        _ = (S.card : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast hcard
    · exfalso
      have hgt : 1 < S.card := Nat.lt_of_not_ge hcard
      obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp hgt
      have hxx := ht x hx x hx
      have hxy := ht x hx y hy
      simp only [CommTree.reachLabel_leaf, ne_eq, not_true_eq_false, decide_false] at hxx
      simp only [CommTree.reachLabel_leaf, ne_eq, hne, not_false_eq_true, decide_true] at hxy
      exact Bool.false_ne_true (hxx.symm.trans hxy)
  | alice bit zero one ih0 ih1 =>
    let S0 := S.filter fun x ↦ !bit x
    let S1 := S.filter fun x ↦ bit x
    have hS0 : ∑ x ∈ S0, ((1 / 2 : ℝ) ^ (zero.cost x x)) ≤ 1 := by
      refine ih0 S0 fun x hx y hy ↦ ?_
      have hx' := (Finset.mem_filter.mp hx).1
      have hy' := (Finset.mem_filter.mp hy).1
      have hbx : bit x = false := by simpa using (Finset.mem_filter.mp hx).2
      simpa [CommTree.reachLabel_alice, hbx] using ht x hx' y hy'
    have hS1 : ∑ x ∈ S1, ((1 / 2 : ℝ) ^ (one.cost x x)) ≤ 1 := by
      refine ih1 S1 fun x hx y hy ↦ ?_
      have hx' := (Finset.mem_filter.mp hx).1
      have hy' := (Finset.mem_filter.mp hy).1
      have hbx : bit x = true := (Finset.mem_filter.mp hx).2
      simpa [CommTree.reachLabel_alice, hbx] using ht x hx' y hy'
    have hsplit : ∑ x ∈ S, ((1 / 2 : ℝ) ^ ((CommTree.alice bit zero one).cost x x)) =
        (1 / 2 : ℝ) * ∑ x ∈ S0, ((1 / 2 : ℝ) ^ (zero.cost x x)) +
        (1 / 2 : ℝ) * ∑ x ∈ S1, ((1 / 2 : ℝ) ^ (one.cost x x)) := by
      have hpart := Finset.sum_filter_add_sum_filter_not S (fun x ↦ bit x = true)
        (fun x ↦ (1 / 2 : ℝ) ^ ((CommTree.alice bit zero one).cost x x))
      have hS0_eq : S0 = S.filter (fun x ↦ ¬ (bit x = true)) := by
        ext x; simp [S0]
      have hS1_eq : S1 = S.filter (fun x ↦ bit x = true) := by
        ext x; simp [S1]
      rw [← hpart, hS0_eq, hS1_eq, add_comm]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hbx : bit x = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hx).2
        rw [CommTree.cost_def]
        simp only [hbx, Bool.false_eq_true, ↓reduceIte]
        rw [add_comm 1, pow_succ']
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hbx : bit x = true := (Finset.mem_filter.mp hx).2
        rw [CommTree.cost_def]
        simp only [hbx, ↓reduceIte]
        rw [add_comm 1, pow_succ']
    rw [hsplit]
    linarith
  | bob bit zero one ih0 ih1 =>
    let S0 := S.filter fun x ↦ !bit x
    let S1 := S.filter fun x ↦ bit x
    have hS0 : ∑ x ∈ S0, ((1 / 2 : ℝ) ^ (zero.cost x x)) ≤ 1 := by
      refine ih0 S0 fun x hx y hy ↦ ?_
      have hx' := (Finset.mem_filter.mp hx).1
      have hy' := (Finset.mem_filter.mp hy).1
      have hby : bit y = false := by simpa using (Finset.mem_filter.mp hy).2
      simpa [CommTree.reachLabel_bob, hby] using ht x hx' y hy'
    have hS1 : ∑ x ∈ S1, ((1 / 2 : ℝ) ^ (one.cost x x)) ≤ 1 := by
      refine ih1 S1 fun x hx y hy ↦ ?_
      have hx' := (Finset.mem_filter.mp hx).1
      have hy' := (Finset.mem_filter.mp hy).1
      have hby : bit y = true := (Finset.mem_filter.mp hy).2
      simpa [CommTree.reachLabel_bob, hby] using ht x hx' y hy'
    have hsplit : ∑ x ∈ S, ((1 / 2 : ℝ) ^ ((CommTree.bob bit zero one).cost x x)) =
        (1 / 2 : ℝ) * ∑ x ∈ S0, ((1 / 2 : ℝ) ^ (zero.cost x x)) +
        (1 / 2 : ℝ) * ∑ x ∈ S1, ((1 / 2 : ℝ) ^ (one.cost x x)) := by
      have hpart := Finset.sum_filter_add_sum_filter_not S (fun x ↦ bit x = true)
        (fun x ↦ (1 / 2 : ℝ) ^ ((CommTree.bob bit zero one).cost x x))
      have hS0_eq : S0 = S.filter (fun x ↦ ¬ (bit x = true)) := by
        ext x; simp [S0]
      have hS1_eq : S1 = S.filter (fun x ↦ bit x = true) := by
        ext x; simp [S1]
      rw [← hpart, hS0_eq, hS1_eq, add_comm]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hbx : bit x = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hx).2
        rw [CommTree.cost_def]
        simp only [hbx, Bool.false_eq_true, ↓reduceIte]
        rw [add_comm 1, pow_succ']
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hbx : bit x = true := (Finset.mem_filter.mp hx).2
        rw [CommTree.cost_def]
        simp only [hbx, ↓reduceIte]
        rw [add_comm 1, pow_succ']
    rw [hsplit]
    linarith

private lemma disjK_one_iff_ne {n : ℕ} (x y : KSubset n 1) :
    disjK n 1 (x, y) = decide (x ≠ y) := by
  unfold disjK
  by_cases hxy : x = y
  · subst hxy
    have hne : x.1.Nonempty := Finset.card_pos.mp (by rw [x.2]; norm_num)
    rcases hne with ⟨a, ha⟩
    simp [Finset.ne_empty_of_mem ha]
  · have hdisj : Disjoint x.1 y.1 := by
      rw [Finset.disjoint_left]
      intro a ha hb
      apply hxy
      apply Subtype.ext
      have hxa : x.1 = {a} := Finset.card_eq_one.mp x.2 |>.elim fun u hu ↦ by
        rw [hu] at ha ⊢
        rw [Finset.mem_singleton] at ha
        subst ha; rfl
      have hyb : y.1 = {a} := Finset.card_eq_one.mp y.2 |>.elim fun u hu ↦ by
        rw [hu] at hb ⊢
        rw [Finset.mem_singleton] at hb
        subst hb; rfl
      exact hxa.trans hyb.symm
    simp [hxy, hdisj]

/-- **Lemma 5.1** (Håstad–Wigderson 2007, Section 5): Any Las Vegas protocol `P` computing
`DISJ^n_1` has expected communication at least `log₂ n` on some singleton input `(x, x)`. -/
theorem lemma_5_1 (n : ℕ) (hn : 1 ≤ n)
    (P : LasVegasProtocol (KSubset n 1) (KSubset n 1) Bool (disjK n 1)) :
    ∃ x : KSubset n 1, Real.log n / Real.log 2 ≤ P.expectedCost x x := by
  classical
  have hcard : Fintype.card (KSubset n 1) = n := by
    rw [Fintype.card_subtype]
    have hpow : Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = 1) =
        (Finset.univ : Finset (Fin n)).powersetCard 1 := by
      ext S; simp
    rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_one_right]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hR_pos : (0 : ℝ) < (Fintype.card P.R : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hkraft : ∀ r : P.R,
      ∑ x : KSubset n 1, ((1 / 2 : ℝ) ^ ((P.tree r).cost x x)) ≤ 1 := fun r ↦ by
    refine kraft_diag_ne (P.tree r) Finset.univ fun x _ y _ ↦ ?_
    rw [P.always_correct x y r, disjK_one_iff_ne]
  have hlog_ineq : ∀ x : KSubset n 1, ∀ r : P.R,
      Real.log n - Real.log 2 * ((P.tree r).cost x x : ℝ) ≤
        (n : ℝ) * ((1 / 2 : ℝ) ^ ((P.tree r).cost x x)) - 1 := by
    intro x r
    have hu_pos : 0 < (n : ℝ) * ((1 / 2 : ℝ) ^ ((P.tree r).cost x x)) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hu_pos
    have hlog_eq : Real.log ((n : ℝ) * ((1 / 2 : ℝ) ^ ((P.tree r).cost x x))) =
        Real.log n - Real.log 2 * ((P.tree r).cost x x : ℝ) := by
      rw [Real.log_mul hn_pos.ne' (by positivity), Real.log_pow, one_div, Real.log_inv]
      ring
    linarith
  have hsum_le :
      (∑ x : KSubset n 1, ∑ r : P.R, (Real.log n - Real.log 2 * ((P.tree r).cost x x : ℝ))) ≤
        0 := by
    calc (∑ x : KSubset n 1, ∑ r : P.R, (Real.log n - Real.log 2 * ((P.tree r).cost x x : ℝ)))
        ≤ ∑ x : KSubset n 1, ∑ r : P.R,
            ((n : ℝ) * ((1 / 2 : ℝ) ^ ((P.tree r).cost x x)) - 1) :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun r _ ↦ hlog_ineq x r
      _ = (n : ℝ) * ∑ r : P.R, (∑ x : KSubset n 1, ((1 / 2 : ℝ) ^ ((P.tree r).cost x x))) -
            (n : ℝ) * (Fintype.card P.R : ℝ) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            hcard]
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
          ring
      _ ≤ (n : ℝ) * ∑ _r : P.R, (1 : ℝ) - (n : ℝ) * (Fintype.card P.R : ℝ) := by
          gcongr with r _
          exact hkraft r
      _ = 0 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have havg : Real.log n / Real.log 2 ≤
      (∑ x : KSubset n 1, P.expectedCost x x) / (n : ℝ) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsum_cost : (n : ℝ) * (Fintype.card P.R : ℝ) * Real.log n ≤
        Real.log 2 * (∑ x : KSubset n 1, ∑ r : P.R, ((P.tree r).cost x x : ℝ)) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hcard, ← Finset.mul_sum] at hsum_le
      linarith
    have hexp_sum : (∑ x : KSubset n 1, P.expectedCost x x) =
        (∑ x : KSubset n 1, ∑ r : P.R, ((P.tree r).cost x x : ℝ)) / (Fintype.card P.R : ℝ) := by
      simp only [LasVegasProtocol.expectedCost, ← Finset.sum_div]
    rw [hexp_sum, div_div, div_le_div_iff₀ hlog2 (by positivity)]
    linarith
  have hne : (Finset.univ : Finset (KSubset n 1)).Nonempty := by
    have hpos : 0 < (Finset.univ : Finset (KSubset n 1)).card := by
      rw [Finset.card_univ, hcard]; exact hn
    exact Finset.card_pos.mp hpos
  by_contra hlt
  push Not at hlt
  have hsum_lt : (∑ x : KSubset n 1, P.expectedCost x x) <
      ∑ _x : KSubset n 1, (Real.log n / Real.log 2) :=
    Finset.sum_lt_sum_of_nonempty hne fun x _ ↦ hlt x
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hsum_lt
  have : (∑ x : KSubset n 1, P.expectedCost x x) / (n : ℝ) < Real.log n / Real.log 2 :=
    (div_lt_iff₀ hn_pos).mpr (by linarith)
  linarith

/-! ### Theorem 1.5: Las Vegas Protocol for `DISJ^n_k` -/

/-- Auxiliary deterministic tree for `DISJ^n_k`: Alice sends her `k`-subset in
`k * (Nat.clog 2 (n + 2) + 1)` bits and Bob decides disjointness. -/
@[expose] noncomputable def detDisjTree (n k : ℕ) :
    CommTree (KSubset n k) (KSubset n k) Bool :=
  let W := k * (Nat.clog 2 (n + 2) + 1)
  let e := Fintype.equivFin (KSubset n k)
  CommTree.ofAliceBits W (fun x ↦ natToBits W (e x).1) fun bs ↦
    let idx := bitsToNat bs
    if h : idx < Fintype.card (KSubset n k) then
      CommTree.bob (fun y ↦ disjK n k (e.symm ⟨idx, h⟩, y))
        (CommTree.leaf false) (CommTree.leaf true)
    else
      CommTree.leaf true

private lemma card_ksubset_le (n k : ℕ) :
    Fintype.card (KSubset n k) ≤ 2 ^ (k * (Nat.clog 2 (n + 2) + 1)) := by
  have hcard : Fintype.card (KSubset n k) = Nat.choose n k := by
    rw [Fintype.card_subtype]
    have hpow : Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = k) =
        (Finset.univ : Finset (Fin n)).powersetCard k := by ext S; simp
    rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  have h1 : Nat.choose n k ≤ n ^ k := Nat.choose_le_pow n k
  have h2 : n ≤ 2 ^ (Nat.clog 2 (n + 2) + 1) :=
    (Nat.le_add_right n 2).trans ((Nat.le_pow_clog (by norm_num) (n + 2)).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)))
  exact h1.trans ((Nat.pow_le_pow_left h2 k).trans_eq (by rw [← pow_mul, mul_comm]))

lemma detDisjTree_depth_le (n k : ℕ) :
    (detDisjTree n k).depth ≤ k * (Nat.clog 2 (n + 2) + 1) + 1 := by
  unfold detDisjTree
  refine (depth_ofAliceBits_le _ _ _ 1 fun bs ↦ ?_).trans (by omega)
  dsimp only
  split_ifs <;> simp [CommTree.depth]

private lemma detDisjTree_reachLabel (n k : ℕ) (x y : KSubset n k) :
    (detDisjTree n k).reachLabel x y = disjK n k (x, y) := by
  classical
  unfold detDisjTree
  rw [CommTree.reachLabel_ofAliceBits]
  have hx : ((Fintype.equivFin (KSubset n k)) x).1 <
      2 ^ (k * (Nat.clog 2 (n + 2) + 1)) :=
    lt_of_lt_of_le ((Fintype.equivFin (KSubset n k)) x).2 (card_ksubset_le n k)
  rw [bitsToNat_natToBits hx]
  dsimp only
  simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply, CommTree.reachLabel_bob,
    CommTree.reachLabel_leaf]
  cases disjK n k (x, y) <;> simp

/-- One round of shared randomness for the Section 5 Las Vegas protocol. -/
abbrev LVStepRand (n k : ℕ) : Type :=
  (Fin ((2 * k + 4) * 2 ^ k) → (Fin n → Bool)) ×
    Fin (Nat.clog 2 (n + 2) + 1) × Fin (k + 1)

/-- Pick an element from a nonempty `Finset (Fin n)` using index `idx : Fin (k + 1)`. -/
@[expose] def pickFromFinset {n k : ℕ} (T : Finset (Fin n)) (idx : Fin (k + 1)) : ℕ :=
  let l := T.sort (· ≤ ·)
  if h : 0 < l.length then (l[idx.1 % l.length]'(Nat.mod_lt _ h)).1 else 0

lemma pickFromFinset_lt {n k : ℕ} {T : Finset (Fin n)} (hT : T.Nonempty)
    (idx : Fin (k + 1)) : pickFromFinset T idx < n := by
  unfold pickFromFinset
  have hlen : 0 < (T.sort (· ≤ ·)).length := by
    rw [Finset.length_sort]
    exact Finset.card_pos.mpr hT
  simp only [hlen, ↓reduceDIte]
  exact ((T.sort (· ≤ ·))[idx.1 % (T.sort (· ≤ ·)).length]'(Nat.mod_lt _ hlen)).isLt

lemma pickFromFinset_mem {n k : ℕ} {T : Finset (Fin n)} (hT : T.Nonempty)
    (idx : Fin (k + 1)) : ⟨pickFromFinset T idx, pickFromFinset_lt hT idx⟩ ∈ T := by
  unfold pickFromFinset
  have hlen : 0 < (T.sort (· ≤ ·)).length := by
    rw [Finset.length_sort]
    exact Finset.card_pos.mpr hT
  simp only [hlen, ↓reduceDIte]
  exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)

lemma count_pickFromFinset_mem {n k : ℕ} (S T : Finset (Fin n)) (hT : T.card ≤ k + 1)
    (hTpos : 0 < T.card) :
    ((S ∩ T).card : ℝ) * (k + 1 : ℝ) ≤
      2 * (T.card : ℝ) *
        ((Finset.univ.filter fun idx : Fin (k + 1) ↦
          ∃ h : pickFromFinset T idx < n, ⟨pickFromFinset T idx, h⟩ ∈ S).card : ℝ) := by
  let l := T.sort (· ≤ ·)
  have hlen : l.length = T.card := Finset.length_sort _
  have hpos : 0 < l.length := by rw [hlen]; exact hTpos
  let q := (k + 1) / T.card
  have hq_pos : 1 ≤ q := Nat.div_pos hT hTpos
  have hq_bound : k + 1 ≤ 2 * T.card * q := by
    have hrem : k + 1 < T.card * (q + 1) := Nat.lt_mul_div_succ (k + 1) hTpos
    nlinarith
  have hmap : ∀ i : Fin T.card, ∀ j : Fin q,
      pickFromFinset T ⟨j.1 * T.card + i.1, by
        have := j.2; have := i.2
        calc j.1 * T.card + i.1
            < j.1 * T.card + T.card := by omega
          _ = (j.1 + 1) * T.card := by ring
          _ ≤ q * T.card := Nat.mul_le_mul_right _ (by omega)
          _ ≤ k + 1 := Nat.div_mul_le_self _ _⟩ = (l[i.1]'(by omega)).1 := by
    intro i j
    unfold pickFromFinset
    dsimp only [l] at hpos ⊢
    simp only [hpos, ↓reduceDIte]
    have hmod : (j.1 * T.card + i.1) % l.length = i.1 := by
      rw [hlen, add_comm (j.1 * T.card), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
    congr 2
  let goodI : Finset (Fin T.card) := Finset.univ.filter fun i : Fin T.card ↦ l[i.1]'(by omega) ∈ S
  have hgoodI_card : (S ∩ T).card ≤ goodI.card := by
    have heq : S ∩ T = goodI.image (fun i : Fin T.card ↦ l[i.1]'(by omega)) := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_image, goodI, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hzS, hzT⟩
        have hzl : z ∈ l := (Finset.mem_sort (· ≤ ·)).mpr hzT
        obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp hzl
        exact ⟨⟨idx, by omega⟩, by simpa [hval] using hzS, hval⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨hi, (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)⟩
    rw [heq]
    exact Finset.card_image_le
  have hinj : (goodI.card * q) ≤
      (Finset.univ.filter fun idx : Fin (k + 1) ↦
        ∃ h : pickFromFinset T idx < n, ⟨pickFromFinset T idx, h⟩ ∈ S).card := by
    let f : Fin T.card × Fin q → Fin (k + 1) := fun ⟨i, j⟩ ↦
      ⟨j.1 * T.card + i.1, by
        have := j.2; have := i.2
        calc j.1 * T.card + i.1
            < j.1 * T.card + T.card := by omega
          _ = (j.1 + 1) * T.card := by ring
          _ ≤ q * T.card := Nat.mul_le_mul_right _ (by omega)
          _ ≤ k + 1 := Nat.div_mul_le_self _ _⟩
    have hf_inj : Function.Injective f := by
      intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
      have hv : j₁.1 * T.card + i₁.1 = j₂.1 * T.card + i₂.1 := congrArg Fin.val h
      have hi : i₁.1 = i₂.1 := by
        have := congrArg (· % T.card) hv
        rwa [add_comm (j₁.1 * T.card), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i₁.2,
          add_comm (j₂.1 * T.card), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i₂.2] at this
      have hj : j₁.1 = j₂.1 := by
        have : j₁.1 * T.card = j₂.1 * T.card := by omega
        exact Nat.eq_of_mul_eq_mul_right hTpos this
      exact Prod.ext (Fin.ext hi) (Fin.ext hj)
    calc goodI.card * q
        = (goodI ×ˢ (Finset.univ : Finset (Fin q))).card := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      _ = ((goodI ×ˢ (Finset.univ : Finset (Fin q))).image f).card :=
          (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (Finset.univ.filter fun idx : Fin (k + 1) ↦
            ∃ h : pickFromFinset T idx < n, ⟨pickFromFinset T idx, h⟩ ∈ S).card := by
          refine Finset.card_le_card fun idx hidx ↦ ?_
          rcases Finset.mem_image.mp hidx with ⟨⟨i, j⟩, hij, rfl⟩
          have hi := (Finset.mem_filter.mp (Finset.mem_product.mp hij).1).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hlt : pickFromFinset T (f (i, j)) < n :=
            pickFromFinset_lt (Finset.card_pos.mp hTpos) _
          refine ⟨hlt, ?_⟩
          have heq : (⟨pickFromFinset T (f (i, j)), hlt⟩ : Fin n) = l[i.1]'(by omega) := by
            ext; exact hmap i j
          rw [heq]
          exact hi
  have hnat : (S ∩ T).card * (k + 1) ≤
      2 * T.card * (Finset.univ.filter fun idx : Fin (k + 1) ↦
        ∃ h : pickFromFinset T idx < n, ⟨pickFromFinset T idx, h⟩ ∈ S).card := by
    calc (S ∩ T).card * (k + 1)
        ≤ goodI.card * (2 * T.card * q) := Nat.mul_le_mul hgoodI_card hq_bound
      _ = 2 * T.card * (goodI.card * q) := by ring
      _ ≤ 2 * T.card *
            (Finset.univ.filter fun idx : Fin (k + 1) ↦
              ∃ h : pickFromFinset T idx < n, ⟨pickFromFinset T idx, h⟩ ∈ S).card :=
          Nat.mul_le_mul_left _ hinj
  exact_mod_cast hnat

/-- Recursive Section 5 Las Vegas communication tree with fuel `fuel`.
Invariant: `S_cur.card = s`, `T_cur.card = t`, and `Disjoint S_cur T_cur ↔ Disjoint x.1 y.1`. -/
@[expose] noncomputable def lvTree (n k : ℕ) :
    ∀ (fuel : ℕ), (Fin fuel → LVStepRand n k) → (Fin n → Bool) → ℕ → ℕ →
      CommTree (KSubset n k) (KSubset n k) Bool
  | fuel, r, mask, s, t =>
    if hs0 : s = 0 ∨ t = 0 then CommTree.leaf true
    else if hk : ¬ (s ≤ k ∧ t ≤ k) then detDisjTree n k
    else match fuel with
    | 0 => detDisjTree n k
    | fuel' + 1 =>
      let hsk : s ≤ k := (not_not.mp hk).1
      let htk : t ≤ k := (not_not.mp hk).2
      let step := r 0
      let r' : Fin fuel' → LVStepRand n k := fun i ↦ r i.succ
      let Z := step.1
      let c := step.2.1
      let jIdx := step.2.2
      let wElem := Nat.clog 2 (n + 2)
      if hst : s ≤ t then
        let M := (s + t + 4) * 2 ^ s
        let hM : M ≤ (2 * k + 4) * 2 ^ k :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hsk)
        let Zs : ℕ → (Fin n → Bool) := fun i ↦
          if hi : i < M then Z ⟨i, lt_of_lt_of_le hi hM⟩ else fun _ ↦ false
        let wA := Nat.clog 2 (M + 1)
        let wB := Nat.clog 2 (t + 1)
        CommTree.ofAliceBits wA
          (fun x ↦ natToBits wA (firstSubsetIndex M Zs (x.1.filter fun z ↦ mask z = true)))
          fun bsA ↦
            let a := bitsToNat bsA
            if ha : a < M then
              CommTree.ofBobBits wB
                (fun y ↦ natToBits wB
                  (((y.1.filter fun z ↦ mask z = true).filter
                    (fun z ↦ Zs a z = true)).card))
                fun bsB ↦
                  let t' := bitsToNat bsB
                  if ht0 : t' = 0 then CommTree.leaf true
                  else if hshrink : 4 * t' ≤ 3 * t then
                    lvTree n k fuel' r' (fun z ↦ mask z && Zs a z) s t'
                  else if hc : c.1 < t then
                    CommTree.ofBobBits wElem
                      (fun y ↦ natToBits wElem
                        (pickFromFinset (y.1.filter fun z ↦ mask z = true) jIdx))
                      fun bsJ ↦
                        let jVal := bitsToNat bsJ
                        if hj : jVal < n then
                          CommTree.alice
                            (fun x ↦ decide (⟨jVal, hj⟩ ∈ x.1.filter fun z ↦ mask z = true))
                            (lvTree n k fuel' r' mask s t)
                            (CommTree.leaf false)
                        else lvTree n k fuel' r' mask s t
                  else lvTree n k fuel' r' mask s t
            else lvTree n k fuel' r' mask s t
      else
        let M := (t + s + 4) * 2 ^ t
        let hM : M ≤ (2 * k + 4) * 2 ^ k :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) htk)
        let Zt : ℕ → (Fin n → Bool) := fun i ↦
          if hi : i < M then Z ⟨i, lt_of_lt_of_le hi hM⟩ else fun _ ↦ false
        let wB := Nat.clog 2 (M + 1)
        let wA := Nat.clog 2 (s + 1)
        CommTree.ofBobBits wB
          (fun y ↦ natToBits wB (firstSubsetIndex M Zt (y.1.filter fun z ↦ mask z = true)))
          fun bsB ↦
            let a := bitsToNat bsB
            if ha : a < M then
              CommTree.ofAliceBits wA
                (fun x ↦ natToBits wA
                  (((x.1.filter fun z ↦ mask z = true).filter
                    (fun z ↦ Zt a z = true)).card))
                fun bsA ↦
                  let s' := bitsToNat bsA
                  if hs0' : s' = 0 then CommTree.leaf true
                  else if hshrink : 4 * s' ≤ 3 * s then
                    lvTree n k fuel' r' (fun z ↦ mask z && Zt a z) s' t
                  else if hc : c.1 < s then
                    CommTree.ofAliceBits wElem
                      (fun x ↦ natToBits wElem
                        (pickFromFinset (x.1.filter fun z ↦ mask z = true) jIdx))
                      fun bsJ ↦
                        let jVal := bitsToNat bsJ
                        if hj : jVal < n then
                          CommTree.bob
                            (fun y ↦ decide (⟨jVal, hj⟩ ∈ y.1.filter fun z ↦ mask z = true))
                            (lvTree n k fuel' r' mask s t)
                            (CommTree.leaf false)
                        else lvTree n k fuel' r' mask s t
                  else lvTree n k fuel' r' mask s t
            else lvTree n k fuel' r' mask s t

lemma cost_ofAliceBits {X Y Z : Type*} (w : ℕ) (f : X → Fin w → Bool)
    (g : (Fin w → Bool) → CommTree X Y Z) (x : X) (y : Y) :
    (CommTree.ofAliceBits w f g).cost x y = w + (g (f x)).cost x y := by
  induction w with
  | zero =>
    have hfun : Fin.elim0 = f x := by ext i; exact Fin.elim0 i
    rw [CommTree.ofAliceBits_zero, hfun, Nat.zero_add]
  | succ w ih =>
    rw [CommTree.ofAliceBits_succ, CommTree.cost_def]
    cases hf0 : f x 0
    · simp only [hf0, Bool.false_eq_true, ↓reduceIte]
      rw [ih (fun x ↦ Fin.tail (f x)) (fun bs ↦ g (Fin.cons false bs))]
      have hcons : Fin.cons false (Fin.tail (f x)) = f x := by
        ext i; refine Fin.cases ?_ (fun j ↦ rfl) i; exact hf0.symm
      rw [hcons]; omega
    · simp only [hf0, ↓reduceIte]
      rw [ih (fun x ↦ Fin.tail (f x)) (fun bs ↦ g (Fin.cons true bs))]
      have hcons : Fin.cons true (Fin.tail (f x)) = f x := by
        ext i; refine Fin.cases ?_ (fun j ↦ rfl) i; exact hf0.symm
      rw [hcons]; omega

lemma cost_ofBobBits {X Y Z : Type*} (w : ℕ) (f : Y → Fin w → Bool)
    (g : (Fin w → Bool) → CommTree X Y Z) (x : X) (y : Y) :
    (CommTree.ofBobBits w f g).cost x y = w + (g (f y)).cost x y := by
  induction w with
  | zero =>
    have hfun : Fin.elim0 = f y := by ext i; exact Fin.elim0 i
    rw [CommTree.ofBobBits_zero, hfun, Nat.zero_add]
  | succ w ih =>
    rw [CommTree.ofBobBits_succ, CommTree.cost_def]
    cases hf0 : f y 0
    · simp only [hf0, Bool.false_eq_true, ↓reduceIte]
      rw [ih (fun y ↦ Fin.tail (f y)) (fun bs ↦ g (Fin.cons false bs))]
      have hcons : Fin.cons false (Fin.tail (f y)) = f y := by
        ext i; refine Fin.cases ?_ (fun j ↦ rfl) i; exact hf0.symm
      rw [hcons]; omega
    · simp only [hf0, ↓reduceIte]
      rw [ih (fun y ↦ Fin.tail (f y)) (fun bs ↦ g (Fin.cons true bs))]
      have hcons : Fin.cons true (Fin.tail (f y)) = f y := by
        ext i; refine Fin.cases ?_ (fun j ↦ rfl) i; exact hf0.symm
      rw [hcons]; omega

lemma lvTree_reachLabel (n k fuel : ℕ) (r : Fin fuel → LVStepRand n k)
    (mask : Fin n → Bool) (s t : ℕ) (x y : KSubset n k)
    (hs : (x.1.filter fun z ↦ mask z = true).card = s)
    (ht : (y.1.filter fun z ↦ mask z = true).card = t)
    (hdisj : Disjoint (x.1.filter fun z ↦ mask z = true) (y.1.filter fun z ↦ mask z = true) ↔
      Disjoint x.1 y.1) :
    (lvTree n k fuel r mask s t).reachLabel x y = disjK n k (x, y) := by
  induction fuel generalizing mask s t with
  | zero =>
    unfold lvTree
    by_cases hs0 : s = 0 ∨ t = 0
    · simp only [hs0, ↓reduceDIte]
      rcases hs0 with rfl | rfl
      · have hS0 : x.1.filter (fun z ↦ mask z = true) = ∅ := Finset.card_eq_zero.mp hs
        have hD : Disjoint x.1 y.1 := hdisj.mp (by rw [hS0]; exact Finset.disjoint_empty_left _)
        simp [CommTree.reachLabel_leaf, disjK, hD]
      · have hT0 : y.1.filter (fun z ↦ mask z = true) = ∅ := Finset.card_eq_zero.mp ht
        have hD : Disjoint x.1 y.1 := hdisj.mp (by rw [hT0]; exact Finset.disjoint_empty_right _)
        simp [CommTree.reachLabel_leaf, disjK, hD]
    · simp only [hs0, ↓reduceDIte]
      split_ifs <;> exact detDisjTree_reachLabel n k x y
  | succ fuel' ih =>
    unfold lvTree
    by_cases hs0 : s = 0 ∨ t = 0
    · simp only [hs0, ↓reduceDIte]
      rcases hs0 with rfl | rfl
      · have hS0 : x.1.filter (fun z ↦ mask z = true) = ∅ := Finset.card_eq_zero.mp hs
        have hD : Disjoint x.1 y.1 := hdisj.mp (by rw [hS0]; exact Finset.disjoint_empty_left _)
        simp [CommTree.reachLabel_leaf, disjK, hD]
      · have hT0 : y.1.filter (fun z ↦ mask z = true) = ∅ := Finset.card_eq_zero.mp ht
        have hD : Disjoint x.1 y.1 := hdisj.mp (by rw [hT0]; exact Finset.disjoint_empty_right _)
        simp [CommTree.reachLabel_leaf, disjK, hD]
    · by_cases hk : s ≤ k ∧ t ≤ k
      swap
      · simp only [hs0, hk, ↓reduceDIte]
        exact detDisjTree_reachLabel n k x y
      have hnk : ¬ (¬ (s ≤ k ∧ t ≤ k)) := not_not.mpr hk
      simp only [hs0, hnk, ↓reduceDIte]
      by_cases hst : s ≤ t
      · simp only [hst, ↓reduceDIte]
        rw [CommTree.reachLabel_ofAliceBits]
        let M := (s + t + 4) * 2 ^ s
        have hsk : s ≤ k := hk.1
        have hM : M ≤ (2 * k + 4) * 2 ^ k :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hsk)
        let Zs : ℕ → (Fin n → Bool) := fun i ↦
          if hi : i < M then (r 0).1 ⟨i, lt_of_lt_of_le hi hM⟩ else fun _ ↦ false
        let S_cur := x.1.filter fun z ↦ mask z = true
        let T_cur := y.1.filter fun z ↦ mask z = true
        have ha_le : firstSubsetIndex M Zs S_cur ≤ M := firstSubsetIndex_le Zs S_cur
        have ha_lt : firstSubsetIndex M Zs S_cur < 2 ^ Nat.clog 2 (M + 1) :=
          lt_of_le_of_lt ha_le
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self M) (Nat.le_pow_clog (by norm_num) (M + 1)))
        rw [bitsToNat_natToBits ha_lt]
        by_cases ha : firstSubsetIndex M Zs S_cur < M
        · rw [dite_eq_left_of_eq_true (eq_true ha)]
          rw [CommTree.reachLabel_ofBobBits]
          let T' := T_cur.filter fun z ↦ Zs (firstSubsetIndex M Zs S_cur) z = true
          have ht'_le : T'.card ≤ t := by rw [← ht]; exact Finset.card_filter_le _ _
          have ht'_lt : T'.card < 2 ^ Nat.clog 2 (t + 1) :=
            lt_of_le_of_lt ht'_le
              (Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (Nat.le_pow_clog (by norm_num) (t + 1)))
          rw [bitsToNat_natToBits ht'_lt]
          have hsub_S : ∀ z ∈ S_cur, Zs (firstSubsetIndex M Zs S_cur) z = true :=
            firstSubsetIndex_spec ha
          have hdisj_next :
              Disjoint (x.1.filter fun z ↦ (mask z && Zs (firstSubsetIndex M Zs S_cur) z) = true)
                (y.1.filter fun z ↦ (mask z && Zs (firstSubsetIndex M Zs S_cur) z) = true) ↔
                Disjoint x.1 y.1 := by
            rw [← hdisj]
            constructor
            · intro hD
              rw [Finset.disjoint_left] at hD ⊢
              intro z hzS hzT
              have hzZ := hsub_S z hzS
              exact hD (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzS).1, by
                  simp [(Finset.mem_filter.mp hzS).2, hzZ]⟩)
                (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzT).1, by
                  simp [(Finset.mem_filter.mp hzT).2, hzZ]⟩)
            · intro hD
              rw [Finset.disjoint_left] at hD ⊢
              intro z hzS hzT
              exact hD (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzS).1, by simp_all⟩)
                (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzT).1, by simp_all⟩)
          by_cases ht0 : T'.card = 0
          · simp only [ht0, ↓reduceDIte, CommTree.reachLabel_leaf]
            have hT'0 : T' = ∅ := Finset.card_eq_zero.mp ht0
            have hD' : Disjoint S_cur T_cur := by
              rw [Finset.disjoint_left]
              intro z hzS hzT
              have : z ∈ T' := Finset.mem_filter.mpr ⟨hzT, hsub_S z hzS⟩
              rw [hT'0] at this; exact Finset.notMem_empty z this
            have hD : Disjoint x.1 y.1 := hdisj.mp hD'
            simp [disjK, hD]
          · simp only [ht0, ↓reduceDIte]
            by_cases hshrink : 4 * T'.card ≤ 3 * t
            · simp only [hshrink, ↓reduceDIte]
              refine ih (fun i ↦ r i.succ) _ s T'.card ?_ ?_ hdisj_next
              · trans S_cur.card
                · congr 1; ext z
                  simp only [S_cur, Finset.mem_filter, Bool.and_eq_true]
                  exact ⟨fun ⟨hx, hm, _⟩ ↦ ⟨hx, hm⟩, fun ⟨hx, hm⟩ ↦
                    ⟨hx, hm, hsub_S z (Finset.mem_filter.mpr ⟨hx, hm⟩)⟩⟩
                · exact hs
              · congr 1; ext z
                simp only [T', T_cur, Bool.and_eq_true, Finset.mem_filter, and_assoc]
                rfl
            · simp only [hshrink, ↓reduceDIte]
              by_cases hc : (r 0).2.1.1 < t
              · simp only [hc, ↓reduceDIte]
                rw [CommTree.reachLabel_ofBobBits]
                have hTne : T_cur.Nonempty := Finset.card_pos.mp (by dsimp [T_cur]; rw [ht]; omega)
                have hj_lt_n : pickFromFinset T_cur (r 0).2.2 < n :=
                  pickFromFinset_lt hTne (r 0).2.2
                have hj_lt_pow : pickFromFinset T_cur (r 0).2.2 < 2 ^ Nat.clog 2 (n + 2) :=
                  lt_of_lt_of_le hj_lt_n (Nat.le_trans (Nat.le_add_right n 2)
                    (Nat.le_pow_clog (by norm_num) (n + 2)))
                rw [bitsToNat_natToBits hj_lt_pow]
                simp only [hj_lt_n, ↓reduceDIte, CommTree.reachLabel_alice]
                by_cases hjS : ⟨pickFromFinset T_cur (r 0).2.2, hj_lt_n⟩ ∈ S_cur
                · have hjT : ⟨pickFromFinset T_cur (r 0).2.2, hj_lt_n⟩ ∈ T_cur :=
                    pickFromFinset_mem hTne (r 0).2.2
                  have hnotD : ¬ Disjoint x.1 y.1 := fun hD ↦
                    Finset.disjoint_left.mp (hdisj.mpr hD) hjS hjT
                  split_ifs with hdec
                  · simp [CommTree.reachLabel_leaf, disjK, hnotD]
                  · exfalso; apply hdec; simpa [S_cur] using hjS
                · split_ifs with hdec
                  · exfalso; exact hjS (by simpa [S_cur] using hdec)
                  · exact ih (fun i ↦ r i.succ) mask s t hs ht hdisj
              · simp only [hc, ↓reduceDIte]
                exact ih (fun i ↦ r i.succ) mask s t hs ht hdisj
        · rw [dite_eq_right_of_eq_false (eq_false ha)]
          exact ih (fun i ↦ r i.succ) mask s t hs ht hdisj
      · simp only [hst, ↓reduceDIte]
        -- `t < s` (symmetric)
        rw [CommTree.reachLabel_ofBobBits]
        let M := (t + s + 4) * 2 ^ t
        have htk : t ≤ k := hk.2
        have hM : M ≤ (2 * k + 4) * 2 ^ k :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) htk)
        let Zt : ℕ → (Fin n → Bool) := fun i ↦
          if hi : i < M then (r 0).1 ⟨i, lt_of_lt_of_le hi hM⟩ else fun _ ↦ false
        let S_cur := x.1.filter fun z ↦ mask z = true
        let T_cur := y.1.filter fun z ↦ mask z = true
        have ha_le : firstSubsetIndex M Zt T_cur ≤ M := firstSubsetIndex_le Zt T_cur
        have ha_lt : firstSubsetIndex M Zt T_cur < 2 ^ Nat.clog 2 (M + 1) :=
          lt_of_le_of_lt ha_le
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self M) (Nat.le_pow_clog (by norm_num) (M + 1)))
        rw [bitsToNat_natToBits ha_lt]
        by_cases ha : firstSubsetIndex M Zt T_cur < M
        · rw [dite_eq_left_of_eq_true (eq_true ha)]
          rw [CommTree.reachLabel_ofAliceBits]
          let S' := S_cur.filter fun z ↦ Zt (firstSubsetIndex M Zt T_cur) z = true
          have hs'_le : S'.card ≤ s := by rw [← hs]; exact Finset.card_filter_le _ _
          have hs'_lt : S'.card < 2 ^ Nat.clog 2 (s + 1) :=
            lt_of_le_of_lt hs'_le
              (Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (Nat.le_pow_clog (by norm_num) (s + 1)))
          rw [bitsToNat_natToBits hs'_lt]
          have hsub_T : ∀ z ∈ T_cur, Zt (firstSubsetIndex M Zt T_cur) z = true :=
            firstSubsetIndex_spec ha
          have hdisj_next :
              Disjoint (x.1.filter fun z ↦ (mask z && Zt (firstSubsetIndex M Zt T_cur) z) = true)
                (y.1.filter fun z ↦ (mask z && Zt (firstSubsetIndex M Zt T_cur) z) = true) ↔
                Disjoint x.1 y.1 := by
            rw [← hdisj]
            constructor
            · intro hD
              rw [Finset.disjoint_left] at hD ⊢
              intro z hzS hzT
              have hzZ := hsub_T z hzT
              exact hD (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzS).1, by
                  simp [(Finset.mem_filter.mp hzS).2, hzZ]⟩)
                (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzT).1, by
                  simp [(Finset.mem_filter.mp hzT).2, hzZ]⟩)
            · intro hD
              rw [Finset.disjoint_left] at hD ⊢
              intro z hzS hzT
              exact hD (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzS).1, by simp_all⟩)
                (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzT).1, by simp_all⟩)
          by_cases hs0' : S'.card = 0
          · simp only [hs0', ↓reduceDIte, CommTree.reachLabel_leaf]
            have hS'0 : S' = ∅ := Finset.card_eq_zero.mp hs0'
            have hD' : Disjoint S_cur T_cur := by
              rw [Finset.disjoint_left]
              intro z hzS hzT
              have : z ∈ S' := Finset.mem_filter.mpr ⟨hzS, hsub_T z hzT⟩
              rw [hS'0] at this; exact Finset.notMem_empty z this
            have hD : Disjoint x.1 y.1 := hdisj.mp hD'
            simp [disjK, hD]
          · simp only [hs0', ↓reduceDIte]
            by_cases hshrink : 4 * S'.card ≤ 3 * s
            · simp only [hshrink, ↓reduceDIte]
              refine ih (fun i ↦ r i.succ) _ S'.card t ?_ ?_ hdisj_next
              · congr 1; ext z
                simp only [S', S_cur, Bool.and_eq_true, Finset.mem_filter, and_assoc]
                rfl
              · trans T_cur.card
                · congr 1; ext z
                  simp only [T_cur, Finset.mem_filter, Bool.and_eq_true]
                  exact ⟨fun ⟨hy, hm, _⟩ ↦ ⟨hy, hm⟩, fun ⟨hy, hm⟩ ↦
                    ⟨hy, hm, hsub_T z (Finset.mem_filter.mpr ⟨hy, hm⟩)⟩⟩
                · exact ht
            · simp only [hshrink, ↓reduceDIte]
              by_cases hc : (r 0).2.1.1 < s
              · simp only [hc, ↓reduceDIte]
                rw [CommTree.reachLabel_ofAliceBits]
                have hSne : S_cur.Nonempty := Finset.card_pos.mp (by dsimp [S_cur]; rw [hs]; omega)
                have hj_lt_n : pickFromFinset S_cur (r 0).2.2 < n :=
                  pickFromFinset_lt hSne (r 0).2.2
                have hj_lt_pow : pickFromFinset S_cur (r 0).2.2 < 2 ^ Nat.clog 2 (n + 2) :=
                  lt_of_lt_of_le hj_lt_n (Nat.le_trans (Nat.le_add_right n 2)
                    (Nat.le_pow_clog (by norm_num) (n + 2)))
                rw [bitsToNat_natToBits hj_lt_pow]
                simp only [hj_lt_n, ↓reduceDIte, CommTree.reachLabel_bob]
                by_cases hjT : ⟨pickFromFinset S_cur (r 0).2.2, hj_lt_n⟩ ∈ T_cur
                · have hjS : ⟨pickFromFinset S_cur (r 0).2.2, hj_lt_n⟩ ∈ S_cur :=
                    pickFromFinset_mem hSne (r 0).2.2
                  have hnotD : ¬ Disjoint x.1 y.1 := fun hD ↦
                    Finset.disjoint_left.mp (hdisj.mpr hD) hjS hjT
                  split_ifs with hdec
                  · simp [CommTree.reachLabel_leaf, disjK, hnotD]
                  · exfalso; apply hdec; simpa [T_cur] using hjT
                · split_ifs with hdec
                  · exfalso; exact hjT (by simpa [T_cur] using hdec)
                  · exact ih (fun i ↦ r i.succ) mask s t hs ht hdisj
              · simp only [hc, ↓reduceDIte]
                exact ih (fun i ↦ r i.succ) mask s t hs ht hdisj
        · rw [dite_eq_right_of_eq_false (eq_false ha)]
          exact ih (fun i ↦ r i.succ) mask s t hs ht hdisj

/-! ### Expected Cost Analysis for Theorem 1.5 -/

lemma avg_fin_cons {α : Type*} [Fintype α] (fuel : ℕ)
    (g : (Fin (fuel + 1) → α) → ℝ) :
    (∑ r : Fin (fuel + 1) → α, g r) / (Fintype.card (Fin (fuel + 1) → α) : ℝ) =
      (∑ a : α, (∑ r' : Fin fuel → α, g (Fin.cons a r')) /
        (Fintype.card (Fin fuel → α) : ℝ)) / (Fintype.card α : ℝ) := by
  let e : (Fin (fuel + 1) → α) ≃ α × (Fin fuel → α) :=
    { toFun := fun r ↦ (r 0, fun i ↦ r i.succ)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun r ↦ by ext i; refine Fin.cases rfl (fun j ↦ rfl) i
      right_inv := fun ⟨a, r'⟩ ↦ Prod.ext rfl (by ext i; rfl) }
  have hsum : (∑ r : Fin (fuel + 1) → α, g r) =
      ∑ a : α, ∑ r' : Fin fuel → α, g (Fin.cons a r') := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    rfl
  have hcard : (Fintype.card (Fin (fuel + 1) → α) : ℝ) =
      (Fintype.card α : ℝ) * (Fintype.card (Fin fuel → α) : ℝ) := by
    simp [Fintype.card_fin, pow_succ']
  rw [hsum, hcard, ← Finset.sum_div, div_div, mul_comm]

lemma avg_restrict_prefix {α : Type*} [Fintype α] [Nonempty α] {M N : ℕ} (hMN : M ≤ N)
    (g : (Fin M → α) → ℝ) :
    (∑ Z : Fin N → α, g (fun i ↦ Z ⟨i.1, lt_of_lt_of_le i.2 hMN⟩)) /
        (Fintype.card (Fin N → α) : ℝ) =
      (∑ Z' : Fin M → α, g Z') / (Fintype.card (Fin M → α) : ℝ) := by
  let rest := { i : Fin N // M ≤ i.1 }
  let e : (Fin N → α) ≃ (Fin M → α) × (rest → α) :=
    { toFun := fun Z ↦ (fun i ↦ Z ⟨i.1, lt_of_lt_of_le i.2 hMN⟩, fun i ↦ Z i.1)
      invFun := fun p i ↦ if hi : i.1 < M then p.1 ⟨i.1, hi⟩ else p.2 ⟨i, Nat.le_of_not_lt hi⟩
      left_inv := fun Z ↦ by
        ext i; by_cases hi : i.1 < M <;> simp [hi]
      right_inv := fun ⟨Z', Z''⟩ ↦ by
        ext i
        · simp [i.2]
        · have hnot : ¬ (i.1 : Fin N).1 < M := Nat.not_lt_of_ge i.2
          simp [hnot] }
  have hsum : (∑ Z : Fin N → α, g (fun i ↦ Z ⟨i.1, lt_of_lt_of_le i.2 hMN⟩)) =
      (Fintype.card (rest → α) : ℝ) * ∑ Z' : Fin M → α, g Z' := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hconst : ∀ Z' : Fin M → α,
        (∑ Z'' : rest → α, g (fun i ↦ e.symm (Z', Z'') ⟨i.1, lt_of_lt_of_le i.2 hMN⟩)) =
          (Fintype.card (rest → α) : ℝ) * g Z' := by
      intro Z'
      have heq : ∀ Z'' : rest → α,
          (fun i : Fin M ↦ e.symm (Z', Z'') ⟨i.1, lt_of_lt_of_le i.2 hMN⟩) = Z' := by
        intro Z''; ext i; simp [e, i.2]
      simp_rw [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [hconst, ← Finset.mul_sum]
  have hcard : (Fintype.card (Fin N → α) : ℝ) =
      (Fintype.card (rest → α) : ℝ) * (Fintype.card (Fin M → α) : ℝ) := by
    have he := Fintype.card_congr e
    rw [Fintype.card_prod] at he
    push_cast [he]
    ring
  have hpos : (0 : ℝ) < (Fintype.card (rest → α) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [hsum, hcard, mul_div_mul_left _ _ hpos.ne']

lemma exp_neg_six_le : Real.exp (-6 : ℝ) ≤ 1 / 100 := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have h12 : (3 / 2 : ℝ) ^ 12 ≤ Real.exp 6 := by
    have := pow_le_pow_left₀ (by norm_num) h1 12
    rw [← Real.exp_nat_mul] at this
    norm_num at this
    linarith
  have h100 : (100 : ℝ) ≤ Real.exp 6 := by
    have : (100 : ℝ) ≤ (3 / 2 : ℝ) ^ 12 := by norm_num
    linarith
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ (by norm_num) (by linarith)

lemma rpow_16_27_bound (t : ℕ) (ht : 1 ≤ t) :
    ((16 : ℝ) / 27) ^ (3 * (t : ℝ) / 16) ≤ 91 / 100 := by
  have hmon : ((16 : ℝ) / 27) ^ (3 * (t : ℝ) / 16) ≤ ((16 : ℝ) / 27) ^ ((3 : ℝ) / 16) := by
    refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  have hpow : (((16 : ℝ) / 27) ^ ((3 : ℝ) / 16)) ^ 16 ≤ (91 / 100 : ℝ) ^ 16 := by
    rw [← Real.rpow_natCast _ 16, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact hmon.trans (le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow)

lemma rpow_16_27_mul_t_le (t : ℕ) :
    ((16 : ℝ) / 27) ^ (3 * (t : ℝ) / 16) * (t : ℝ) ≤ 10 := by
  by_cases ht : t ≤ 10
  · have h1 : ((16 : ℝ) / 27) ^ (3 * (t : ℝ) / 16) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
    have ht_real : (t : ℝ) ≤ 10 := by exact_mod_cast ht
    nlinarith
  · have ht1 : 1 ≤ t := by omega
    have hbase : ((16 : ℝ) / 27) ^ ((3 : ℝ) / 16) ≤ 91 / 100 := by
      have hpow : (((16 : ℝ) / 27) ^ ((3 : ℝ) / 16)) ^ 16 ≤ (91 / 100 : ℝ) ^ 16 := by
        rw [← Real.rpow_natCast _ 16, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
    have hexp : ((16 : ℝ) / 27) ^ (3 * (t : ℝ) / 16) =
        (((16 : ℝ) / 27) ^ ((3 : ℝ) / 16)) ^ t := by
      rw [← Real.rpow_natCast _ t, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [hexp]
    have h91 : (91 / 100 : ℝ) ^ t * (t : ℝ) ≤ 10 := by
      clear hexp hbase ht1
      induction t with
      | zero => norm_num
      | succ m ih =>
        by_cases hm : m ≤ 10
        · have hm1 : (m + 1 : ℝ) ≤ 11 := by exact_mod_cast (by omega : m + 1 ≤ 11)
          have hpow : (91 / 100 : ℝ) ^ (m + 1) ≤ (91 / 100 : ℝ) ^ 11 := by
            by_cases hm10 : m = 10
            · subst hm10; norm_num
            · exfalso; omega
          have hm10 : m = 10 := by omega
          subst hm10
          norm_num
        · have ih' := ih (by omega)
          have hm_real : (11 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 11 ≤ m)
          have hstep : (91 / 100 : ℝ) * ((m : ℝ) + 1) ≤ (m : ℝ) := by linarith
          calc (91 / 100 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ)
              = (91 / 100 : ℝ) ^ m * ((91 / 100 : ℝ) * ((m : ℝ) + 1)) := by
                push_cast; rw [pow_succ]; ring
            _ ≤ (91 / 100 : ℝ) ^ m * (m : ℝ) :=
                mul_le_mul_of_nonneg_left hstep (by positivity)
            _ ≤ 10 := ih'
    have hpow_le : (((16 : ℝ) / 27) ^ ((3 : ℝ) / 16)) ^ t ≤ (91 / 100 : ℝ) ^ t :=
      pow_le_pow_left₀ (by positivity) hbase t
    exact (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg t)).trans h91

lemma clog_step_bound (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    Nat.clog 2 ((s + t + 4) * 2 ^ s + 1) + Nat.clog 2 (t + 1) ≤ 6 * (s + t) := by
  have h1 : (s + t + 4) * 2 ^ s + 1 ≤ 2 ^ (s + s + t + 3) := by
    have hst4 : s + t + 4 + 1 ≤ 2 ^ (s + t + 3) := by
      have : ∀ m : ℕ, m + 5 ≤ 2 ^ (m + 3) := fun m ↦ by
        induction m with
        | zero => norm_num
        | succ m ih => rw [Nat.succ_add, pow_succ']; omega
      exact this (s + t)
    have h2s : 1 ≤ 2 ^ s := Nat.one_le_pow _ 2 (by norm_num)
    calc (s + t + 4) * 2 ^ s + 1
        ≤ (s + t + 4) * 2 ^ s + 2 ^ s := by omega
      _ = (s + t + 5) * 2 ^ s := by ring
      _ ≤ 2 ^ (s + t + 3) * 2 ^ s := Nat.mul_le_mul_right _ hst4
      _ = 2 ^ (s + s + t + 3) := by rw [← pow_add]; congr 1; ring
  have hc1 : Nat.clog 2 ((s + t + 4) * 2 ^ s + 1) ≤ s + s + t + 3 :=
    (Nat.clog_mono_right 2 h1).trans_eq (Nat.clog_pow 2 _ (by norm_num))
  have hc2 : Nat.clog 2 (t + 1) ≤ t + 1 := by
    have htpow : t + 1 ≤ 2 ^ (t + 1) := by
      clear hs ht h1 hc1
      induction t with
      | zero => norm_num
      | succ m ih => rw [pow_succ']; omega
    exact (Nat.clog_mono_right 2 htpow).trans_eq (Nat.clog_pow 2 _ (by norm_num))
  omega

/-- Markov-type lower bound on `|S ∩ T|` when `Pr[4 * t' > 3 * t] ≥ 4 / 5`. -/
lemma markov_intersect_size {n : ℕ} (S T : Finset (Fin n))
    (hheavy : 4 * (2 ^ (T \ S).card : ℝ) / 5 ≤
      ((Finset.univ.filter fun z : { y : Fin n // y ∈ T \ S } → Bool ↦
        3 * T.card < 4 * ((S ∩ T).card +
          (Finset.univ.filter fun y ↦ z y = true).card)).card : ℝ)) :
    T.card ≤ 5 * (S ∩ T).card := by
  let R := { y : Fin n // y ∈ T \ S }
  have hcardR : Fintype.card R = (T \ S).card := Fintype.card_coe _
  have hsum_flip :
      2 * (∑ z : R → Bool, (Finset.univ.filter fun y : R ↦ z y = true).card) =
        2 ^ (T \ S).card * (T \ S).card := by
    let flip : (R → Bool) ≃ (R → Bool) :=
      { toFun := fun z y ↦ !z y
        invFun := fun z y ↦ !z y
        left_inv := fun z ↦ by ext y; simp
        right_inv := fun z ↦ by ext y; simp }
    have hflip : (∑ z : R → Bool, (Finset.univ.filter fun y : R ↦ (!z y) = true).card) =
        ∑ z : R → Bool, (Finset.univ.filter fun y : R ↦ z y = true).card := by
      exact Equiv.sum_comp flip
        (fun z : R → Bool ↦ (Finset.univ.filter fun y : R ↦ z y = true).card)
    have hpair : ∀ z : R → Bool,
        (Finset.univ.filter fun y : R ↦ z y = true).card +
          (Finset.univ.filter fun y : R ↦ (!z y) = true).card = (T \ S).card := by
      intro z
      have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset R))
        (p := fun y ↦ z y = true)
      rw [Finset.card_univ, hcardR] at hc
      have hnot : Finset.univ.filter (fun y : R ↦ (!z y) = true) =
          Finset.univ.filter (fun y : R ↦ ¬ z y = true) := by ext y; simp
      rw [hnot, hc]
    calc 2 * (∑ z : R → Bool, (Finset.univ.filter fun y : R ↦ z y = true).card)
        = (∑ z : R → Bool, (Finset.univ.filter fun y : R ↦ z y = true).card) +
            (∑ z : R → Bool, (Finset.univ.filter fun y : R ↦ (!z y) = true).card) := by
          rw [hflip, two_mul]
      _ = ∑ z : R → Bool, ((Finset.univ.filter fun y : R ↦ z y = true).card +
            (Finset.univ.filter fun y : R ↦ (!z y) = true).card) := by
          rw [← Finset.sum_add_distrib]
      _ = ∑ _z : R → Bool, (T \ S).card := Finset.sum_congr rfl fun z _ ↦ hpair z
      _ = 2 ^ (T \ S).card * (T \ S).card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, hcardR,
            smul_eq_mul]
  let bad := Finset.univ.filter fun z : R → Bool ↦
    3 * T.card < 4 * ((S ∩ T).card + (Finset.univ.filter fun y ↦ z y = true).card)
  have hmarkov_nat : bad.card * (3 * T.card) ≤
      2 ^ (T \ S).card * (4 * (S ∩ T).card + 2 * (T \ S).card) := by
    have hsum_bad : bad.card * (3 * T.card) ≤
        ∑ z ∈ bad, 4 * ((S ∩ T).card + (Finset.univ.filter fun y : R ↦ z y = true).card) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun z hz ↦ ?_
      have := (Finset.mem_filter.mp hz).2
      omega
    have hsum_all :
        ∑ z ∈ bad, 4 * ((S ∩ T).card + (Finset.univ.filter fun y : R ↦ z y = true).card) ≤
        ∑ z : R → Bool, 4 * ((S ∩ T).card + (Finset.univ.filter fun y : R ↦ z y = true).card) :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
    have hsum_eq :
        ∑ z : R → Bool, 4 * ((S ∩ T).card + (Finset.univ.filter fun y : R ↦ z y = true).card) =
          2 ^ (T \ S).card * (4 * (S ∩ T).card + 2 * (T \ S).card) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, hcardR, smul_eq_mul, ← Finset.mul_sum]
      calc 2 ^ (T \ S).card * (4 * (S ∩ T).card) +
            4 * ∑ z : R → Bool, (Finset.univ.filter fun y : R ↦ z y = true).card
          = 2 ^ (T \ S).card * (4 * (S ∩ T).card) +
              2 * (2 * ∑ z : R → Bool, (Finset.univ.filter fun y : R ↦ z y = true).card) := by
            ring
        _ = 2 ^ (T \ S).card * (4 * (S ∩ T).card) + 2 * (2 ^ (T \ S).card * (T \ S).card) := by
            rw [hsum_flip]
        _ = 2 ^ (T \ S).card * (4 * (S ∩ T).card + 2 * (T \ S).card) := by ring
      ring
    exact hsum_bad.trans (hsum_all.trans_eq hsum_eq)
  have hpart : (S ∩ T).card + (T \ S).card = T.card := by
    have h := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h
    omega
  have hreal : (bad.card : ℝ) * (3 * (T.card : ℝ)) ≤
      (2 ^ (T \ S).card : ℝ) * (2 * (T.card : ℝ) + 2 * ((S ∩ T).card : ℝ)) := by
    have h1 : ((bad.card * (3 * T.card) : ℕ) : ℝ) ≤
        ((2 ^ (T \ S).card * (4 * (S ∩ T).card + 2 * (T \ S).card) : ℕ) : ℝ) := by
      exact_mod_cast hmarkov_nat
    have h2 : (4 * ((S ∩ T).card : ℝ) + 2 * ((T \ S).card : ℝ)) =
        2 * (T.card : ℝ) + 2 * ((S ∩ T).card : ℝ) := by
      have hp : ((S ∩ T).card : ℝ) + ((T \ S).card : ℝ) = (T.card : ℝ) := by exact_mod_cast hpart
      linarith
    push_cast at h1
    rw [← h2]
    exact h1
  have hlow : (12 / 5 : ℝ) * (2 ^ (T \ S).card : ℝ) * (T.card : ℝ) ≤
      (bad.card : ℝ) * (3 * (T.card : ℝ)) := by
    have hbad : (4 : ℝ) * (2 ^ (T \ S).card : ℝ) / 5 ≤ (bad.card : ℝ) := hheavy
    nlinarith [show (0 : ℝ) ≤ (T.card : ℝ) from Nat.cast_nonneg _]
  have hpos2 : (0 : ℝ) < (2 ^ (T \ S).card : ℝ) := by positivity
  have hfin : (T.card : ℝ) ≤ 5 * ((S ∩ T).card : ℝ) := by
    nlinarith [hlow.trans hreal]
  exact_mod_cast hfin

/-- General heavy-event probability bound for `firstSubsetIndex M Z S`:
for any `S, T : Finset (Fin n)`, the fraction of `Z : Fin M → (Fin n → Bool)` where
`a = firstSubsetIndex M Z S < M` and `3 * T.card < 4 * (T.filter (Z a · = true)).card`
is at most `(bad.card : ℝ) / 2 ^ (T \ S).card`, where `bad` counts `z : T \ S → Bool` with
`3 * T.card < 4 * ((S ∩ T).card + #{y ∈ T \ S | z y = true})`. -/
lemma firstSubsetIndex_heavy_prob_le {n M : ℕ} (S T : Finset (Fin n)) :
    let bad := Finset.univ.filter fun z : { y : Fin n // y ∈ T \ S } → Bool ↦
      3 * T.card < 4 * ((S ∩ T).card + (Finset.univ.filter fun y ↦ z y = true).card)
    ((Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦
      let Z' : ℕ → Fin n → Bool := fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false
      let a := firstSubsetIndex M Z' S
      a < M ∧ 3 * T.card < 4 * (T.filter (fun y ↦ Z' a y = true)).card).card : ℝ) /
      ((2 : ℝ) ^ n) ^ M ≤ (bad.card : ℝ) / (2 : ℝ) ^ (T \ S).card := by
  classical
  intro bad
  let T0 := T \ S
  let rest : Finset (Fin n) := Finset.univ \ (S ∪ T0)
  let pack : (Fin M → Fin n → Bool) →
      (Fin M → S → Bool) × (Fin M → T0 → Bool) × (Fin M → rest → Bool) :=
    fun Z ↦ (fun a x ↦ Z a x.1, fun a y ↦ Z a y.1, fun a u ↦ Z a u.1)
  have hpack_inj : Function.Injective pack := by
    intro Z₁ Z₂ h
    ext a x
    by_cases hxS : x ∈ S
    · exact congrFun (congrFun (congrArg Prod.fst h) a) ⟨x, hxS⟩
    · by_cases hxT0 : x ∈ T0
      · exact congrFun (congrFun (congrArg (fun p ↦ p.2.1) h) a) ⟨x, hxT0⟩
      · have hxR : x ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxS, hxT0]⟩
        exact congrFun (congrFun (congrArg (fun p ↦ p.2.2) h) a) ⟨x, hxR⟩
  let minA (fS : Fin M → S → Bool) : Option (Fin M) :=
    let s := Finset.univ.filter fun a : Fin M ↦ ∀ x : S, fS a x = true
    if hs : s.Nonempty then some (s.min' hs) else none
  let Sset := (Finset.univ : Finset (Fin M → S → Bool)).sigma fun fS ↦
    match minA fS with
    | some a =>
      (Finset.univ.filter fun fT : Fin M → T0 → Bool ↦ fT a ∈ bad) ×ˢ
        (Finset.univ : Finset (Fin M → rest → Bool))
    | none => ∅
  have himg : (Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦
      let Z' : ℕ → Fin n → Bool := fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false
      let a := firstSubsetIndex M Z' S
      a < M ∧ 3 * T.card < 4 * (T.filter (fun y ↦ Z' a y = true)).card).card ≤ Sset.card := by
    let embed : (Fin M → Fin n → Bool) →
        Sigma (fun _ : Fin M → S → Bool ↦ (Fin M → T0 → Bool) × (Fin M → rest → Bool)) :=
      fun Z ↦ ⟨(pack Z).1, (pack Z).2⟩
    refine Finset.card_le_card_of_injOn embed ?_ ?_
    · intro Z hZ
      rcases (Finset.mem_filter.mp hZ).2 with ⟨haM, hheavy⟩
      let Z' : ℕ → Fin n → Bool := fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false
      let a : Fin M := ⟨firstSubsetIndex M Z' S, haM⟩
      have haS : ∀ x ∈ S, Z a x = true := by
        intro x hx
        have := firstSubsetIndex_spec haM x hx
        simpa [Z', haM, a] using this
      have haMin : ∀ b : Fin M, b < a → ¬ ∀ x ∈ S, Z b x = true := by
        intro b hb hS
        have hex := (firstSubsetIndex_lt_iff Z' S).mp haM
        have hfind : Nat.find hex = a.1 := by simp [a, firstSubsetIndex, hex]
        have hmin := Nat.find_min hex (m := b.1) (by rw [hfind]; exact hb)
        exact hmin ⟨b.2, fun x hx ↦ by simpa [Z', b.2] using hS x hx⟩
      have hs : (Finset.univ.filter fun a' : Fin M ↦ ∀ x : S, (pack Z).1 a' x = true).Nonempty :=
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, fun x ↦ haS x.1 x.2⟩⟩
      have hmin_eq : (Finset.univ.filter fun a' : Fin M ↦
          ∀ x : S, (pack Z).1 a' x = true).min' hs = a := by
        refine le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ a, fun (x : S) ↦ haS x.1 x.2⟩)) ?_
        by_contra hlt
        have hlt' := not_le.mp hlt
        have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ hs)).2
        exact haMin _ hlt' (fun x hx ↦ hmem ⟨x, hx⟩)
      have hminA : minA (pack Z).1 = some a := by simp only [minA, hs, ↓reduceDIte, hmin_eq]
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hminA]
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_univ _⟩
      have hTsplit : (T.filter (fun y ↦ Z' a.1 y = true)).card =
          (S ∩ T).card + (Finset.univ.filter fun y : T0 ↦ (pack Z).2.1 a y = true).card := by
        have hpart : T.filter (fun y ↦ Z' a.1 y = true) =
            (S ∩ T) ∪ (T0.filter fun y ↦ Z a y = true) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, T0, Finset.mem_sdiff]
          constructor
          · rintro ⟨hyT, hyZ⟩
            by_cases hyS : y ∈ S
            · exact Or.inl ⟨hyS, hyT⟩
            · exact Or.inr ⟨⟨hyT, hyS⟩, by simpa [Z', a, haM] using hyZ⟩
          · rintro (⟨hyS, hyT⟩ | ⟨⟨hyT, _⟩, hyZ⟩)
            · exact ⟨hyT, by simpa [Z', a, haM] using haS y hyS⟩
            · exact ⟨hyT, by simpa [Z', a, haM] using hyZ⟩
        have hdisjST0 : Disjoint (S ∩ T) (T0.filter fun y ↦ Z a y = true) := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy2).1).2 (Finset.mem_inter.mp hy1).1
        rw [hpart, Finset.card_union_of_disjoint hdisjST0]
        congr 1
        refine Finset.card_bij (fun y _ ↦ ⟨y, (Finset.mem_filter.mp ‹_›).1⟩) ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          exact hy.2
        · intro y₁ _ y₂ _ h; exact congrArg Subtype.val h
        · intro y hy
          refine ⟨y.1, Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩, rfl⟩
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hTsplit] at hheavy
      exact hheavy
    · intro Z₁ _ Z₂ _ h
      apply hpack_inj
      exact Prod.ext (Sigma.ext_iff.mp h).1 (eq_of_heq (Sigma.ext_iff.mp h).2)
  have hSset_bound : Sset.card * 2 ^ T0.card ≤
      (2 ^ S.card) ^ M * (bad.card * (2 ^ T0.card) ^ M) * (2 ^ rest.card) ^ M := by
    rw [Finset.card_sigma, Finset.sum_mul]
    have hterm : ∀ fS : Fin M → S → Bool,
        (match minA fS with
          | some a =>
            (Finset.univ.filter fun fT : Fin M → T0 → Bool ↦ fT a ∈ bad) ×ˢ
              (Finset.univ : Finset (Fin M → rest → Bool))
          | none => ∅).card * 2 ^ T0.card ≤
          bad.card * (2 ^ T0.card) ^ M * (2 ^ rest.card) ^ M := by
      intro fS
      cases hmin : minA fS with
      | none => simp
      | some a =>
        dsimp only
        rw [Finset.card_product, Finset.card_univ]
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin]
        have hcard_eq : (Finset.univ.filter fun fT : Fin M → T0 → Bool ↦ fT a ∈ bad).card =
            bad.card * (2 ^ T0.card) ^ (M - 1) := by
          let e : (Fin M → T0 → Bool) ≃ (T0 → Bool) × ({ i : Fin M // i ≠ a } → (T0 → Bool)) :=
            { toFun := fun fT ↦ (fT a, fun i ↦ fT i.1)
              invFun := fun p i ↦ if hi : i = a then p.1 else p.2 ⟨i, hi⟩
              left_inv := fun fT ↦ by ext i y; by_cases hi : i = a <;> simp [hi]
              right_inv := fun ⟨z, g⟩ ↦ by
                ext i y
                · simp
                · dsimp; split_ifs with hi
                  · exact absurd hi i.2
                  · rfl }
          have him : (Finset.univ.filter fun fT : Fin M → T0 → Bool ↦ fT a ∈ bad) =
              (bad ×ˢ (Finset.univ : Finset ({ i : Fin M // i ≠ a } → (T0 → Bool)))).map
                e.symm.toEmbedding := by
            ext fT
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Equiv.coe_toEmbedding, Finset.mem_product, Prod.exists]
            constructor
            · intro hfT; exact ⟨fT a, fun i ↦ fT i.1, ⟨hfT, trivial⟩, e.left_inv fT⟩
            · rintro ⟨z, g, ⟨hz, _⟩, rfl⟩; simpa [e] using hz
          rw [him, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
          have hsub : Fintype.card { i : Fin M // i ≠ a } = M - 1 := by
            rw [Fintype.card_subtype, Finset.filter_ne',
              Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
          rw [hsub, ← pow_mul]
        rw [hcard_eq]
        have hM : 1 ≤ M := Fin.pos a
        refine le_of_eq ?_
        calc bad.card * (2 ^ T0.card) ^ (M - 1) * (2 ^ rest.card) ^ M * 2 ^ T0.card
            = bad.card * ((2 ^ T0.card) ^ (M - 1) * 2 ^ T0.card) * (2 ^ rest.card) ^ M := by ring
          _ = bad.card * (2 ^ T0.card) ^ M * (2 ^ rest.card) ^ M := by
            rw [← pow_succ, Nat.sub_add_cancel hM]
    calc ∑ fS : Fin M → S → Bool, _
        ≤ ∑ _fS : Fin M → S → Bool, bad.card * (2 ^ T0.card) ^ M * (2 ^ rest.card) ^ M :=
          Finset.sum_le_sum fun fS _ ↦ hterm fS
      _ = (2 ^ S.card) ^ M * (bad.card * (2 ^ T0.card) ^ M) * (2 ^ rest.card) ^ M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
            Fintype.card_coe, Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
          ring
  have hn_eq : S.card + T0.card + rest.card = n := by
    have hsub : S ∪ T0 ⊆ Finset.univ := Finset.subset_univ _
    have hdisjST0 : Disjoint S T0 := by
      rw [Finset.disjoint_left]; intro y hyS hyT0; exact (Finset.mem_sdiff.mp hyT0).2 hyS
    rw [show rest.card = n - (S ∪ T0).card by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]]
    have hcard_le : (S ∪ T0).card ≤ n := (S ∪ T0).card_le_univ.trans_eq (Fintype.card_fin n)
    rw [Finset.card_union_of_disjoint hdisjST0] at hcard_le ⊢
    omega
  have hpow_n : ((2 : ℝ) ^ S.card) ^ M * ((2 : ℝ) ^ T0.card) ^ M * ((2 : ℝ) ^ rest.card) ^ M =
      ((2 : ℝ) ^ n) ^ M := by
    rw [← mul_pow, ← mul_pow, ← pow_add, ← pow_add, hn_eq]
  have h1 : ((Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦
      let Z' : ℕ → Fin n → Bool := fun i ↦ if hi : i < M then Z ⟨i, hi⟩ else fun _ ↦ false
      let a := firstSubsetIndex M Z' S
      a < M ∧ 3 * T.card < 4 * (T.filter (fun y ↦ Z' a y = true)).card).card : ℝ) *
      (2 : ℝ) ^ T0.card ≤
      ((2 : ℝ) ^ S.card) ^ M * ((bad.card : ℝ) * ((2 : ℝ) ^ T0.card) ^ M) *
        ((2 : ℝ) ^ rest.card) ^ M := by
    exact_mod_cast (Nat.mul_le_mul_right (2 ^ T0.card) himg).trans hSset_bound
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ ((2 : ℝ) ^ S.card) ^ M * ((bad.card : ℝ) * ((2 : ℝ) ^ T0.card) ^ M) *
          ((2 : ℝ) ^ rest.card) ^ M := h1
    _ = (bad.card : ℝ) * (((2 : ℝ) ^ S.card) ^ M * ((2 : ℝ) ^ T0.card) ^ M *
          ((2 : ℝ) ^ rest.card) ^ M) := by ring
    _ = (bad.card : ℝ) * ((2 : ℝ) ^ n) ^ M := by rw [hpow_n]

end Papers.toc_v003a011
