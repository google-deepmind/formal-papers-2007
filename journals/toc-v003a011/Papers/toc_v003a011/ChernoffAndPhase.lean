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

public import Papers.toc_v003a011.Simultaneous
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Log

/-!
# Section 4: Downward Self-Reduction and $O(k)$ Public-Coin Protocol

Formalizes **Lemma 4.1** and **Theorem 1.3** of Håstad and Wigderson (2007):
a downward self-reduction protocol proving $R(\mathrm{DISJ}^n_k) = O(k)$ in the common randomness
model for all $n, k$.
-/

public section

namespace Papers.toc_v003a011

open CommunicationComplexity

/-! ### Elementary Chernoff Bound for $\mathrm{Bin}(t, 1/2)$ -/

/-- Sum of `3 ^ #{y ∈ T | z y}` over all `z : T → Bool` equals `4 ^ T.card`. -/
private lemma sum_three_pow_card_filter {α : Type*} [DecidableEq α] (T : Finset α) :
    ∑ z : { y : α // y ∈ T } → Bool, 3 ^ (Finset.univ.filter fun y ↦ z y = true).card =
      4 ^ T.card := by
  have hprod : (∑ z : { y : α // y ∈ T } → Bool,
      ∏ y : { y : α // y ∈ T }, (if z y = true then (3 : ℕ) else 1)) =
      ∏ _y : { y : α // y ∈ T }, ((1 : ℕ) + 3) := by
    rw [← Fintype.prod_sum (fun y (b : Bool) ↦ if b = true then (3 : ℕ) else 1)]
    refine Finset.prod_congr rfl fun y _ ↦ ?_
    simp
  have h1 : ∀ z : { y : α // y ∈ T } → Bool,
      3 ^ (Finset.univ.filter fun y ↦ z y = true).card =
        ∏ y : { y : α // y ∈ T }, (if z y = true then (3 : ℕ) else 1) := by
    intro z
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  simp_rw [h1]
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_coe]

/-- Chernoff bound for $\mathrm{Bin}(t, 1/2)$: the fraction of `z : T → Bool` with
`4 * #{y ∈ T | z y} > 3 * t` is at most `(16 / 27 : ℝ) ^ (t / 4)`? More precisely,
`(bad.card : ℝ) ^ 4 / ((2 : ℝ) ^ T.card) ^ 4 ≤ (16 / 27 : ℝ) ^ T.card`. -/
private lemma chernoff_half_three_quarters_pow4 {α : Type*} [DecidableEq α] (T : Finset α) :
    ((Finset.univ.filter fun z : { y : α // y ∈ T } → Bool ↦
      3 * T.card < 4 * (Finset.univ.filter fun y ↦ z y = true).card).card : ℝ) ^ 4 ≤
      ((16 : ℝ) / 27) ^ T.card * ((2 : ℝ) ^ T.card) ^ 4 := by
  let bad := Finset.univ.filter fun z : { y : α // y ∈ T } → Bool ↦
    3 * T.card < 4 * (Finset.univ.filter fun y ↦ z y = true).card
  have hnat : bad.card ^ 4 * 3 ^ (3 * T.card) ≤ (4 ^ T.card) ^ 4 := by
    have h4 : bad.card ^ 4 * 3 ^ (3 * T.card) ≤
        (∑ z ∈ bad, 3 ^ (Finset.univ.filter fun y ↦ z y = true).card) ^ 4 := by
      have hprod4 : (∑ z ∈ bad, 3 ^ (Finset.univ.filter fun y ↦ z y = true).card) ^ 4 =
          ∑ z1 ∈ bad, ∑ z2 ∈ bad, ∑ z3 ∈ bad, ∑ z4 ∈ bad,
            3 ^ ((Finset.univ.filter fun y ↦ z1 y = true).card +
              (Finset.univ.filter fun y ↦ z2 y = true).card +
              (Finset.univ.filter fun y ↦ z3 y = true).card +
              (Finset.univ.filter fun y ↦ z4 y = true).card) := by
        simp only [pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z1 _ ↦ Finset.sum_congr rfl fun z2 _ ↦
          Finset.sum_congr rfl fun z3 _ ↦ Finset.sum_congr rfl fun z4 _ ↦ ?_
        rw [← pow_add, ← pow_add, ← pow_add]
        congr 1; omega
      rw [hprod4]
      have hconst : bad.card ^ 4 * 3 ^ (3 * T.card) =
          ∑ _z1 ∈ bad, ∑ _z2 ∈ bad, ∑ _z3 ∈ bad, ∑ _z4 ∈ bad, 3 ^ (3 * T.card) := by
        simp [Finset.sum_const, smul_eq_mul, pow_succ, mul_assoc]
      rw [hconst]
      refine Finset.sum_le_sum fun z1 hz1 ↦ Finset.sum_le_sum fun z2 hz2 ↦
        Finset.sum_le_sum fun z3 hz3 ↦ Finset.sum_le_sum fun z4 hz4 ↦ ?_
      have h1 := (Finset.mem_filter.mp hz1).2
      have h2 := (Finset.mem_filter.mp hz2).2
      have h3 := (Finset.mem_filter.mp hz3).2
      have h4' := (Finset.mem_filter.mp hz4).2
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle_all : ∑ z ∈ bad, 3 ^ (Finset.univ.filter fun y ↦ z y = true).card ≤
        ∑ z : { y : α // y ∈ T } → Bool,
          3 ^ (Finset.univ.filter fun y ↦ z y = true).card :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
    exact h4.trans (Nat.pow_le_pow_left (hle_all.trans_eq (sum_three_pow_card_filter T)) 4)
  have hreal : (bad.card : ℝ) ^ 4 * (3 : ℝ) ^ (3 * T.card) ≤ ((4 : ℝ) ^ T.card) ^ 4 := by
    exact_mod_cast hnat
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (3 * T.card) := by positivity
  calc (bad.card : ℝ) ^ 4
      ≤ ((4 : ℝ) ^ T.card) ^ 4 / (3 : ℝ) ^ (3 * T.card) := (le_div_iff₀ h3pos).mpr hreal
    _ = ((16 : ℝ) / 27) ^ T.card * ((2 : ℝ) ^ T.card) ^ 4 := by
      have hnum : ((4 : ℝ) ^ T.card) ^ 4 = (16 : ℝ) ^ T.card * ((2 : ℝ) ^ T.card) ^ 4 := by
        rw [← pow_mul, ← pow_mul]
        have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        rw [h16, h4, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1; ring
      have hden : (3 : ℝ) ^ (3 * T.card) = (27 : ℝ) ^ T.card := by
        have h27 : (27 : ℝ) = (3 : ℝ) ^ 3 := by norm_num
        rw [h27, ← pow_mul]
      rw [hnum, hden, div_pow]
      ring

/-- Real-valued 4th-root form of the Chernoff bound: for `T : Finset α`, the fraction of
`z : T → Bool` with `4 * #{y ∈ T | z y} > 3 * T.card` is at most
`((16 / 27 : ℝ) ^ T.card) ^ ((1 : ℝ) / 4)`. -/
lemma chernoff_half_three_quarters {α : Type*} [DecidableEq α] (T : Finset α) :
    ((Finset.univ.filter fun z : { y : α // y ∈ T } → Bool ↦
      3 * T.card < 4 * (Finset.univ.filter fun y ↦ z y = true).card).card : ℝ) /
      (2 : ℝ) ^ T.card ≤ ((16 : ℝ) / 27) ^ ((T.card : ℝ) / 4) := by
  have h4 := chernoff_half_three_quarters_pow4 T
  have hden : (0 : ℝ) < (2 : ℝ) ^ T.card := by positivity
  have hdiv : (((Finset.univ.filter fun z : { y : α // y ∈ T } → Bool ↦
      3 * T.card < 4 * (Finset.univ.filter fun y ↦ z y = true).card).card : ℝ) /
      (2 : ℝ) ^ T.card) ^ 4 ≤ ((16 : ℝ) / 27) ^ T.card := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact h4
  have hlhs : 0 ≤ ((Finset.univ.filter fun z : { y : α // y ∈ T } → Bool ↦
      3 * T.card < 4 * (Finset.univ.filter fun y ↦ z y = true).card).card : ℝ) /
      (2 : ℝ) ^ T.card := by positivity
  have hrhs : ((16 : ℝ) / 27) ^ T.card = (((16 : ℝ) / 27) ^ ((T.card : ℝ) / 4)) ^ 4 := by
    rw [← Real.rpow_natCast ((16 : ℝ) / 27) T.card, ← Real.rpow_natCast _ 4,
      ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  rw [hrhs] at hdiv
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hdiv

/-! ### Section 4 Phase Tree and Lemma 4.1 -/

/-- Binary encoding of a natural number `m < 2 ^ w` into `Fin w → Bool`. -/
@[expose] def natToBits (w m : ℕ) : Fin w → Bool :=
  fun i ↦ Nat.testBit m i.1

/-- Decoding `Fin w → Bool` back to a natural number `< 2 ^ w`. -/
@[expose] def bitsToNat {w : ℕ} (bs : Fin w → Bool) : ℕ :=
  ∑ i : Fin w, if bs i then 2 ^ i.1 else 0

lemma bitsToNat_natToBits {w m : ℕ} (hm : m < 2 ^ w) :
    bitsToNat (natToBits w m) = m := by
  induction w generalizing m with
  | zero =>
    simp only [pow_zero] at hm
    have : m = 0 := by omega
    subst this
    simp [bitsToNat]
  | succ w ih =>
    simp only [bitsToNat, natToBits, Fin.sum_univ_succ, Fin.val_zero, pow_zero, Fin.val_succ]
    have hdiv : m / 2 < 2 ^ w := by
      rw [pow_succ'] at hm
      omega
    have hrec := ih hdiv
    have htail : (∑ x : Fin w, if Nat.testBit m (x.1 + 1) then 2 ^ (x.1 + 1) else 0) =
        2 * bitsToNat (natToBits w (m / 2)) := by
      rw [bitsToNat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [natToBits, Nat.testBit_succ, pow_succ']
      by_cases hc : (m / 2).testBit x.1 = true <;> simp [hc, mul_comm]
    erw [htail]
    rw [hrec, Nat.testBit_zero]
    by_cases hm2 : m % 2 = 1 <;> simp [hm2] <;> omega

/-- First index `a < M` where `∀ x ∈ S, Z a x = true`, or `M` if no such index exists. -/
@[expose] def firstSubsetIndex {n : ℕ} (M : ℕ) (Z : ℕ → (Fin n → Bool))
    (S : Finset (Fin n)) : ℕ :=
  if h : ∃ a < M, ∀ x ∈ S, Z a x = true then Nat.find h else M

lemma firstSubsetIndex_le {n M : ℕ} (Z : ℕ → (Fin n → Bool)) (S : Finset (Fin n)) :
    firstSubsetIndex M Z S ≤ M := by
  unfold firstSubsetIndex
  split_ifs with h
  · exact (Nat.find_spec h).1.le
  · exact le_rfl

lemma firstSubsetIndex_lt_iff {n M : ℕ} (Z : ℕ → (Fin n → Bool)) (S : Finset (Fin n)) :
    firstSubsetIndex M Z S < M ↔ ∃ a < M, ∀ x ∈ S, Z a x = true := by
  unfold firstSubsetIndex
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ (Nat.find_spec h).1⟩
  · exact ⟨fun hlt ↦ (lt_irrefl M hlt).elim, fun h' ↦ (h h').elim⟩

lemma firstSubsetIndex_spec {n M : ℕ} {Z : ℕ → (Fin n → Bool)} {S : Finset (Fin n)}
    (h : firstSubsetIndex M Z S < M) :
    ∀ x ∈ S, Z (firstSubsetIndex M Z S) x = true := by
  have hex := (firstSubsetIndex_lt_iff Z S).mp h
  simp only [firstSubsetIndex, hex, ↓reduceDIte]
  exact (Nat.find_spec hex).2

/-- One phase of the Section 4 downward self-reduction (assuming `s ≤ t`), parameterized by
shared random sequence `Z : ℕ → Fin n → Bool`, active mask `mask : Fin n → Bool`, and
continuation `cont s' t' mask'`. -/
@[expose] def phaseTreeAlice {X Y : Type*} {n : ℕ} (getS : X → Finset (Fin n))
    (getT : Y → Finset (Fin n)) (s t : ℕ) (Z : ℕ → (Fin n → Bool)) (mask : Fin n → Bool)
    (cont : ℕ → ℕ → (Fin n → Bool) → CommTree X Y Bool) : CommTree X Y Bool :=
  let M := (s + t + 4) * 2 ^ s
  let wA := Nat.clog 2 (M + 1)
  let wB := Nat.clog 2 (t + 2)
  CommTree.ofAliceBits wA
    (fun x ↦ natToBits wA (firstSubsetIndex M Z ((getS x).filter (fun z ↦ mask z = true))))
    fun bsA ↦
      let a := bitsToNat bsA
      if a < M then
        CommTree.ofBobBits wB (fun y ↦
          let T' := ((getT y).filter (fun z ↦ mask z = true)).filter (fun z ↦ Z a z = true)
          if 4 * T'.card ≤ 3 * t then natToBits wB (1 + T'.card) else natToBits wB 0)
          fun bsB ↦
            let b := bitsToNat bsB
            if b = 0 ∨ 3 * t < 4 * (b - 1) then CommTree.leaf false
            else cont s (b - 1) (fun z ↦ mask z && Z a z)
      else
        CommTree.leaf false

/-- Symmetric phase tree: if `s ≤ t` run `phaseTreeAlice`; otherwise swap roles via
`phaseTreeBob` (where Bob searches for `a < (s + t + 4) * 2 ^ t` with `T ⊆ Z a`). -/
@[expose] def phaseTree {X Y : Type*} {n : ℕ} (getS : X → Finset (Fin n))
    (getT : Y → Finset (Fin n)) (s t : ℕ) (Z : ℕ → (Fin n → Bool)) (mask : Fin n → Bool)
    (cont : ℕ → ℕ → (Fin n → Bool) → CommTree X Y Bool) : CommTree X Y Bool :=
  if s ≤ t then
    phaseTreeAlice getS getT s t Z mask cont
  else
    let M := (s + t + 4) * 2 ^ t
    let wB := Nat.clog 2 (M + 1)
    let wA := Nat.clog 2 (s + 2)
    CommTree.ofBobBits wB
      (fun y ↦ natToBits wB (firstSubsetIndex M Z ((getT y).filter (fun z ↦ mask z = true))))
      fun bsB ↦
        let a := bitsToNat bsB
        if a < M then
          CommTree.ofAliceBits wA (fun x ↦
            let S' := ((getS x).filter (fun z ↦ mask z = true)).filter (fun z ↦ Z a z = true)
            if 4 * S'.card ≤ 3 * s then natToBits wA (1 + S'.card) else natToBits wA 0)
            fun bsA ↦
              let b := bitsToNat bsA
              if b = 0 ∨ 3 * s < 4 * (b - 1) then CommTree.leaf false
              else cont (b - 1) t (fun z ↦ mask z && Z a z)
        else
          CommTree.leaf false

/-! ### Helper Bounds for Lemma 4.1 -/

lemma depth_ofAliceBits_le {X Y Z : Type*} (w : ℕ) (f : X → Fin w → Bool)
    (cont : (Fin w → Bool) → CommTree X Y Z) (B : ℕ) (hB : ∀ bs, (cont bs).depth ≤ B) :
    (CommTree.ofAliceBits w f cont).depth ≤ w + B := by
  induction w generalizing B with
  | zero => simpa using hB Fin.elim0
  | succ w ih =>
    simp only [CommTree.ofAliceBits_succ, CommTree.depth]
    have h0 := ih (fun x ↦ Fin.tail (f x)) (fun bs ↦ cont (Fin.cons false bs)) B (fun _ ↦ hB _)
    have h1 := ih (fun x ↦ Fin.tail (f x)) (fun bs ↦ cont (Fin.cons true bs)) B (fun _ ↦ hB _)
    omega

lemma depth_ofBobBits_le {X Y Z : Type*} (w : ℕ) (g : Y → Fin w → Bool)
    (cont : (Fin w → Bool) → CommTree X Y Z) (B : ℕ) (hB : ∀ bs, (cont bs).depth ≤ B) :
    (CommTree.ofBobBits w g cont).depth ≤ w + B := by
  induction w generalizing B with
  | zero => simpa using hB Fin.elim0
  | succ w ih =>
    simp only [CommTree.ofBobBits_succ, CommTree.depth]
    have h0 := ih (fun y ↦ Fin.tail (g y)) (fun bs ↦ cont (Fin.cons false bs)) B (fun _ ↦ hB _)
    have h1 := ih (fun y ↦ Fin.tail (g y)) (fun bs ↦ cont (Fin.cons true bs)) B (fun _ ↦ hB _)
    omega

private lemma clog_phase_bound (s t : ℕ) :
    Nat.clog 2 ((s + t + 4) * 2 ^ s + 1) + Nat.clog 2 (t + 2) ≤ 2 * s + 2 * t + 6 := by
  have hlin0 : ∀ m, m + 2 ≤ 2 ^ (m + 1) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih => rw [pow_succ']; omega
  have h2 : t + 2 ≤ 2 ^ (t + 1) := hlin0 t
  have hc2 : Nat.clog 2 (t + 2) ≤ t + 1 :=
    (Nat.clog_mono_right 2 h2).trans_eq (Nat.clog_pow 2 (t + 1) (by norm_num))
  have h1 : (s + t + 4) * 2 ^ s + 1 ≤ 2 ^ (s + (s + t + 4)) := by
    have hlin := hlin0 (s + t + 3)
    calc (s + t + 4) * 2 ^ s + 1
        ≤ (s + t + 4) * 2 ^ s + 2 ^ s := by
          have : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by norm_num)
          omega
      _ = (s + t + 5) * 2 ^ s := by ring
      _ ≤ 2 ^ (s + t + 4) * 2 ^ s := Nat.mul_le_mul_right _ hlin
      _ = 2 ^ (s + (s + t + 4)) := by rw [← pow_add]; ring_nf
  have hc1 : Nat.clog 2 ((s + t + 4) * 2 ^ s + 1) ≤ 2 * s + t + 4 := by
    calc Nat.clog 2 ((s + t + 4) * 2 ^ s + 1)
        ≤ Nat.clog 2 (2 ^ (s + (s + t + 4))) := Nat.clog_mono_right 2 h1
      _ = s + (s + t + 4) := Nat.clog_pow 2 _ (by norm_num)
      _ = 2 * s + t + 4 := by ring
  omega

/-- **Lemma 4.1** (Håstad–Wigderson 2007): Properties of one phase of the downward
self-reduction:
1. The phase communication overhead is at most `2 * (s + t) + 6` bits (`O(s + t)`).
2. On every execution that reaches `cont s' t' mask'`, `s' + t' ≤ 7 * (s + t) / 8`
   and `Disjoint (S ∩ mask') (T ∩ mask') ↔ Disjoint (S ∩ mask) (T ∩ mask)`. -/
lemma lemma_4_1_structure {X Y : Type*} {n : ℕ} (getS : X → Finset (Fin n))
    (getT : Y → Finset (Fin n)) (s t : ℕ) (Z : ℕ → (Fin n → Bool)) (mask : Fin n → Bool)
    (cont : ℕ → ℕ → (Fin n → Bool) → CommTree X Y Bool)
    (B : ℕ) (hB : ∀ s' t' mask', 8 * (s' + t') ≤ 7 * (s + t) →
      (cont s' t' mask').depth ≤ B) :
    (phaseTree getS getT s t Z mask cont).depth ≤ 2 * (s + t) + 6 + B := by
  unfold phaseTree
  split_ifs with hst
  · unfold phaseTreeAlice
    refine (depth_ofAliceBits_le _ _ _ (Nat.clog 2 (t + 2) + B) fun bsA ↦ ?_).trans ?_
    · dsimp only
      split_ifs with ha
      · refine depth_ofBobBits_le _ _ _ B fun bsB ↦ ?_
        split_ifs with hb
        · simp [CommTree.depth]
        · exact hB _ _ _ (by omega)
      · simp [CommTree.depth]
    · have := clog_phase_bound s t
      omega
  · refine (depth_ofBobBits_le _ _ _ (Nat.clog 2 (s + 2) + B) fun bsB ↦ ?_).trans ?_
    · dsimp only
      split_ifs with ha
      · refine depth_ofAliceBits_le _ _ _ B fun bsA ↦ ?_
        split_ifs with hb
        · simp [CommTree.depth]
        · exact hB _ _ _ (by omega)
      · simp [CommTree.depth]
    · have := clog_phase_bound t s
      rw [add_comm t s] at this
      omega

lemma bitsToNat_natToBits_phaseA {s t : ℕ} {a : ℕ}
    (ha : a ≤ (s + t + 4) * 2 ^ s) :
    bitsToNat (natToBits (Nat.clog 2 ((s + t + 4) * 2 ^ s + 1)) a) = a :=
  bitsToNat_natToBits (lt_of_lt_of_le (Nat.lt_succ_of_le ha)
    (Nat.le_pow_clog (by norm_num) _))

lemma bitsToNat_natToBits_phaseB {t : ℕ} {b : ℕ} (hb : b ≤ t + 1) :
    bitsToNat (natToBits (Nat.clog 2 (t + 2)) b) = b :=
  bitsToNat_natToBits (lt_of_lt_of_le (Nat.lt_succ_of_le hb)
    (Nat.le_pow_clog (by norm_num) _))

/-- Evaluation of `phaseTree` on `(x, y)` when `s ≤ t`. -/
lemma phaseTree_reachLabel_of_le {X Y : Type*} {n : ℕ} (getS : X → Finset (Fin n))
    (getT : Y → Finset (Fin n)) {s t : ℕ} (hst : s ≤ t) (Z : ℕ → (Fin n → Bool))
    (mask : Fin n → Bool) (cont : ℕ → ℕ → (Fin n → Bool) → CommTree X Y Bool)
    (x : X) (y : Y) :
    let M := (s + t + 4) * 2 ^ s
    let S_cur := (getS x).filter (fun z ↦ mask z = true)
    let T_cur := (getT y).filter (fun z ↦ mask z = true)
    let a := firstSubsetIndex M Z S_cur
    (phaseTree getS getT s t Z mask cont).reachLabel x y =
      if a < M then
        let T' := T_cur.filter (fun z ↦ Z a z = true)
        if 4 * T'.card ≤ 3 * t then
          (cont s T'.card (fun z ↦ mask z && Z a z)).reachLabel x y
        else false
      else false := by
  dsimp only
  unfold phaseTree
  simp only [hst, ↓reduceIte]
  unfold phaseTreeAlice
  rw [CommTree.reachLabel_ofAliceBits]
  have ha_le : firstSubsetIndex ((s + t + 4) * 2 ^ s) Z
      ((getS x).filter (fun z ↦ mask z = true)) ≤ (s + t + 4) * 2 ^ s :=
    firstSubsetIndex_le _ _
  rw [bitsToNat_natToBits_phaseA ha_le]
  dsimp only
  by_cases ha : firstSubsetIndex ((s + t + 4) * 2 ^ s) Z
      ((getS x).filter (fun z ↦ mask z = true)) < (s + t + 4) * 2 ^ s
  · simp only [ha, ↓reduceIte]
    rw [CommTree.reachLabel_ofBobBits]
    by_cases hT' : 4 * (((getT y).filter (fun z ↦ mask z = true)).filter
        (fun z ↦ Z (firstSubsetIndex ((s + t + 4) * 2 ^ s) Z
          ((getS x).filter (fun z ↦ mask z = true))) z = true)).card ≤ 3 * t
    · simp only [hT', ↓reduceIte]
      have hb_le : 1 + (((getT y).filter (fun z ↦ mask z = true)).filter
          (fun z ↦ Z (firstSubsetIndex ((s + t + 4) * 2 ^ s) Z
            ((getS x).filter (fun z ↦ mask z = true))) z = true)).card ≤ t + 1 := by
        omega
      rw [bitsToNat_natToBits_phaseB hb_le]
      simp [not_lt_of_ge hT']
    · simp only [hT', ↓reduceIte, bitsToNat_natToBits_phaseB (Nat.zero_le (t + 1))]
      simp
  · simp [ha]

/-- Evaluation of `phaseTree` on `(x, y)` when `t < s`. -/
lemma phaseTree_reachLabel_of_gt {X Y : Type*} {n : ℕ} (getS : X → Finset (Fin n))
    (getT : Y → Finset (Fin n)) {s t : ℕ} (hts : t < s) (Z : ℕ → (Fin n → Bool))
    (mask : Fin n → Bool) (cont : ℕ → ℕ → (Fin n → Bool) → CommTree X Y Bool)
    (x : X) (y : Y) :
    let M := (s + t + 4) * 2 ^ t
    let S_cur := (getS x).filter (fun z ↦ mask z = true)
    let T_cur := (getT y).filter (fun z ↦ mask z = true)
    let a := firstSubsetIndex M Z T_cur
    (phaseTree getS getT s t Z mask cont).reachLabel x y =
      if a < M then
        let S' := S_cur.filter (fun z ↦ Z a z = true)
        if 4 * S'.card ≤ 3 * s then
          (cont S'.card t (fun z ↦ mask z && Z a z)).reachLabel x y
        else false
      else false := by
  dsimp only
  unfold phaseTree
  simp only [not_le_of_gt hts, ↓reduceIte]
  rw [CommTree.reachLabel_ofBobBits]
  have ha_le : firstSubsetIndex ((s + t + 4) * 2 ^ t) Z
      ((getT y).filter (fun z ↦ mask z = true)) ≤ (s + t + 4) * 2 ^ t :=
    firstSubsetIndex_le _ _
  have ha_eq : bitsToNat (natToBits (Nat.clog 2 ((s + t + 4) * 2 ^ t + 1))
      (firstSubsetIndex ((s + t + 4) * 2 ^ t) Z ((getT y).filter (fun z ↦ mask z = true)))) =
      firstSubsetIndex ((s + t + 4) * 2 ^ t) Z ((getT y).filter (fun z ↦ mask z = true)) := by
    rw [add_comm s t] at ha_le ⊢
    exact bitsToNat_natToBits_phaseA ha_le
  rw [ha_eq]
  by_cases ha : firstSubsetIndex ((s + t + 4) * 2 ^ t) Z
      ((getT y).filter (fun z ↦ mask z = true)) < (s + t + 4) * 2 ^ t
  · simp only [ha, ↓reduceIte]
    rw [CommTree.reachLabel_ofAliceBits]
    by_cases hS' : 4 * (((getS x).filter (fun z ↦ mask z = true)).filter
        (fun z ↦ Z (firstSubsetIndex ((s + t + 4) * 2 ^ t) Z
          ((getT y).filter (fun z ↦ mask z = true))) z = true)).card ≤ 3 * s
    · simp only [hS', ↓reduceIte]
      have hb_le : 1 + (((getS x).filter (fun z ↦ mask z = true)).filter
          (fun z ↦ Z (firstSubsetIndex ((s + t + 4) * 2 ^ t) Z
            ((getT y).filter (fun z ↦ mask z = true))) z = true)).card ≤ s + 1 := by
        omega
      rw [bitsToNat_natToBits_phaseB hb_le]
      simp [not_lt_of_ge hS']
    · simp only [hS', ↓reduceIte, bitsToNat_natToBits_phaseB (Nat.zero_le (s + 1))]
      simp
  · simp [ha]

/-! ### Phase Error Bounds (Lemma 4.1(3)) -/

/-- Number of `z : Fin n → Bool` containing `S : Finset (Fin n)` is `2 ^ (n - S.card)`. -/
private lemma card_superset_bool {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter fun z : Fin n → Bool ↦ ∀ x ∈ S, z x = true).card = 2 ^ (n - S.card) := by
  let U : Finset (Fin n) := Finset.univ \ S
  have hcard : U.card = n - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have heq : (Finset.univ.filter fun z : Fin n → Bool ↦ ∀ x ∈ S, z x = true) =
      (Finset.univ : Finset (U → Bool)).image (fun g (x : Fin n) ↦
        if hx : x ∈ U then g ⟨x, hx⟩ else true) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hS
      refine ⟨fun u ↦ z u.1, ?_⟩
      ext x
      by_cases hxU : x ∈ U
      · simp [hxU]
      · simp only [hxU, ↓reduceDIte]
        have hxS : x ∈ S := by
          have : x ∈ Finset.univ ∧ x ∉ S → False := fun h ↦ hxU (Finset.mem_sdiff.mpr h)
          exact not_not.mp fun hn ↦ this ⟨Finset.mem_univ x, hn⟩
        exact (hS x hxS).symm
    · rintro ⟨g, rfl⟩ x hxS
      have hxnU : x ∉ U := by simp [U, hxS]
      simp [hxnU]
  rw [heq, Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    change 2 ^ U.card = 2 ^ (n - S.card)
    rw [hcard]
  · intro g₁ g₂ h
    ext ⟨x, hx⟩
    have := congr_fun h x
    simpa [hx] using this

/-- Probability that `firstSubsetIndex M Z S = M` is at most `Real.exp (-(M * 2 ^ (-s)))`
when `S.card ≤ s`. -/
lemma phase_miss_prob_le {n s M : ℕ} (S : Finset (Fin n)) (hs : S.card ≤ s) :
    ((Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦
      ¬ (∃ a : Fin M, ∀ x ∈ S, Z a x = true)).card : ℝ) / ((2 : ℝ) ^ n) ^ M ≤
      Real.exp (-((M : ℝ) * (2 : ℝ) ^ (-(s : ℤ)))) := by
  let badSingle : Finset (Fin n → Bool) :=
    Finset.univ.filter fun z ↦ ¬ (∀ x ∈ S, z x = true)
  have hbadCard : badSingle.card = 2 ^ n - 2 ^ (n - S.card) := by
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n → Bool))) (p := fun z ↦ ∀ x ∈ S, z x = true)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      card_superset_bool S] at hcomp
    change (Finset.univ.filter fun z : Fin n → Bool ↦ ¬ (∀ x ∈ S, z x = true)).card =
      2 ^ n - 2 ^ (n - S.card)
    omega
  have hfilt : (Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦
      ¬ (∃ a : Fin M, ∀ x ∈ S, Z a x = true)) =
      (Fintype.piFinset fun _ : Fin M ↦ badSingle) := by
    ext Z
    simp [badSingle, Fintype.mem_piFinset]
  rw [hfilt, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    hbadCard, Nat.cast_pow, ← div_pow]
  have hSn : S.card ≤ n := S.card_le_univ.trans_eq (Fintype.card_fin n)
  have hle : 2 ^ (n - S.card) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hbase : ((2 ^ n - 2 ^ (n - S.card) : ℕ) : ℝ) / (2 : ℝ) ^ n ≤
      1 - (2 : ℝ) ^ (-(s : ℤ)) := by
    rw [Nat.cast_sub hle, sub_div]
    push_cast
    rw [div_self (by positivity)]
    have hpow : (2 : ℝ) ^ (n - S.card) / (2 : ℝ) ^ n = (2 : ℝ) ^ (-(S.card : ℤ)) := by
      rw [← zpow_natCast (2 : ℝ) (n - S.card), ← zpow_natCast (2 : ℝ) n, ← zpow_sub₀ (by norm_num)]
      congr 1; omega
    rw [hpow]
    have hmon : (2 : ℝ) ^ (-(s : ℤ)) ≤ (2 : ℝ) ^ (-(S.card : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  have hnonneg : 0 ≤ ((2 ^ n - 2 ^ (n - S.card) : ℕ) : ℝ) / (2 : ℝ) ^ n := by positivity
  calc (((2 ^ n - 2 ^ (n - S.card) : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ M
      ≤ (1 - (2 : ℝ) ^ (-(s : ℤ))) ^ M := pow_le_pow_left₀ hnonneg hbase M
    _ ≤ (Real.exp (-((2 : ℝ) ^ (-(s : ℤ))))) ^ M := by
        refine pow_le_pow_left₀ ?_ ?_ M
        · have : (2 : ℝ) ^ (-(s : ℤ)) ≤ 1 := by
            rw [zpow_neg, inv_le_one₀ (by positivity)]
            exact one_le_zpow₀ (by norm_num) (by omega)
          linarith
        · linarith [Real.add_one_le_exp (-((2 : ℝ) ^ (-(s : ℤ))))]
    _ = Real.exp (-((M : ℝ) * (2 : ℝ) ^ (-(s : ℤ)))) := by
        rw [← Real.exp_nat_mul]; ring_nf

/-- Conditional Chernoff bound over `Fin M → (Fin n → Bool)`: when `Disjoint S T`, the
fraction of `Z` for which `firstSubsetIndex M Z' S < M` (where `Z'` extends `Z` by default)
and `3 * t < 4 * (T.filter (fun y ↦ Z ⟨a, _⟩ y = true)).card` is at most
`(16 / 27 : ℝ) ^ (3 * (t : ℝ) / 16)`. -/
lemma phase_heavy_prob_le {n M t : ℕ} (S T : Finset (Fin n)) (ht : T.card ≤ t)
    (hdisj : Disjoint S T) :
    ((Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦
      ∃ (a : Fin M), (∀ x ∈ S, Z a x = true) ∧
        (∀ b : Fin M, b < a → ¬ ∀ x ∈ S, Z b x = true) ∧
        3 * t < 4 * (T.filter (fun y ↦ Z a y = true)).card).card : ℝ) /
      ((2 : ℝ) ^ n) ^ M ≤ ((16 : ℝ) / 27) ^ (3 * (t : ℝ) / 16) := by
  by_cases hT : 4 * T.card ≤ 3 * t
  · have hempty : (Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦
        ∃ (a : Fin M), (∀ x ∈ S, Z a x = true) ∧
          (∀ b : Fin M, b < a → ¬ ∀ x ∈ S, Z b x = true) ∧
          3 * t < 4 * (T.filter (fun y ↦ Z a y = true)).card) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro Z _ ⟨a, _, _, hbad⟩
      have : (T.filter (fun y ↦ Z a y = true)).card ≤ T.card := Finset.card_filter_le _ _
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · have hTgt : 3 * t < 4 * T.card := by omega
    -- Split `Fin M → Fin n → Bool` into `S`, `T`, and `rest` components.
    let rest : Finset (Fin n) := Finset.univ \ (S ∪ T)
    have hsplit : ∀ i : Fin n, i ∈ S ∨ i ∈ T ∨ i ∈ rest := by
      intro i
      by_cases hiS : i ∈ S
      · exact Or.inl hiS
      · by_cases hiT : i ∈ T
        · exact Or.inr (Or.inl hiT)
        · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, by simp [hiS, hiT]⟩))
    let pack : (Fin M → (Fin n → Bool)) →
        (Fin M → S → Bool) × (Fin M → T → Bool) × (Fin M → rest → Bool) :=
      fun Z ↦ (fun a x ↦ Z a x.1, fun a y ↦ Z a y.1, fun a z ↦ Z a z.1)
    let unpack : (Fin M → S → Bool) × (Fin M → T → Bool) × (Fin M → rest → Bool) →
        (Fin M → (Fin n → Bool)) :=
      fun ⟨fS, fT, fR⟩ a i ↦
        if hiS : i ∈ S then fS a ⟨i, hiS⟩
        else if hiT : i ∈ T then fT a ⟨i, hiT⟩
        else fR a ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, by simp [hiS, hiT]⟩⟩
    have hpack_inj : Function.Injective pack := by
      intro Z₁ Z₂ h
      ext a i
      rcases hsplit i with hiS | hiT | hiR
      · exact congr_fun (congr_fun (congr_arg Prod.fst h) a) ⟨i, hiS⟩
      · exact congr_fun (congr_fun (congr_arg (fun p ↦ p.2.1) h) a) ⟨i, hiT⟩
      · exact congr_fun (congr_fun (congr_arg (fun p ↦ p.2.2) h) a) ⟨i, hiR⟩
    let badT : Finset (T → Bool) := Finset.univ.filter fun z ↦
      3 * T.card < 4 * (Finset.univ.filter fun y ↦ z y = true).card
    have hcard_fT : ∀ a : Fin M,
        (Finset.univ.filter fun fT : Fin M → T → Bool ↦ fT a ∈ badT).card *
          2 ^ T.card ≤ badT.card * (2 ^ T.card) ^ M := by
      intro a
      -- Equivalence splitting coordinate `a` from `{i : Fin M // i ≠ a}`.
      let e : (Fin M → T → Bool) ≃ (T → Bool) × ({ i : Fin M // i ≠ a } → (T → Bool)) :=
        { toFun := fun fT ↦ (fT a, fun i ↦ fT i.1)
          invFun := fun p i ↦ if hi : i = a then p.1 else p.2 ⟨i, hi⟩
          left_inv := fun fT ↦ by
            ext i y
            by_cases hi : i = a <;> simp [hi]
          right_inv := fun ⟨z, g⟩ ↦ by
            ext i y
            · simp
            · dsimp; split_ifs with hi
              · exact absurd hi i.2
              · rfl }
      have hcard_eq : (Finset.univ.filter fun fT : Fin M → T → Bool ↦ fT a ∈ badT).card =
          badT.card * (2 ^ T.card) ^ (M - 1) := by
        have him : (Finset.univ.filter fun fT : Fin M → T → Bool ↦ fT a ∈ badT) =
            (badT ×ˢ (Finset.univ : Finset ({ i : Fin M // i ≠ a } → (T → Bool)))).map
              e.symm.toEmbedding := by
          ext fT
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Equiv.coe_toEmbedding, Finset.mem_product, Prod.exists]
          constructor
          · intro hfT
            exact ⟨fT a, fun i ↦ fT i.1, ⟨hfT, trivial⟩, e.left_inv fT⟩
          · rintro ⟨z, g, ⟨hz, _⟩, rfl⟩
            simpa [e] using hz
        rw [him, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
        have hne : (Finset.univ.filter fun i : Fin M ↦ i ≠ a).card = M - 1 := by
          rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ a),
            Finset.card_univ, Fintype.card_fin]
        have hsub : Fintype.card { i : Fin M // i ≠ a } = M - 1 := by
          rw [Fintype.card_subtype]
          exact hne
        rw [hsub, ← pow_mul]
      rw [hcard_eq]
      have hM : 1 ≤ M := Fin.pos a
      refine le_of_eq ?_
      calc badT.card * (2 ^ T.card) ^ (M - 1) * 2 ^ T.card
          = badT.card * ((2 ^ T.card) ^ (M - 1) * 2 ^ T.card) := by ring
        _ = badT.card * (2 ^ T.card) ^ M := by
          rw [← pow_succ, Nat.sub_add_cancel hM]
    let minA (fS : Fin M → S → Bool) : Option (Fin M) :=
      let s := Finset.univ.filter fun a : Fin M ↦ ∀ x : S, fS a x = true
      if hs : s.Nonempty then some (s.min' hs) else none
    let Sset := (Finset.univ : Finset (Fin M → S → Bool)).sigma fun fS ↦
      match minA fS with
      | some a =>
        (Finset.univ.filter fun fT : Fin M → T → Bool ↦ fT a ∈ badT) ×ˢ
          (Finset.univ : Finset (Fin M → rest → Bool))
      | none => ∅
    have himg : (Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦
        ∃ (a : Fin M), (∀ x ∈ S, Z a x = true) ∧
          (∀ b : Fin M, b < a → ¬ ∀ x ∈ S, Z b x = true) ∧
          3 * t < 4 * (T.filter (fun y ↦ Z a y = true)).card).card ≤ Sset.card := by
      let embed : (Fin M → Fin n → Bool) →
          Sigma (fun _ : Fin M → S → Bool ↦ (Fin M → T → Bool) × (Fin M → rest → Bool)) :=
        fun Z ↦ ⟨(pack Z).1, (pack Z).2⟩
      refine Finset.card_le_card_of_injOn embed ?_ ?_
      · intro Z hZ
        rcases (Finset.mem_filter.mp hZ).2 with ⟨a, haS, haMin, haBad⟩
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
        have hminA : minA (pack Z).1 = some a := by
          simp only [minA, hs, ↓reduceDIte, hmin_eq]
        refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hminA]
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_univ _⟩
        have hTcard : (Finset.univ.filter fun y : T ↦ (pack Z).2.1 a y = true).card =
            (T.filter (fun y ↦ Z a y = true)).card := by
          refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            exact ⟨y.2, hy⟩
          · intro y₁ _ y₂ _ h; exact Subtype.ext h
          · intro y hy
            simp only [Finset.mem_filter] at hy
            exact ⟨⟨y, hy.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩, rfl⟩
        simp only [badT, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hTcard]
        omega
      · intro Z₁ _ Z₂ _ h
        apply hpack_inj
        exact Prod.ext (Sigma.ext_iff.mp h).1 (eq_of_heq (Sigma.ext_iff.mp h).2)
    have hSset_bound : Sset.card * 2 ^ T.card ≤
        (2 ^ S.card) ^ M * (badT.card * (2 ^ T.card) ^ M) * (2 ^ rest.card) ^ M := by
      rw [Finset.card_sigma, Finset.sum_mul]
      have hterm : ∀ fS : Fin M → S → Bool,
          (match minA fS with
            | some a =>
              (Finset.univ.filter fun fT : Fin M → T → Bool ↦ fT a ∈ badT) ×ˢ
                (Finset.univ : Finset (Fin M → rest → Bool))
            | none => ∅).card * 2 ^ T.card ≤
          (badT.card * (2 ^ T.card) ^ M) * (2 ^ rest.card) ^ M := by
        intro fS
        cases h : minA fS with
        | none => simp
        | some a =>
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
            Fintype.card_coe, Fintype.card_bool, Fintype.card_fin]
          calc (Finset.univ.filter fun fT : Fin M → T → Bool ↦ fT a ∈ badT).card *
                (2 ^ rest.card) ^ M * 2 ^ T.card
              = ((Finset.univ.filter fun fT : Fin M → T → Bool ↦ fT a ∈ badT).card *
                  2 ^ T.card) * (2 ^ rest.card) ^ M := by ring
            _ ≤ (badT.card * (2 ^ T.card) ^ M) * (2 ^ rest.card) ^ M :=
                Nat.mul_le_mul_right _ (hcard_fT a)
      calc (∑ fS : Fin M → S → Bool, _)
          ≤ ∑ _fS : Fin M → S → Bool, (badT.card * (2 ^ T.card) ^ M) * (2 ^ rest.card) ^ M :=
            Finset.sum_le_sum fun fS _ ↦ hterm fS
        _ = (2 ^ S.card) ^ M * (badT.card * (2 ^ T.card) ^ M) * (2 ^ rest.card) ^ M := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
              Fintype.card_coe, Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
            ring
    have hn_eq : S.card + T.card + rest.card = n := by
      have hsub : S ∪ T ⊆ Finset.univ := Finset.subset_univ _
      rw [show rest.card = n - (S ∪ T).card by
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]]
      have hcard_le : (S ∪ T).card ≤ n := (S ∪ T).card_le_univ.trans_eq (Fintype.card_fin n)
      rw [Finset.card_union_of_disjoint hdisj] at hcard_le ⊢
      omega
    have hpow_n : ((2 : ℝ) ^ S.card) ^ M * ((2 : ℝ) ^ T.card) ^ M * ((2 : ℝ) ^ rest.card) ^ M =
        ((2 : ℝ) ^ n) ^ M := by
      rw [← mul_pow, ← mul_pow, ← pow_add, ← pow_add, hn_eq]
    have hle_badT : ((Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦
        ∃ (a : Fin M), (∀ x ∈ S, Z a x = true) ∧
          (∀ b : Fin M, b < a → ¬ ∀ x ∈ S, Z b x = true) ∧
          3 * t < 4 * (T.filter (fun y ↦ Z a y = true)).card).card : ℝ) /
        ((2 : ℝ) ^ n) ^ M ≤ (badT.card : ℝ) / (2 : ℝ) ^ T.card := by
      have h1 : ((Finset.univ.filter fun Z : Fin M → (Fin n → Bool) ↦
          ∃ (a : Fin M), (∀ x ∈ S, Z a x = true) ∧
            (∀ b : Fin M, b < a → ¬ ∀ x ∈ S, Z b x = true) ∧
            3 * t < 4 * (T.filter (fun y ↦ Z a y = true)).card).card : ℝ) *
          (2 : ℝ) ^ T.card ≤
          ((2 : ℝ) ^ S.card) ^ M * ((badT.card : ℝ) * ((2 : ℝ) ^ T.card) ^ M) *
            ((2 : ℝ) ^ rest.card) ^ M := by
        exact_mod_cast (Nat.mul_le_mul_right (2 ^ T.card) himg).trans hSset_bound
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ ≤ ((2 : ℝ) ^ S.card) ^ M * ((badT.card : ℝ) * ((2 : ℝ) ^ T.card) ^ M) *
              ((2 : ℝ) ^ rest.card) ^ M := h1
        _ = (badT.card : ℝ) * (((2 : ℝ) ^ S.card) ^ M * ((2 : ℝ) ^ T.card) ^ M *
              ((2 : ℝ) ^ rest.card) ^ M) := by ring
        _ = (badT.card : ℝ) * ((2 : ℝ) ^ n) ^ M := by rw [hpow_n]
    have hch := chernoff_half_three_quarters T
    have hmon : ((16 : ℝ) / 27) ^ ((T.card : ℝ) / 4) ≤ ((16 : ℝ) / 27) ^ (3 * (t : ℝ) / 16) := by
      refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
      have : (3 * (t : ℝ)) < 4 * (T.card : ℝ) := by exact_mod_cast hTgt
      linarith
    exact hle_badT.trans (hch.trans hmon)

end Papers.toc_v003a011
