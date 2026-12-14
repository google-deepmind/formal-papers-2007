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

/-!
# Yao's Private-Coin Lower Bound (Section 6)

This file formalizes **Theorem 6.1** (Yao [13]) from Håstad and Wigderson (2007), Section 6:
every private-coin randomized protocol computing a non-redundant function `f : X × Y → Bool` with
error at most `1 / 3` uses `Ω(log log |X| + log log |Y|)` communication bits.

## Main declarations

- `Papers.toc_v003a011.NonRedundant`: row- and column-distinctness of `f : X × Y → Bool`.
- `Papers.toc_v003a011.thm_6_1`: `Nat.clog 2 (Nat.clog 2 |X|) + Nat.clog 2 (Nat.clog 2 |Y|) ≤`
  `4 * Q.worstCost + 4` for any `Q : PrivateCoinProtocol X Y Bool` with error `≤ 1 / 3`.
-/

public section

namespace Papers.toc_v003a011

open CommunicationComplexity

/-- A Boolean matrix `f : X × Y → Bool` is **non-redundant** if no two rows are identical and
no two columns are identical (Håstad–Wigderson 2007, Section 6). -/
@[expose] def NonRedundant {X Y : Type*} (f : X × Y → Bool) : Prop :=
  (∀ x₁ x₂ : X, x₁ ≠ x₂ → ∃ y : Y, f (x₁, y) ≠ f (x₂, y)) ∧
  (∀ y₁ y₂ : Y, y₁ ≠ y₂ → ∃ x : X, f (x, y₁) ≠ f (x, y₂))

/-- Combinatorial rectangles at the leaves of a `CommTree`: each entry `(z, pA, pB)` records the
leaf output `z` and the Alice/Bob path predicates `pA : A → Bool`, `pB : B → Bool`. -/
@[expose] def leafRects {A B : Type*} :
    CommTree A B Bool → List (Bool × (A → Bool) × (B → Bool))
  | .leaf z => [(z, fun _ ↦ true, fun _ ↦ true)]
  | .alice bit zero one =>
    (leafRects zero).map (fun r ↦ (r.1, fun a ↦ !bit a && r.2.1 a, r.2.2)) ++
    (leafRects one).map (fun r ↦ (r.1, fun a ↦ bit a && r.2.1 a, r.2.2))
  | .bob bit zero one =>
    (leafRects zero).map (fun r ↦ (r.1, r.2.1, fun b ↦ !bit b && r.2.2 b)) ++
    (leafRects one).map (fun r ↦ (r.1, r.2.1, fun b ↦ bit b && r.2.2 b))

lemma leafRects_length_pos {A B : Type*} (t : CommTree A B Bool) :
    0 < (leafRects t).length := by
  induction t with
  | leaf _ => simp [leafRects]
  | alice _ zero one ih0 _ => simp [leafRects]; omega
  | bob _ zero one ih0 _ => simp [leafRects]; omega

lemma leafRects_length_le {A B : Type*} (t : CommTree A B Bool) :
    (leafRects t).length ≤ 2 ^ t.depth := by
  induction t with
  | leaf _ => simp [leafRects, CommTree.depth]
  | alice _ zero one ih0 ih1 =>
    simp only [leafRects, List.length_append, List.length_map, CommTree.depth]
    have h0 : (leafRects zero).length ≤ 2 ^ max zero.depth one.depth :=
      ih0.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
    have h1 : (leafRects one).length ≤ 2 ^ max zero.depth one.depth :=
      ih1.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
    rw [add_comm 1, pow_succ']
    omega
  | bob _ zero one ih0 ih1 =>
    simp only [leafRects, List.length_append, List.length_map, CommTree.depth]
    have h0 : (leafRects zero).length ≤ 2 ^ max zero.depth one.depth :=
      ih0.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
    have h1 : (leafRects one).length ≤ 2 ^ max zero.depth one.depth :=
      ih1.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
    rw [add_comm 1, pow_succ']
    omega

lemma reachLabel_eq_sum_leafRects {A B : Type*} (t : CommTree A B Bool) (a : A) (b : B) :
    (if t.reachLabel a b = true then (1 : ℝ) else 0) =
      ((leafRects t).map fun r ↦ if r.1 && r.2.1 a && r.2.2 b then (1 : ℝ) else 0).sum := by
  induction t with
  | leaf z =>
    cases z <;> simp [leafRects, CommTree.reachLabel_leaf]
  | alice bit zero one ih0 ih1 =>
    simp only [leafRects, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      CommTree.reachLabel_alice]
    by_cases ha : bit a = true
    · have hzero : ((leafRects zero).map fun r ↦
          if r.1 && (!bit a && r.2.1 a) && r.2.2 b then (1 : ℝ) else 0).sum = 0 := by
        refine List.sum_eq_zero fun x hx ↦ ?_
        rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
        simp [ha]
      have hone : ((leafRects one).map fun r ↦
          if r.1 && (bit a && r.2.1 a) && r.2.2 b then (1 : ℝ) else 0) =
          (leafRects one).map fun r ↦ if r.1 && r.2.1 a && r.2.2 b then (1 : ℝ) else 0 := by
        refine List.map_congr_left fun r _ ↦ ?_
        simp [ha]
      rw [hzero, zero_add, hone, ← ih1]
      simp [ha]
    · have ha' : bit a = false := Bool.eq_false_iff.mpr ha
      have hone : ((leafRects one).map fun r ↦
          if r.1 && (bit a && r.2.1 a) && r.2.2 b then (1 : ℝ) else 0).sum = 0 := by
        refine List.sum_eq_zero fun x hx ↦ ?_
        rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
        simp [ha']
      have hzero : ((leafRects zero).map fun r ↦
          if r.1 && (!bit a && r.2.1 a) && r.2.2 b then (1 : ℝ) else 0) =
          (leafRects zero).map fun r ↦ if r.1 && r.2.1 a && r.2.2 b then (1 : ℝ) else 0 := by
        refine List.map_congr_left fun r _ ↦ ?_
        simp [ha']
      rw [hone, add_zero, hzero, ← ih0]
      simp [ha']
  | bob bit zero one ih0 ih1 =>
    simp only [leafRects, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      CommTree.reachLabel_bob]
    by_cases hb : bit b = true
    · have hzero : ((leafRects zero).map fun r ↦
          if r.1 && r.2.1 a && (!bit b && r.2.2 b) then (1 : ℝ) else 0).sum = 0 := by
        refine List.sum_eq_zero fun x hx ↦ ?_
        rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
        simp [hb]
      have hone : ((leafRects one).map fun r ↦
          if r.1 && r.2.1 a && (bit b && r.2.2 b) then (1 : ℝ) else 0) =
          (leafRects one).map fun r ↦ if r.1 && r.2.1 a && r.2.2 b then (1 : ℝ) else 0 := by
        refine List.map_congr_left fun r _ ↦ ?_
        simp [hb]
      rw [hzero, zero_add, hone, ← ih1]
      simp [hb]
    · have hb' : bit b = false := Bool.eq_false_iff.mpr hb
      have hone : ((leafRects one).map fun r ↦
          if r.1 && r.2.1 a && (bit b && r.2.2 b) then (1 : ℝ) else 0).sum = 0 := by
        refine List.sum_eq_zero fun x hx ↦ ?_
        rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
        simp [hb']
      have hzero : ((leafRects zero).map fun r ↦
          if r.1 && r.2.1 a && (!bit b && r.2.2 b) then (1 : ℝ) else 0) =
          (leafRects zero).map fun r ↦ if r.1 && r.2.1 a && r.2.2 b then (1 : ℝ) else 0 := by
        refine List.map_congr_left fun r _ ↦ ?_
        simp [hb']
      rw [hone, add_zero, hzero, ← ih0]
      simp [hb']

private lemma list_sum_map_eq_fin_sum {α : Type*} (l : List α) (g : α → ℝ) :
    (l.map g).sum = ∑ i : Fin l.length, g l[i] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    symm
    exact Fin.sum_univ_succ (fun i : Fin (l.length + 1) ↦ g (a :: l)[i])

private lemma add_three_le_two_pow_add_two (c : ℕ) : c + 3 ≤ 2 ^ (c + 2) := by
  induction c with
  | zero => norm_num
  | succ c ih => rw [Nat.succ_add, pow_succ']; omega

/-- Half-sided Yao lower bound: if every two distinct `x₁ ≠ x₂` in `X` are separated by some
`y ∈ Y`, then `Nat.clog 2 (Nat.clog 2 |X|) ≤ 2 * Q.worstCost + 2`. -/
private lemma yao_half_lb {X Y : Type*} [Fintype X]
    (Q : PrivateCoinProtocol X Y Bool) (f : X × Y → Bool)
    (hQ : Q.ComputesWithError f (1 / 3))
    (hsep : ∀ x₁ x₂ : X, x₁ ≠ x₂ → ∃ y : Y, f (x₁, y) ≠ f (x₂, y)) :
    Nat.clog 2 (Nat.clog 2 (Fintype.card X)) ≤ 2 * Q.worstCost + 2 := by
  classical
  let rects := leafRects Q.tree
  let L := rects.length
  have hL_pos : 0 < L := leafRects_length_pos Q.tree
  have hL_le : L ≤ 2 ^ Q.worstCost := leafRects_length_le Q.tree
  have hRA_pos : (0 : ℝ) < Fintype.card Q.RA := Nat.cast_pos.mpr Fintype.card_pos
  have hRB_pos : (0 : ℝ) < Fintype.card Q.RB := Nat.cast_pos.mpr Fintype.card_pos
  let u : X → Fin L → ℝ := fun x i ↦
    ((Finset.univ.filter fun rA : Q.RA ↦ (rects[i]).2.1 (x, rA) = true).card : ℝ) /
      (Fintype.card Q.RA : ℝ)
  let v : Y → Fin L → ℝ := fun y i ↦
    ((Finset.univ.filter fun rB : Q.RB ↦ (rects[i]).2.2 (y, rB) = true).card : ℝ) /
      (Fintype.card Q.RB : ℝ)
  have hu_bounds : ∀ x i, 0 ≤ u x i ∧ u x i ≤ 1 := fun x i ↦ by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
    rw [div_le_one hRA_pos]
    exact_mod_cast Finset.card_le_univ _
  have hv_bounds : ∀ y i, 0 ≤ v y i ∧ v y i ≤ 1 := fun y i ↦ by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
    rw [div_le_one hRB_pos]
    exact_mod_cast Finset.card_le_univ _
  -- Acceptance probability factors as `∑ i, (if rects[i].1 then 1 else 0) * u x i * v y i`.
  have hacc : ∀ x y,
      ((Finset.univ.filter fun p : Q.RA × Q.RB ↦
        Q.tree.reachLabel (x, p.1) (y, p.2) = true).card : ℝ) /
        ((Fintype.card Q.RA * Fintype.card Q.RB : ℕ) : ℝ) =
      ∑ i : Fin L, (if (rects[i]).1 then (1 : ℝ) else 0) * u x i * v y i := by
    intro x y
    have hsum_acc : ((Finset.univ.filter fun p : Q.RA × Q.RB ↦
        Q.tree.reachLabel (x, p.1) (y, p.2) = true).card : ℝ) =
        ∑ p : Q.RA × Q.RB, if Q.tree.reachLabel (x, p.1) (y, p.2) = true then (1 : ℝ) else 0 := by
      rw [Finset.card_filter]; push_cast; rfl
    rw [hsum_acc]
    have hswap : (∑ p : Q.RA × Q.RB,
        if Q.tree.reachLabel (x, p.1) (y, p.2) = true then (1 : ℝ) else 0) =
        ∑ i : Fin L, (if (rects[i]).1 then (1 : ℝ) else 0) *
          ((Finset.univ.filter fun rA : Q.RA ↦ (rects[i]).2.1 (x, rA) = true).card : ℝ) *
          ((Finset.univ.filter fun rB : Q.RB ↦ (rects[i]).2.2 (y, rB) = true).card : ℝ) := by
      have hpoint : ∀ p : Q.RA × Q.RB,
          (if Q.tree.reachLabel (x, p.1) (y, p.2) = true then (1 : ℝ) else 0) =
          ∑ i : Fin L, (if (rects[i]).1 then (1 : ℝ) else 0) *
            (if (rects[i]).2.1 (x, p.1) = true then (1 : ℝ) else 0) *
            (if (rects[i]).2.2 (y, p.2) = true then (1 : ℝ) else 0) := by
        intro p
        rw [reachLabel_eq_sum_leafRects, list_sum_map_eq_fin_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases (rects[i]).1 <;> cases (rects[i]).2.1 (x, p.1) <;>
          cases (rects[i]).2.2 (y, p.2) <;> simp
      simp_rw [hpoint]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [hswap, Nat.cast_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [u, v]
    field_simp
  -- For `x₁ ≠ x₂`, the L1 distance `∑ i, |u x₁ i - u x₂ i|` is at least `1 / 3`.
  have hl1 : ∀ x₁ x₂ : X, x₁ ≠ x₂ → (1 / 3 : ℝ) ≤ ∑ i : Fin L, |u x₁ i - u x₂ i| := by
    intro x₁ x₂ hne
    obtain ⟨y, hy⟩ := hsep x₁ x₂ hne
    have hdiff : (1 / 3 : ℝ) ≤
        |∑ i : Fin L, (if (rects[i]).1 then (1 : ℝ) else 0) * u x₁ i * v y i -
          ∑ i : Fin L, (if (rects[i]).1 then (1 : ℝ) else 0) * u x₂ i * v y i| := by
      have hp : ∀ x : X,
          (if f (x, y) = true then
            (2 / 3 : ℝ) ≤ ∑ i : Fin L, (if (rects[i]).1 then (1 : ℝ) else 0) * u x i * v y i
          else
            ∑ i : Fin L, (if (rects[i]).1 then (1 : ℝ) else 0) * u x i * v y i ≤ 1 / 3) := by
        intro x
        have herr := hQ x y
        unfold PrivateCoinProtocol.errorProb at herr
        rw [← hacc x y]
        have htot : ((Finset.univ.filter fun p : Q.RA × Q.RB ↦
            Q.tree.reachLabel (x, p.1) (y, p.2) = true).card : ℝ) +
            ((Finset.univ.filter fun p : Q.RA × Q.RB ↦
            Q.tree.reachLabel (x, p.1) (y, p.2) = false).card : ℝ) =
            ((Fintype.card Q.RA * Fintype.card Q.RB : ℕ) : ℝ) := by
          have hc := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Q.RA × Q.RB)))
            (p := fun p ↦ Q.tree.reachLabel (x, p.1) (y, p.2) = true)
          rw [Finset.card_univ, Fintype.card_prod] at hc
          have hfalse : Finset.univ.filter (fun p : Q.RA × Q.RB ↦
              ¬ Q.tree.reachLabel (x, p.1) (y, p.2) = true) =
              Finset.univ.filter (fun p : Q.RA × Q.RB ↦
              Q.tree.reachLabel (x, p.1) (y, p.2) = false) := by
            ext p; simp
          rw [hfalse] at hc
          exact_mod_cast hc
        split_ifs with hf
        · have hne_filt : Finset.univ.filter (fun p : Q.RA × Q.RB ↦
              Q.tree.reachLabel (x, p.1) (y, p.2) ≠ f (x, y)) =
              Finset.univ.filter (fun p : Q.RA × Q.RB ↦
              Q.tree.reachLabel (x, p.1) (y, p.2) = false) := by
            ext p; simp [hf]
          rw [hne_filt] at herr
          have hden : (0 : ℝ) < ((Fintype.card Q.RA * Fintype.card Q.RB : ℕ) : ℝ) := by positivity
          rw [le_div_iff₀ hden]
          rw [div_le_iff₀ hden] at herr
          linarith
        · have hf' : f (x, y) = false := Bool.eq_false_iff.mpr hf
          have hne_filt : Finset.univ.filter (fun p : Q.RA × Q.RB ↦
              Q.tree.reachLabel (x, p.1) (y, p.2) ≠ f (x, y)) =
              Finset.univ.filter (fun p : Q.RA × Q.RB ↦
              Q.tree.reachLabel (x, p.1) (y, p.2) = true) := by
            ext p; simp [hf']
          rw [hne_filt] at herr
          exact herr
      have h1 := hp x₁
      have h2 := hp x₂
      cases hf1 : f (x₁, y) <;> cases hf2 : f (x₂, y)
      · exact absurd (hf1.trans hf2.symm) hy
      · simp only [hf1, hf2, ↓reduceIte, Bool.false_eq_true] at h1 h2
        rw [abs_of_nonpos (by linarith)]
        linarith
      · simp only [hf1, hf2, ↓reduceIte, Bool.false_eq_true] at h1 h2
        rw [abs_of_nonneg (by linarith)]
        linarith
      · exact absurd (hf1.trans hf2.symm) hy
    refine hdiff.trans ?_
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hcoeff : |(if (rects[i]).1 then (1 : ℝ) else 0) * v y i| ≤ 1 := by
      have hv := (hv_bounds y i).1
      have hv1 := (hv_bounds y i).2
      cases (rects[i]).1 <;> simp [abs_of_nonneg hv, hv1]
    calc |(if (rects[i]).1 then (1 : ℝ) else 0) * u x₁ i * v y i -
          (if (rects[i]).1 then (1 : ℝ) else 0) * u x₂ i * v y i|
        = |((if (rects[i]).1 then (1 : ℝ) else 0) * v y i) * (u x₁ i - u x₂ i)| := by
          congr 1; ring
      _ = |(if (rects[i]).1 then (1 : ℝ) else 0) * v y i| * |u x₁ i - u x₂ i| := abs_mul _ _
      _ ≤ 1 * |u x₁ i - u x₂ i| := mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
      _ = |u x₁ i - u x₂ i| := one_mul _
  -- Discretize `u x i ∈ [0, 1]` into `4 * L + 1` buckets; injectivity bounds `|X|`.
  let q : X → Fin L → Fin (4 * L + 1) := fun x i ↦
    ⟨min (Nat.floor ((4 * L : ℝ) * u x i)) (4 * L), Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hq_inj : Function.Injective q := by
    intro x₁ x₂ hq
    by_contra hne
    have hdist := hl1 x₁ x₂ hne
    have hcoord : ∀ i : Fin L, |u x₁ i - u x₂ i| ≤ 1 / (4 * L : ℝ) := by
      intro i
      have hi : (q x₁ i).1 = (q x₂ i).1 := congrArg Fin.val (congrFun hq i)
      have hfloor_le : ∀ x : X, Nat.floor ((4 * L : ℝ) * u x i) ≤ 4 * L := fun x ↦
        Nat.floor_le_of_le (by
          have h := mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ 4 * L) (hu_bounds x i).2
          exact_mod_cast h)
      have hi' : Nat.floor ((4 * L : ℝ) * u x₁ i) = Nat.floor ((4 * L : ℝ) * u x₂ i) := by
        simpa [q, min_eq_left (hfloor_le x₁), min_eq_left (hfloor_le x₂)] using hi
      have h1_lo : (Nat.floor ((4 * L : ℝ) * u x₁ i) : ℝ) ≤ (4 * L : ℝ) * u x₁ i :=
        Nat.floor_le (mul_nonneg (by positivity) (hu_bounds x₁ i).1)
      have h1_hi : (4 * L : ℝ) * u x₁ i < (Nat.floor ((4 * L : ℝ) * u x₁ i) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h2_lo : (Nat.floor ((4 * L : ℝ) * u x₂ i) : ℝ) ≤ (4 * L : ℝ) * u x₂ i :=
        Nat.floor_le (mul_nonneg (by positivity) (hu_bounds x₂ i).1)
      have h2_hi : (4 * L : ℝ) * u x₂ i < (Nat.floor ((4 * L : ℝ) * u x₂ i) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      rw [← hi'] at h2_lo h2_hi
      have h4L : (0 : ℝ) < (4 * L : ℝ) := by positivity
      have hmul_le : |u x₁ i - u x₂ i| * (4 * L : ℝ) ≤ 1 := by
        rw [← abs_of_pos h4L, ← abs_mul, abs_le]
        constructor <;> linarith
      exact (le_div_iff₀ h4L).mpr hmul_le
    have hsum_lt : ∑ i : Fin L, |u x₁ i - u x₂ i| ≤ 1 / 4 := by
      calc ∑ i : Fin L, |u x₁ i - u x₂ i|
          ≤ ∑ _i : Fin L, (1 / (4 * L : ℝ)) := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (L : ℝ) * (1 / (4 * L : ℝ)) := by simp
        _ = 1 / 4 := by
          have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
          field_simp
    linarith
  have hcardX : Fintype.card X ≤ (4 * L + 1) ^ L := by
    calc Fintype.card X ≤ Fintype.card (Fin L → Fin (4 * L + 1)) :=
          Fintype.card_le_of_injective q hq_inj
      _ = (4 * L + 1) ^ L := by simp
  have hpowX : Fintype.card X ≤ 2 ^ (2 ^ (2 * Q.worstCost + 2)) := by
    have hbase : 4 * L + 1 ≤ 2 ^ (Q.worstCost + 3) := by
      calc 4 * L + 1 ≤ 4 * 2 ^ Q.worstCost + 1 := by omega
        _ ≤ 8 * 2 ^ Q.worstCost := by
          have : 1 ≤ 2 ^ Q.worstCost := Nat.one_le_pow _ 2 (by norm_num)
          omega
        _ = 2 ^ (Q.worstCost + 3) := by rw [pow_add]; ring
    have hexp : (Q.worstCost + 3) * L ≤ 2 ^ (2 * Q.worstCost + 2) := by
      calc (Q.worstCost + 3) * L
          ≤ 2 ^ (Q.worstCost + 2) * 2 ^ Q.worstCost :=
            Nat.mul_le_mul (add_three_le_two_pow_add_two Q.worstCost) hL_le
        _ = 2 ^ (2 * Q.worstCost + 2) := by rw [← pow_add]; congr 1; ring
    calc Fintype.card X ≤ (4 * L + 1) ^ L := hcardX
      _ ≤ (2 ^ (Q.worstCost + 3)) ^ L := Nat.pow_le_pow_left hbase L
      _ = 2 ^ ((Q.worstCost + 3) * L) := by rw [← pow_mul]
      _ ≤ 2 ^ (2 ^ (2 * Q.worstCost + 2)) := Nat.pow_le_pow_right (by norm_num) hexp
  have h1 : Nat.clog 2 (Fintype.card X) ≤ 2 ^ (2 * Q.worstCost + 2) :=
    (Nat.clog_mono_right 2 hpowX).trans_eq (Nat.clog_pow 2 _ (by norm_num))
  exact (Nat.clog_mono_right 2 h1).trans_eq (Nat.clog_pow 2 _ (by norm_num))

/-- Flip Alice and Bob in a `CommTree`. -/
@[expose] def swapCommTree {A B Z : Type*} : CommTree A B Z → CommTree B A Z
  | .leaf z => .leaf z
  | .alice bit zero one => .bob bit (swapCommTree zero) (swapCommTree one)
  | .bob bit zero one => .alice bit (swapCommTree zero) (swapCommTree one)

lemma swapCommTree_depth {A B Z : Type*} (t : CommTree A B Z) :
    (swapCommTree t).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | alice _ _ _ ih0 ih1 => simp [swapCommTree, CommTree.depth, ih0, ih1]
  | bob _ _ _ ih0 ih1 => simp [swapCommTree, CommTree.depth, ih0, ih1]

lemma swapCommTree_reachLabel {A B Z : Type*} (t : CommTree A B Z) (b : B) (a : A) :
    (swapCommTree t).reachLabel b a = t.reachLabel a b := by
  induction t with
  | leaf _ => simp [swapCommTree, CommTree.reachLabel_leaf]
  | alice bit zero one ih0 ih1 =>
    simp only [swapCommTree, CommTree.reachLabel_bob, CommTree.reachLabel_alice]
    split_ifs <;> simp [ih0, ih1]
  | bob bit zero one ih0 ih1 =>
    simp only [swapCommTree, CommTree.reachLabel_alice, CommTree.reachLabel_bob]
    split_ifs <;> simp [ih0, ih1]

/-- **Theorem 6.1** (Yao [13]; Håstad–Wigderson 2007, Section 6): Any private-coin protocol `Q`
computing a non-redundant function `f : X × Y → Bool` with error at most `1 / 3` satisfies
`Nat.clog 2 (Nat.clog 2 |X|) + Nat.clog 2 (Nat.clog 2 |Y|) ≤ 4 * Q.worstCost + 4`, i.e.
`R^priv(f) = Ω(log log |X| + log log |Y|)`. -/
theorem thm_6_1 {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X × Y → Bool) (hf : NonRedundant f)
    (Q : PrivateCoinProtocol X Y Bool)
    (hQ : Q.ComputesWithError f (1 / 3)) :
    Nat.clog 2 (Nat.clog 2 (Fintype.card X)) +
      Nat.clog 2 (Nat.clog 2 (Fintype.card Y)) ≤ 4 * Q.worstCost + 4 := by
  have hx : Nat.clog 2 (Nat.clog 2 (Fintype.card X)) ≤ 2 * Q.worstCost + 2 :=
    yao_half_lb Q f hQ hf.1
  let Qswap : PrivateCoinProtocol Y X Bool :=
    { RA := Q.RB
      RB := Q.RA
      fintypeRA := Q.fintypeRB
      fintypeRB := Q.fintypeRA
      nonemptyRA := Q.nonemptyRB
      nonemptyRB := Q.nonemptyRA
      tree := swapCommTree Q.tree }
  have hQswap_cost : Qswap.worstCost = Q.worstCost := swapCommTree_depth Q.tree
  have hQswap_err : Qswap.ComputesWithError (fun p ↦ f (p.2, p.1)) (1 / 3) := by
    intro y x
    have herr := hQ x y
    unfold PrivateCoinProtocol.errorProb at herr ⊢
    have hcard : Fintype.card Qswap.RA * Fintype.card Qswap.RB =
        Fintype.card Q.RA * Fintype.card Q.RB := by
      simp [Qswap, mul_comm]
    rw [hcard]
    have hfilt : (Finset.univ.filter fun p : Qswap.RA × Qswap.RB ↦
        Qswap.tree.reachLabel (y, p.1) (x, p.2) ≠ f (x, y)).card =
        (Finset.univ.filter fun p : Q.RA × Q.RB ↦
          Q.tree.reachLabel (x, p.1) (y, p.2) ≠ f (x, y)).card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Qswap] at hp ⊢
        simpa [swapCommTree_reachLabel] using hp
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        refine ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simpa [Qswap, swapCommTree_reachLabel] using (Finset.mem_filter.mp hp).2
    rw [hfilt]
    exact herr
  have hy : Nat.clog 2 (Nat.clog 2 (Fintype.card Y)) ≤ 2 * Q.worstCost + 2 := by
    have := yao_half_lb Qswap (fun p ↦ f (p.2, p.1)) hQswap_err hf.2
    omega
  omega

end Papers.toc_v003a011
