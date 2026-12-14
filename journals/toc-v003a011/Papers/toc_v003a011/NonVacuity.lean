/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source attribution: Johan Håstad and Avi Wigderson, "The Randomized Communication Complexity of
Set Disjointness", Theory of Computing, Vol. 3 (2007), pp. 211-219,
DOI 10.4086/toc.2007.v003a011, licensed under CC-BY-ND-2.0.
-/
module

public import Papers.toc_v003a011.IntroBounds
public import Papers.toc_v003a011.Simultaneous
public import Papers.toc_v003a011.DownwardReduction
public import Papers.toc_v003a011.NewmanAndPrivate
public import Papers.toc_v003a011.LasVegasNotDisjoint
public import Papers.toc_v003a011.YaoPrivateLB

/-!
# Non-Vacuity Witnesses

Unconditional joint-hypothesis witnesses instantiating the main theorems and communication
complexity models for concrete parameters.
-/

public section

namespace Papers.toc_v003a011

example : ∃ T : CommunicationComplexity.CommTree (Fin 3 → Bool) (Fin 3 → Bool) Bool,
    T.Computes (disjFull 3) ∧ T.depth ≤ 4 :=
  thm_1_1_full_upper 3

example : ∃ T : CommunicationComplexity.CommTree (KSubset 4 2) (KSubset 4 2) Bool,
    T.Computes (disjK 4 2) ∧ T.depth ≤ Nat.clog 2 (Nat.choose 4 2) + 1 :=
  thm_1_1_k_upper 4 2

example : ∃ P : SimultaneousProtocol (KSubset 4 2) (KSubset 4 2) Bool,
    P.cA + P.cB ≤ 4 * 2 ^ 4 ∧
      P.toPublicCoin.worstCost ≤ 4 * 2 ^ 4 ∧
      P.toPublicCoin.ComputesWithError (disjK 4 2) (1 / 3) :=
  thm_3_1 4 2

example : ∃ P : LasVegasProtocol (KSubset 4 2) (KSubset 4 2) Bool (disjK 4 2),
    ∀ x y, Disjoint x.1 y.1 → P.expectedCost x y ≤ 4000 * 2 + 1 := by
  rcases thm_1_5 4 2 (by norm_num) with ⟨P, hdisj, _⟩
  exact ⟨P, hdisj⟩

example : ∃ T : CommunicationComplexity.CommTree (Fin 3 → Bool) (Fin 3 → Bool) Bool,
    T.Computes (disjFull 3) ∧ 3 ≤ T.depth ∧ T.depth ≤ 4 := by
  rcases thm_1_1_full_upper 3 with ⟨T, hT, hdepth⟩
  exact ⟨T, hT, thm_1_1_full_lower 3 T hT, hdepth⟩

example : ∃ T : CommunicationComplexity.CommTree (KSubset 4 2) (KSubset 4 2) Bool,
    T.Computes (disjK 4 2) ∧
      Nat.clog 2 (Nat.choose 4 2) ≤ T.depth ∧
      T.depth ≤ Nat.clog 2 (Nat.choose 4 2) + 1 := by
  rcases thm_1_1_k_upper 4 2 with ⟨T, hT, hdepth⟩
  exact ⟨T, hT, thm_1_1_k_lower 4 2 (by omega) T hT, hdepth⟩

example : ∃ Q : PublicCoinProtocol (Fin 2 → Bool) (Fin 2 → Bool) Bool,
    Q.worstCost ≤ 4 * 2 ^ 4 ∧ Q.ComputesWithError (disjFull 2) (1 / 3) := by
  rcases thm_3_1 6 2 with ⟨P, _, hcost, herr⟩
  rcases thm_1_2_reduction 6 2 2 (by omega) (by omega) P.toPublicCoin (1 / 3) herr with
    ⟨Q, hQcost, hQerr⟩
  exact ⟨Q, hQcost.trans hcost, hQerr⟩

example : ∃ (T : CommunicationComplexity.CommTree (Fin 3 → Bool) (Fin 3 → Bool) Bool)
    (F : Finset ((Fin 3 → Bool) × (Fin 3 → Bool))),
    F.Nonempty ∧ IsFoolingSet T true F := by
  rcases thm_1_1_full_upper 3 with ⟨T, hT, _⟩
  let f : (Fin 3 → Bool) → (Fin 3 → Bool) × (Fin 3 → Bool) := fun x ↦ (x, fun i ↦ !(x i))
  let F := Finset.univ.image f
  refine ⟨T, F, ⟨f (fun _ ↦ false), Finset.mem_image_of_mem f (Finset.mem_univ _)⟩, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
    dsimp only [f]
    have h1 := hT x (fun i ↦ !(x i))
    change T.runGlobal x (fun i ↦ !(x i)) = true
    rw [h1]
    simp [disjFull]
  · intro p hp q hq hpq
    rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨y, _, rfl⟩
    dsimp only [f]
    have hxy : x ≠ y := fun h ↦ hpq (by subst h; rfl)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    cases hx : x i <;> cases hy : y i
    · exact absurd (hx.trans hy.symm) hi
    · right
      have h1 := hT y (fun j ↦ !(x j))
      change T.runGlobal y (fun j ↦ !(x j)) ≠ true
      rw [h1, disjFull]
      intro h
      exact (of_decide_eq_true h) i ⟨hy, by simp [hx]⟩
    · left
      have h1 := hT x (fun j ↦ !(y j))
      change T.runGlobal x (fun j ↦ !(y j)) ≠ true
      rw [h1, disjFull]
      intro h
      exact (of_decide_eq_true h) i ⟨hx, by simp [hy]⟩
    · exact absurd (hx.trans hy.symm) hi

example : ∃ (P : LasVegasProtocol (KSubset 4 1) (KSubset 4 1) Bool (disjK 4 1))
    (x : KSubset 4 1), Real.log 4 / Real.log 2 ≤ P.expectedCost x x ∧ 0 < P.expectedCost x x := by
  rcases thm_1_5 4 1 (by norm_num) with ⟨P, _, _⟩
  rcases lemma_5_1 4 (by norm_num) P with ⟨x, hx⟩
  have hlog : (0 : ℝ) < Real.log 4 / Real.log 2 := by
    have h1 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
    exact div_pos h4 h1
  exact ⟨P, x, hx, hlog.trans_le hx⟩

example : ∃ P : PublicCoinProtocol Unit Unit Bool,
    P.errorProb (fun _ ↦ true) () () = 1 / 2 := by
  let P : PublicCoinProtocol Unit Unit Bool :=
    { R := Bool
      tree := fun r ↦ CommunicationComplexity.CommTree.leaf r }
  refine ⟨P, ?_⟩
  have hcard : P.errorCount (fun _ ↦ true) () () = 1 := by decide
  simp only [PublicCoinProtocol.errorProb]
  rw [hcard]
  have hR : Fintype.card P.R = 2 := by decide
  rw [hR]
  norm_num

example : ∃ P : PrivateCoinProtocol Unit Unit Bool,
    P.errorProb (fun _ ↦ true) () () = 1 / 2 := by
  let P : PrivateCoinProtocol Unit Unit Bool :=
    { RA := Bool
      RB := Bool
      tree := CommunicationComplexity.CommTree.alice (fun p ↦ p.2)
        (CommunicationComplexity.CommTree.leaf false)
        (CommunicationComplexity.CommTree.leaf true) }
  refine ⟨P, ?_⟩
  have hcard : (Finset.univ.filter fun p : Bool × Bool ↦
      P.tree.reachLabel ((), p.1) ((), p.2) ≠ true).card = 2 := by decide
  simp only [PrivateCoinProtocol.errorProb]
  rw [hcard]
  have hR : Fintype.card P.RA * Fintype.card P.RB = 4 := by decide
  rw [hR]
  norm_num

example : NonRedundant (disjFull 5) ∧
    ∃ Q : PrivateCoinProtocol (Fin 5 → Bool) (Fin 5 → Bool) Bool,
      Q.ComputesWithError (disjFull 5) (1 / 3) ∧
      Nat.clog 2 (Nat.clog 2 (Fintype.card (Fin 5 → Bool))) +
        Nat.clog 2 (Nat.clog 2 (Fintype.card (Fin 5 → Bool))) ≤ 4 * Q.worstCost + 4 := by
  have hnr : NonRedundant (disjFull 5) := by
    unfold NonRedundant
    refine ⟨fun x₁ x₂ hne ↦ ?_, fun y₁ y₂ hne ↦ ?_⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      refine ⟨fun j ↦ decide (j = i), ?_⟩
      cases hx1 : x₁ i <;> cases hx2 : x₂ i
      · exact absurd (hx1.trans hx2.symm) hi
      · simp only [disjFull, ne_eq, decide_eq_decide]
        intro h
        exact (h.mp (fun _ ⟨h1, h2⟩ ↦ by cases of_decide_eq_true h2; simp [hx1] at h1) i)
          ⟨hx2, decide_eq_true rfl⟩
      · simp only [disjFull, ne_eq, decide_eq_decide]
        intro h
        exact (h.mpr (fun _ ⟨h1, h2⟩ ↦ by cases of_decide_eq_true h2; simp [hx2] at h1) i)
          ⟨hx1, decide_eq_true rfl⟩
      · exact absurd (hx1.trans hx2.symm) hi
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      refine ⟨fun j ↦ decide (j = i), ?_⟩
      cases hy1 : y₁ i <;> cases hy2 : y₂ i
      · exact absurd (hy1.trans hy2.symm) hi
      · simp only [disjFull, ne_eq, decide_eq_decide]
        intro h
        exact (h.mp (fun _ ⟨h1, h2⟩ ↦ by cases of_decide_eq_true h1; simp [hy1] at h2) i)
          ⟨decide_eq_true rfl, hy2⟩
      · simp only [disjFull, ne_eq, decide_eq_decide]
        intro h
        exact (h.mpr (fun _ ⟨h1, h2⟩ ↦ by cases of_decide_eq_true h1; simp [hy2] at h2) i)
          ⟨decide_eq_true rfl, hy1⟩
      · exact absurd (hy1.trans hy2.symm) hi
  let Q : PrivateCoinProtocol (Fin 5 → Bool) (Fin 5 → Bool) Bool :=
    { RA := Bool
      RB := Bool
      tree := CommunicationComplexity.CommTree.ofAliceBits 5 (fun p ↦ p.1) fun bs ↦
        CommunicationComplexity.CommTree.bob
          (fun q ↦ decide (∀ i : Fin 5, ¬ (bs i = true ∧ q.1 i = true)))
          (.leaf false) (.leaf true) }
  have hQ : Q.ComputesWithError (disjFull 5) (1 / 3) := by
    intro x y
    have hcard : (Finset.univ.filter fun p : Bool × Bool ↦
        Q.tree.reachLabel (x, p.1) (y, p.2) ≠ disjFull 5 (x, y)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _
      dsimp only [Q]
      rw [CommunicationComplexity.CommTree.reachLabel_ofAliceBits]
      simp [disjFull]
    simp only [PrivateCoinProtocol.errorProb]
    rw [hcard]
    norm_num
  exact ⟨hnr, Q, hQ, thm_6_1 (disjFull 5) hnr Q hQ⟩

end Papers.toc_v003a011
