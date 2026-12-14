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

public import Papers.toc_v003a011.DownwardReduction
import Mathlib.Data.Nat.Log

/-!
# Sections 1 & 6: Newman's Theorem, $O(k + \log\log n)$ Private-Coin Protocol, and Yao's Lower Bound

Formalizes Newman's public-to-private-coin transformation, **Theorem 1.4**
($R^{\mathrm{priv}}(\mathrm{DISJ}^n_k) = O(k + \log\log n)$), and **Theorem 6.1**
(Yao's $\Omega(\log\log |X| + \log\log |Y|)$ lower bound for non-redundant functions).
-/

public section

namespace Papers.toc_v003a011

open CommunicationComplexity

/-! ### Converting a Public-Coin Tree to a Private-Coin Tree -/

/-- Lift a deterministic `CommTree X Y Z` to a `CommTree (X × RA) (Y × RB) Z` ignoring
the private random coins `RA, RB`. -/
@[expose] def liftCommTree {X Y Z RA RB : Type*} :
    CommTree X Y Z → CommTree (X × RA) (Y × RB) Z
  | .leaf z => .leaf z
  | .alice bit zero one => .alice (fun p ↦ bit p.1) (liftCommTree zero) (liftCommTree one)
  | .bob bit zero one => .bob (fun p ↦ bit p.1) (liftCommTree zero) (liftCommTree one)

@[simp] lemma liftCommTree_reachLabel {X Y Z RA RB : Type*} (T : CommTree X Y Z)
    (x : X) (ra : RA) (y : Y) (rb : RB) :
    (liftCommTree (RA := RA) (RB := RB) T).reachLabel (x, ra) (y, rb) = T.reachLabel x y := by
  induction T with
  | leaf z => simp [liftCommTree]
  | alice bit zero one ih0 ih1 =>
    simp only [liftCommTree, CommTree.reachLabel_alice]
    split_ifs <;> simp [ih0, ih1]
  | bob bit zero one ih0 ih1 =>
    simp only [liftCommTree, CommTree.reachLabel_bob]
    split_ifs <;> simp [ih0, ih1]

lemma liftCommTree_depth {X Y Z RA RB : Type*} (T : CommTree X Y Z) :
    (liftCommTree (RA := RA) (RB := RB) T).depth = T.depth := by
  induction T with
  | leaf z => simp [liftCommTree, CommTree.depth]
  | alice bit zero one ih0 ih1 =>
    simp [liftCommTree, CommTree.depth, ih0, ih1]
  | bob bit zero one ih0 ih1 =>
    simp [liftCommTree, CommTree.depth, ih0, ih1]

/-! ### Majority Amplification of a Public-Coin Protocol -/

/-- Recursive majority-vote tree over `m` shared random strings `rs : Fin m → P.R`,
accumulating the number of `true` outputs `acc` and outputting `decide (thresh ≤ acc)`. -/
@[expose] def repeatMajTree {X Y : Type*} (P : PublicCoinProtocol X Y Bool) :
    (m : ℕ) → (Fin m → P.R) → ℕ → ℕ → CommTree X Y Bool
  | 0, _, acc, thresh => CommTree.leaf (decide (thresh ≤ acc))
  | m + 1, rs, acc, thresh =>
    (P.tree (rs 0)).bind fun b ↦
      repeatMajTree P m (fun i ↦ rs i.succ) (acc + if b then 1 else 0) thresh

lemma repeatMajTree_depth_le {X Y : Type*} (P : PublicCoinProtocol X Y Bool) (m : ℕ)
    (rs : Fin m → P.R) (acc thresh : ℕ) :
    (repeatMajTree P m rs acc thresh).depth ≤ m * P.worstCost := by
  induction m generalizing acc with
  | zero => simp [repeatMajTree]
  | succ m ih =>
    simp only [repeatMajTree]
    refine (CommTree.depth_bind_le (d := m * P.worstCost) _ _ (fun b ↦ ?_)).trans ?_
    · exact ih (fun i ↦ rs i.succ) _
    · have h0 : (P.tree (rs 0)).depth ≤ P.worstCost :=
        Finset.le_sup (f := fun r : P.R ↦ (P.tree r).depth) (Finset.mem_univ (rs 0))
      rw [Nat.succ_mul]
      omega

lemma repeatMajTree_reachLabel {X Y : Type*} (P : PublicCoinProtocol X Y Bool) (m : ℕ)
    (rs : Fin m → P.R) (acc thresh : ℕ) (x : X) (y : Y) :
    (repeatMajTree P m rs acc thresh).reachLabel x y =
      decide (thresh ≤ acc + ∑ i : Fin m, if (P.tree (rs i)).reachLabel x y then 1 else 0) := by
  induction m generalizing acc with
  | zero => simp [repeatMajTree, CommTree.reachLabel_leaf]
  | succ m ih =>
    simp only [repeatMajTree, CommTree.reachLabel_bind]
    rw [ih (fun i ↦ rs i.succ) (acc + if (P.tree (rs 0)).reachLabel x y then 1 else 0)]
    rw [Fin.sum_univ_succ, ← add_assoc]

/-- Majority of `19` independent runs of `P`: reduces error from `≤ 1 / 3` to `≤ 1 / 4`. -/
@[expose] def majority19 {X Y : Type*} (P : PublicCoinProtocol X Y Bool) :
    PublicCoinProtocol X Y Bool where
  R := Fin 19 → P.R
  tree rs := repeatMajTree P 19 rs 0 10

lemma majority19_worstCost {X Y : Type*} (P : PublicCoinProtocol X Y Bool) :
    (majority19 P).worstCost ≤ 19 * P.worstCost := by
  unfold PublicCoinProtocol.worstCost majority19
  exact Finset.sup_le fun rs _ ↦ repeatMajTree_depth_le P 19 rs 0 10

lemma majority19_errorProb {X Y : Type*} (P : PublicCoinProtocol X Y Bool) (f : X × Y → Bool)
    (hP : P.ComputesWithError f (1 / 3)) :
    (majority19 P).ComputesWithError f (1 / 4) := by
  classical
  intro x y
  let badSingle : Finset P.R := Finset.univ.filter fun r ↦ (P.tree r).reachLabel x y ≠ f (x, y)
  have hp : (badSingle.card : ℝ) / (Fintype.card P.R : ℝ) ≤ 1 / 3 := hP x y
  let bad19 := Finset.univ.filter fun rs : Fin 19 → P.R ↦
    ((majority19 P).tree rs).reachLabel x y ≠ f (x, y)
  have hsub : bad19 ⊆ Finset.univ.filter fun rs : Fin 19 → P.R ↦
      10 ≤ (Finset.univ.filter fun i : Fin 19 ↦ rs i ∈ badSingle).card := by
    intro rs hrs
    simp only [bad19, Finset.mem_filter, Finset.mem_univ, true_and, majority19,
      repeatMajTree_reachLabel, zero_add] at hrs ⊢
    by_contra hlt
    have hle9 : (Finset.univ.filter fun i : Fin 19 ↦ rs i ∈ badSingle).card ≤ 9 := by
      have := not_le.mp hlt; omega
    have hgood10 : 10 ≤ (Finset.univ.filter fun i : Fin 19 ↦ rs i ∉ badSingle).card := by
      have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 19)))
        (p := fun i ↦ rs i ∈ badSingle)
      rw [Finset.card_univ, Fintype.card_fin] at hc
      omega
    apply hrs
    have hval : ∀ i : Fin 19, rs i ∉ badSingle → (P.tree (rs i)).reachLabel x y = f (x, y) := by
      intro i hi; simpa [badSingle] using hi
    cases hf : f (x, y)
    · have hsum_le : (∑ i : Fin 19, if (P.tree (rs i)).reachLabel x y = true then 1 else 0) ≤
          (Finset.univ.filter fun i : Fin 19 ↦ rs i ∈ badSingle).card := by
        rw [Finset.card_filter]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : rs i ∈ badSingle
        · simp [hi]; split_ifs <;> norm_num
        · have := hval i hi; rw [hf] at this; simp [hi, this]
      have hdec : decide (10 ≤ ∑ i : Fin 19,
          if (P.tree (rs i)).reachLabel x y = true then 1 else 0) = false :=
        decide_eq_false (by omega)
      rw [hdec] at hrs
      simp [hf] at hrs
    · have hsum_ge : (Finset.univ.filter fun i : Fin 19 ↦ rs i ∉ badSingle).card ≤
          ∑ i : Fin 19, if (P.tree (rs i)).reachLabel x y = true then 1 else 0 := by
        rw [Finset.card_filter]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : rs i ∈ badSingle
        · simp [hi]
        · have := hval i hi; rw [hf] at this; simp [hi, this]
      have hdec : decide (10 ≤ ∑ i : Fin 19,
          if (P.tree (rs i)).reachLabel x y = true then 1 else 0) = true :=
        decide_eq_true (by omega)
      rw [hdec] at hrs
      simp [hf] at hrs
  have hsum2 : ∑ rs : Fin 19 → P.R,
      2 ^ (Finset.univ.filter fun i : Fin 19 ↦ rs i ∈ badSingle).card =
      (Fintype.card P.R + badSingle.card) ^ 19 := by
    have hprod : (∑ rs : Fin 19 → P.R,
        ∏ i : Fin 19, (if rs i ∈ badSingle then (2 : ℕ) else 1)) =
        ∏ _i : Fin 19, (Fintype.card P.R + badSingle.card) := by
      rw [← Fintype.prod_sum (fun (_ : Fin 19) (r : P.R) ↦
        if r ∈ badSingle then (2 : ℕ) else 1)]
      refine Finset.prod_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
        mul_one, mul_two]
      have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset P.R))
        (p := fun r ↦ r ∈ badSingle)
      rw [Finset.card_univ] at hc
      have hb : Finset.univ.filter (fun r ↦ r ∈ badSingle) = badSingle := by ext r; simp
      rw [hb] at hc ⊢
      omega
    have h1 : ∀ rs : Fin 19 → P.R,
        2 ^ (Finset.univ.filter fun i : Fin 19 ↦ rs i ∈ badSingle).card =
          ∏ i : Fin 19, (if rs i ∈ badSingle then (2 : ℕ) else 1) := by
      intro rs
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    simp_rw [h1]
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmarkov : bad19.card * 1024 ≤ (Fintype.card P.R + badSingle.card) ^ 19 := by
    calc bad19.card * 1024
        ≤ (Finset.univ.filter fun rs : Fin 19 → P.R ↦
            10 ≤ (Finset.univ.filter fun i : Fin 19 ↦ rs i ∈ badSingle).card).card * 1024 :=
          Nat.mul_le_mul_right 1024 (Finset.card_le_card hsub)
      _ ≤ ∑ rs ∈ Finset.univ.filter (fun rs : Fin 19 → P.R ↦
            10 ≤ (Finset.univ.filter fun i : Fin 19 ↦ rs i ∈ badSingle).card),
            2 ^ (Finset.univ.filter fun i : Fin 19 ↦ rs i ∈ badSingle).card := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun rs hrs ↦ ?_
          have hge := (Finset.mem_filter.mp hrs).2
          exact (show 1024 = 2 ^ 10 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hge
      _ ≤ ∑ rs : Fin 19 → P.R,
            2 ^ (Finset.univ.filter fun i : Fin 19 ↦ rs i ∈ badSingle).card :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
      _ = (Fintype.card P.R + badSingle.card) ^ 19 := hsum2
  unfold PublicCoinProtocol.errorProb PublicCoinProtocol.errorCount
  change (bad19.card : ℝ) / (Fintype.card (Fin 19 → P.R) : ℝ) ≤ 1 / 4
  have hRpos : (0 : ℝ) < Fintype.card P.R := Nat.cast_pos.mpr Fintype.card_pos
  have hcard19 : (Fintype.card (Fin 19 → P.R) : ℝ) = (Fintype.card P.R : ℝ) ^ 19 := by
    simp [Fintype.card_fin]
  rw [hcard19, div_le_iff₀ (by positivity)]
  have hreal : (bad19.card : ℝ) * 1024 ≤ ((Fintype.card P.R : ℝ) + (badSingle.card : ℝ)) ^ 19 := by
    exact_mod_cast hmarkov
  have hbad_le : (badSingle.card : ℝ) ≤ (1 / 3) * (Fintype.card P.R : ℝ) :=
    (div_le_iff₀ hRpos).mp hp
  have hpow19 : ((Fintype.card P.R : ℝ) + (badSingle.card : ℝ)) ^ 19 ≤
      ((4 / 3 : ℝ) * (Fintype.card P.R : ℝ)) ^ 19 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 19
  have hnum : ((4 / 3 : ℝ) ^ 19) / 1024 ≤ 1 / 4 := by norm_num
  calc (bad19.card : ℝ)
      ≤ ((Fintype.card P.R : ℝ) + (badSingle.card : ℝ)) ^ 19 / 1024 :=
        (le_div_iff₀ (by norm_num)).mpr hreal
    _ ≤ ((4 / 3 : ℝ) * (Fintype.card P.R : ℝ)) ^ 19 / 1024 :=
        div_le_div_of_nonneg_right hpow19 (by norm_num)
    _ = ((4 / 3 : ℝ) ^ 19 / 1024) * (Fintype.card P.R : ℝ) ^ 19 := by ring
    _ ≤ (1 / 4) * (Fintype.card P.R : ℝ) ^ 19 :=
        mul_le_mul_of_nonneg_right hnum (by positivity)

/-! ### Newman's Theorem (Public Coins to Private Coins) -/

/-- **Newman's Theorem** [7]: Any public-coin protocol `P` over finite domains `X, Y` with error
at most `1 / 3` can be simulated in the private-coin model with error at most `1 / 3` and
communication cost at most `19 * P.worstCost + Nat.clog 2 (90 * Nat.clog 2 (|X| * |Y| + 2))`
(`O(P.worstCost + log log |X × Y|)`). -/
private lemma ratio_pow_lt_half : ((5 / 4 : ℝ) ^ (3 : ℕ) / 2) ^ (30 : ℕ) < 1 / 2 := by norm_num

private lemma succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

theorem newman_public_to_private {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (P : PublicCoinProtocol X Y Bool) (f : X × Y → Bool)
    (hP : P.ComputesWithError f (1 / 3)) :
    ∃ Q : PrivateCoinProtocol X Y Bool,
      Q.worstCost ≤ 19 * P.worstCost +
        Nat.clog 2 (90 * Nat.clog 2 (Fintype.card X * Fintype.card Y + 2)) ∧
      Q.ComputesWithError f (1 / 3) := by
  classical
  obtain ⟨P', hP'_cost, hP'⟩ : ∃ P' : PublicCoinProtocol X Y Bool,
      P'.worstCost ≤ 19 * P.worstCost ∧ P'.ComputesWithError f (1 / 4) :=
    ⟨majority19 P, majority19_worstCost P, majority19_errorProb P f hP⟩
  set B := Nat.clog 2 (Fintype.card X * Fintype.card Y + 2)
  set L := 30 * B
  set m := 3 * L
  have hm_pos : 0 < m := by
    have hB : 0 < B := Nat.clog_pos (by norm_num) (by omega)
    omega
  -- For a fixed `(x, y)`, the fraction of `ω` with `#bad ≥ L` is `< 1 / (|X| * |Y| + 1)`.
  have hbad_pair : ∀ x : X, ∀ y : Y,
      ((Finset.univ.filter fun ω : Fin m → P'.R ↦
        L ≤ (Finset.univ.filter fun j : Fin m ↦
          (P'.tree (ω j)).reachLabel x y ≠ f (x, y)).card).card : ℝ) <
        ((Fintype.card P'.R : ℝ) ^ m) / ((Fintype.card X * Fintype.card Y + 1 : ℕ) : ℝ) := by
    intro x y
    let badR : Finset P'.R := Finset.univ.filter fun r ↦ (P'.tree r).reachLabel x y ≠ f (x, y)
    have hbadR_le : (badR.card : ℝ) ≤ (1 / 4) * (Fintype.card P'.R : ℝ) := by
      have := hP' x y
      unfold PublicCoinProtocol.errorProb PublicCoinProtocol.errorCount at this
      exact (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp this
    have hsum2 : ∑ ω : Fin m → P'.R,
        2 ^ (Finset.univ.filter fun j : Fin m ↦ ω j ∈ badR).card =
        (Fintype.card P'.R + badR.card) ^ m := by
      have hprod : (∑ ω : Fin m → P'.R,
          ∏ j : Fin m, (if ω j ∈ badR then (2 : ℕ) else 1)) =
          ∏ _j : Fin m, (Fintype.card P'.R + badR.card) := by
        rw [← Fintype.prod_sum (fun (_ : Fin m) (r : P'.R) ↦ if r ∈ badR then (2 : ℕ) else 1)]
        refine Finset.prod_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
          mul_one, mul_two]
        have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset P'.R))
          (p := fun r ↦ r ∈ badR)
        rw [Finset.card_univ] at hc
        have hb : Finset.univ.filter (fun r ↦ r ∈ badR) = badR := by ext r; simp
        rw [hb] at hc ⊢
        omega
      have h1 : ∀ ω : Fin m → P'.R,
          2 ^ (Finset.univ.filter fun j : Fin m ↦ ω j ∈ badR).card =
            ∏ j : Fin m, (if ω j ∈ badR then (2 : ℕ) else 1) := by
        intro ω; rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      simp_rw [h1]
      rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hbad_eq : ∀ ω : Fin m → P'.R,
        (Finset.univ.filter fun j : Fin m ↦ (P'.tree (ω j)).reachLabel x y ≠ f (x, y)) =
          Finset.univ.filter fun j : Fin m ↦ ω j ∈ badR := fun ω ↦ by
      ext j; simp [badR]
    simp_rw [hbad_eq]
    have hmarkov : (Finset.univ.filter fun ω : Fin m → P'.R ↦
        L ≤ (Finset.univ.filter fun j : Fin m ↦ ω j ∈ badR).card).card *
        2 ^ L ≤ (Fintype.card P'.R + badR.card) ^ m := by
      calc _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → P'.R ↦
              L ≤ (Finset.univ.filter fun j : Fin m ↦ ω j ∈ badR).card),
              2 ^ (Finset.univ.filter fun j : Fin m ↦ ω j ∈ badR).card := by
            rw [← smul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_le_sum fun ω hω ↦ ?_
            exact Nat.pow_le_pow_right (by norm_num) (Finset.mem_filter.mp hω).2
        _ ≤ ∑ ω : Fin m → P'.R,
              2 ^ (Finset.univ.filter fun j : Fin m ↦ ω j ∈ badR).card :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
        _ = (Fintype.card P'.R + badR.card) ^ m := hsum2
    have hreal : ((Finset.univ.filter fun ω : Fin m → P'.R ↦
        L ≤ (Finset.univ.filter fun j : Fin m ↦ ω j ∈ badR).card).card : ℝ) *
        (2 : ℝ) ^ L ≤ ((5 / 4 : ℝ) * (Fintype.card P'.R : ℝ)) ^ m := by
      have h1 : ((Finset.univ.filter fun ω : Fin m → P'.R ↦
          L ≤ (Finset.univ.filter fun j : Fin m ↦ ω j ∈ badR).card).card : ℝ) *
          (2 : ℝ) ^ L ≤ ((Fintype.card P'.R : ℝ) + (badR.card : ℝ)) ^ m := by
        exact_mod_cast hmarkov
      exact h1.trans (pow_le_pow_left₀ (by positivity) (by linarith) m)
    have hratio : ((5 / 4 : ℝ) ^ (3 : ℕ) / 2) ^ (30 : ℕ) < 1 / 2 := ratio_pow_lt_half
    have hpowB : (((5 / 4 : ℝ) ^ (3 : ℕ) / 2) ^ (30 : ℕ)) ^ B < (1 / 2 : ℝ) ^ B := by
      refine pow_lt_pow_left₀ hratio (by positivity) (Nat.clog_pos (by norm_num) (by omega)).ne'
    have hB_le : (Fintype.card X * Fintype.card Y + 1 : ℝ) < (2 : ℝ) ^ B := by
      have h2 := Nat.le_pow_clog (by norm_num : 1 < 2) (Fintype.card X * Fintype.card Y + 2)
      exact_mod_cast Nat.lt_of_lt_of_le (by omega) h2
    have hhalfB : (1 / 2 : ℝ) ^ B < 1 / ((Fintype.card X * Fintype.card Y + 1 : ℕ) : ℝ) := by
      rw [one_div_pow, one_div_lt_one_div (by positivity) (by positivity)]
      exact_mod_cast hB_le
    have hstep : ((5 / 4 : ℝ) ^ m) / (2 : ℝ) ^ L <
        1 / ((Fintype.card X * Fintype.card Y + 1 : ℕ) : ℝ) := by
      have heq : ((5 / 4 : ℝ) ^ m) / (2 : ℝ) ^ L =
          (((5 / 4 : ℝ) ^ (3 : ℕ) / 2) ^ (30 : ℕ)) ^ B := by
        dsimp [m, L]
        rw [pow_mul (5 / 4 : ℝ) 3 (30 * B), ← div_pow, pow_mul]
      rw [heq]
      exact hpowB.trans hhalfB
    calc _ ≤ (((5 / 4 : ℝ) * (Fintype.card P'.R : ℝ)) ^ m) / (2 : ℝ) ^ L :=
          (le_div_iff₀ (by positivity)).mpr hreal
      _ = (((5 / 4 : ℝ) ^ m) / (2 : ℝ) ^ L) * (Fintype.card P'.R : ℝ) ^ m := by
          rw [mul_pow]; ring
      _ < (1 / ((Fintype.card X * Fintype.card Y + 1 : ℕ) : ℝ)) * (Fintype.card P'.R : ℝ) ^ m :=
          mul_lt_mul_of_pos_right hstep (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) m)
      _ = ((Fintype.card P'.R : ℝ) ^ m) / ((Fintype.card X * Fintype.card Y + 1 : ℕ) : ℝ) := by
          ring
  -- Union bound over all `(x, y) ∈ X × Y`: there exists `ω` good for ALL `(x, y)`.
  have hex_good : ∃ ω : Fin m → P'.R, ∀ x : X, ∀ y : Y,
      (Finset.univ.filter fun j : Fin m ↦ (P'.tree (ω j)).reachLabel x y ≠ f (x, y)).card ≤ L := by
    let allBad := (Finset.univ : Finset (X × Y)).biUnion fun p ↦
      Finset.univ.filter fun ω : Fin m → P'.R ↦
        L ≤ (Finset.univ.filter fun j : Fin m ↦ (P'.tree (ω j)).reachLabel p.1 p.2 ≠ f p).card
    have hcard_allBad : (allBad.card : ℝ) < (Fintype.card (Fin m → P'.R) : ℝ) := by
      have h1 : (allBad.card : ℝ) ≤ ∑ p : X × Y, ((Finset.univ.filter fun ω : Fin m → P'.R ↦
          L ≤ (Finset.univ.filter fun j : Fin m ↦
            (P'.tree (ω j)).reachLabel p.1 p.2 ≠ f p).card).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have h2 : (∑ p : X × Y, ((Finset.univ.filter fun ω : Fin m → P'.R ↦
          L ≤ (Finset.univ.filter fun j : Fin m ↦
            (P'.tree (ω j)).reachLabel p.1 p.2 ≠ f p).card).card : ℝ)) <
          (Fintype.card (X × Y) : ℝ) *
            (((Fintype.card P'.R : ℝ) ^ m) / ((Fintype.card X * Fintype.card Y + 1 : ℕ) : ℝ)) := by
        have hlt_each : ∀ p ∈ (Finset.univ : Finset (X × Y)),
            ((Finset.univ.filter fun ω : Fin m → P'.R ↦
              L ≤ (Finset.univ.filter fun j : Fin m ↦
                (P'.tree (ω j)).reachLabel p.1 p.2 ≠ f p).card).card : ℝ) <
              ((Fintype.card P'.R : ℝ) ^ m) /
                ((Fintype.card X * Fintype.card Y + 1 : ℕ) : ℝ) :=
          fun p _ ↦ hbad_pair p.1 p.2
        have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hlt_each
        simpa [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] using this
      have h3 : (Fintype.card (X × Y) : ℝ) *
          (((Fintype.card P'.R : ℝ) ^ m) / ((Fintype.card X * Fintype.card Y + 1 : ℕ) : ℝ)) ≤
          (Fintype.card (Fin m → P'.R) : ℝ) := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
        have hle : ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) ≤
            ((Fintype.card X * Fintype.card Y + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
        calc _ ≤ ((Fintype.card X * Fintype.card Y + 1 : ℕ) : ℝ) *
              (((Fintype.card P'.R : ℝ) ^ m) / ((Fintype.card X * Fintype.card Y + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hle (by positivity)
          _ = (Fintype.card P'.R : ℝ) ^ m := by field_simp
      exact h1.trans_lt (h2.trans_le h3)
    have hlt_nat : allBad.card < (Finset.univ : Finset (Fin m → P'.R)).card := by
      rw [Finset.card_univ]
      exact_mod_cast hcard_allBad
    obtain ⟨ω, _, hω⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_nat
    refine ⟨ω, fun x y ↦ ?_⟩
    by_contra hge
    apply hω
    exact Finset.mem_biUnion.mpr ⟨(x, y), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hge |>.le⟩⟩
  rcases hex_good with ⟨ω, hω⟩
  -- Alice picks `j : Fin m` uniformly, sends `j` (`Nat.clog 2 m` bits), then runs `P'.tree (ω j)`.
  let w := Nat.clog 2 m
  let Q : PrivateCoinProtocol X Y Bool :=
    { RA := Fin m
      RB := Unit
      fintypeRA := Fin.fintype m
      nonemptyRA := ⟨⟨0, hm_pos⟩⟩
      tree := CommTree.ofAliceBits w (fun p ↦ natToBits w p.2.1) fun bs ↦
        let j := bitsToNat bs
        if hj : j < m then liftCommTree (P'.tree (ω ⟨j, hj⟩)) else CommTree.leaf false }
  refine ⟨Q, ?_, ?_⟩
  · -- Cost bound
    unfold PrivateCoinProtocol.worstCost
    dsimp only [Q]
    refine (depth_ofAliceBits_le _ _ _ (19 * P.worstCost) fun bs ↦ ?_).trans ?_
    · split_ifs with hj
      · rw [liftCommTree_depth]
        exact (Finset.le_sup (f := fun r : P'.R ↦ (P'.tree r).depth)
          (Finset.mem_univ (ω ⟨bitsToNat bs, hj⟩))).trans hP'_cost
      · simp [CommTree.depth]
    · have hw : w = Nat.clog 2 (90 * B) := by
        dsimp [w, m, L]; ring_nf
      omega
  · -- Error bound `≤ L / m = 1 / 3`
    intro x y
    unfold PrivateCoinProtocol.errorProb
    have hcard_ab : Fintype.card Q.RA * Fintype.card Q.RB = m := by
      simp [Q, Fintype.card_fin]
    rw [hcard_ab]
    have hfilt : (Finset.univ.filter fun p : Q.RA × Q.RB ↦
        Q.tree.reachLabel (x, p.1) (y, p.2) ≠ f (x, y)).card =
        (Finset.univ.filter fun j : Fin m ↦ (P'.tree (ω j)).reachLabel x y ≠ f (x, y)).card := by
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro ⟨j, _⟩ hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q, CommTree.reachLabel_ofAliceBits]
          at hj ⊢
        have hj_lt : j.1 < 2 ^ w := lt_of_lt_of_le j.2 (Nat.le_pow_clog (by norm_num) m)
        rw [bitsToNat_natToBits hj_lt] at hj
        simpa [j.2] using hj
      · intro ⟨j₁, ⟨⟩⟩ _ ⟨j₂, ⟨⟩⟩ _ h; exact Prod.ext h rfl
      · intro j hj
        refine ⟨(j, ()), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simp only [Q, CommTree.reachLabel_ofAliceBits]
        have hj_lt : j.1 < 2 ^ w := lt_of_lt_of_le j.2 (Nat.le_pow_clog (by norm_num) m)
        rw [bitsToNat_natToBits hj_lt]
        simpa [j.2] using (Finset.mem_filter.mp hj).2
    rw [hfilt]
    have hL : ((Finset.univ.filter fun j : Fin m ↦
        (P'.tree (ω j)).reachLabel x y ≠ f (x, y)).card : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast hω x y
    rw [div_le_div_iff₀ (by exact_mod_cast hm_pos) (by norm_num)]
    calc _ ≤ (L : ℝ) * 3 := by linarith
      _ = 1 * (m : ℝ) := by dsimp [m]; push_cast; ring

/-- **Theorem 1.4** (Håstad–Wigderson 2007): In the model of private randomness,
$R^{\mathrm{priv}}(\mathrm{DISJ}^n_k) = O(k + \log\log n)$ for all $n, k$. -/
theorem thm_1_4 : ∃ C : ℕ, ∀ n k : ℕ, k ≤ n →
    ∃ P : PrivateCoinProtocol (KSubset n k) (KSubset n k) Bool,
      P.worstCost ≤ C * (k + Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 1) ∧
      P.ComputesWithError (disjK n k) (1 / 3) := by
  obtain ⟨C0, h13⟩ := thm_1_3
  refine ⟨19 * C0 + 10, fun n k hkn ↦ ?_⟩
  obtain ⟨P, hP_cost, hP_err⟩ := h13 n k
  have : Nonempty (KSubset n k) := by
    obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (by simpa [Fintype.card_fin] using hkn)
    exact ⟨⟨S, hS.2⟩⟩
  obtain ⟨Q, hQ_cost, hQ_err⟩ := newman_public_to_private P (disjK n k) hP_err
  refine ⟨Q, ?_, hQ_err⟩
  have hcard_K : Fintype.card (KSubset n k) ≤ (n + 2) ^ k := by
    have hinj : Function.Injective (fun S : KSubset n k ↦
        fun i : Fin k ↦ (S.1.orderIsoOfFin S.2 i).1) := by
      intro S₁ S₂ h
      ext x
      have himg : ∀ (S : KSubset n k),
          S.1 = Finset.univ.image (fun i : Fin k ↦ (S.1.orderIsoOfFin S.2 i).1) := by
        intro S
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro hy
          let o := S.1.orderIsoOfFin S.2
          exact ⟨o.symm ⟨y, hy⟩, by simp [o]⟩
        · rintro ⟨i, rfl⟩
          exact (S.1.orderIsoOfFin S.2 i).2
      have hfun : (fun i : Fin k ↦ (S₁.1.orderIsoOfFin S₁.2 i).1) =
          (fun i : Fin k ↦ (S₂.1.orderIsoOfFin S₂.2 i).1) := h
      rw [himg S₁, himg S₂, hfun]
    calc Fintype.card (KSubset n k) ≤ Fintype.card (Fin k → Fin n) :=
          Fintype.card_le_of_injective _ hinj
      _ = n ^ k := by simp [Fintype.card_fin]
      _ ≤ (n + 2) ^ k := Nat.pow_le_pow_left (by omega) k
  have hB_le : Nat.clog 2 (Fintype.card (KSubset n k) * Fintype.card (KSubset n k) + 2) ≤
      2 * k * Nat.clog 2 (n + 2) + 2 := by
    have hn2 : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) (n + 2)
    have hle : Fintype.card (KSubset n k) * Fintype.card (KSubset n k) + 2 ≤
        2 ^ (2 * k * Nat.clog 2 (n + 2) + 2) := by
      have hsq : Fintype.card (KSubset n k) * Fintype.card (KSubset n k) ≤
          (2 ^ (k * Nat.clog 2 (n + 2))) * (2 ^ (k * Nat.clog 2 (n + 2))) := by
        have h1 : Fintype.card (KSubset n k) ≤ 2 ^ (k * Nat.clog 2 (n + 2)) := by
          calc Fintype.card (KSubset n k) ≤ (n + 2) ^ k := hcard_K
            _ ≤ (2 ^ Nat.clog 2 (n + 2)) ^ k := Nat.pow_le_pow_left hn2 k
            _ = 2 ^ (k * Nat.clog 2 (n + 2)) := by rw [← pow_mul, mul_comm]
        exact Nat.mul_le_mul h1 h1
      rw [← pow_add] at hsq
      have h2k : 2 ^ (k * Nat.clog 2 (n + 2) + k * Nat.clog 2 (n + 2)) =
          2 ^ (2 * k * Nat.clog 2 (n + 2)) := by
        congr 1; ring
      rw [h2k] at hsq
      have hpos : 1 ≤ 2 ^ (2 * k * Nat.clog 2 (n + 2)) := Nat.one_le_pow _ 2 (by norm_num)
      rw [pow_add]
      omega
    exact (Nat.clog_mono_right 2 hle).trans_eq
      (Nat.clog_pow 2 (2 * k * Nat.clog 2 (n + 2) + 2) (by norm_num))
  have hlog_le : Nat.clog 2 (90 * Nat.clog 2
      (Fintype.card (KSubset n k) * Fintype.card (KSubset n k) + 2)) ≤
      k + Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 9 := by
    have h90 : 90 * Nat.clog 2 (Fintype.card (KSubset n k) * Fintype.card (KSubset n k) + 2) ≤
        90 * (2 * k * Nat.clog 2 (n + 2) + 2) := Nat.mul_le_mul_left 90 hB_le
    have hmul : 90 * (2 * k * Nat.clog 2 (n + 2) + 2) ≤
        256 * (k + 1) * (Nat.clog 2 (n + 2) + 2) := by
      nlinarith
    have hk : k + 1 ≤ 2 ^ k := succ_le_two_pow k
    have hll : Nat.clog 2 (n + 2) + 2 ≤ 2 ^ Nat.clog 2 (Nat.clog 2 (n + 2) + 2) :=
      Nat.le_pow_clog (by norm_num) _
    have hpow2 : 90 * Nat.clog 2 (Fintype.card (KSubset n k) * Fintype.card (KSubset n k) + 2) ≤
        2 ^ (k + Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 8) := by
      calc _ ≤ 256 * (k + 1) * (Nat.clog 2 (n + 2) + 2) := h90.trans hmul
        _ ≤ 2 ^ 8 * 2 ^ k * 2 ^ Nat.clog 2 (Nat.clog 2 (n + 2) + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hk) hll
        _ = 2 ^ (k + Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 8) := by
            rw [← pow_add, ← pow_add]; congr 1; ring
    exact (Nat.clog_mono_right 2 hpow2).trans
      ((Nat.clog_pow 2 _ (by norm_num)).le.trans (by omega))
  calc Q.worstCost
      ≤ 19 * P.worstCost + Nat.clog 2 (90 * Nat.clog 2
          (Fintype.card (KSubset n k) * Fintype.card (KSubset n k) + 2)) := hQ_cost
    _ ≤ 19 * (C0 * (k + 1)) + (k + Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 9) :=
        Nat.add_le_add (Nat.mul_le_mul_left 19 hP_cost) hlog_le
    _ ≤ (19 * C0 + 10) * (k + Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 1) := by
        nlinarith

end Papers.toc_v003a011
