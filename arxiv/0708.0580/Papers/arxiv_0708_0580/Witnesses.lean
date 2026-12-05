module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Pritchard, "Efficient
   Divide-and-Conquer Implementations Of Symmetric FSAs", arXiv:0708.0580,
   https://arxiv.org/abs/0708.0580. Original paper copyright (c) 2007 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0708_0580.Defs
public import Papers.arxiv_0708_0580.Compose
public import Papers.arxiv_0708_0580.Symmetric
public import Papers.arxiv_0708_0580.LowerBound
public import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Basic

/-!
# Intended-domain non-vacuity and sharpness witnesses

This module provides concrete, non-degenerate intended-domain witnesses jointly inhabiting the
hypotheses of every main definition and theorem in `Papers.arxiv_0708_0580`, together with
concrete sharpness witnesses for Theorem 5, Theorem 7, Lemma 10, Claims 12–13, and
Proposition 14.

## Main definitions

* `Papers.arxiv_0708_0580.mod3CountFSA`: a 3-state, 2-symbol symmetric FSA over `ZMod 3` with
  non-injective Boolean output (`q = 0`), jointly satisfying `IsSymmetric`, `IsAccessible`,
  `IsDistinguishable`, and `IsMinimal`.

## Main results

* `Papers.arxiv_0708_0580.mod3CountFSA_joint_witness`: joint non-vacuity of `IsSymmetric`,
  `IsAccessible`, `IsDistinguishable`, `IsMinimal`, and state-preserving DCA equivalence on a
  nontrivial 3-state, 2-symbol FSA.
* `Papers.arxiv_0708_0580.denesFSA_two_witness`: concrete demonstration that `denesFSA 2`
  is non-symmetric, its functional-composition DCA achieves `4` states, and every equivalent
  finite-state DCA has at least $2^2 = 4$ states.
-/

public section

namespace Papers.arxiv_0708_0580

/-- A 3-state, 2-symbol symmetric FSA tracking weighted symbol sums modulo `3` (symbol `0`
adds `1`, symbol `1` adds `2`) and outputting whether the running sum is `0 : ZMod 3`. -/
def mod3CountFSA : FSA (Fin 2) (ZMod 3) Bool where
  step q a := q + if a = 0 then (1 : ZMod 3) else 2
  start := 0
  output q := decide (q = 0)

private theorem zmod3_cases (q : ZMod 3) : q = 0 ∨ q = 1 ∨ q = 2 := by
  rcases q with ⟨val, hval⟩
  match val, hval with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr rfl)
  | n + 3, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 n))

/-- `mod3CountFSA` is symmetric: its transitions commute pairwise. -/
theorem mod3CountFSA_isSymmetric : mod3CountFSA.IsSymmetric :=
  isSymmetric_of_commute mod3CountFSA fun _ _ q ↦ add_right_comm q _ _

/-- `mod3CountFSA` is accessible: every state in `ZMod 3` is reached from `0`. -/
theorem mod3CountFSA_isAccessible : mod3CountFSA.IsAccessible := by
  rw [FSA.isAccessible_iff]
  intro q
  rw [FSA.isAccessibleState_iff]
  rcases zmod3_cases q with rfl | rfl | rfl
  · exact ⟨[], TauCeti.DFAO.eval_nil mod3CountFSA⟩
  · exact ⟨[0], by rw [TauCeti.DFAO.eval_singleton]; decide⟩
  · exact ⟨[1], by rw [TauCeti.DFAO.eval_singleton]; decide⟩

/-- `mod3CountFSA` is distinguishable: states `1` and `2` share output `false` but are separated
by reading symbol `0`. -/
theorem mod3CountFSA_isDistinguishable : mod3CountFSA.IsDistinguishable := by
  rw [FSA.isDistinguishable_iff]
  intro q₁ q₂ hne
  rw [FSA.areDistinguishable_iff]
  rcases zmod3_cases q₁ with rfl | rfl | rfl <;> rcases zmod3_cases q₂ with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact ⟨[], by rw [TauCeti.DFAO.evalFrom_nil, TauCeti.DFAO.evalFrom_nil]; decide⟩
  · exact ⟨[], by rw [TauCeti.DFAO.evalFrom_nil, TauCeti.DFAO.evalFrom_nil]; decide⟩
  · exact ⟨[], by rw [TauCeti.DFAO.evalFrom_nil, TauCeti.DFAO.evalFrom_nil]; decide⟩
  · exact absurd rfl hne
  · exact ⟨[0], by rw [TauCeti.DFAO.evalFrom_singleton, TauCeti.DFAO.evalFrom_singleton]; decide⟩
  · exact ⟨[], by rw [TauCeti.DFAO.evalFrom_nil, TauCeti.DFAO.evalFrom_nil]; decide⟩
  · exact ⟨[0], by rw [TauCeti.DFAO.evalFrom_singleton, TauCeti.DFAO.evalFrom_singleton]; decide⟩
  · exact absurd rfl hne

private theorem mod3CountFSA_computes_pair :
    mod3CountFSA.computes ⟨[0, 1], List.cons_ne_nil _ _⟩ = true := by
  rw [FSA.computes_eq, TauCeti.DFAO.eval_cons, TauCeti.DFAO.evalFrom_singleton]
  decide

private theorem mod3CountFSA_computes_zero :
    mod3CountFSA.computes ⟨[0], List.cons_ne_nil _ _⟩ = false := by
  rw [FSA.computes_eq, TauCeti.DFAO.eval_singleton]
  decide

private theorem mod3CountFSA_computes_one :
    mod3CountFSA.computes ⟨[1], List.cons_ne_nil _ _⟩ = false := by
  rw [FSA.computes_eq, TauCeti.DFAO.eval_singleton]
  decide

private theorem mod3CountFSA_computes_zero_zero :
    mod3CountFSA.computes ⟨[0, 0], List.cons_ne_nil _ _⟩ = false := by
  rw [FSA.computes_eq, TauCeti.DFAO.eval_cons, TauCeti.DFAO.evalFrom_singleton]
  decide

private theorem mod3CountFSA_computes_one_zero :
    mod3CountFSA.computes ⟨[1, 0], List.cons_ne_nil _ _⟩ = true := by
  rw [FSA.computes_eq, TauCeti.DFAO.eval_cons, TauCeti.DFAO.evalFrom_singleton]
  decide

/-- `mod3CountFSA` is minimal (for $\Sigma^+$-equivalence): every equivalent finite-state FSA
has at least `3` states. -/
theorem mod3CountFSA_isMinimal : mod3CountFSA.IsMinimal := by
  rw [FSA.isMinimal_iff]
  refine ⟨inferInstance, fun Q' hfin' A' heq ↦ ?_⟩
  rw [FSA.equiv_iff] at heq
  let w0 : NonemptyWord (Fin 2) := ⟨[0, 1], List.cons_ne_nil _ _⟩
  let w1 : NonemptyWord (Fin 2) := ⟨[0], List.cons_ne_nil _ _⟩
  let w2 : NonemptyWord (Fin 2) := ⟨[1], List.cons_ne_nil _ _⟩
  let φ : ZMod 3 → Q'
    | 0 => A'.eval w0.1
    | 1 => A'.eval w1.1
    | 2 => A'.eval w2.1
  have hcomp : ∀ u : NonemptyWord (Fin 2), A'.output (A'.eval u.1) = mod3CountFSA.computes u := by
    intro u
    rw [← FSA.computes_eq]
    exact (congrFun heq u).symm
  have hinj : Function.Injective φ := by
    intro x y hxy
    rcases zmod3_cases x with rfl | rfl | rfl <;> rcases zmod3_cases y with rfl | rfl | rfl
    · rfl
    · exfalso
      have heq_out : mod3CountFSA.computes w0 = mod3CountFSA.computes w1 := by
        rw [← hcomp w0, ← hcomp w1]
        exact congrArg A'.output hxy
      rw [mod3CountFSA_computes_pair, mod3CountFSA_computes_zero] at heq_out
      exact Bool.noConfusion heq_out
    · exfalso
      have heq_out : mod3CountFSA.computes w0 = mod3CountFSA.computes w2 := by
        rw [← hcomp w0, ← hcomp w2]
        exact congrArg A'.output hxy
      rw [mod3CountFSA_computes_pair, mod3CountFSA_computes_one] at heq_out
      exact Bool.noConfusion heq_out
    · exfalso
      have heq_out : mod3CountFSA.computes w1 = mod3CountFSA.computes w0 := by
        rw [← hcomp w1, ← hcomp w0]
        exact congrArg A'.output hxy
      rw [mod3CountFSA_computes_zero, mod3CountFSA_computes_pair] at heq_out
      exact Bool.noConfusion heq_out
    · rfl
    · exfalso
      have heq_out : mod3CountFSA.computes (NonemptyWord.append w1 w1) =
          mod3CountFSA.computes (NonemptyWord.append w2 w1) := by
        rw [← hcomp (NonemptyWord.append w1 w1), ← hcomp (NonemptyWord.append w2 w1),
          NonemptyWord.val_append, NonemptyWord.val_append,
          TauCeti.DFAO.eval_append, TauCeti.DFAO.eval_append]
        exact congrArg (fun s ↦ A'.output (A'.evalFrom s w1.1)) hxy
      have h11 : NonemptyWord.append w1 w1 = ⟨[0, 0], List.cons_ne_nil _ _⟩ :=
        Subtype.ext (by simp [NonemptyWord.val_append, w1])
      have h21 : NonemptyWord.append w2 w1 = ⟨[1, 0], List.cons_ne_nil _ _⟩ :=
        Subtype.ext (by simp [NonemptyWord.val_append, w2, w1])
      rw [h11, h21, mod3CountFSA_computes_zero_zero, mod3CountFSA_computes_one_zero] at heq_out
      exact Bool.noConfusion heq_out
    · exfalso
      have heq_out : mod3CountFSA.computes w2 = mod3CountFSA.computes w0 := by
        rw [← hcomp w2, ← hcomp w0]
        exact congrArg A'.output hxy
      rw [mod3CountFSA_computes_one, mod3CountFSA_computes_pair] at heq_out
      exact Bool.noConfusion heq_out
    · exfalso
      have heq_out : mod3CountFSA.computes (NonemptyWord.append w2 w1) =
          mod3CountFSA.computes (NonemptyWord.append w1 w1) := by
        rw [← hcomp (NonemptyWord.append w2 w1), ← hcomp (NonemptyWord.append w1 w1),
          NonemptyWord.val_append, NonemptyWord.val_append,
          TauCeti.DFAO.eval_append, TauCeti.DFAO.eval_append]
        exact congrArg (fun s ↦ A'.output (A'.evalFrom s w1.1)) hxy
      have h11 : NonemptyWord.append w1 w1 = ⟨[0, 0], List.cons_ne_nil _ _⟩ :=
        Subtype.ext (by simp [NonemptyWord.val_append, w1])
      have h21 : NonemptyWord.append w2 w1 = ⟨[1, 0], List.cons_ne_nil _ _⟩ :=
        Subtype.ext (by simp [NonemptyWord.val_append, w2, w1])
      rw [h21, h11, mod3CountFSA_computes_one_zero, mod3CountFSA_computes_zero_zero] at heq_out
      exact Bool.noConfusion heq_out
    · rfl
  exact Nat.card_le_card_of_injective φ hinj

/-- Joint intended-domain non-vacuity witness for Lemma 10, Claim 12, Claim 13, and Theorem 7:
`mod3CountFSA` is a 3-state, 2-symbol symmetric, accessible, distinguishable, minimal FSA
admitting an equivalent 3-state symmetric DCA. -/
theorem mod3CountFSA_joint_witness :
    mod3CountFSA.IsSymmetric ∧
      mod3CountFSA.IsAccessible ∧
      mod3CountFSA.IsDistinguishable ∧
      mod3CountFSA.IsMinimal ∧
      ∃ (Q' : Type) (_ : Finite Q') (A' : DCA (Fin 2) Q' Bool),
        mod3CountFSA.EquivDCA A' ∧ A'.IsSymmetric ∧ Nat.card Q' = 3 := by
  refine ⟨mod3CountFSA_isSymmetric, mod3CountFSA_isAccessible, mod3CountFSA_isDistinguishable,
    mod3CountFSA_isMinimal, ?_⟩
  let r : ZMod 3 → List (Fin 2)
    | 0 => []
    | 1 => [0]
    | 2 => [1]
  have hr : ∀ q : ZMod 3, mod3CountFSA.eval (r q) = q := by
    intro q
    rcases zmod3_cases q with rfl | rfl | rfl
    · exact TauCeti.DFAO.eval_nil mod3CountFSA
    · rw [TauCeti.DFAO.eval_singleton]; decide
    · rw [TauCeti.DFAO.eval_singleton]; decide
  let A' := symmetricDCA mod3CountFSA mod3CountFSA_isSymmetric mod3CountFSA_isAccessible
    mod3CountFSA_isDistinguishable r hr
  have heq : mod3CountFSA.EquivDCA A' :=
    (mod3CountFSA.equivDCA_iff A').mpr
      (symmetricDCA_computes mod3CountFSA mod3CountFSA_isSymmetric mod3CountFSA_isAccessible
        mod3CountFSA_isDistinguishable r hr).symm
  refine ⟨ZMod 3, inferInstance, A', heq, mod3CountFSA_isSymmetric.toDCA heq, ?_⟩
  rw [Nat.card_eq_fintype_card, ZMod.card]

/-- Non-symmetry and tight $2^2 = 4$-state DCA witness for Proposition 14 and Theorem 5 at
`n = 2`: `denesFSA 2` is not symmetric, its functional-composition DCA achieves `4` states, and
every equivalent finite-state DCA has at least `4` states. -/
theorem denesFSA_two_witness :
    ¬ (denesFSA 2 (by omega)).IsSymmetric ∧
      (denesFSA 2 (by omega)).EquivDCA (denesFSA 2 (by omega)).toComposeDCA ∧
      Nat.card (Fin 2 → Fin 2) = 4 ∧
      ∀ {Q' : Type*} [Finite Q'] (A' : DCA (Fin 3) Q' (Fin 2)),
        (denesFSA 2 (by omega)).EquivDCA A' → 4 ≤ Nat.card Q' := by
  refine ⟨denesFSA_not_isSymmetric 2 (by omega), (denesFSA 2 (by omega)).equivDCA_toComposeDCA,
    ?_, ?_⟩
  · rw [Nat.card_fun, Nat.card_fin]
    rfl
  · intro Q' _ A' heq
    exact denesFSA_dca_state_lower_bound 2 (by omega) A' heq

end Papers.arxiv_0708_0580
