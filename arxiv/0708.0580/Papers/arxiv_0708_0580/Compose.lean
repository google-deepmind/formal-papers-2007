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
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Functional-composition DCA simulation and sequential converse

This module formalizes Theorem 5 (`thm:compose`) and the sequential-simulation remark
(`main.tex:271-273`) of David Pritchard, *Efficient Divide-and-Conquer Implementations Of
Symmetric FSAs* (`arXiv:0708.0580`).

## Main definitions

* `Papers.arxiv_0708_0580.FSA.toComposeDCA`: converts an FSA with state space `Q` into an
  equivalent DCA with state space `Q → Q` via functional composition.
* `Papers.arxiv_0708_0580.DCA.toSequentialFSA`: simulates a DCA with state space `Q` by a
  sequential FSA with state space `Option Q`.

## Main results

* `Papers.arxiv_0708_0580.exists_dca_equiv_fsa`: Theorem 5 (`thm:compose`) — every FSA has an
  equivalent DCA (with state space $Q^Q$, of cardinality $|Q|^{|Q|}$).
* `Papers.arxiv_0708_0580.exists_fsa_equiv_dca`: converse remark (`main.tex:271-273`) — every
  DCA over a nonempty output alphabet has an equivalent sequential FSA (with $|Q| + 1$ states).
-/

public section

universe u v w

namespace Papers.arxiv_0708_0580

namespace FSA

variable {α : Type u} {Q : Type v} {O : Type w}

/-- The functional-composition `PreDCA` on state space `Q → Q` associated to an FSA `A`
(proof of Theorem 5, `thm:compose`, in `arXiv:0708.0580`): each symbol maps to its transition
function `f_σ`, combination is reverse composition `(f₁, f₂) ↦ f₂ ∘ f₁`, and output evaluates
`β (f q₀)`. -/
def composePreDCA (A : FSA α Q O) : PreDCA α (Q → Q) O where
  input a := A.transition a
  combine f₁ f₂ := f₂ ∘ f₁
  output f := A.output (f A.start)

private theorem eq_evalWord_of_mem_chi_composePreDCA (A : FSA α Q O) {w : List α} {f : Q → Q}
    (hf : f ∈ A.composePreDCA.chi w) : f = A.evalWord w := by
  rw [PreDCA.mem_chi_iff] at hf
  induction hf with
  | single a => exact (A.evalWord_singleton a).symm
  | @split u v f₁ f₂ _ _ _ _ ih₁ ih₂ =>
    rw [ih₁, ih₂, A.evalWord_append]
    rfl

/-- On every nonempty string `w`, the reachable-state set of `A.composePreDCA` is the singleton
`{A.evalWord w.1}`. -/
theorem chi_composePreDCA (A : FSA α Q O) (w : NonemptyWord α) :
    A.composePreDCA.chi w.1 = {A.evalWord w.1} := by
  ext f
  constructor
  · intro hf
    exact Set.mem_singleton_iff.mpr (A.eq_evalWord_of_mem_chi_composePreDCA hf)
  · intro hf
    rw [Set.mem_singleton_iff] at hf
    obtain ⟨g, hg⟩ := A.composePreDCA.chi_nonempty w
    have hge : g = A.evalWord w.1 := A.eq_evalWord_of_mem_chi_composePreDCA hg
    rwa [hf, ← hge]

/-- The functional-composition DCA on state space `Q → Q` simulating `A`
(proof of Theorem 5, `thm:compose`, in `arXiv:0708.0580`). -/
def toComposeDCA (A : FSA α Q O) : DCA α (Q → Q) O where
  toPreDCA := A.composePreDCA
  output_singleton w := by
    refine ⟨A.computes w, ?_⟩
    rw [A.chi_composePreDCA w, Set.image_singleton, A.computes_eq, TauCeti.DFAO.eval_eq_evalFrom]
    change {A.output (A.evalWord w.1 A.start)} = _
    rw [A.evalWord_apply]

/-- `A.toComposeDCA` computes the exact same function $\nu : \Sigma^+ \to O$ as `A`. -/
theorem toComposeDCA_computes (A : FSA α Q O) : A.toComposeDCA.computes = A.computes := by
  funext w
  have hmem : A.evalWord w.1 ∈ A.toComposeDCA.toPreDCA.chi w.1 := by
    rw [toComposeDCA, A.chi_composePreDCA w]
    exact Set.mem_singleton _
  rw [A.toComposeDCA.computes_eq_output_of_mem_chi w hmem, A.computes_eq,
    TauCeti.DFAO.eval_eq_evalFrom]
  change A.output (A.evalWord w.1 A.start) = _
  rw [A.evalWord_apply]

/-- `A` and `A.toComposeDCA` are equivalent. -/
theorem equivDCA_toComposeDCA (A : FSA α Q O) : A.EquivDCA A.toComposeDCA :=
  (A.equivDCA_iff A.toComposeDCA).mpr A.toComposeDCA_computes.symm

end FSA

/-- **Theorem 5** (`thm:compose` of `arXiv:0708.0580`): given any finite-state FSA `A`, there
exists a finite-state DCA `A'` over the same input and output alphabets computing the same
function, with $|Q'| = |Q|^{|Q|}$. -/
theorem exists_dca_equiv_fsa_card {α : Type u} {Q : Type v} {O : Type w} [Finite Q]
    (A : FSA α Q O) :
    ∃ (Q' : Type v) (_ : Finite Q') (A' : DCA α Q' O),
      A.EquivDCA A' ∧ Nat.card Q' = Nat.card Q ^ Nat.card Q :=
  ⟨Q → Q, inferInstance, A.toComposeDCA, A.equivDCA_toComposeDCA, Nat.card_fun⟩

/-- **Theorem 5** (`thm:compose` of `arXiv:0708.0580`): given any finite-state FSA `A`, there
exists an equivalent finite-state DCA `A'`. -/
theorem exists_dca_equiv_fsa {α : Type u} {Q : Type v} {O : Type w} [Finite Q]
    (A : FSA α Q O) :
    ∃ (Q' : Type v) (_ : Finite Q') (A' : DCA α Q' O), A.EquivDCA A' := by
  obtain ⟨Q', hfin, A', heq, _⟩ := exists_dca_equiv_fsa_card A
  exact ⟨Q', hfin, A', heq⟩

namespace DCA

variable {α : Type u} {Q : Type v} {O : Type w}

/-- Sequential FSA simulating a DCA `A'` by conquering one input symbol at a time
(converse remark in Section 2, `main.tex:271-273`, of `arXiv:0708.0580`). The initial state
`none` represents having read no symbols yet; after reading a nonempty prefix, the state is
`some q` for some `q ∈ χ_{A'}(prefix)`. -/
def toSequentialFSA (A' : DCA α Q O) (o₀ : O) : FSA α (Option Q) O where
  step
    | none, a => some (A'.input a)
    | some q, a => some (A'.combine q (A'.input a))
  start := none
  output
    | none => o₀
    | some q => A'.output q

private theorem exists_mem_chi_eval_toSequentialFSA (A' : DCA α Q O) (o₀ : O)
    (w : NonemptyWord α) :
    ∃ q ∈ A'.toPreDCA.chi w.1, (A'.toSequentialFSA o₀).eval w.1 = some q := by
  rcases w with ⟨w, hw⟩
  induction w using List.reverseRecOn with
  | nil => exact False.elim (hw rfl)
  | append_singleton u a ih =>
    by_cases hu : u = []
    · subst hu
      refine ⟨A'.input a, ?_, ?_⟩
      · dsimp only
        rw [List.nil_append, A'.toPreDCA.chi_singleton a]
        exact Set.mem_singleton _
      · dsimp only
        rw [List.nil_append, TauCeti.DFAO.eval_singleton]
        rfl
    · obtain ⟨q, hq, heval⟩ := ih hu
      refine ⟨A'.combine q (A'.input a), ?_, ?_⟩
      · exact A'.toPreDCA.combine_mem_chi_append hu (List.cons_ne_nil a []) hq
          (by rw [A'.toPreDCA.chi_singleton a]; exact Set.mem_singleton _)
      · rw [TauCeti.DFAO.eval_append_singleton, heval]
        rfl

/-- `A'.toSequentialFSA o₀` computes the same function on nonempty strings as `A'`. -/
theorem toSequentialFSA_computes (A' : DCA α Q O) (o₀ : O) :
    (A'.toSequentialFSA o₀).computes = A'.computes := by
  funext w
  obtain ⟨q, hq, heval⟩ := A'.exists_mem_chi_eval_toSequentialFSA o₀ w
  rw [FSA.computes_eq, heval, A'.computes_eq_output_of_mem_chi w hq]
  rfl

end DCA

/-- Converse remark (`main.tex:271-273` of `arXiv:0708.0580`): every finite-state DCA over a
nonempty output alphabet has an equivalent finite-state sequential FSA with $|Q| + 1$ states. -/
theorem exists_fsa_equiv_dca {α : Type u} {Q : Type v} {O : Type w} [Finite Q] [Nonempty O]
    (A' : DCA α Q O) :
    ∃ (Q' : Type v) (_ : Finite Q') (A : FSA α Q' O),
      A.EquivDCA A' ∧ Nat.card Q' = Nat.card Q + 1 := by
  classical
  refine ⟨Option Q, inferInstance, A'.toSequentialFSA (Classical.arbitrary O),
    (FSA.equivDCA_iff _ _).mpr (A'.toSequentialFSA_computes _), Finite.card_option⟩

end Papers.arxiv_0708_0580
