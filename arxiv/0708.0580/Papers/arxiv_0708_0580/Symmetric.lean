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
import Mathlib.Data.List.Perm.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Minimization, Commutativity Lemma, and efficient DCA construction for symmetric FSAs

This module formalizes Section 3 (`sec:inside`) and Section 4 (`sec:mainproof`) of David
Pritchard, *Efficient Divide-and-Conquer Implementations Of Symmetric FSAs* (`arXiv:0708.0580`).

## Main definitions

* `Papers.arxiv_0708_0580.FSA.accessibleSubFSA`: restriction of an FSA to its accessible states.
* `Papers.arxiv_0708_0580.FSA.distinguishableQuotFSA`: quotient of an FSA by state
  indistinguishability.
* `Papers.arxiv_0708_0580.symmetricPreDCA`, `Papers.arxiv_0708_0580.symmetricDCA`:
  the state-preserving DCA constructed in Section 4.1 (`main.tex:400-407`) from an accessible,
  distinguishable symmetric FSA and a choice of representative strings `r : Q → List α`.

## Main results

* `Papers.arxiv_0708_0580.FSA.IsMinimal.isAccessible`,
  `Papers.arxiv_0708_0580.FSA.IsMinimal.isDistinguishable`,
  `Papers.arxiv_0708_0580.FSA.exists_minimal_equiv`: every finite-state FSA has a minimal
  equivalent FSA, and every minimal FSA is accessible and distinguishable (`main.tex:336-346`).
* `Papers.arxiv_0708_0580.commutativity_lemma`: Lemma 10 (`lemma:ma`, Commutativity Lemma) —
  the transition functions of an accessible, distinguishable symmetric FSA commute.
* `Papers.arxiv_0708_0580.evalWord_eq_evalWord_rep`: Claim 12 (`claim:key`) — every word
  induces the same state transformation as the representative string of its reached state.
* `Papers.arxiv_0708_0580.chi_symmetricPreDCA`, `Papers.arxiv_0708_0580.claim_final`:
  Claim 13 (`claim:final`) — $\chi_{\mathcal{A}'}(w)$ is the singleton $\{f_w(q_0)\}$.
* `Papers.arxiv_0708_0580.exists_dca_equiv_symmetric_fsa`: Theorem 7 (`thm:main`) — every
  symmetric finite-state FSA has an equivalent DCA with at most as many states.
* `Papers.arxiv_0708_0580.not_isMinimal_of_isAccessible_isDistinguishable` and
  `Papers.arxiv_0708_0580.FSA.isMinimalAllWords_of_isAccessible_isDistinguishable`:
  counterexample to Footnote 1 (`main.tex:337-341`) under $\Sigma^+$-equivalence together with
  the sharp Myhill–Nerode converse under $\Sigma^*$-equivalence.
-/

public section

universe u v v' w

namespace Papers.arxiv_0708_0580

/-! ### Minimization, accessibility, and distinguishability (`main.tex:336-346`) -/

namespace FSA

variable {α : Type u} {Q : Type v} {O : Type w}

/-- Equivalence of FSAs preserves symmetry. -/
theorem IsSymmetric.of_equiv {Q' : Type v'} {A : FSA α Q O} {A' : FSA α Q' O}
    (hsym : A.IsSymmetric) (heq : A.Equiv A') : A'.IsSymmetric := by
  rw [FSA.isSymmetric_iff] at hsym ⊢
  rw [FSA.equiv_iff] at heq
  intro w w' hperm
  have h1 : A'.computes w = A.computes w := (congrFun heq w).symm
  have h2 : A'.computes w' = A.computes w' := (congrFun heq w').symm
  rw [h1, h2]
  exact hsym w w' hperm

/-- Symmetry of an FSA transfers to any equivalent DCA. -/
theorem IsSymmetric.toDCA {Q' : Type v'} {A : FSA α Q O} {A' : DCA α Q' O}
    (hsym : A.IsSymmetric) (heq : A.EquivDCA A') : A'.IsSymmetric := by
  rw [FSA.isSymmetric_iff] at hsym
  rw [DCA.isSymmetric_iff]
  rw [FSA.equivDCA_iff] at heq
  intro w w' hperm
  have h1 : A'.computes w = A.computes w := (congrFun heq w).symm
  have h2 : A'.computes w' = A.computes w' := (congrFun heq w').symm
  rw [h1, h2]
  exact hsym w w' hperm

/-- The restriction of an FSA `A` to its subtype of accessible states. -/
def accessibleSubFSA (A : FSA α Q O) : FSA α { q : Q // A.IsAccessibleState q } O where
  step q a := ⟨A.step q.1 a, A.isAccessibleState_step q.2 a⟩
  start := ⟨A.start, A.isAccessibleState_start⟩
  output q := A.output q.1

private theorem val_evalFrom_accessibleSubFSA (A : FSA α Q O)
    (q : { s : Q // A.IsAccessibleState s }) (w : List α) :
    (A.accessibleSubFSA.evalFrom q w).1 = A.evalFrom q.1 w := by
  induction w generalizing q with
  | nil =>
    rw [TauCeti.DFAO.evalFrom_nil, TauCeti.DFAO.evalFrom_nil]
  | cons a rest ih =>
    simpa [TauCeti.DFAO.evalFrom_cons, accessibleSubFSA] using
      ih (A.accessibleSubFSA.step q a)

/-- Restricting to accessible states preserves the computed function on nonempty strings. -/
theorem equiv_accessibleSubFSA (A : FSA α Q O) : A.Equiv A.accessibleSubFSA := by
  rw [FSA.equiv_iff]
  funext w
  rw [FSA.computes_eq, FSA.computes_eq, TauCeti.DFAO.eval_eq_evalFrom,
    TauCeti.DFAO.eval_eq_evalFrom]
  change A.output (A.evalFrom A.start w.1) =
    A.output (A.accessibleSubFSA.evalFrom A.accessibleSubFSA.start w.1).1
  rw [A.val_evalFrom_accessibleSubFSA]
  rfl

/-- Every minimal finite-state FSA is accessible (`main.tex:336-337`). -/
theorem IsMinimal.isAccessible {A : FSA α Q O} (hmin : A.IsMinimal) :
    A.IsAccessible := by
  obtain ⟨_, hmin⟩ := (FSA.isMinimal_iff A).mp hmin
  rw [FSA.isAccessible_iff]
  intro q
  by_contra hnot
  have hlt : Nat.card { s : Q // A.IsAccessibleState s } < Nat.card Q :=
    Finite.card_subtype_lt hnot
  have hle : Nat.card Q ≤ Nat.card { s : Q // A.IsAccessibleState s } :=
    hmin { s : Q // A.IsAccessibleState s } A.accessibleSubFSA A.equiv_accessibleSubFSA
  omega

/-- State indistinguishability equivalence relation on `Q`: two states are related when no
string separates their future outputs. -/
def indistinguishableSetoid (A : FSA α Q O) : Setoid Q where
  r q₁ q₂ := ∀ w : List α, A.output (A.evalFrom q₁ w) = A.output (A.evalFrom q₂ w)
  iseqv :=
    { refl := fun _ _ ↦ rfl
      symm := fun h w ↦ (h w).symm
      trans := fun h₁ h₂ w ↦ (h₁ w).trans (h₂ w) }

/-- The quotient FSA obtained by collapsing indistinguishable states of `A`. -/
def distinguishableQuotFSA (A : FSA α Q O) :
    FSA α (Quotient A.indistinguishableSetoid) O where
  step q a := Quotient.liftOn q (fun s ↦ ⟦A.step s a⟧) fun _ _ h ↦
    Quotient.sound fun w ↦ by
      simpa [TauCeti.DFAO.evalFrom_cons] using h (a :: w)
  start := ⟦A.start⟧
  output q := Quotient.liftOn q A.output fun s₁ s₂ h ↦ by
    simpa [TauCeti.DFAO.evalFrom_nil] using h []

private theorem evalFrom_distinguishableQuotFSA (A : FSA α Q O) (q : Q) (w : List α) :
    A.distinguishableQuotFSA.evalFrom ⟦q⟧ w = ⟦A.evalFrom q w⟧ := by
  induction w generalizing q with
  | nil =>
    rw [TauCeti.DFAO.evalFrom_nil, TauCeti.DFAO.evalFrom_nil]
  | cons a rest ih =>
    simpa [TauCeti.DFAO.evalFrom_cons, distinguishableQuotFSA] using ih (A.step q a)

/-- Collapsing indistinguishable states preserves the computed function on nonempty strings. -/
theorem equiv_distinguishableQuotFSA (A : FSA α Q O) : A.Equiv A.distinguishableQuotFSA := by
  rw [FSA.equiv_iff]
  funext w
  rw [FSA.computes_eq, FSA.computes_eq, TauCeti.DFAO.eval_eq_evalFrom,
    TauCeti.DFAO.eval_eq_evalFrom]
  change A.output (A.evalFrom A.start w.1) =
    A.distinguishableQuotFSA.output (A.distinguishableQuotFSA.evalFrom ⟦A.start⟧ w.1)
  rw [A.evalFrom_distinguishableQuotFSA]
  rfl

private theorem natCard_lt_of_surjective_not_injective {β : Type v} {γ : Type v'}
    [Finite β] {f : β → γ} (hsurj : Function.Surjective f)
    {b₁ b₂ : β} (hne : b₁ ≠ b₂) (heq : f b₁ = f b₂) :
    Nat.card γ < Nat.card β := by
  have hlt : Nat.card { x : β // x ≠ b₂ } < Nat.card β :=
    Finite.card_subtype_lt (p := fun x ↦ x ≠ b₂) (not_not.mpr rfl)
  have hsurj' : Function.Surjective (fun x : { x : β // x ≠ b₂ } ↦ f x.1) := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    by_cases hx : x = b₂
    · subst hx
      exact ⟨⟨b₁, hne⟩, heq⟩
    · exact ⟨⟨x, hx⟩, rfl⟩
  have hle : Nat.card γ ≤ Nat.card { x : β // x ≠ b₂ } :=
    Nat.card_le_card_of_surjective _ hsurj'
  exact lt_of_le_of_lt hle hlt

/-- Every minimal finite-state FSA is distinguishable (`main.tex:336-337`). -/
theorem IsMinimal.isDistinguishable {A : FSA α Q O} (hmin : A.IsMinimal) :
    A.IsDistinguishable := by
  obtain ⟨_, hmin⟩ := (FSA.isMinimal_iff A).mp hmin
  rw [FSA.isDistinguishable_iff]
  intro q₁ q₂ hne
  rw [FSA.areDistinguishable_iff]
  by_contra hnot
  have hrel : A.indistinguishableSetoid.r q₁ q₂ := by
    intro w
    by_contra hne_out
    exact hnot ⟨w, hne_out⟩
  have hqeq : (⟦q₁⟧ : Quotient A.indistinguishableSetoid) = ⟦q₂⟧ := Quotient.sound hrel
  have hlt : Nat.card (Quotient A.indistinguishableSetoid) < Nat.card Q :=
    natCard_lt_of_surjective_not_injective Quotient.mk_surjective hne hqeq
  have : Finite (Quotient A.indistinguishableSetoid) :=
    Finite.of_surjective _ Quotient.mk_surjective
  have hle : Nat.card Q ≤ Nat.card (Quotient A.indistinguishableSetoid) :=
    hmin (Quotient A.indistinguishableSetoid) A.distinguishableQuotFSA
      A.equiv_distinguishableQuotFSA
  omega

/-- Minimality holds against equivalent finite-state FSAs in any universe `Type v'`. -/
theorem IsMinimal.card_le_any {A : FSA α Q O} (hmin : A.IsMinimal)
    {Q' : Type v'} [Finite Q'] (A' : FSA α Q' O) (heq : A.Equiv A') :
    Nat.card Q ≤ Nat.card Q' := by
  obtain ⟨_, hmin⟩ := (FSA.isMinimal_iff A).mp hmin
  rw [FSA.equiv_iff] at heq
  let e : Q' ≃ ULift.{v} (Fin (Nat.card Q')) := (Finite.equivFin Q').trans Equiv.ulift.symm
  let A'' : FSA α (ULift.{v} (Fin (Nat.card Q'))) O := TauCeti.DFAO.reindex e A'
  have heq'' : A.Equiv A'' := by
    rw [FSA.equiv_iff]
    funext w
    have hre : A''.computes w = A'.computes w := by
      rw [FSA.computes_eq, FSA.computes_eq]
      exact TauCeti.DFAO.output_eval_reindex A' e w.1
    exact (congrFun heq w).trans hre.symm
  have hle := hmin (ULift.{v} (Fin (Nat.card Q'))) A'' heq''
  simpa [Nat.card_congr Equiv.ulift, Nat.card_fin] using hle

/-- Every finite-state FSA has a minimal equivalent finite-state FSA with at most as many states
(`main.tex:341-342`). -/
theorem exists_minimal_equiv [Finite Q] (A : FSA α Q O) :
    ∃ (Q' : Type v) (_ : Finite Q') (A' : FSA α Q' O),
      A.Equiv A' ∧ A'.IsMinimal ∧ Nat.card Q' ≤ Nat.card Q := by
  classical
  let P : ℕ → Prop := fun k ↦
    ∃ (Q' : Type v) (_ : Finite Q') (A' : FSA α Q' O), A.Equiv A' ∧ Nat.card Q' = k
  have hP : ∃ k, P k := ⟨Nat.card Q, Q, inferInstance, A, A.equiv_iff A |>.mpr rfl, rfl⟩
  obtain ⟨Q', hfin', A', heq', hcard'⟩ := Nat.find_spec hP
  refine ⟨Q', hfin', A', heq', ?_, ?_⟩
  · rw [FSA.isMinimal_iff]
    refine ⟨hfin', fun Q'' hfin'' A'' heq'' ↦ ?_⟩
    rw [hcard']
    exact Nat.find_min' hP ⟨Q'', hfin'', A'', heq'.trans heq'', rfl⟩
  · rw [hcard']
    exact Nat.find_min' hP ⟨Q, inferInstance, A, FSA.Equiv.refl A, rfl⟩

/-! ### Footnote 1 (`main.tex:337-341`): counterexample on $\Sigma^+$ and sharp $\Sigma^*$ repair -/

/-- Two FSAs agree on all strings in $\Sigma^*$ (including the empty string). -/
def EquivAllWords {Q' : Type v'} (A : FSA α Q O) (A' : FSA α Q' O) : Prop :=
  ∀ w : List α, A.output (A.eval w) = A'.output (A'.eval w)

/-- Minimality with respect to $\Sigma^*$-equivalence (matching Hopcroft–Ullman `[HU79]`). -/
def IsMinimalAllWords (A : FSA α Q O) : Prop :=
  Finite Q ∧
    ∀ (Q' : Type v) [Finite Q'] (A' : FSA α Q' O), A.EquivAllWords A' → Nat.card Q ≤ Nat.card Q'

/-- Sharp repair for Footnote 1 (`main.tex:337-341`): under $\Sigma^*$-equivalence (including
the empty string), every accessible and distinguishable finite-state FSA is minimal. -/
theorem isMinimalAllWords_of_isAccessible_isDistinguishable [Finite Q] {A : FSA α Q O}
    (hacc : A.IsAccessible) (hdist : A.IsDistinguishable) : A.IsMinimalAllWords := by
  rw [FSA.isAccessible_iff] at hacc
  rw [FSA.isDistinguishable_iff] at hdist
  refine ⟨inferInstance, fun Q' hfin' A' heq ↦ ?_⟩
  let wRep : Q → List α := fun q ↦ ((A.isAccessibleState_iff q).mp (hacc q)).choose
  have hwRep : ∀ q, A.eval (wRep q) = q :=
    fun q ↦ ((A.isAccessibleState_iff q).mp (hacc q)).choose_spec
  let φ : Q → Q' := fun q ↦ A'.eval (wRep q)
  have hinj : Function.Injective φ := by
    intro q₁ q₂ hφ
    by_contra hne
    obtain ⟨z, hz⟩ := (A.areDistinguishable_iff q₁ q₂).mp (hdist q₁ q₂ hne)
    apply hz
    have h1 : A.evalFrom q₁ z = A.eval (wRep q₁ ++ z) := by
      rw [TauCeti.DFAO.eval_append, hwRep q₁]
    have h2 : A.evalFrom q₂ z = A.eval (wRep q₂ ++ z) := by
      rw [TauCeti.DFAO.eval_append, hwRep q₂]
    rw [h1, h2, heq (wRep q₁ ++ z), heq (wRep q₂ ++ z),
      TauCeti.DFAO.eval_append, TauCeti.DFAO.eval_append]
    exact congrArg (fun s ↦ A'.output (A'.evalFrom s z)) hφ
  exact Nat.card_le_card_of_injective φ hinj

end FSA

/-- Counterexample to Footnote 1 (`main.tex:337-341`) under $\Sigma^+$-equivalence: there exists
a finite-state FSA on a two-symbol alphabet that is accessible and distinguishable, yet not
minimal with respect to $\nu_{\mathcal{A}} : \Sigma^+ \to O$. -/
theorem not_isMinimal_of_isAccessible_isDistinguishable :
    ∃ (A : FSA (Fin 2) Bool Bool),
      A.IsAccessible ∧ A.IsDistinguishable ∧ ¬ A.IsMinimal := by
  let A : FSA (Fin 2) Bool Bool :=
    { step := fun _ _ ↦ true
      start := false
      output := id }
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [FSA.isAccessible_iff]
    intro q
    rw [FSA.isAccessibleState_iff]
    cases q with
    | false => exact ⟨[], TauCeti.DFAO.eval_nil A⟩
    | true => exact ⟨[0], TauCeti.DFAO.eval_singleton A 0⟩
  · rw [FSA.isDistinguishable_iff]
    intro q₁ q₂ hne
    rw [FSA.areDistinguishable_iff]
    refine ⟨[], ?_⟩
    rw [TauCeti.DFAO.evalFrom_nil, TauCeti.DFAO.evalFrom_nil]
    exact hne
  · intro hmin
    obtain ⟨_, hmin⟩ := (FSA.isMinimal_iff A).mp hmin
    let A₁ : FSA (Fin 2) Unit Bool :=
      { step := fun _ _ ↦ ()
        start := ()
        output := fun _ ↦ true }
    have heq : A.Equiv A₁ := by
      rw [FSA.equiv_iff]
      funext ⟨w, hw⟩
      induction w using List.reverseRecOn with
      | nil => exact False.elim (hw rfl)
      | append_singleton u a _ =>
        rw [FSA.computes_eq, FSA.computes_eq, TauCeti.DFAO.eval_append_singleton,
          TauCeti.DFAO.eval_append_singleton]
        rfl
    have hle : Nat.card Bool ≤ Nat.card Unit := hmin Unit A₁ heq
    have hcards : Nat.card Bool = 2 ∧ Nat.card Unit = 1 := by
      simp [Nat.card_eq_fintype_card]
    omega

/-! ### Lemma 10: Commutativity Lemma (`lemma:ma`, `main.tex:323-326, 349-369`) -/

/-- **Lemma 10** (`lemma:ma`, Commutativity Lemma of `arXiv:0708.0580`): if an FSA `A` is
symmetric, accessible, and distinguishable, then its single-symbol transition functions
$\{f_\sigma\}_{\sigma \in \Sigma}$ commute pairwise. -/
theorem commutativity_lemma {α : Type u} {Q : Type v} {O : Type w}
    (A : FSA α Q O) (hsym : A.IsSymmetric) (hacc : A.IsAccessible)
    (hdist : A.IsDistinguishable) (a b : α) (q : Q) :
    A.step (A.step q a) b = A.step (A.step q b) a := by
  rw [FSA.isSymmetric_iff] at hsym
  rw [FSA.isAccessible_iff] at hacc
  rw [FSA.isDistinguishable_iff] at hdist
  by_contra hne
  set q₁ := A.step (A.step q a) b
  set q₂ := A.step (A.step q b) a
  obtain ⟨w_l, hwl⟩ := (A.isAccessibleState_iff q).mp (hacc q)
  obtain ⟨w_r, hwr⟩ := (A.areDistinguishable_iff q₁ q₂).mp (hdist q₁ q₂ hne)
  let w₁ : NonemptyWord α :=
    ⟨w_l ++ [a, b] ++ w_r,
      List.append_ne_nil_of_left_ne_nil
        (List.append_ne_nil_of_right_ne_nil w_l (List.cons_ne_nil a [b])) w_r⟩
  let w₂ : NonemptyWord α :=
    ⟨w_l ++ [b, a] ++ w_r,
      List.append_ne_nil_of_left_ne_nil
        (List.append_ne_nil_of_right_ne_nil w_l (List.cons_ne_nil b [a])) w_r⟩
  have hperm : w₁.1.Perm w₂.1 :=
    (List.Perm.swap b a []).append_left w_l |>.append_right w_r
  have hcomp : A.computes w₁ = A.computes w₂ := hsym w₁ w₂ hperm
  have he₁ : A.eval w₁.1 = A.evalFrom q₁ w_r := by
    simp only [w₁, TauCeti.DFAO.eval_append, TauCeti.DFAO.evalFrom_cons,
      TauCeti.DFAO.evalFrom_nil, hwl, q₁]
  have he₂ : A.eval w₂.1 = A.evalFrom q₂ w_r := by
    simp only [w₂, TauCeti.DFAO.eval_append, TauCeti.DFAO.evalFrom_cons,
      TauCeti.DFAO.evalFrom_nil, hwl, q₂]
  rw [FSA.computes_eq, FSA.computes_eq, he₁, he₂] at hcomp
  exact hwr hcomp

/-- Function-composition form of Lemma 10: `A.transition b ∘ A.transition a = A.transition a ∘
A.transition b`. -/
theorem commutativity_lemma_transition {α : Type u} {Q : Type v} {O : Type w}
    (A : FSA α Q O) (hsym : A.IsSymmetric) (hacc : A.IsAccessible)
    (hdist : A.IsDistinguishable) (a b : α) :
    A.transition b ∘ A.transition a = A.transition a ∘ A.transition b := by
  funext q
  simp only [Function.comp_apply, FSA.transition_apply]
  exact commutativity_lemma A hsym hacc hdist a b q

private theorem evalFrom_step_comm {α : Type u} {Q : Type v} {O : Type w}
    (A : FSA α Q O) (hcomm : ∀ a b q, A.step (A.step q a) b = A.step (A.step q b) a)
    (u : List α) (a : α) (q : Q) :
    A.evalFrom (A.step q a) u = A.step (A.evalFrom q u) a := by
  induction u generalizing q with
  | nil =>
    rw [TauCeti.DFAO.evalFrom_nil, TauCeti.DFAO.evalFrom_nil]
  | cons b rest ih =>
    simp only [TauCeti.DFAO.evalFrom_cons]
    rw [hcomm a b q, ih (A.step q b)]

/-- When single-symbol transitions commute pairwise, word transitions commute pairwise:
$f_v(f_u(q)) = f_u(f_v(q))$. -/
theorem evalFrom_comm_of_commute {α : Type u} {Q : Type v} {O : Type w}
    (A : FSA α Q O) (hcomm : ∀ a b q, A.step (A.step q a) b = A.step (A.step q b) a)
    (u v : List α) (q : Q) :
    A.evalFrom (A.evalFrom q u) v = A.evalFrom (A.evalFrom q v) u := by
  induction v generalizing q with
  | nil =>
    rw [TauCeti.DFAO.evalFrom_nil, TauCeti.DFAO.evalFrom_nil]
  | cons a rest ih =>
    simp only [TauCeti.DFAO.evalFrom_cons]
    rw [← evalFrom_step_comm A hcomm u a q, ih (A.step q a)]

/-- Any FSA whose single-symbol transitions commute pairwise is invariant under word
permutations, and in particular symmetric. -/
theorem isSymmetric_of_commute {α : Type u} {Q : Type v} {O : Type w}
    (A : FSA α Q O) (hcomm : ∀ a b q, A.step (A.step q a) b = A.step (A.step q b) a) :
    A.IsSymmetric := by
  have heval : ∀ {w₁ w₂ : List α}, w₁.Perm w₂ → ∀ q, A.evalFrom q w₁ = A.evalFrom q w₂ := by
    intro w₁ w₂ hperm
    induction hperm with
    | nil => intro _; rfl
    | cons a _ ih =>
      intro q
      simp only [TauCeti.DFAO.evalFrom_cons]
      exact ih (A.step q a)
    | swap a b l =>
      intro q
      simp only [TauCeti.DFAO.evalFrom_cons]
      rw [hcomm b a q]
    | trans _ _ ih₁ ih₂ =>
      intro q
      exact (ih₁ q).trans (ih₂ q)
  rw [FSA.isSymmetric_iff]
  intro w w' hperm
  rw [FSA.computes_eq, FSA.computes_eq, TauCeti.DFAO.eval_eq_evalFrom,
    TauCeti.DFAO.eval_eq_evalFrom, heval hperm A.start]

/-! ### Section 4: Claim 12, Construction, Claim 13, and Theorem 7 (`sec:mainproof`) -/

/-- **Claim 12** (`claim:key` of `arXiv:0708.0580`): for an accessible, distinguishable symmetric
FSA `A` with fixed representative strings `r : Q → List α` satisfying `A.eval (r q) = q`,
every word `w` induces the same state transformation as `r (A.eval w)`: $f_w = f_{r[f_w(q_0)]}$. -/
theorem evalWord_eq_evalWord_rep {α : Type u} {Q : Type v} {O : Type w}
    (A : FSA α Q O) (hsym : A.IsSymmetric) (hacc : A.IsAccessible)
    (hdist : A.IsDistinguishable) (r : Q → List α) (hr : ∀ q, A.eval (r q) = q)
    (w : List α) :
    A.evalWord w = A.evalWord (r (A.eval w)) := by
  have hcomm : ∀ a b q, A.step (A.step q a) b = A.step (A.step q b) a :=
    commutativity_lemma A hsym hacc hdist
  funext q
  simp only [FSA.evalWord_apply]
  calc
    A.evalFrom q w
        = A.evalFrom (A.evalFrom A.start (r q)) w := by rw [← TauCeti.DFAO.eval_eq_evalFrom, hr q]
    _ = A.evalFrom (A.evalFrom A.start w) (r q) := evalFrom_comm_of_commute A hcomm (r q) w A.start
    _ = A.evalFrom (A.evalFrom A.start (r (A.eval w))) (r q) := by
      rw [← TauCeti.DFAO.eval_eq_evalFrom, ← TauCeti.DFAO.eval_eq_evalFrom, hr (A.eval w)]
    _ = A.evalFrom (A.evalFrom A.start (r q)) (r (A.eval w)) :=
      evalFrom_comm_of_commute A hcomm (r (A.eval w)) (r q) A.start
    _ = A.evalFrom q (r (A.eval w)) := by rw [← TauCeti.DFAO.eval_eq_evalFrom, hr q]

/-- The divide-and-conquer pre-automaton constructed in Section 4.1 (`main.tex:400-404`) of
`arXiv:0708.0580` on the same state space `Q`: $\alpha(\sigma) = f_\sigma(q_0)$,
$c(q, q') = f_{r[q']}(q)$, and $\beta' = \beta$. -/
def symmetricPreDCA {α : Type u} {Q : Type v} {O : Type w}
    (A : FSA α Q O) (r : Q → List α) : PreDCA α Q O where
  input a := A.step A.start a
  combine q q' := A.evalFrom q (r q')
  output := A.output

private theorem eq_eval_of_mem_chi_symmetricPreDCA {α : Type u} {Q : Type v} {O : Type w}
    (A : FSA α Q O) (hsym : A.IsSymmetric) (hacc : A.IsAccessible)
    (hdist : A.IsDistinguishable) (r : Q → List α) (hr : ∀ q, A.eval (r q) = q)
    {w : List α} {q : Q} (hq : q ∈ (symmetricPreDCA A r).chi w) :
    q = A.eval w := by
  rw [PreDCA.mem_chi_iff] at hq
  induction hq with
  | single a => exact (TauCeti.DFAO.eval_singleton A a).symm
  | @split u v q₁ q₂ _ _ _ _ ih₁ ih₂ =>
    rw [ih₁, ih₂]
    change A.evalFrom (A.eval u) (r (A.eval v)) = A.eval (u ++ v)
    have hkey := congrFun (evalWord_eq_evalWord_rep A hsym hacc hdist r hr v) (A.eval u)
    rw [FSA.evalWord_apply, FSA.evalWord_apply] at hkey
    rw [← hkey, TauCeti.DFAO.eval_append]

/-- **Claim 13** (`claim:final` of `arXiv:0708.0580`, set-equality form): for every nonempty
string `w`, $\chi_{\mathcal{A}'}(w) = \{f_w(q_0)\}$. -/
theorem chi_symmetricPreDCA {α : Type u} {Q : Type v} {O : Type w}
    (A : FSA α Q O) (hsym : A.IsSymmetric) (hacc : A.IsAccessible)
    (hdist : A.IsDistinguishable) (r : Q → List α) (hr : ∀ q, A.eval (r q) = q)
    (w : NonemptyWord α) :
    (symmetricPreDCA A r).chi w.1 = {A.eval w.1} := by
  ext q
  constructor
  · intro hq
    exact Set.mem_singleton_iff.mpr
      (eq_eval_of_mem_chi_symmetricPreDCA A hsym hacc hdist r hr hq)
  · intro hq
    rw [Set.mem_singleton_iff] at hq
    obtain ⟨q', hq'⟩ := (symmetricPreDCA A r).chi_nonempty w
    have hq'e : q' = A.eval w.1 :=
      eq_eval_of_mem_chi_symmetricPreDCA A hsym hacc hdist r hr hq'
    rwa [hq, ← hq'e]

/-- **Claim 13** (`claim:final` of `arXiv:0708.0580`, literal `theMember` form): for every
nonempty string `w`, $\chi_{\mathcal{A}'}(w)$ is a singleton and
$\mathtt{the.member}(\chi_{\mathcal{A}'}(w)) = f_w(q_0)$. -/
theorem claim_final {α : Type u} {Q : Type v} {O : Type w}
    (A : FSA α Q O) (hsym : A.IsSymmetric) (hacc : A.IsAccessible)
    (hdist : A.IsDistinguishable) (r : Q → List α) (hr : ∀ q, A.eval (r q) = q)
    (w : NonemptyWord α) :
    ∃ h : ∃ q, (symmetricPreDCA A r).chi w.1 = {q},
      theMember ((symmetricPreDCA A r).chi w.1) h = A.eval w.1 := by
  have hchi := chi_symmetricPreDCA A hsym hacc hdist r hr w
  refine ⟨⟨A.eval w.1, hchi⟩, ?_⟩
  exact (eq_theMember_of_mem ⟨A.eval w.1, hchi⟩ (by rw [hchi]; exact Set.mem_singleton _)).symm

/-- The DCA on the same state space `Q` constructed from an accessible, distinguishable
symmetric FSA `A` and representative strings `r` (Section 4.1 of `arXiv:0708.0580`). -/
def symmetricDCA {α : Type u} {Q : Type v} {O : Type w}
    (A : FSA α Q O) (hsym : A.IsSymmetric) (hacc : A.IsAccessible)
    (hdist : A.IsDistinguishable) (r : Q → List α) (hr : ∀ q, A.eval (r q) = q) :
    DCA α Q O where
  toPreDCA := symmetricPreDCA A r
  output_singleton w := by
    refine ⟨A.computes w, ?_⟩
    rw [chi_symmetricPreDCA A hsym hacc hdist r hr w, Set.image_singleton, A.computes_eq]
    rfl

/-- `symmetricDCA` computes the exact same function $\nu : \Sigma^+ \to O$ as `A`. -/
theorem symmetricDCA_computes {α : Type u} {Q : Type v} {O : Type w}
    (A : FSA α Q O) (hsym : A.IsSymmetric) (hacc : A.IsAccessible)
    (hdist : A.IsDistinguishable) (r : Q → List α) (hr : ∀ q, A.eval (r q) = q) :
    (symmetricDCA A hsym hacc hdist r hr).computes = A.computes := by
  funext w
  have hmem : A.eval w.1 ∈ (symmetricDCA A hsym hacc hdist r hr).toPreDCA.chi w.1 := by
    rw [symmetricDCA, chi_symmetricPreDCA A hsym hacc hdist r hr w]
    exact Set.mem_singleton _
  rw [(symmetricDCA A hsym hacc hdist r hr).computes_eq_output_of_mem_chi w hmem, A.computes_eq]
  rfl

/-- **Theorem 7** (`thm:main` of `arXiv:0708.0580`): given any symmetric finite-state FSA
$\mathcal{A} = (\Sigma, Q, q_0, f, O, \beta)$, there exists an equivalent finite-state DCA
$\mathcal{A}' = (\Sigma, Q', \alpha, c, O, \beta')$ with $\nu_{\mathcal{A}} = \nu_{\mathcal{A}'}$
and $|Q'| \le |Q|$. -/
theorem exists_dca_equiv_symmetric_fsa {α : Type u} {Q : Type v} {O : Type w} [Finite Q]
    (A : FSA α Q O) (hsym : A.IsSymmetric) :
    ∃ (Q' : Type v) (_ : Finite Q') (A' : DCA α Q' O),
      A.EquivDCA A' ∧ Nat.card Q' ≤ Nat.card Q := by
  obtain ⟨Q₀, hfin₀, A₀, heq₀, hmin₀, hcard₀⟩ := A.exists_minimal_equiv
  have hsym₀ : A₀.IsSymmetric := hsym.of_equiv heq₀
  have hacc₀ : A₀.IsAccessible := hmin₀.isAccessible
  have hdist₀ : A₀.IsDistinguishable := hmin₀.isDistinguishable
  let r : Q₀ → List α := fun q ↦
    ((A₀.isAccessibleState_iff q).mp ((A₀.isAccessible_iff).mp hacc₀ q)).choose
  have hr : ∀ q, A₀.eval (r q) = q := fun q ↦
    ((A₀.isAccessibleState_iff q).mp ((A₀.isAccessible_iff).mp hacc₀ q)).choose_spec
  let A' := symmetricDCA A₀ hsym₀ hacc₀ hdist₀ r hr
  refine ⟨Q₀, hfin₀, A', ?_, hcard₀⟩
  exact heq₀.trans_dca
    ((A₀.equivDCA_iff A').mpr (symmetricDCA_computes A₀ hsym₀ hacc₀ hdist₀ r hr).symm)

end Papers.arxiv_0708_0580
