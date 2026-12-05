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

public import TauCeti.Computability.DFAO
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Core definitions for symmetric FSAs and divide-and-conquer automata

This module formalizes the definitions from Section 2 (`sec:prelim`) and Section 3 (`sec:inside`)
of David Pritchard, *Efficient Divide-and-Conquer Implementations Of Symmetric FSAs*
(`arXiv:0708.0580`).

## Main definitions

* `Papers.arxiv_0708_0580.NonemptyWord`: nonempty strings $\Sigma^+$ over an input alphabet.
* `Papers.arxiv_0708_0580.FSA`: deterministic finite-state automaton with output
  (Definition 1), realized directly by `TauCeti.DFAO`.
* `Papers.arxiv_0708_0580.FSA.computes`: the function $\nu_{\mathcal{A}} : \Sigma^+ \to O$
  computed by an FSA (Definition 2).
* `Papers.arxiv_0708_0580.PreDCA`, `Papers.arxiv_0708_0580.PreDCA.chi`,
  `Papers.arxiv_0708_0580.PreDCA.IsDCA`, `Papers.arxiv_0708_0580.DCA`: divide-and-conquer
  automata, their reachable-state sets $\chi_{\mathcal{A}'}$, and well-definedness (Definition 3,
  Equations (1)–(2)).
* `Papers.arxiv_0708_0580.theMember`, `Papers.arxiv_0708_0580.DCA.computes`: singleton
  unwrapping and the function $\nu_{\mathcal{A}'} : \Sigma^+ \to O$ computed by a DCA
  (Definition 4, Equation (3)).
* `Papers.arxiv_0708_0580.FSA.IsSymmetric`, `Papers.arxiv_0708_0580.DCA.IsSymmetric`:
  permutation invariance of outputs (Definition 6).
* `Papers.arxiv_0708_0580.FSA.IsAccessible`, `Papers.arxiv_0708_0580.FSA.IsDistinguishable`,
  `Papers.arxiv_0708_0580.FSA.Equiv`, `Papers.arxiv_0708_0580.FSA.IsMinimal`: accessibility,
  distinguishability, equivalence, and minimality (Definitions 8, 9, 11).
-/

public section

universe u v v' w

namespace Papers.arxiv_0708_0580

/-! ### Nonempty words ($\Sigma^+$) -/

/-- A nonempty string over an alphabet `α`, representing an element of $\Sigma^+$. -/
public abbrev NonemptyWord (α : Type u) : Type u :=
  { w : List α // w ≠ [] }

namespace NonemptyWord

variable {α : Type u}

/-- The length-one nonempty string consisting of a single symbol `a`. -/
def singleton (a : α) : NonemptyWord α :=
  ⟨[a], List.cons_ne_nil a []⟩

/-- Concatenation of two nonempty strings. -/
def append (u v : NonemptyWord α) : NonemptyWord α :=
  ⟨u.1 ++ v.1, List.append_ne_nil_of_left_ne_nil u.2 v.1⟩

/-- The underlying list of a singleton nonempty word is `[a]`. -/
@[simp]
theorem val_singleton (a : α) : (singleton a).1 = [a] :=
  (rfl)

/-- The underlying list of an appended nonempty word is `u.1 ++ v.1`. -/
@[simp]
theorem val_append (u v : NonemptyWord α) : (append u v).1 = u.1 ++ v.1 :=
  (rfl)

/-- Every nonempty string has positive length. -/
theorem length_pos (w : NonemptyWord α) : 0 < w.1.length :=
  List.length_pos_of_ne_nil w.2

end NonemptyWord

/-! ### Deterministic finite-state automata with output (Definitions 1 & 2) -/

/-- A deterministic finite-state automaton with output $(\Sigma, Q, q_0, \{f_\sigma\}, O, \beta)$
(Definition 1 of `arXiv:0708.0580`), represented directly by `TauCeti.DFAO`. Finiteness of
`α`, `Q`, and `O` is supplied via typeclass hypotheses where used. -/
public abbrev FSA (α : Type u) (Q : Type v) (O : Type w) : Type max u v w :=
  TauCeti.DFAO α Q O

namespace FSA

variable {α : Type u} {Q : Type v} {O : Type w}

/-- The single-symbol transition map $f_\sigma : Q \to Q$ of an FSA `A`. -/
def transition (A : FSA α Q O) (a : α) : Q → Q :=
  fun q ↦ A.step q a

/-- The word transition map $f_w : Q \to Q$ obtained by composing single-symbol transitions along
a string `w : List α`, satisfying $f_{uv}(q) = f_v(f_u(q))$. -/
def evalWord (A : FSA α Q O) (w : List α) : Q → Q :=
  fun q ↦ A.evalFrom q w

/-- Applying `transition` to a state `q` performs a single step of `A`. -/
theorem transition_apply (A : FSA α Q O) (a : α) (q : Q) :
    A.transition a q = A.step q a :=
  (rfl)

/-- Evaluating the empty string yields the identity map on states. -/
@[simp]
theorem evalWord_nil (A : FSA α Q O) : A.evalWord [] = id := by
  funext q
  exact A.evalFrom_nil q

/-- Evaluating a single-character string yields its transition function. -/
@[simp]
theorem evalWord_singleton (A : FSA α Q O) (a : α) : A.evalWord [a] = A.transition a := by
  funext q
  exact A.evalFrom_singleton q a

/-- Word evaluation composes in sequential order: $f_{uv} = f_v \circ f_u$. -/
theorem evalWord_append (A : FSA α Q O) (u v : List α) :
    A.evalWord (u ++ v) = A.evalWord v ∘ A.evalWord u := by
  funext q
  exact A.evalFrom_append q u v

/-- Evaluation on `w` starting at `q` equals `A.evalFrom q w`. -/
theorem evalWord_apply (A : FSA α Q O) (w : List α) (q : Q) :
    A.evalWord w q = A.evalFrom q w :=
  (rfl)

/-- The function $\nu_{\mathcal{A}} : \Sigma^+ \to O$ computed by an FSA `A` on nonempty strings
(Definition 2 of `arXiv:0708.0580`), defined by $\nu_{\mathcal{A}}(w) = \beta(f_w(q_0))$. -/
def computes (A : FSA α Q O) (w : NonemptyWord α) : O :=
  A.output (A.eval w.1)

/-- The computed output on `w` is `A.output (A.eval w.1)`. -/
theorem computes_eq (A : FSA α Q O) (w : NonemptyWord α) :
    A.computes w = A.output (A.eval w.1) :=
  (rfl)

/-- An FSA is *symmetric* if its output on nonempty strings is invariant under permutations of the
input (Definition 6 of `arXiv:0708.0580`). -/
def IsSymmetric (A : FSA α Q O) : Prop :=
  ∀ w w' : NonemptyWord α, w.1.Perm w'.1 → A.computes w = A.computes w'

/-- Characterization of FSA symmetry. -/
theorem isSymmetric_iff (A : FSA α Q O) :
    A.IsSymmetric ↔ ∀ w w' : NonemptyWord α, w.1.Perm w'.1 → A.computes w = A.computes w' :=
  Iff.rfl

/-- A state `q` of `A` is *accessible* if some string `w : List α` drives `A.start` to `q`
(Definition 8 of `arXiv:0708.0580`). -/
def IsAccessibleState (A : FSA α Q O) (q : Q) : Prop :=
  ∃ w : List α, A.eval w = q

/-- Characterization of state accessibility. -/
theorem isAccessibleState_iff (A : FSA α Q O) (q : Q) :
    A.IsAccessibleState q ↔ ∃ w : List α, A.eval w = q :=
  Iff.rfl

/-- The initial state `A.start` is always accessible. -/
theorem isAccessibleState_start (A : FSA α Q O) : A.IsAccessibleState A.start :=
  ⟨[], A.eval_nil⟩

/-- Taking one transition step from an accessible state produces an accessible state. -/
theorem isAccessibleState_step {A : FSA α Q O} {q : Q} (hq : A.IsAccessibleState q) (a : α) :
    A.IsAccessibleState (A.step q a) := by
  obtain ⟨w, hw⟩ := hq
  exact ⟨w ++ [a], by rw [A.eval_append_singleton, hw]⟩

/-- An FSA `A` is *accessible* if every state is accessible (Definition 8 of `arXiv:0708.0580`). -/
def IsAccessible (A : FSA α Q O) : Prop :=
  ∀ q : Q, A.IsAccessibleState q

/-- Characterization of FSA accessibility. -/
theorem isAccessible_iff (A : FSA α Q O) :
    A.IsAccessible ↔ ∀ q : Q, A.IsAccessibleState q :=
  Iff.rfl

/-- States `q` and `q'` of `A` are *distinguishable* if some string `w : List α` separates their
resulting outputs (Definition 9 of `arXiv:0708.0580`). -/
def AreDistinguishable (A : FSA α Q O) (q q' : Q) : Prop :=
  ∃ w : List α, A.output (A.evalFrom q w) ≠ A.output (A.evalFrom q' w)

/-- Characterization of pairwise state distinguishability. -/
theorem areDistinguishable_iff (A : FSA α Q O) (q q' : Q) :
    A.AreDistinguishable q q' ↔
      ∃ w : List α, A.output (A.evalFrom q w) ≠ A.output (A.evalFrom q' w) :=
  Iff.rfl

/-- An FSA `A` is *distinguishable* if every pair of distinct states is distinguishable
(Definition 9 of `arXiv:0708.0580`). -/
def IsDistinguishable (A : FSA α Q O) : Prop :=
  ∀ q q' : Q, q ≠ q' → A.AreDistinguishable q q'

/-- Characterization of FSA distinguishability. -/
theorem isDistinguishable_iff (A : FSA α Q O) :
    A.IsDistinguishable ↔ ∀ q q' : Q, q ≠ q' → A.AreDistinguishable q q' :=
  Iff.rfl

/-- Two FSAs over the same input and output alphabets are *equivalent* if they compute the same
function on nonempty strings (Definition 11 of `arXiv:0708.0580`). -/
def Equiv {Q' : Type v'} (A : FSA α Q O) (A' : FSA α Q' O) : Prop :=
  A.computes = A'.computes

/-- Characterization of FSA equivalence. -/
theorem equiv_iff {Q' : Type v'} (A : FSA α Q O) (A' : FSA α Q' O) :
    A.Equiv A' ↔ A.computes = A'.computes :=
  Iff.rfl

/-- FSA equivalence is reflexive. -/
theorem Equiv.refl (A : FSA α Q O) : A.Equiv A :=
  (rfl)

/-- FSA equivalence is symmetric. -/
theorem Equiv.symm {Q' : Type v'} {A : FSA α Q O} {A' : FSA α Q' O} (h : A.Equiv A') :
    A'.Equiv A :=
  Eq.symm h

/-- FSA equivalence is transitive. -/
theorem Equiv.trans {Q₁ : Type v'} {Q₂ : Type*} {A : FSA α Q O} {A₁ : FSA α Q₁ O}
    {A₂ : FSA α Q₂ O} (h₁ : A.Equiv A₁) (h₂ : A₁.Equiv A₂) : A.Equiv A₂ :=
  Eq.trans h₁ h₂

/-- An FSA `A` is *minimal* if its state space is finite and every equivalent finite-state FSA has
at least as many states (Definition 11 of `arXiv:0708.0580`). -/
def IsMinimal (A : FSA α Q O) : Prop :=
  Finite Q ∧ ∀ (Q' : Type v) [Finite Q'] (A' : FSA α Q' O), A.Equiv A' → Nat.card Q ≤ Nat.card Q'

/-- Characterization of FSA minimality. -/
theorem isMinimal_iff (A : FSA α Q O) :
    A.IsMinimal ↔
      Finite Q ∧
        ∀ (Q' : Type v) [Finite Q'] (A' : FSA α Q' O), A.Equiv A' → Nat.card Q ≤ Nat.card Q' :=
  Iff.rfl

end FSA

/-! ### Divide-and-conquer automata (Definitions 3 & 4) -/

/-- The underlying tuple $(\Sigma, Q, \alpha, c, O, \beta)$ of a divide-and-conquer automaton
before imposing output well-definedness (Definition 3 of `arXiv:0708.0580`). -/
@[ext]
structure PreDCA (α : Type u) (Q : Type v) (O : Type w) where
  /-- The input map $\alpha : \Sigma \to Q$. -/
  input : α → Q
  /-- The combining operation $c : Q \times Q \to Q$. -/
  combine : Q → Q → Q
  /-- The output map $\beta : Q \to O$. -/
  output : Q → O

namespace PreDCA

variable {α : Type u} {Q : Type v} {O : Type w}

/-- `A.Reachable w q` holds when `q` can be produced from the string `w` by applying `A.input` to
each symbol and combining states along some binary parenthesization of `w`. -/
inductive Reachable (A : PreDCA α Q O) : List α → Q → Prop
  | single (a : α) : Reachable A [a] (A.input a)
  | split {u v : List α} {q₁ q₂ : Q} (hu : u ≠ []) (hv : v ≠ [])
      (h₁ : Reachable A u q₁) (h₂ : Reachable A v q₂) :
      Reachable A (u ++ v) (A.combine q₁ q₂)

/-- The set $\chi_{\mathcal{A}'}(w) \subseteq Q$ of states producible by `A` on input `w` under
all divide-and-conquer partitions (Definition 3, Equation (1) of `arXiv:0708.0580`). -/
def chi (A : PreDCA α Q O) (w : List α) : Set Q :=
  { q | A.Reachable w q }

/-- Membership in `A.chi w` is equivalent to `A.Reachable w q`. -/
theorem mem_chi_iff (A : PreDCA α Q O) {w : List α} {q : Q} :
    q ∈ A.chi w ↔ A.Reachable w q :=
  Iff.rfl

/-- Any string producing a state under `A.chi` is nonempty. -/
theorem ne_nil_of_mem_chi {A : PreDCA α Q O} {w : List α} {q : Q} (hq : q ∈ A.chi w) :
    w ≠ [] := by
  cases hq with
  | single a => exact List.cons_ne_nil a []
  | split hu _ _ _ => exact List.append_ne_nil_of_left_ne_nil hu _

/-- No state is producible on the empty string. -/
@[simp]
theorem chi_nil (A : PreDCA α Q O) : A.chi [] = ∅ := by
  ext q
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  exact ne_nil_of_mem_chi h rfl

/-- On a length-one string `[a]`, $\chi_{\mathcal{A}'}([a]) = \{\alpha(a)\}$
(Definition 3 of `arXiv:0708.0580`). -/
@[simp]
theorem chi_singleton (A : PreDCA α Q O) (a : α) : A.chi [a] = {A.input a} := by
  ext q
  constructor
  · intro h
    change A.Reachable [a] q at h
    generalize hw : [a] = w at h
    cases h with
    | single b =>
      have hab : a = b := List.cons.inj hw |>.1
      rw [hab]
      exact Set.mem_singleton _
    | split hu hv _ _ =>
      have hlen := congrArg List.length hw
      rw [List.length_append] at hlen
      have hlu : 0 < List.length _ := List.length_pos_of_ne_nil hu
      have hlv : 0 < List.length _ := List.length_pos_of_ne_nil hv
      simp only [List.length_cons, List.length_nil] at hlen
      omega
  · intro h
    rw [Set.mem_singleton_iff] at h
    rw [h]
    exact Reachable.single a

/-- Combining states from nonempty parts `u` and `v` yields a state in `A.chi (u ++ v)`. -/
theorem combine_mem_chi_append {A : PreDCA α Q O} {u v : List α} {q₁ q₂ : Q}
    (hu : u ≠ []) (hv : v ≠ []) (h₁ : q₁ ∈ A.chi u) (h₂ : q₂ ∈ A.chi v) :
    A.combine q₁ q₂ ∈ A.chi (u ++ v) :=
  Reachable.split hu hv h₁ h₂

/-- Recursive characterization of $\chi_{\mathcal{A}'}(w)$ for $|w| \ge 2$
(Equation (1) of `arXiv:0708.0580`). -/
theorem chi_of_two_le_length (A : PreDCA α Q O) {w : List α} (hw : 2 ≤ w.length) :
    A.chi w =
      ⋃ (u : List α) (v : List α) (_ : u ≠ []) (_ : v ≠ []) (_ : u ++ v = w),
        { q | ∃ q₁ ∈ A.chi u, ∃ q₂ ∈ A.chi v, q = A.combine q₁ q₂ } := by
  ext q
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · intro h
    cases h with
    | single a =>
      simp only [List.length_cons, List.length_nil] at hw
      omega
    | @split u v q₁ q₂ hu hv h₁ h₂ =>
      exact ⟨u, v, hu, hv, rfl, q₁, h₁, q₂, h₂, rfl⟩
  · rintro ⟨u, v, hu, hv, rfl, q₁, h₁, q₂, h₂, rfl⟩
    exact Reachable.split hu hv h₁ h₂

/-- For every nonempty string `w`, $\chi_{\mathcal{A}'}(w)$ is nonempty. -/
theorem chi_nonempty (A : PreDCA α Q O) (w : NonemptyWord α) : (A.chi w.1).Nonempty := by
  rcases w with ⟨w, hw⟩
  induction w with
  | nil => exact False.elim (hw rfl)
  | cons a rest ih =>
    cases rest with
    | nil =>
      exact ⟨A.input a, Reachable.single a⟩
    | cons b tail =>
      obtain ⟨q₂, hq₂⟩ := ih (List.cons_ne_nil b tail)
      exact ⟨A.combine (A.input a) q₂,
        Reachable.split (List.cons_ne_nil a []) (List.cons_ne_nil b tail)
          (Reachable.single a) hq₂⟩

/-- The well-definedness condition (Equation (2) of `arXiv:0708.0580`): for every nonempty string
`w`, the set $\{\beta(q^*) \mid q^* \in \chi_{\mathcal{A}'}(w)\}$ is a singleton. -/
def IsDCA (A : PreDCA α Q O) : Prop :=
  ∀ w : NonemptyWord α, ∃ o : O, A.output '' A.chi w.1 = {o}

/-- `A.IsDCA` holds if and only if $\{\beta(q^*) \mid q^* \in \chi_{\mathcal{A}'}(w)\}$ has
extended cardinality `1` for every nonempty string `w` (Equation (2) of `arXiv:0708.0580`). -/
theorem isDCA_iff_encard_eq_one (A : PreDCA α Q O) :
    A.IsDCA ↔ ∀ w : NonemptyWord α, (A.output '' A.chi w.1).encard = 1 := by
  simp only [IsDCA, Set.encard_eq_one]

end PreDCA

/-- A divide-and-conquer automaton (DCA) $(\Sigma, Q, \alpha, c, O, \beta)$ satisfying output
well-definedness on all nonempty strings (Definition 3 of `arXiv:0708.0580`). -/
@[ext]
structure DCA (α : Type u) (Q : Type v) (O : Type w) extends PreDCA α Q O where
  /-- Every nonempty string induces a unique output regardless of how it is partitioned. -/
  output_singleton : ∀ w : NonemptyWord α, ∃ o : O, output '' toPreDCA.chi w.1 = {o}

/-- Unwrap a singleton set `S` to obtain its unique element ($\mathtt{the.member}(S)$ in
Definition 4 of `arXiv:0708.0580`). -/
noncomputable def theMember {β : Type u} (S : Set β) (hS : ∃ x, S = {x}) : β :=
  Classical.choose hS

/-- The unwrapped element of a singleton set is the set's sole member. -/
theorem eq_singleton_theMember {β : Type u} {S : Set β} (hS : ∃ x, S = {x}) :
    S = {theMember S hS} :=
  Classical.choose_spec hS

/-- The unwrapped element belongs to the singleton set. -/
theorem theMember_mem {β : Type u} {S : Set β} (hS : ∃ x, S = {x}) :
    theMember S hS ∈ S :=
  (congrArg (theMember S hS ∈ ·) (eq_singleton_theMember hS)).mpr (Set.mem_singleton _)

/-- Any element of a singleton set equals `theMember` of that set. -/
theorem eq_theMember_of_mem {β : Type u} {S : Set β} (hS : ∃ x, S = {x})
    {x : β} (hx : x ∈ S) : x = theMember S hS := by
  have h := eq_singleton_theMember hS
  exact Set.mem_singleton_iff.mp (h ▸ hx)

/-- Unwrapping `{x}` returns `x`. -/
@[simp]
theorem theMember_singleton {β : Type u} (x : β) (h : ∃ y, ({x} : Set β) = {y}) :
    theMember {x} h = x :=
  (eq_theMember_of_mem h (Set.mem_singleton x)).symm

namespace DCA

variable {α : Type u} {Q : Type v} {O : Type w}

/-- The underlying `PreDCA` of a `DCA` satisfies `PreDCA.IsDCA`. -/
theorem isDCA (A : DCA α Q O) : A.toPreDCA.IsDCA :=
  A.output_singleton

/-- The function $\nu_{\mathcal{A}'} : \Sigma^+ \to O$ computed by a DCA `A`
(Definition 4, Equation (3) of `arXiv:0708.0580`). -/
noncomputable def computes (A : DCA α Q O) (w : NonemptyWord α) : O :=
  theMember (A.output '' A.toPreDCA.chi w.1) (A.output_singleton w)

/-- The image of `A.toPreDCA.chi w.1` under `A.output` is the singleton `{A.computes w}`. -/
theorem output_image_chi_eq_singleton (A : DCA α Q O) (w : NonemptyWord α) :
    A.output '' A.toPreDCA.chi w.1 = {A.computes w} :=
  eq_singleton_theMember (A.output_singleton w)

/-- Any state producible by `A` on `w` maps via `A.output` to `A.computes w`. -/
theorem computes_eq_output_of_mem_chi (A : DCA α Q O) (w : NonemptyWord α)
    {q : Q} (hq : q ∈ A.toPreDCA.chi w.1) : A.computes w = A.output q :=
  (eq_theMember_of_mem (A.output_singleton w) ⟨q, hq, rfl⟩).symm

/-- A DCA is *symmetric* if its output on nonempty strings is invariant under permutations of the
input (Definition 6 of `arXiv:0708.0580`). -/
def IsSymmetric (A : DCA α Q O) : Prop :=
  ∀ w w' : NonemptyWord α, w.1.Perm w'.1 → A.computes w = A.computes w'

/-- Characterization of DCA symmetry. -/
theorem isSymmetric_iff (A : DCA α Q O) :
    A.IsSymmetric ↔ ∀ w w' : NonemptyWord α, w.1.Perm w'.1 → A.computes w = A.computes w' :=
  Iff.rfl

/-- Two DCAs over the same input and output alphabets are *equivalent* if they compute the same
function on nonempty strings (Definition 11 of `arXiv:0708.0580`). -/
def Equiv {Q' : Type v'} (A : DCA α Q O) (A' : DCA α Q' O) : Prop :=
  A.computes = A'.computes

/-- Characterization of DCA equivalence. -/
theorem equiv_iff {Q' : Type v'} (A : DCA α Q O) (A' : DCA α Q' O) :
    A.Equiv A' ↔ A.computes = A'.computes :=
  Iff.rfl

end DCA

/-- An FSA and a DCA over the same input and output alphabets are *equivalent* if they compute
the same function on nonempty strings (Definition 11 of `arXiv:0708.0580`). -/
def FSA.EquivDCA {α : Type u} {Q : Type v} {Q' : Type v'} {O : Type w}
    (A : FSA α Q O) (A' : DCA α Q' O) : Prop :=
  A.computes = A'.computes

/-- Characterization of FSA–DCA equivalence. -/
theorem FSA.equivDCA_iff {α : Type u} {Q : Type v} {Q' : Type v'} {O : Type w}
    (A : FSA α Q O) (A' : DCA α Q' O) :
    A.EquivDCA A' ↔ A.computes = A'.computes :=
  Iff.rfl

/-- Composing FSA equivalence with FSA–DCA equivalence yields FSA–DCA equivalence. -/
theorem FSA.Equiv.trans_dca {α : Type u} {Q : Type v} {Q₁ : Type v'} {Q₂ : Type*} {O : Type w}
    {A : FSA α Q O} {A₁ : FSA α Q₁ O} {A₂ : DCA α Q₂ O}
    (h₁ : A.Equiv A₁) (h₂ : A₁.EquivDCA A₂) : A.EquivDCA A₂ :=
  Eq.trans h₁ h₂

end Papers.arxiv_0708_0580
