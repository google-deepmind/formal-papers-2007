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

public import PaperLib.Computability.CommunicationComplexity.Distributional

/-!
# Communication Complexity Models and Set Disjointness for `DISJ^n_k`

Defines the $k$-subset set disjointness predicate `disjK n k`, public-coin (common randomness)
protocols `PublicCoinProtocol`, simultaneous public-coin protocols `SimultaneousProtocol`,
private-coin protocols `PrivateCoinProtocol`, and Las Vegas (zero-error) protocols
`LasVegasProtocol`, reusing `CommunicationComplexity.CommTree` from `PaperLib`.
-/

public section

namespace Papers.toc_v003a011

open CommunicationComplexity

/-! ### $k$-Subset Set Disjointness -/

/-- The $k$-subset domain: subsets of `Fin n` of cardinality `k`. -/
abbrev KSubset (n k : ℕ) : Type := { S : Finset (Fin n) // S.card = k }

/-- The $k$-subset disjointness function $\mathrm{DISJ}^n_k(S, T)$: returns `true` iff
$S \cap T = \emptyset$. -/
@[expose] def disjK (n k : ℕ) (p : KSubset n k × KSubset n k) : Bool :=
  decide (Disjoint p.1.1 p.2.1)

/-- `disjK n k (S, T) = true` iff `Disjoint S.1 T.1`. -/
@[simp] lemma disjK_eq_true_iff (n k : ℕ) (S T : KSubset n k) :
    disjK n k (S, T) = true ↔ Disjoint S.1 T.1 := by
  simp [disjK]

/-! ### Public-Coin, Simultaneous, Private-Coin, and Las Vegas Protocols -/

/-- A public-coin (common randomness) communication protocol for `X × Y → Z` over a finite
nonempty shared random space `R`. For each random string `r : R`, `tree r` is a deterministic
`CommTree X Y Z`. -/
structure PublicCoinProtocol (X Y Z : Type*) where
  /-- Sample space of shared random strings. -/
  R : Type
  [fintypeR : Fintype R]
  [nonemptyR : Nonempty R]
  /-- Deterministic communication tree executed on shared random string `r`. -/
  tree : R → CommTree X Y Z

attribute [instance] PublicCoinProtocol.fintypeR PublicCoinProtocol.nonemptyR

namespace PublicCoinProtocol

variable {X Y Z : Type*}

/-- Worst-case number of bits exchanged on `(x, y)` across all shared random strings `r`. -/
@[expose] noncomputable def worstCost (P : PublicCoinProtocol X Y Z) : ℕ :=
  Finset.univ.sup fun r : P.R ↦ (P.tree r).depth

/-- Error count (number of shared random strings `r` where output differs from `f (x, y)`). -/
@[expose] def errorCount (P : PublicCoinProtocol X Y Z) (f : X × Y → Z) [DecidableEq Z]
    (x : X) (y : Y) : ℕ :=
  (Finset.univ.filter fun r : P.R ↦ (P.tree r).reachLabel x y ≠ f (x, y)).card

/-- Error probability on input `(x, y)` under the uniform distribution on `P.R`. -/
@[expose] noncomputable def errorProb (P : PublicCoinProtocol X Y Z) (f : X × Y → Z) [DecidableEq Z]
    (x : X) (y : Y) : ℝ :=
  (P.errorCount f x y : ℝ) / (Fintype.card P.R : ℝ)

/-- `P` computes `f` with error at most `ε` on every input `(x, y)`. -/
@[expose] def ComputesWithError (P : PublicCoinProtocol X Y Z) (f : X × Y → Z) [DecidableEq Z]
    (ε : ℝ) : Prop :=
  ∀ x y, P.errorProb f x y ≤ ε

end PublicCoinProtocol

/-- A simultaneous public-coin protocol where Alice sends a message in `Fin (2 ^ cA)` and Bob
sends a message in `Fin (2 ^ cB)` to a referee who does not see the shared randomness `R`. -/
structure SimultaneousProtocol (X Y Z : Type*) where
  /-- Sample space of shared random strings. -/
  R : Type
  [fintypeR : Fintype R]
  [nonemptyR : Nonempty R]
  /-- Alice's message bit-length. -/
  cA : ℕ
  /-- Bob's message bit-length. -/
  cB : ℕ
  /-- Alice's message function. -/
  aliceMsg : X → R → (Fin cA → Bool)
  /-- Bob's message function. -/
  bobMsg : Y → R → (Fin cB → Bool)
  /-- Referee's output function (independent of `R`, `X`, `Y`). -/
  referee : (Fin cA → Bool) → (Fin cB → Bool) → Z

attribute [instance] SimultaneousProtocol.fintypeR SimultaneousProtocol.nonemptyR

namespace SimultaneousProtocol

variable {X Y Z : Type*}

/-- Output of a simultaneous protocol on `(x, y)` and shared randomness `r`. -/
@[expose] def run (P : SimultaneousProtocol X Y Z) (x : X) (y : Y) (r : P.R) : Z :=
  P.referee (P.aliceMsg x r) (P.bobMsg y r)

/-- Convert a simultaneous protocol into a `PublicCoinProtocol` of depth `P.cA + P.cB`
preserving `reachLabel`. -/
@[expose] noncomputable def toPublicCoin (P : SimultaneousProtocol X Y Z) :
    PublicCoinProtocol X Y Z where
  R := P.R
  tree r :=
    CommTree.ofAliceBits P.cA (fun x ↦ P.aliceMsg x r) fun a ↦
      CommTree.ofBobBits P.cB (fun y ↦ P.bobMsg y r) fun b ↦
        CommTree.leaf (P.referee a b)

end SimultaneousProtocol

/-- A private-coin randomized protocol: Alice has private randomness `RA`, Bob has private
randomness `RB`, and for each `(ra, rb)` they run a deterministic `CommTree (X × RA) (Y × RB) Z`
so Alice's bits depend only on `(x, ra)` and Bob's bits depend only on `(y, rb)`. -/
structure PrivateCoinProtocol (X Y Z : Type*) where
  /-- Alice's private random space. -/
  RA : Type
  /-- Bob's private random space. -/
  RB : Type
  [fintypeRA : Fintype RA]
  [fintypeRB : Fintype RB]
  [nonemptyRA : Nonempty RA]
  [nonemptyRB : Nonempty RB]
  /-- Underlying communication tree over `(X × RA) × (Y × RB)`. -/
  tree : CommTree (X × RA) (Y × RB) Z

attribute [instance] PrivateCoinProtocol.fintypeRA PrivateCoinProtocol.fintypeRB
  PrivateCoinProtocol.nonemptyRA PrivateCoinProtocol.nonemptyRB

namespace PrivateCoinProtocol

variable {X Y Z : Type*}

/-- Worst-case communication cost of a private-coin protocol. -/
@[expose] def worstCost (P : PrivateCoinProtocol X Y Z) : ℕ := P.tree.depth

/-- Error probability on `(x, y)` under the uniform product distribution on `RA × RB`. -/
@[expose] noncomputable def errorProb (P : PrivateCoinProtocol X Y Z) (f : X × Y → Z)
    [DecidableEq Z] (x : X) (y : Y) : ℝ :=
  ((Finset.univ.filter fun p : P.RA × P.RB ↦
    P.tree.reachLabel (x, p.1) (y, p.2) ≠ f (x, y)).card : ℝ) /
    ((Fintype.card P.RA * Fintype.card P.RB : ℕ) : ℝ)

/-- `P` computes `f` in the private-coin model with error at most `ε` on every input. -/
@[expose] def ComputesWithError (P : PrivateCoinProtocol X Y Z) (f : X × Y → Z) [DecidableEq Z]
    (ε : ℝ) : Prop :=
  ∀ x y, P.errorProb f x y ≤ ε

end PrivateCoinProtocol

/-- A Las Vegas (zero-error) public-coin protocol for `f`: always outputs `f (x, y)` on every
shared random string `r`, with expected communication cost on `(x, y)`. -/
structure LasVegasProtocol (X Y Z : Type*) (f : X × Y → Z) extends
    PublicCoinProtocol X Y Z where
  /-- Zero-error correctness on every input and random string. -/
  always_correct : ∀ x y r, (tree r).reachLabel x y = f (x, y)

namespace LasVegasProtocol

variable {X Y Z : Type*} {f : X × Y → Z}

/-- Expected number of bits exchanged by a Las Vegas protocol on input `(x, y)`. -/
@[expose] noncomputable def expectedCost (P : LasVegasProtocol X Y Z f) (x : X) (y : Y) : ℝ :=
  (∑ r : P.R, ((P.tree r).cost x y : ℝ)) / (Fintype.card P.R : ℝ)

end LasVegasProtocol

end Papers.toc_v003a011
