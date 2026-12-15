import LeanCondensedMatter.Math.Combinatorics.Cumulant.Moment
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

set_option linter.style.header false

/-!
# Connected decompositions and multiplicative weights

A combinatorial object family may decompose uniquely into a partition of its vertex set and one
connected object on every block. Weight data are layered separately, so the same decomposition can
be reused with different coefficient rings and physical amplitudes. Only the connected-object family
requires a finite enumeration; finiteness of all objects follows from the decomposition equivalence.
Connected objects have nonempty support, as in the labelled SET construction of Flajolet and
Sedgewick, *Analytic Combinatorics*, Chapter II (https://ac.cs.princeton.edu/home/).
This is a fixed-label decomposition, not a full combinatorial species: no relabeling naturality
is assumed. A cardinality-indexed exponential generating function requires additional hypotheses.

The finite-sum factorization retains an arbitrary partition-dependent coefficient. Multiplicative
weights specialize that coefficient to one, giving the ordinary moment identity. Compare the
ordered-to-unordered step in Scott and Sokal, https://people.maths.ox.ac.uk/~scott/Papers/expid.pdf,
Eqs. (3.19)–(3.20): summing over partitions introduces no ordering factorial.

This module stops at the moment transform and therefore only requires a commutative semiring.
Möbius-inversion consequences live in `Inversion.lean`.
-/

namespace Combinatorics

universe u v

/-- A family of finite objects with a unique connected-component decomposition. -/
structure ConnectedDecomposition (α : Type u) [DecidableEq α] where
  /-- Objects supported on a finite vertex set. -/
  Object : Finset α → Type v
  /-- Connected objects supported on a finite vertex set. -/
  ConnectedObject : Finset α → Type v
  /-- Finiteness of the connected-object family on each finite vertex set. -/
  fintypeConnectedObject : ∀ S, Fintype (ConnectedObject S)
  /-- The empty support admits no connected object. -/
  connectedObject_empty : IsEmpty (ConnectedObject ∅)
  /-- Equivalence between an object and its partition-indexed connected components. -/
  decompose : ∀ S : Finset α,
    Object S ≃ Σ π : Finpartition S, ∀ B : π.parts, ConnectedObject (B : Finset α)

/-- A multiplicative weight on a connected decomposition. -/
structure MultiplicativeWeight {α : Type*} [DecidableEq α]
    (D : ConnectedDecomposition α) (R : Type*) [CommSemiring R] where
  /-- Weight assigned to a full object. -/
  objectWeight : ∀ {S : Finset α}, D.Object S → R
  /-- Weight assigned to a connected object. -/
  connectedWeight : ∀ {S : Finset α}, D.ConnectedObject S → R
  weight_decompose : ∀ {S : Finset α} (d : D.Object S),
    objectWeight d =
      ∏ B : (D.decompose S d).1.parts, connectedWeight ((D.decompose S d).2 B)

namespace ConnectedDecomposition

attribute [local instance] ConnectedDecomposition.fintypeConnectedObject

variable {α : Type*} [DecidableEq α]

/-- The finite object family is enumerated by its partition-indexed connected components. -/
@[instance_reducible]
noncomputable def fintypeObject (D : ConnectedDecomposition α) (S : Finset α) :
    Fintype (D.Object S) := by
  classical
  exact Fintype.ofEquiv _ (D.decompose S).symm

variable {R : Type*} [CommSemiring R]

/-- A connected decomposition transports object weights on a fixed support to a weighted
partition sum. The partition coefficient is arbitrary; no normalization or Möbius inversion is assumed.
Any enumeration of the objects on this support suffices; weight factorization is local to it. -/
theorem sum_objectWeight_eq_weightedPartitionSum
    (D : ConnectedDecomposition α) (S : Finset α) [Fintype (D.Object S)]
    (partitionWeight : ∀ T : Finset α, Finpartition T → R)
    (objectWeight : D.Object S → R)
    (connectedWeight : ∀ {T : Finset α}, D.ConnectedObject T → R)
    (hweight : ∀ d : D.Object S,
      objectWeight d =
        partitionWeight S (D.decompose S d).1 *
          ∏ B : (D.decompose S d).1.parts, connectedWeight ((D.decompose S d).2 B)) :
    (∑ d : D.Object S, objectWeight d) =
      Finpartition.weightedPartitionSum partitionWeight
        (fun T => ∑ d : D.ConnectedObject T, connectedWeight d) S := by
  classical
  calc
    _ = ∑ x : Σ π : Finpartition S, ∀ B : π.parts, D.ConnectedObject (B : Finset α),
        partitionWeight S x.1 * ∏ B : x.1.parts, connectedWeight (x.2 B) :=
      Fintype.sum_equiv (D.decompose S) _ _ hweight
    _ = _ := by
      rw [Fintype.sum_sigma, Finpartition.weightedPartitionSum]
      refine Finset.sum_congr rfl fun π _ => ?_
      dsimp only
      rw [← Finset.mul_sum, Finpartition.partitionProduct,
        ← Finset.prod_coe_sort π.parts
          (fun T => ∑ d : D.ConnectedObject T, connectedWeight d),
        Fintype.prod_sum]

end ConnectedDecomposition

namespace MultiplicativeWeight

attribute [local instance] ConnectedDecomposition.fintypeObject
  ConnectedDecomposition.fintypeConnectedObject

variable {α R : Type*} [DecidableEq α] [CommSemiring R]
variable {D : ConnectedDecomposition α} (W : MultiplicativeWeight D R)

/-- Total weight of all objects on a finite vertex set. -/
noncomputable def objectMoment (S : Finset α) : R :=
  ∑ d : D.Object S, W.objectWeight d

/-- Total weight of all connected objects on a finite vertex set. -/
noncomputable def connectedContribution (S : Finset α) : R :=
  ∑ d : D.ConnectedObject S, W.connectedWeight d

/-- The connected contribution has zero constant term, as required by the SET construction. -/
@[simp]
theorem connectedContribution_empty : W.connectedContribution ∅ = 0 := by
  letI := D.connectedObject_empty
  simp [connectedContribution]

/-- Object weights form the moment transform of connected-object weights. -/
theorem objectMoment_eq_momentFromCumulant (S : Finset α) :
    W.objectMoment S = Finpartition.momentFromCumulant W.connectedContribution S := by
  exact D.sum_objectWeight_eq_weightedPartitionSum S (fun _ _ => (1 : R))
    W.objectWeight W.connectedWeight
    (fun d => by simpa only [one_mul] using W.weight_decompose d)

end MultiplicativeWeight
end Combinatorics
