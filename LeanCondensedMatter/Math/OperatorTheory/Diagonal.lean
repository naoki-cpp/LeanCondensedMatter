import LeanCondensedMatter.Math.FunctionalAnalysis.InnerProductSpace.HilbertBasis
import LeanCondensedMatter.Math.OperatorAlgebra.Ideals.Compact
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Hilbert-basis diagonal operators

This module constructs the bounded operator

`∑' i, a i • |b i⟩⟨b i|`

from a Hilbert basis `b` and an operator-norm convergent series. Absolute summability of
the scalar family `a` suffices. This neutral operator layer
is reused by Fredholm, density-state, and Gibbs constructions. It also records positivity for
summable nonnegative real coefficients, while trace-class and spectral consequences remain downstream.
-/

noncomputable section

open Filter Topology
open scoped ComplexOrder

namespace HilbertBasis

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The `i`th rank-one term of a diagonal operator in the Hilbert basis `b`. -/
def diagonalTerm (b : HilbertBasis ι ℂ H) (a : ι → ℂ) (i : ι) : H →L[ℂ] H :=
  a i • InnerProductSpace.rankOne ℂ (b i) (b i)

/-- Absolute summability of the coefficients implies summability of the diagonal rank-one
operator series in operator norm. -/
theorem summable_diagonalTerm (b : HilbertBasis ι ℂ H) (a : ι → ℂ)
    (ha : Summable fun i => ‖a i‖) : Summable (diagonalTerm b a) := by
  refine Summable.of_norm_bounded ha fun i => ?_
  simp [diagonalTerm, norm_smul, b.orthonormal.1 i]

open scoped Classical in
/-- If a bounded operator retains exactly the basis vectors selected by `P` and kills the
rest, the selected terms of a norm-convergent diagonal series sum to its compression.
No absolute summability of the coefficients is required. -/
theorem hasSum_diagonalTerm_compression (b : HilbertBasis ι ℂ H)
    {a : ι → ℂ} {A : H →L[ℂ] H} (hA : HasSum (b.diagonalTerm a) A)
    (P : ι → Prop) (Q : H →L[ℂ] H) (hQ : ∀ i, Q (b i) = if P i then b i else 0) :
    HasSum (fun i : {i // P i} => b.diagonalTerm a i.val) (Q * (A * Q)) := by
  classical
  let L := ContinuousLinearMap.mulLeftRight ℂ (H →L[ℂ] H) Q Q
  apply (hasSum_subtype_iff_indicator (s := {i | P i}) (f := b.diagonalTerm a)).2
  apply (hA.mapL L).congr_fun
  intro i
  refine b.ext_continuousLinearMap fun j => ?_
  change (if P i then b.diagonalTerm a i else 0) (b j) =
    Q (b.diagonalTerm a i (Q (b j)))
  by_cases hij : i = j
  · subst j
    by_cases hi : P i <;> simp [diagonalTerm, InnerProductSpace.rankOne_apply, hQ, hi]
  · by_cases hi : P i <;> by_cases hj : P j <;>
      simp [diagonalTerm, InnerProductSpace.rankOne_apply, hQ, hi, hj, b.orthonormal.2 hij]

/-- The operator-norm sum of a convergent diagonal series. -/
def diagonalOp (b : HilbertBasis ι ℂ H) (a : ι → ℂ)
    (_ha : Summable (b.diagonalTerm a)) : H →L[ℂ] H :=
  ∑' i, diagonalTerm b a i

/-- The diagonal series converges in operator norm inside the closed submodule of compact
operators. No trace-class factorization is needed. -/
theorem isCompactOperator_diagonalOp (b : HilbertBasis ι ℂ H) (a : ι → ℂ)
    (ha : Summable (b.diagonalTerm a)) : IsCompactOperator (b.diagonalOp a ha) := by
  change b.diagonalOp a ha ∈ compactOperator (RingHom.id ℂ) H H
  refine ha.hasSum.mem
    (s := compactOperator (RingHom.id ℂ) H H) isClosed_setOfPred_isCompactOperator ?_
  exact fun i => (InnerProductSpace.isCompactOperator_rankOne (𝕜 := ℂ) (b i) (b i)).smul (a i)

omit [CompleteSpace H] in
/-- The diagonal operator acts on each basis vector by its corresponding coefficient. -/
theorem diagonalOp_apply_basis (b : HilbertBasis ι ℂ H) (a : ι → ℂ)
    (ha : Summable (b.diagonalTerm a)) (j : ι) :
    diagonalOp b a ha (b j) = a j • b j := by
  have h := ha.hasSum.mapL (ContinuousLinearMap.apply ℂ H (b j))
  refine h.unique ?_
  have hs := hasSum_single j (f := fun i => b.diagonalTerm a i (b j)) fun i hi => by
    simp [diagonalTerm, InnerProductSpace.rankOne_apply, b.orthonormal.2 hi]
  simpa [diagonalTerm, InnerProductSpace.rankOne_apply, b.orthonormal.1 j] using hs

/-- A diagonal operator with summable real nonnegative coefficients is positive. -/
theorem diagonalOp_isPositive (b : HilbertBasis ι ℂ H) (a : ι → ℝ)
    (ha : Summable fun i => ‖a i‖) (ha_nonneg : ∀ i, 0 ≤ a i) :
    (diagonalOp b (fun i => (a i : ℂ))
      (b.summable_diagonalTerm _ (by simpa using ha))).IsPositive := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mp
  refine (summable_diagonalTerm b _ (by simpa using ha)).hasSum.nonneg fun i => ?_
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((InnerProductSpace.isPositive_rankOne_self (𝕜 := ℂ) (b i)).smul_of_nonneg
      ((RCLike.ofReal_nonneg (K := ℂ)).mpr (ha_nonneg i)))

end HilbertBasis
