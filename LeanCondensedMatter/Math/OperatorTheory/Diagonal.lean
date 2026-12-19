import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Hilbert-basis diagonal operators

This module constructs the bounded operator

`∑' i, a i • |b i⟩⟨b i|`

from a Hilbert basis `b` and an absolutely summable scalar family `a`. This neutral operator layer
is reused by Fredholm, density-state, and Gibbs constructions. It also records positivity for
summable nonnegative real coefficients, while trace-class and spectral consequences remain downstream.
-/

noncomputable section

open Filter Topology
open scoped ComplexOrder

namespace HilbertBasis

/-- Bounded linear maps are determined by their values on a Hilbert basis.
The span need only be dense; no finite basis or completeness of the target is required.
Cf. [Teschl, Problem 1.2](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=55). -/
theorem ext_continuousLinearMap {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (b : HilbertBasis ι 𝕜 E) {S T : E →L[𝕜] F} (h : ∀ i, S (b i) = T (b i)) : S = T :=
  ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
    (fun _ ⟨i, hi⟩ => hi ▸ h i)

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

/-- The totalized diagonal operator series with coefficients `a` in the Hilbert basis `b`.
Analytic results about its action and compactness state absolute summability explicitly. -/
def diagonalOp (b : HilbertBasis ι ℂ H) (a : ι → ℂ) : H →L[ℂ] H :=
  ∑' i, diagonalTerm b a i

/-- The diagonal operator acts on each basis vector by its corresponding coefficient. -/
theorem diagonalOp_apply_basis (b : HilbertBasis ι ℂ H) (a : ι → ℂ)
    (ha : Summable fun i => ‖a i‖) (j : ι) :
    diagonalOp b a (b j) = a j • b j := by
  classical
  have hmap := (summable_diagonalTerm b a ha).hasSum.mapL
    (ContinuousLinearMap.apply ℂ H (b j))
  have htsum : (∑' i, diagonalTerm b a i (b j)) = a j • b j := by
    rw [tsum_eq_single j]
    · simp [diagonalTerm, InnerProductSpace.rankOne_apply,
        inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]
    · intro i hij
      simp [diagonalTerm, InnerProductSpace.rankOne_apply, b.orthonormal.2 hij]
  calc
    diagonalOp b a (b j) = ∑' i, diagonalTerm b a i (b j) := hmap.tsum_eq.symm
    _ = a j • b j := htsum

/-- A diagonal operator with summable real nonnegative coefficients is positive. -/
theorem diagonalOp_isPositive (b : HilbertBasis ι ℂ H) (a : ι → ℝ)
    (ha : Summable fun i => ‖a i‖) (ha_nonneg : ∀ i, 0 ≤ a i) :
    (diagonalOp b (fun i => (a i : ℂ))).IsPositive := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mp
  have hac : Summable fun i => ‖(a i : ℂ)‖ := by simpa using ha
  refine hasSum_le (fun i => ?_)
    (hasSum_zero : HasSum (fun _ : ι => (0 : H →L[ℂ] H)) 0)
    (summable_diagonalTerm b (fun i => (a i : ℂ)) hac).hasSum
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  have hcoeff : 0 ≤ (a i : ℂ) :=
    (RCLike.ofReal_nonneg (K := ℂ)).mpr (ha_nonneg i)
  simpa [diagonalTerm] using
    (InnerProductSpace.isPositive_rankOne_self (𝕜 := ℂ) (b i)).smul_of_nonneg hcoeff

end HilbertBasis
