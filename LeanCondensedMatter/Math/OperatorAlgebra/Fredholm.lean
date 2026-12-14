import LeanCondensedMatter.Math.OperatorTheory.Diagonal
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Fredholm determinant for absolutely summable diagonal data

For `A = HilbertBasis.diagonalOp b coeff` with `Summable (fun i => ‖coeff i‖)`, the ordinary
Fredholm determinant `det(I + A)` is `∏' i, (1 + coeff i)`, one factor per basis vector.
It agrees with `ContinuousLinearMap.det` on finite bases. This is neither the regularized
determinant `det₂(I + A)` nor a definition on general trace-class operators.
-/

noncomputable section

namespace Fredholm

variable {ι κ : Type*}

/-- The Fredholm determinant attached to explicit diagonal coefficients `coeff`.

The definition is total, as is Mathlib's `tprod`; analytic theorems below state the absolute
summability hypothesis that guarantees convergence. -/
def diagonalDet (coeff : ι → ℂ) : ℂ :=
  ∏' i, (1 + coeff i)

/-- Equivalent enumerations of the same diagonal coefficients give the same determinant. -/
theorem diagonalDet_reindex (e : κ ≃ ι) (coeff : ι → ℂ) :
    diagonalDet (coeff ∘ e) = diagonalDet coeff :=
  e.tprod_eq (fun i => 1 + coeff i)

/-- The determinant of the zero diagonal perturbation is one. -/
@[simp]
theorem diagonalDet_zero : diagonalDet (fun _ : ι => 0) = 1 := by
  simp [diagonalDet]

/-- If the coefficient family vanishes outside a finite set, the Fredholm determinant reduces to
that finite product. -/
theorem diagonalDet_eq_finsetProd (coeff : ι → ℂ) (s : Finset ι)
    (hcoeff : ∀ i ∉ s, coeff i = 0) :
    diagonalDet coeff = ∏ i ∈ s, (1 + coeff i) :=
  tprod_eq_prod (f := fun i => 1 + coeff i) fun i hi => by simp [hcoeff i hi]

/-- On a finite index type, the diagonal Fredholm determinant is the ordinary finite product of the
diagonal factors. -/
@[simp]
theorem diagonalDet_fintype [Fintype ι] (coeff : ι → ℂ) :
    diagonalDet coeff = ∏ i, (1 + coeff i) :=
  tprod_fintype (fun i => 1 + coeff i)

/-- For absolutely summable diagonal data, the determinant vanishes exactly when one coefficient is
`-1`, equivalently when one factor `1 + coeff i` vanishes. -/
theorem diagonalDet_eq_zero_iff_exists_coeff_eq_neg_one (coeff : ι → ℂ)
    (hcoeff : Summable fun i => ‖coeff i‖) :
    diagonalDet coeff = 0 ↔ ∃ i, coeff i = -1 := by
  constructor
  · contrapose!
    exact fun h => tprod_one_add_ne_zero_of_summable (f := coeff)
      (fun i hi => h i (eq_neg_of_add_eq_zero_right hi)) hcoeff
  · rintro ⟨i, hi⟩
    exact tprod_of_exists_eq_zero (f := fun j => 1 + coeff j) ⟨i, by simp [hi]⟩

private theorem one_add_diagonalOp_apply_basis
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (coeff : ι → ℂ) (hcoeff : Summable fun i => ‖coeff i‖) (i : ι) :
    ((1 : H →L[ℂ] H) + b.diagonalOp coeff) (b i) = (1 + coeff i) • b i := by
  simp [add_smul, b.diagonalOp_apply_basis coeff hcoeff]

/-- On a finite Hilbert basis, the diagonal Fredholm determinant agrees with Mathlib's ordinary
determinant of `1 + diagonalOp b coeff`. -/
theorem diagonalDet_eq_det_one_add_diagonalOp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Finite ι] (b : HilbertBasis ι ℂ H) (coeff : ι → ℂ) :
    diagonalDet coeff =
      ((1 : H →L[ℂ] H) + HilbertBasis.diagonalOp b coeff).det := by
  classical
  let := Fintype.ofFinite ι
  let B : Module.Basis ι ℂ H := b.toOrthonormalBasis.toBasis
  rw [diagonalDet_fintype, ← Matrix.det_diagonal, ← LinearMap.det_toLin B]
  apply congrArg LinearMap.det
  refine B.ext fun i => ?_
  rw [Matrix.toLin_self]
  simpa [Matrix.diagonal_apply, B] using
    (one_add_diagonalOp_apply_basis b coeff Summable.of_finite i).symm

end Fredholm

namespace HilbertBasis

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Vanishing of the absolutely summable diagonal Fredholm determinant produces a nonzero kernel
vector of `1 + diagonalOp b coeff`. -/
theorem one_add_diagonalOp_has_nonzero_kernel_vector_of_diagonalDet_eq_zero
    (b : HilbertBasis ι ℂ H) (coeff : ι → ℂ)
    (hcoeff : Summable fun i => ‖coeff i‖) (hdet : Fredholm.diagonalDet coeff = 0) :
    ∃ x : H, x ≠ 0 ∧ ((1 : H →L[ℂ] H) + diagonalOp b coeff) x = 0 := by
  obtain ⟨i, hi⟩ :=
    (Fredholm.diagonalDet_eq_zero_iff_exists_coeff_eq_neg_one coeff hcoeff).mp hdet
  refine ⟨b i, b.orthonormal.ne_zero i, ?_⟩
  rw [Fredholm.one_add_diagonalOp_apply_basis b coeff hcoeff i, hi]
  simp

end HilbertBasis
