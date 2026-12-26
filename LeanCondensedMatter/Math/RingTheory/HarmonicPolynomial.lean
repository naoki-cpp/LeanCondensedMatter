import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Homogeneous harmonic polynomials and orthogonal substitutions -/

namespace MvPolynomial

open Matrix
open scoped Matrix

noncomputable section

variable (ι K : Type*) [Fintype ι] [CommRing K]

/-- The algebraic Laplacian in Cartesian coordinates. -/
def laplacian : MvPolynomial ι K →ₗ[K] MvPolynomial ι K :=
  ∑ i : ι, (pderiv i).toLinearMap.comp (pderiv i).toLinearMap

/-- Homogeneous solutions of the algebraic Laplace equation. -/
def harmonicHomogeneous (l : ℕ) : Submodule K (MvPolynomial ι K) :=
  homogeneousSubmodule ι K l ⊓ LinearMap.ker (laplacian ι K)

variable {ι K}

theorem mem_harmonicHomogeneous {l : ℕ} {p : MvPolynomial ι K} :
    p ∈ harmonicHomogeneous ι K l ↔ p.IsHomogeneous l ∧ ∑ i, pderiv i (pderiv i p) = 0 := by
  simp [harmonicHomogeneous, laplacian, LinearMap.sum_apply, mem_homogeneousSubmodule]

/-- The linear form with coefficient vector c. -/
def linearForm (c : ι → K) : MvPolynomial ι K := ∑ i, C (c i) * X i

theorem linearForm_homogeneous (c : ι → K) : (linearForm c).IsHomogeneous 1 :=
  (homogeneousSubmodule ι K 1).sum_mem fun _ _ => isHomogeneous_C_mul_X _ _

theorem pderiv_linearForm (c : ι → K) (i : ι) :
    pderiv i (linearForm c) = C (c i) := by
  classical
  simp [linearForm, pderiv_X, Pi.single_apply]

theorem eval_linearForm (x c : ι → K) : eval x (linearForm c) = c ⬝ᵥ x := by
  simp [linearForm, dotProduct]

/-- Substitute the rows of a matrix for the coordinate functions. -/
def linearSubstitution (A : Matrix ι ι K) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
  aeval fun i => linearForm (A i)

theorem eval_linearSubstitution (A : Matrix ι ι K) (p : MvPolynomial ι K) (x : ι → K) :
    eval x (linearSubstitution A p) = eval (A *ᵥ x) p := by
  induction p using MvPolynomial.induction_on with
  | C => simp [linearSubstitution, algebraMap_eq]
  | add _ _ hp hq => simp [hp, hq]
  | mul_X _ i hp =>
    rw [map_mul, map_mul, hp]
    simp [linearSubstitution, eval_linearForm, mulVec]

theorem pderiv_linearSubstitution (A : Matrix ι ι K) (p : MvPolynomial ι K) (i : ι) :
    pderiv i (linearSubstitution A p) =
      ∑ j, C (A j i) * linearSubstitution A (pderiv j p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C => simp [linearSubstitution, algebraMap_eq]
  | add _ _ hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp only [map_mul, pderiv_mul, hp, map_add, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul, mul_assoc]
    congr 1
    simp [linearSubstitution, pderiv_linearForm, pderiv_X, Pi.single_apply, mul_comm]

variable [DecidableEq ι]

theorem laplacian_linearSubstitution (A : Matrix ι ι K) (hA : A * Aᵀ = 1)
    (p : MvPolynomial ι K) :
    laplacian ι K (linearSubstitution A p) = linearSubstitution A (laplacian ι K p) := by
  simp only [laplacian, LinearMap.sum_apply, LinearMap.comp_apply]
  change (∑ i, pderiv i (pderiv i (linearSubstitution A p))) = linearSubstitution A (∑ i, pderiv i (pderiv i p))
  simp only [pderiv_linearSubstitution, map_sum, pderiv_C_mul, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_mul, ← map_sum]
  change (∑ k, C ((A * Aᵀ) j k) * _) = _
  simp [hA, Matrix.one_apply]

theorem linearSubstitution_mem {l : ℕ} (A : Matrix ι ι K) (hA : A * Aᵀ = 1)
    {p : MvPolynomial ι K} (hp : p ∈ harmonicHomogeneous ι K l) :
    linearSubstitution A p ∈ harmonicHomogeneous ι K l := by
  have hd : p.IsHomogeneous l := hp.1
  have hz : laplacian ι K p = 0 := hp.2
  refine ⟨?_, LinearMap.mem_ker.mpr ?_⟩
  · simpa [mem_homogeneousSubmodule, linearSubstitution] using
      hd.aeval (fun i => linearForm (A i)) (fun i => linearForm_homogeneous _)
  · rw [laplacian_linearSubstitution A hA, hz, map_zero]

end

end MvPolynomial
