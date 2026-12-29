import LeanCondensedMatter.Math.RingTheory.HarmonicPolynomial
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.SymmetricTraceFree

/-! # Linear and quadratic solid harmonics in Cartesian coordinates -/

namespace MvPolynomial

open Matrix
open scoped Matrix

noncomputable section

variable {ι : Type*} [Fintype ι]
variable {K : Type*} [Field K]

private theorem linear_reconstruction {p : MvPolynomial ι K} (hp : p.IsHomogeneous 1) :
    linearForm (fun i => (pderiv i p).coeff 0) = p := by
  have hc (i : ι) : pderiv i p = C ((pderiv i p).coeff 0) :=
    totalDegree_eq_zero_iff_eq_C.mp (by rw [totalDegree_zero_iff_isHomogeneous]; exact hp.pderiv)
  simpa only [linearForm, ← hc, one_smul, mul_comm] using hp.sum_X_mul_pderiv

/-- The gradient recovers a homogeneous linear polynomial. -/
def linearHarmonicEquiv : (ι → K) ≃ₗ[K] harmonicHomogeneous ι K 1 where
  toFun c := ⟨linearForm c, mem_harmonicHomogeneous.mpr
    ⟨linearForm_homogeneous c, by simp [pderiv_linearForm]⟩⟩
  invFun p i := (pderiv i p.val).coeff 0
  left_inv c := by funext i; simp [pderiv_linearForm]
  right_inv p := Subtype.ext (linear_reconstruction p.property.1)
  map_add' a b := by
    apply Subtype.ext
    simp [linearForm, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    apply Subtype.ext
    simp [linearForm, smul_eq_C_mul, Finset.mul_sum, mul_assoc]

/-- The polynomial xᵀQx, with both entries of each off-diagonal pair included. -/
def quadraticPolynomial (Q : Matrix ι ι K) : MvPolynomial ι K :=
  ∑ i, X i * linearForm (Q i)

theorem eval_quadraticPolynomial (Q : Matrix ι ι K) (x : ι → K) :
    eval x (quadraticPolynomial Q) = x ⬝ᵥ Q *ᵥ x := by
  simp [quadraticPolynomial, eval_linearForm, mulVec, dotProduct]

theorem pderiv_quadraticPolynomial {Q : Matrix ι ι K} (hs : Qᵀ = Q) (i : ι) :
    pderiv i (quadraticPolynomial Q) = 2 * linearForm (Q i) := by
  classical
  have h (j : ι) : Q j i = Q i j := congrArg (fun A : Matrix ι ι K => A i j) hs
  simp only [quadraticPolynomial, map_sum, pderiv_mul, pderiv_linearForm, Finset.sum_add_distrib,
    pderiv_X, h, two_mul]
  simp [Pi.single_apply, linearForm, mul_comm]

theorem laplacian_quadraticPolynomial {Q : Matrix ι ι K} (hs : Qᵀ = Q) :
    (∑ i, pderiv i (pderiv i (quadraticPolynomial Q))) = 2 * C Q.trace := by
  simp [pderiv_quadraticPolynomial hs, two_mul, pderiv_linearForm, Finset.sum_add_distrib, trace]

private def halfHessian [_h₂ : NeZero (2 : K)] (p : MvPolynomial (Fin 3) K) :
    Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => (pderiv j (pderiv i p)).coeff 0 / 2

variable [CharZero K]

private theorem halfHessian_mem (p : harmonicHomogeneous (Fin 3) K 2) :
    halfHessian p.val ∈ symmetricTraceFree K := by
  rw [mem_symmetricTraceFree]
  constructor
  · ext i j
    simp only [transpose_apply, halfHessian, Matrix.of_apply, pderiv_comm i j]
  · have h := (mem_harmonicHomogeneous.mp p.property).2
    simp [trace, halfHessian, div_eq_mul_inv, ← Finset.sum_mul, ← coeff_sum, h]

private theorem quadratic_reconstruction {p : MvPolynomial (Fin 3) K} (hp : p.IsHomogeneous 2) :
    quadraticPolynomial (halfHessian p) = p := by
  have h (i : Fin 3) : 2 * linearForm (halfHessian p i) = pderiv i p := by
    refine Eq.trans ?_ (linear_reconstruction hp.pderiv)
    unfold linearForm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc]
    rw [← map_ofNat C 2, ← map_mul]
    simp only [halfHessian, Matrix.of_apply, mul_div_cancel₀ _ (two_ne_zero : (2 : K) ≠ 0)]
  apply mul_left_cancel₀ (two_ne_zero : (2 : MvPolynomial (Fin 3) K) ≠ 0)
  simpa only [quadraticPolynomial, Finset.mul_sum, mul_left_comm (2 : MvPolynomial (Fin 3) K),
    h, two_smul, two_mul] using hp.sum_X_mul_pderiv

/-- Half the Hessian identifies harmonic quadratics with symmetric trace-free tensors. -/
def quadraticHarmonicEquiv : symmetricTraceFree K ≃ₗ[K] harmonicHomogeneous (Fin 3) K 2 where
  toFun Q := ⟨quadraticPolynomial Q.val, by
    obtain ⟨hs, ht⟩ := (mem_symmetricTraceFree K).mp Q.property
    refine mem_harmonicHomogeneous.mpr ⟨?_, by rw [laplacian_quadraticPolynomial hs, ht]; simp⟩
    exact (homogeneousSubmodule (Fin 3) K 2).sum_mem fun i _ =>
      (isHomogeneous_X K i).mul (linearForm_homogeneous _)⟩
  invFun p := ⟨halfHessian p.val, halfHessian_mem p⟩
  left_inv Q := by
    apply Subtype.ext
    ext i j
    have hs := ((mem_symmetricTraceFree K).mp Q.property).1
    simp [halfHessian, pderiv_quadraticPolynomial hs, two_mul, pderiv_linearForm]
  right_inv p := Subtype.ext (quadratic_reconstruction p.property.1)
  map_add' A B := by
    apply Subtype.ext
    simp [quadraticPolynomial, linearForm, add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    apply Subtype.ext
    simp [quadraticPolynomial, linearForm, smul_eq_C_mul, Finset.mul_sum, mul_assoc, mul_left_comm]

end

end MvPolynomial
