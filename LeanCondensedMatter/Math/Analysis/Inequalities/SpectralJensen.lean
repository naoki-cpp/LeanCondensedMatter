import LeanCondensedMatter.Math.OperatorTheory.DiagonalExpectation
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Positive
import LeanCondensedMatter.Math.OperatorTheory.Spectral.FunctionalCalculus
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

set_option linter.style.header false

/-!
# Spectral Jensen inequality for a vector state

For a bounded self-adjoint operator and a unit vector, the Mond–Pečarić form of Jensen's
inequality compares `g` of the diagonal expectation with the diagonal expectation of `g(T)`.
It suffices to supply a supporting affine minorant at this expectation on the spectrum.
Both expectations are real by self-adjointness; no operator convexity is required.
-/

namespace ContinuousLinearMap

attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

open scoped ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Spectral Jensen from an affine lower bound touching `g` at the diagonal expectation. -/
theorem spectral_jensen_of_affine_minorant (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (g : ℝ → ℝ)
    (hgc : ContinuousOn g (spectrum ℝ T)) (e : H) (he : ‖e‖ = 1) (m : ℝ)
    (hminor : let x₀ := diagonalExpectationValue T hT e
              ∀ x ∈ spectrum ℝ T, m * x + (g x₀ - m * x₀) ≤ g x) :
    g (diagonalExpectationValue T hT e) ≤
      diagonalExpectationValue (cfc g T) IsSelfAdjoint.cfc e := by
  let x₀ := diagonalExpectationValue T hT e
  have hle : cfc (R := ℝ) (fun x : ℝ => m * x + (g x₀ - m * x₀)) T ≤ cfc (R := ℝ) g T :=
    cfc_mono hminor (by fun_prop) hgc
  rw [ContinuousLinearMap.le_def] at hle
  have hpos := hle.inner_nonneg_left e
  rw [cfc_add T (fun x => m * x) (fun x => g x₀ - m * x₀) (by fun_prop) (by fun_prop)] at hpos
  rw [cfc_const (R := ℝ) (g x₀ - m * x₀) T,
    show (fun x : ℝ => m * x) = fun x => m • x from rfl,
    cfc_smul_id (R := ℝ) m T, Algebra.algebraMap_eq_smul_one] at hpos
  have hreal : ∀ (r : ℝ) (x y : H), (inner ℂ (r • x) y : ℂ) = (r : ℂ) * inner ℂ x y := by
    intro r x y
    rw [← algebraMap_smul ℂ r x, RCLike.algebraMap_eq_ofReal, inner_smul_real_left,
      Complex.real_smul]
  simp only [sub_apply, add_apply, smul_apply, one_apply_eq_self, inner_sub_left,
    inner_add_left, hreal] at hpos
  have hnorm : (inner ℂ e e : ℂ) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he]
    norm_num
  rw [hnorm, mul_one] at hpos
  rw [← coe_diagonalExpectationValue T hT e,
    ← coe_diagonalExpectationValue (cfc g T) IsSelfAdjoint.cfc e] at hpos
  have hcollapse :
      (m : ℂ) * (x₀ : ℂ) + ((g x₀ - m * x₀ : ℝ) : ℂ) = (g x₀ : ℂ) := by
    push_cast
    ring
  rw [hcollapse] at hpos
  exact_mod_cast sub_nonneg.mp hpos

/-- The exponential Jensen bound for every real `β`, including zero. -/
theorem spectral_jensen_exp_neg_mul (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (β : ℝ) (e : H)
    (he : ‖e‖ = 1) :
    Real.exp (-β * diagonalExpectationValue T hT e) ≤
      diagonalExpectationValue (cfc (fun x : ℝ => Real.exp (-β * x)) T) IsSelfAdjoint.cfc e := by
  let x₀ := diagonalExpectationValue T hT e
  apply spectral_jensen_of_affine_minorant T hT _ (by fun_prop) e he (-β * Real.exp (-β * x₀))
  intro _ x _
  have h := Real.add_one_le_exp (-β * (x - x₀))
  have hexp : Real.exp (-β * x) = Real.exp (-β * x₀) * Real.exp (-β * (x - x₀)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hexp]
  linarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos (-β * x₀)).le]

/-- In finite dimension, the lossless diagonal expectation of a self-adjoint operator is the
weighted sum of the eigenvalues in any supplied orthonormal eigenbasis, with squared basis
coordinates as weights. -/
private theorem diagonalExpectationValue_eq_sum_orthonormal_eigenbasis
    {ι : Type*} [Fintype ι] (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (b : OrthonormalBasis ι ℂ H) (E : ι → ℝ)
    (hE : ∀ i, (T : H →ₗ[ℂ] H) (b i) = (E i : ℂ) • b i) (x : H) :
    diagonalExpectationValue T hT x =
      ∑ i, E i * ‖b.repr x i‖ ^ 2 := by
  have hcoord (i : ι) : b.repr (T x) i = (E i : ℂ) * b.repr x i := by
    calc
      b.repr (T x) i = inner ℂ (b i) (T x) := b.repr_apply_apply (T x) i
      _ = inner ℂ (T (b i)) x := (hT.isSymmetric (b i) x).symm
      _ = inner ℂ ((E i : ℂ) • b i) x := by
        apply congrArg (fun y : H => inner ℂ y x)
        exact hE i
      _ = (E i : ℂ) * inner ℂ (b i) x := by
        rw [inner_smul_left]
        simp
      _ = (E i : ℂ) * b.repr x i := by rw [b.repr_apply_apply]
  apply Complex.ofReal_injective
  rw [coe_diagonalExpectationValue]
  have hinner := b.repr.inner_map_map (T x) x
  rw [PiLp.inner_apply] at hinner
  rw [← hinner]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  rw [hcoord i]
  change
    inner ℂ ((E i : ℂ) * b.repr x i) (b.repr x i) =
      (E i : ℂ) * (‖b.repr x i‖ : ℂ) ^ 2
  rw [show (E i : ℂ) * b.repr x i = (E i : ℂ) • b.repr x i from rfl]
  rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
  simp

/-- For `β ≠ 0`, a unit vector saturates the finite-dimensional exponential Jensen bound
exactly when its spectral weight is concentrated at a single eigenvalue. -/
theorem spectral_jensen_exp_neg_mul_eq_iff_eigenvector [FiniteDimensional ℂ H]
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (β : ℝ) (hβ : β ≠ 0)
    (e : H) (he : ‖e‖ = 1) :
    Real.exp (-β * diagonalExpectationValue T hT e) =
        diagonalExpectationValue (cfc (fun x : ℝ => Real.exp (-β * x)) T) IsSelfAdjoint.cfc e ↔
      (T : H →ₗ[ℂ] H) e = (diagonalExpectationValue T hT e : ℂ) • e := by
  let x₀ : ℝ := diagonalExpectationValue T hT e
  constructor
  · intro heq
    let E : Fin (Module.finrank ℂ H) → ℝ := hT.isSymmetric.eigenvalues rfl
    let b : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H :=
      hT.isSymmetric.eigenvectorBasis rfl
    let w : Fin (Module.finrank ℂ H) → ℝ := fun i => ‖b.repr e i‖ ^ 2
    let G : H →L[ℂ] H := cfc (R := ℝ) (fun x => Real.exp (-β * x)) T
    let hG : IsSelfAdjoint G := IsSelfAdjoint.cfc (f := fun x : ℝ => Real.exp (-β * x)) (a := T)
    have hTb (i : Fin (Module.finrank ℂ H)) :
        (T : H →ₗ[ℂ] H) (b i) = (E i : ℂ) • b i := by
      simp [E, b]
    have hGb (i : Fin (Module.finrank ℂ H)) :
        (G : H →ₗ[ℂ] H) (b i) = (Real.exp (-β * E i) : ℂ) • b i := by
      simpa [G] using
        (cfc_apply_eigenvector (T := T) hT (hTb i)
          (f := fun x : ℝ => Real.exp (-β * x)) (by fun_prop))
    have hw_nonneg (i : Fin (Module.finrank ℂ H)) : 0 ≤ w i := by
      exact sq_nonneg _
    have hw_sum : ∑ i, w i = 1 := by
      have hnorm := (EuclideanSpace.norm_sq_eq (b.repr e)).symm
      simpa [w, he] using hnorm
    have hmean : ∑ i, w i * E i = x₀ := by
      simpa only [w, mul_comm] using
        (diagonalExpectationValue_eq_sum_orthonormal_eigenbasis T hT b E hTb e).symm
    have hGsum : diagonalExpectationValue G hG e =
        ∑ i, Real.exp (-β * E i) * w i := by
      simpa [w] using
        (diagonalExpectationValue_eq_sum_orthonormal_eigenbasis
          G hG b (fun i => Real.exp (-β * E i)) hGb e)
    have hscaled : ∑ i, w i * (-β * E i) = -β * x₀ := by
      rw [← hmean, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    have hj := strictConvexOn_exp.map_sum_eq_iff' (p := fun i => -β * E i)
      (fun i _ => hw_nonneg i) hw_sum (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul, hscaled] at hj
    change Real.exp (-β * x₀) = diagonalExpectationValue G hG e at heq
    have hsupport := hj.mp (heq.trans (hGsum.trans
      (Finset.sum_congr rfl fun _ _ => mul_comm _ _)))
    apply b.repr.injective
    ext i
    have hcoord := hT.isSymmetric.eigenvectorBasis_apply_self_apply rfl e i
    change b.repr (T e) i = b.repr ((x₀ : ℂ) • e) i
    rw [show b.repr (T e) i = (E i : ℂ) * b.repr e i by
      simpa [E, b] using hcoord]
    simp only [map_smul]
    change (E i : ℂ) * b.repr e i = (x₀ : ℂ) * b.repr e i
    by_cases hcoordzero : b.repr e i = 0
    · simp [hcoordzero]
    · have hwpos : 0 < w i := by
        dsimp [w]
        exact sq_pos_of_pos (norm_pos_iff.mpr hcoordzero)
      rw [mul_left_cancel₀ (neg_ne_zero.mpr hβ) (hsupport i (Finset.mem_univ i) hwpos.ne')]
  · intro heigen
    have hcfc :
        cfc (R := ℝ) (fun x => Real.exp (-β * x)) T e =
          (Real.exp (-β * x₀) : ℂ) • e := by
      exact cfc_apply_eigenvector (T := T) hT heigen
        (f := fun x : ℝ => Real.exp (-β * x)) (by fun_prop)
    apply Complex.ofReal_injective
    rw [coe_diagonalExpectationValue, hcfc, inner_smul_left, inner_self_eq_norm_sq_to_K, he]
    rw [Complex.conj_ofReal]
    norm_num [x₀]

end ContinuousLinearMap
