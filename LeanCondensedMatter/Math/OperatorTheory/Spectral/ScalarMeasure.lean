import LeanCondensedMatter.Math.OperatorTheory.DiagonalExpectation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Scalar spectral measures of bounded self-adjoint operators

The continuous functional calculus and the Riesz–Markov–Kakutani theorem construct a
regular scalar measure on the compact real spectrum of any bounded self-adjoint operator.
These vector measures provide the input to the cyclic L² spectral calculus.
-/

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped CompactlySupported ENNReal

attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace ContinuousLinearMap

/-- The positive functional associated with the vector quadratic form. -/
private def spectralFunctional (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (x : H) :
    C_c(spectrum ℝ A.1, ℝ) →ₚ[ℝ] ℝ :=
  let L := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H x)
  PositiveLinearMap.mk₀
    { toFun := fun f => (L (cfcHom A.2 f.toContinuousMap)).re
      map_add' := fun f g => by
        change (L (cfcHom A.2 (f.toContinuousMap + g.toContinuousMap))).re = _
        rw [map_add, map_add, Complex.add_re]
      map_smul' := fun r f => by
        change (L (cfcHom A.2 (r • f.toContinuousMap))).re = _
        rw [map_smul]
        change ((L.restrictScalars ℝ) (r • cfcHom A.2 f.toContinuousMap)).re = _
        rw [map_smul]
        simp [Complex.real_smul] }
    (fun f hf => by
      change 0 ≤ (inner ℂ x (cfcHom A.2 f.toContinuousMap x)).re
      exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
        ((cfcHom_nonneg_iff A.2).mpr (fun t => hf t))).re_inner_nonneg_right x)

/-- Scalar spectral measure of an arbitrary, not necessarily normalized, vector. -/
def vectorSpectralMeasure (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (x : H) : Measure (spectrum ℝ A.1) :=
  RealRMK.rieszMeasure (spectralFunctional A x)

instance vectorSpectralMeasure_isFiniteMeasure (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (x : H) :
    IsFiniteMeasure (vectorSpectralMeasure A x) := by
  unfold vectorSpectralMeasure
  infer_instance

/-- The scalar vector measure represents every continuous real spectral test function. -/
theorem integral_vectorSpectralMeasure (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (x : H)
    (f : C_c(spectrum ℝ A.1, ℝ)) :
    Complex.ofReal (∫ t, f t ∂vectorSpectralMeasure A x) =
      inner ℂ x (cfcHom A.2 f.toContinuousMap x) := by
  have hr : (∫ t, f t ∂vectorSpectralMeasure A x) =
      (inner ℂ x (cfcHom A.2 f.toContinuousMap x)).re :=
    RealRMK.integral_rieszMeasure (spectralFunctional A x) f
  have him : (inner ℂ x (cfcHom A.2 f.toContinuousMap x)).im = 0 :=
    (cfcHom_predicate A.2 f.toContinuousMap).isSymmetric.im_inner_self_apply x
  apply Complex.ext
  · exact hr
  · simpa only [Complex.ofReal_im] using him.symm

/-- The vector spectral measure has total mass equal to the squared vector norm. -/
theorem vectorSpectralMeasure_univ (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (x : H) :
    vectorSpectralMeasure A x Set.univ = ENNReal.ofReal (‖x‖ ^ 2) := by
  let f : C_c(spectrum ℝ A.1, ℝ) := ⟨1, HasCompactSupport.of_compactSpace 1⟩
  have h := integral_vectorSpectralMeasure A x f
  change Complex.ofReal (∫ _ : spectrum ℝ A.1, (1 : ℝ) ∂vectorSpectralMeasure A x) =
    inner ℂ x (cfcHom A.2 (1 : C(spectrum ℝ A.1, ℝ)) x) at h
  rw [map_one] at h
  change _ = inner ℂ x x at h
  have hr' : (vectorSpectralMeasure A x).real Set.univ = (inner ℂ x x).re := by
    simpa only [integral_const, smul_eq_mul, mul_one, Complex.ofReal_re] using congrArg Complex.re h
  have hr := hr'.trans (inner_self_eq_norm_sq (𝕜 := ℂ) x)
  rw [← hr, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

end ContinuousLinearMap
