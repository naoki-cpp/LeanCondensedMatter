import LeanCondensedMatter.QuantumTheory.DensityOperator.ObservableExpectation
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Scalar spectral measures of bounded observables

The continuous functional calculus and the Riesz–Markov–Kakutani theorem construct a
regular scalar measure on the compact real spectrum of any bounded self-adjoint operator.
The coordinate integral represents its expectation, without a pure-point or finite-dimensional
assumption. The operator-valued spectral resolution is a separate construction.
-/

noncomputable section

namespace QuantumTheory

open MeasureTheory ContinuousLinearMap
open scoped CompactlySupported ENNReal

attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Observable

/-- The positive functional on continuous real test functions on the spectrum.
The real part is the real-linear realization of the trace pairing, which is real on
the self-adjoint image of the real continuous functional calculus. -/
private def spectralFunctional (A : Observable H) (ρ : DensityOperator H) :
    C_c(spectrum ℝ A.1, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f => (ρ.expectation (cfcHom A.2 f.toContinuousMap)).re
      map_add' := fun f g => by
        change (ρ.expectation (cfcHom A.2 (f.toContinuousMap + g.toContinuousMap))).re = _
        rw [map_add, map_add, Complex.add_re]
      map_smul' := fun r f => by
        change (ρ.expectation (cfcHom A.2 (r • f.toContinuousMap))).re = _
        rw [map_smul]
        change ((ρ.expectation.restrictScalars ℝ) (r • cfcHom A.2 f.toContinuousMap)).re = _
        rw [map_smul]
        simp [Complex.real_smul] }
    (fun f hf => by
      apply ρ.expectation_re_nonneg_of_isPositive
      apply ContinuousLinearMap.nonneg_iff_isPositive.mp
      apply (cfcHom_nonneg_iff A.2).mpr
      intro x
      exact hf x)

/-- The regular scalar spectral measure in a density state. The space is the actual compact
real spectrum, not a list of eigenvalues. -/
def spectralMeasure (A : Observable H) (ρ : DensityOperator H) : Measure (spectrum ℝ A.1) :=
  RealRMK.rieszMeasure (A.spectralFunctional ρ)

/-- Continuous test functions have the functional-calculus trace representation.
The self-adjointness proof makes the real part lossless. -/
theorem integral_spectralMeasure (A : Observable H) (ρ : DensityOperator H)
    (f : C_c(spectrum ℝ A.1, ℝ)) :
    ((∫ x, f x ∂A.spectralMeasure ρ) : ℂ) =
      ρ.expectation (cfcHom A.2 f.toContinuousMap) := by
  rw [spectralMeasure, RealRMK.integral_rieszMeasure]
  have hself : IsSelfAdjoint (cfcHom A.2 f.toContinuousMap) :=
    cfcHom_predicate A.2 f.toContinuousMap
  have him := ρ.expectation_im_eq_zero_of_isSymmetric hself.isSymmetric
  change (((ρ.expectation (cfcHom A.2 f.toContinuousMap)).re : ℝ) : ℂ) = _
  apply Complex.ext
  · simp
  · simpa using him.symm

/-- The spectrum's scalar measure is a probability measure. -/
instance spectralMeasure_isProbabilityMeasure (A : Observable H) (ρ : DensityOperator H) :
    IsProbabilityMeasure (A.spectralMeasure ρ) where
  measure_univ := by
    letI : IsFiniteMeasure (A.spectralMeasure ρ) := by
      unfold spectralMeasure
      infer_instance
    let f : C_c(spectrum ℝ A.1, ℝ) := ⟨1, HasCompactSupport.of_compactSpace 1⟩
    have h := A.integral_spectralMeasure ρ f
    change (((∫ _ : spectrum ℝ A.1, (1 : ℝ) ∂A.spectralMeasure ρ)) : ℂ) =
      ρ.expectation (cfcHom A.2 (1 : C(spectrum ℝ A.1, ℝ))) at h
    rw [map_one] at h
    change _ = ρ.expectation (ContinuousLinearMap.id ℂ H) at h
    rw [ρ.expectation_id, integral_const, smul_eq_mul, mul_one] at h
    have hu : (A.spectralMeasure ρ).real Set.univ = 1 :=
      Complex.ofReal_injective (by simpa using h)
    exact (ENNReal.toReal_eq_one_iff _).mp hu

/-- The physical mean is the integral of the measured spectral coordinate. -/
def measurementExpectation (A : Observable H) (ρ : DensityOperator H) : ℝ :=
  ∫ x : spectrum ℝ A.1, (x : ℝ) ∂A.spectralMeasure ρ

/-- The spectral measurement mean equals the bounded trace expectation, for every Hilbert
space. -/
theorem measurementExpectation_eq_observableExpectation (A : Observable H)
    (ρ : DensityOperator H) :
    A.measurementExpectation ρ = ρ.observableExpectation A := by
  let f : C_c(spectrum ℝ A.1, ℝ) :=
    ⟨(ContinuousMap.id ℝ).restrict (spectrum ℝ A.1), HasCompactSupport.of_compactSpace _⟩
  have h := A.integral_spectralMeasure ρ f
  change (A.measurementExpectation ρ : ℂ) =
    ρ.expectation (cfcHom A.2 ((ContinuousMap.id ℝ).restrict (spectrum ℝ A.1))) at h
  rw [cfcHom_id] at h
  exact Complex.ofReal_injective (h.trans (ρ.expectation_observable A))

end Observable

end QuantumTheory
