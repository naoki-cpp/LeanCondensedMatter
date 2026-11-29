import LeanCondensedMatter.QuantumTheory.POVM.Measure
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
private def spectralFunctional (A : Observable H)
    (L : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hL : ∀ T : H →L[ℂ] H, T.IsPositive → 0 ≤ (L T).re) :
    C_c(spectrum ℝ A.1, ℝ) →ₚ[ℝ] ℝ :=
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
      apply hL
      apply ContinuousLinearMap.nonneg_iff_isPositive.mp
      apply (cfcHom_nonneg_iff A.2).mpr
      intro x
      exact hf x)

/-- Scalar spectral measure of an arbitrary, not necessarily normalized, vector. -/
def vectorSpectralMeasure (A : Observable H) (x : H) : Measure (spectrum ℝ A.1) :=
  RealRMK.rieszMeasure (A.spectralFunctional
    ((innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H x))
    (fun _ hT => hT.re_inner_nonneg_right x))

instance vectorSpectralMeasure_isFiniteMeasure (A : Observable H) (x : H) :
    IsFiniteMeasure (A.vectorSpectralMeasure x) := by
  unfold vectorSpectralMeasure
  infer_instance

/-- The scalar vector measure represents every continuous real spectral test function. -/
theorem integral_vectorSpectralMeasure (A : Observable H) (x : H)
    (f : C_c(spectrum ℝ A.1, ℝ)) :
    Complex.ofReal (∫ t, f t ∂A.vectorSpectralMeasure x) =
      inner ℂ x (cfcHom A.2 f.toContinuousMap x) := by
  have hr : (∫ t, f t ∂A.vectorSpectralMeasure x) =
      (inner ℂ x (cfcHom A.2 f.toContinuousMap x)).re :=
    RealRMK.integral_rieszMeasure (A.spectralFunctional
      ((innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H x))
      (fun _ hT => hT.re_inner_nonneg_right x)) f
  have him := (cfcHom_predicate A.2 f.toContinuousMap).isSymmetric.im_inner_self_apply x
  calc
    _ = Complex.ofReal (inner ℂ x (cfcHom A.2 f.toContinuousMap x)).re :=
      congrArg Complex.ofReal hr
    _ = _ := by
      simpa only [him, Complex.ofReal_zero, zero_mul, add_zero] using
        (Complex.re_add_im (inner ℂ x (cfcHom A.2 f.toContinuousMap x)))

/-- The vector spectral measure has total mass equal to the squared vector norm. -/
theorem vectorSpectralMeasure_univ (A : Observable H) (x : H) :
    A.vectorSpectralMeasure x Set.univ = ENNReal.ofReal (‖x‖ ^ 2) := by
  let f : C_c(spectrum ℝ A.1, ℝ) := ⟨1, HasCompactSupport.of_compactSpace 1⟩
  have h := A.integral_vectorSpectralMeasure x f
  change Complex.ofReal (∫ _ : spectrum ℝ A.1, (1 : ℝ) ∂A.vectorSpectralMeasure x) =
    inner ℂ x (cfcHom A.2 (1 : C(spectrum ℝ A.1, ℝ)) x) at h
  rw [map_one] at h
  change _ = inner ℂ x x at h
  have hr : (A.vectorSpectralMeasure x).real Set.univ = ‖x‖ ^ 2 := by
    simpa only [integral_const, smul_eq_mul, mul_one, Complex.ofReal_re,
      inner_self_eq_norm_sq] using congrArg Complex.re h
  rw [← hr, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Each event gives a nonnegative quadratic-form candidate bounded by the squared norm. -/
theorem vectorSpectralMeasure_le_norm_sq (A : Observable H) (x : H)
    (s : Set (spectrum ℝ A.1)) :
    A.vectorSpectralMeasure x s ≤ ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← A.vectorSpectralMeasure_univ x]
  exact measure_mono (Set.subset_univ s)

/-- The scalar spectral measure in a density state is the same spectral mixture used for POVMs. -/
def spectralMeasure (A : Observable H) (ρ : DensityOperator H) : Measure (spectrum ℝ A.1) :=
  densityMeasure ρ A.vectorSpectralMeasure

instance spectralMeasure_isProbabilityMeasure (A : Observable H) (ρ : DensityOperator H) :
    IsProbabilityMeasure (A.spectralMeasure ρ) :=
  densityMeasure_isProbabilityMeasure ρ A.vectorSpectralMeasure (fun x hx => by
    rw [A.vectorSpectralMeasure_univ, hx]; simp)

/-- Continuous test functions have the functional-calculus trace representation. -/
theorem integral_spectralMeasure (A : Observable H) (ρ : DensityOperator H)
    (f : C_c(spectrum ℝ A.1, ℝ)) :
    Complex.ofReal (∫ x, f x ∂A.spectralMeasure ρ) =
      ρ.expectation (cfcHom A.2 f.toContinuousMap) := by
  let B : Observable H := ⟨cfcHom A.2 f.toContinuousMap, cfcHom_predicate A.2 f.toContinuousMap⟩
  have hf : Integrable (fun x => f x) (A.spectralMeasure ρ) :=
    f.1.2.integrable_of_hasCompactSupport f.2
  have h := integral_densityMeasure_eq_observableExpectation ρ A.vectorSpectralMeasure
    (fun x => f x) B hf (fun x => by
      apply Complex.ofReal_injective
      rw [coe_diagonalExpectationValue_right]
      exact A.integral_vectorSpectralMeasure x f)
  exact (congrArg Complex.ofReal h).trans (ρ.expectation_observable B).symm

/-- The vector spectral measure of a normalized state agrees with its density-state measure. -/
theorem vectorSpectralMeasure_eq_pure (A : Observable H) (ψ : StateVector H) :
    A.vectorSpectralMeasure ψ.1 = A.spectralMeasure (pure ψ) := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  apply Complex.ofReal_injective
  rw [A.integral_vectorSpectralMeasure, A.integral_spectralMeasure, DensityOperator.expectation_pure]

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
  change Complex.ofReal (A.measurementExpectation ρ) =
    ρ.expectation (cfcHom A.2 ((ContinuousMap.id ℝ).restrict (spectrum ℝ A.1))) at h
  rw [cfcHom_id] at h
  exact Complex.ofReal_injective (h.trans (ρ.expectation_observable A))

end Observable

end QuantumTheory
