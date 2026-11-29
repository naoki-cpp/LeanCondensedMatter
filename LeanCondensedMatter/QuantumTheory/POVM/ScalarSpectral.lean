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

/-- The scalar spectral measure associated to a positive operator functional. -/
private def spectralMeasureOf (A : Observable H) (L : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hL : ∀ T : H →L[ℂ] H, T.IsPositive → 0 ≤ (L T).re) :
    Measure (spectrum ℝ A.1) :=
  RealRMK.rieszMeasure (A.spectralFunctional L hL)

private theorem integral_spectralMeasureOf (A : Observable H)
    (L : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hL : ∀ T : H →L[ℂ] H, T.IsPositive → 0 ≤ (L T).re)
    (f : C_c(spectrum ℝ A.1, ℝ)) :
    (∫ t, f t ∂A.spectralMeasureOf L hL) =
      (L (cfcHom A.2 f.toContinuousMap)).re :=
  RealRMK.integral_rieszMeasure (A.spectralFunctional L hL) f

/-- Complex representation of the real integral when the functional is real on
the self-adjoint operator in question. -/
private theorem integral_spectralMeasureOf_complex (A : Observable H)
    (L : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hL : ∀ T : H →L[ℂ] H, T.IsPositive → 0 ≤ (L T).re)
    (f : C_c(spectrum ℝ A.1, ℝ))
    (him : (L (cfcHom A.2 f.toContinuousMap)).im = 0) :
    Complex.ofReal (∫ t, f t ∂A.spectralMeasureOf L hL) =
      L (cfcHom A.2 f.toContinuousMap) := by
  rw [A.integral_spectralMeasureOf L hL f]
  simpa only [him, Complex.ofReal_zero, zero_mul, add_zero] using (Complex.re_add_im (L (cfcHom A.2 f.toContinuousMap)))

/-- The total spectral mass is the functional evaluated at the identity. -/
private theorem spectralMeasureOf_univ (A : Observable H)
    (L : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hL : ∀ T : H →L[ℂ] H, T.IsPositive → 0 ≤ (L T).re) :
    A.spectralMeasureOf L hL Set.univ =
      ENNReal.ofReal (L (ContinuousLinearMap.id ℂ H)).re := by
  letI : IsFiniteMeasure (A.spectralMeasureOf L hL) := by
    unfold spectralMeasureOf
    infer_instance
  let f : C_c(spectrum ℝ A.1, ℝ) := ⟨1, HasCompactSupport.of_compactSpace 1⟩
  have h := A.integral_spectralMeasureOf L hL f
  change (∫ _ : spectrum ℝ A.1, (1 : ℝ) ∂A.spectralMeasureOf L hL) =
    (L (cfcHom A.2 (1 : C(spectrum ℝ A.1, ℝ)))).re at h
  rw [map_one] at h
  change _ = (L (ContinuousLinearMap.id ℂ H)).re at h
  have hr : (A.spectralMeasureOf L hL).real Set.univ =
      (L (ContinuousLinearMap.id ℂ H)).re := by
    simpa only [integral_const, smul_eq_mul, mul_one] using h
  rw [← hr, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The regular scalar spectral measure in a density state. The space is the actual compact
real spectrum, not a list of eigenvalues. -/
def spectralMeasure (A : Observable H) (ρ : DensityOperator H) : Measure (spectrum ℝ A.1) :=
  A.spectralMeasureOf ρ.expectation (fun _ hT => ρ.expectation_re_nonneg_of_isPositive hT)

/-- Continuous test functions have the functional-calculus trace representation. -/
theorem integral_spectralMeasure (A : Observable H) (ρ : DensityOperator H)
    (f : C_c(spectrum ℝ A.1, ℝ)) :
    Complex.ofReal (∫ x, f x ∂A.spectralMeasure ρ) =
      ρ.expectation (cfcHom A.2 f.toContinuousMap) :=
  A.integral_spectralMeasureOf_complex ρ.expectation
    (fun _ hT => ρ.expectation_re_nonneg_of_isPositive hT) f
    (ρ.expectation_im_eq_zero_of_isSymmetric
      (cfcHom_predicate A.2 f.toContinuousMap).isSymmetric)

/-- Scalar spectral measure of an arbitrary, not necessarily normalized, vector. -/
def vectorSpectralMeasure (A : Observable H) (x : H) : Measure (spectrum ℝ A.1) :=
  A.spectralMeasureOf ((innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H x))
    (fun _ hT => hT.re_inner_nonneg_right x)

instance vectorSpectralMeasure_isFiniteMeasure (A : Observable H) (x : H) :
    IsFiniteMeasure (A.vectorSpectralMeasure x) := by
  unfold vectorSpectralMeasure spectralMeasureOf
  infer_instance

/-- The scalar vector measure represents every continuous real spectral test function. -/
theorem integral_vectorSpectralMeasure (A : Observable H) (x : H)
    (f : C_c(spectrum ℝ A.1, ℝ)) :
    Complex.ofReal (∫ t, f t ∂A.vectorSpectralMeasure x) =
      inner ℂ x (cfcHom A.2 f.toContinuousMap x) :=
  A.integral_spectralMeasureOf_complex
    ((innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H x))
    (fun _ hT => hT.re_inner_nonneg_right x) f
    ((cfcHom_predicate A.2 f.toContinuousMap).isSymmetric.im_inner_self_apply x)

/-- The vector spectral measure has total mass equal to the squared vector norm. -/
theorem vectorSpectralMeasure_univ (A : Observable H) (x : H) :
    A.vectorSpectralMeasure x Set.univ = ENNReal.ofReal (‖x‖ ^ 2) := by
  calc
    _ = ENNReal.ofReal
        (((innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H x))
          (ContinuousLinearMap.id ℂ H)).re :=
      A.spectralMeasureOf_univ
        ((innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H x))
        (fun _ hT => hT.re_inner_nonneg_right x)
    _ = _ := by
      change ENNReal.ofReal (inner ℂ x x).re = _
      rw [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
      simp

/-- Each event gives a nonnegative quadratic-form candidate bounded by the squared norm. -/
theorem vectorSpectralMeasure_le_norm_sq (A : Observable H) (x : H)
    (s : Set (spectrum ℝ A.1)) :
    A.vectorSpectralMeasure x s ≤ ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← A.vectorSpectralMeasure_univ x]
  exact measure_mono (Set.subset_univ s)

/-- The vector spectral measure of a normalized state agrees with its density-state measure. -/
theorem vectorSpectralMeasure_eq_pure (A : Observable H) (ψ : StateVector H) :
    A.vectorSpectralMeasure ψ.1 = A.spectralMeasure (pure ψ) := by
  unfold vectorSpectralMeasure spectralMeasure spectralMeasureOf
  congr 1
  ext f
  change (inner ℂ ψ.1 (cfcHom A.2 f.toContinuousMap ψ.1)).re =
    ((pure ψ).expectation (cfcHom A.2 f.toContinuousMap)).re
  rw [DensityOperator.expectation_pure]

/-- The spectrum's scalar measure is a probability measure. -/
instance spectralMeasure_isProbabilityMeasure (A : Observable H) (ρ : DensityOperator H) :
    IsProbabilityMeasure (A.spectralMeasure ρ) where
  measure_univ := by
    unfold spectralMeasure
    rw [A.spectralMeasureOf_univ, ρ.expectation_id]
    simp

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
