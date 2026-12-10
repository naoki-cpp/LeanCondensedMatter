import LeanCondensedMatter.Transport.Streda.TraceRepresentation
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Permutation decomposition of the traced Bastin response matrix

The matrix contains the complete ordered finite-window Bastin integrals. Its symmetric and
antisymmetric projections are the overlap-free surface and sea contributions of Bonbien–Manchon,
not the conventional I and II contributions separately. The finite-window surface identification
uses the existing integration-by-parts boundary data; the sea projection needs only integrability.
No separate response structure, supplied antisymmetry invariant, or physical normalization is needed.
-/

namespace QuantumTheory.Transport

open MeasureTheory ContinuousLinearMap

noncomputable section

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

/-- The complete ordered finite-window traced Bastin response, as an ordinary complex matrix. -/
noncomputable def regularizedTracedBastinResponseMatrix
    (hamiltonian : H →L[ℂ] H) (current : ι → H →L[ℂ] H)
    (broadening lowerEnergy upperEnergy : ℝ) (occupation : ℝ → ℂ) : Matrix ι ι ℂ :=
  fun i j => regularizedTracedBastinEnergyIntegral hamiltonian (current i) (current j)
    broadening lowerEnergy upperEnergy occupation

/-- The antisymmetric projection of the full response is the overlap-free sea integral.
There is no integration-by-parts boundary assumption. -/
theorem regularizedTracedBastinResponseMatrix_antisymm
    (hamiltonian : H →L[ℂ] H) (current : ι → H →L[ℂ] H)
    (broadening lowerEnergy upperEnergy : ℝ) (occupation : ℝ → ℂ)
    (hself : IsSelfAdjoint hamiltonian) (hη : 0 < broadening)
    (hocc : ContinuousOn occupation (Set.uIcc lowerEnergy upperEnergy)) (i j : ι) :
    let M := regularizedTracedBastinResponseMatrix hamiltonian current broadening
      lowerEnergy upperEnergy occupation
    (M i j - M j i) / 2 =
      ∫ energy in lowerEnergy..upperEnergy,
        occupation energy * ((1 / 2 : ℂ) * finiteDimensionalOperatorTrace
          ((current i * ((retardedResolvent hamiltonian energy broadening) ^ 2 +
            (advancedResolvent hamiltonian energy broadening) ^ 2) * current j -
            current j * ((retardedResolvent hamiltonian energy broadening) ^ 2 +
              (advancedResolvent hamiltonian energy broadening) ^ 2) * current i) *
            retardedAdvancedResolventDifference hamiltonian energy broadening)) := by
  let B (k l : ι) (energy : ℝ) :=
    regularizedBastinTraceIntegrand hamiltonian (current k) (current l) energy broadening
  have hi (k l : ι) : IntervalIntegrable (fun energy => occupation energy * B k l energy)
      volume lowerEnergy upperEnergy :=
    ContinuousOn.intervalIntegrable (hocc.mul
      ((finiteDimensionalOperatorTrace (H := H)).continuous.comp
        (continuous_regularizedBastinOperatorIntegrand_energy hamiltonian hself
          (current k) (current l) broadening hη)).continuousOn)
  dsimp only [regularizedTracedBastinResponseMatrix, regularizedTracedBastinEnergyIntegral]
  change ((∫ energy in lowerEnergy..upperEnergy, occupation energy * B i j energy) -
    (∫ energy in lowerEnergy..upperEnergy, occupation energy * B j i energy)) / 2 = _
  rw [← intervalIntegral.integral_sub (hi i j) (hi j i)]
  rw [div_eq_mul_inv, mul_comm _ (2 : ℂ)⁻¹, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro energy _
  calc
    _ = occupation energy * ((B i j energy - B j i energy) / 2) := by ring
    _ = _ := by
      exact congrArg (fun z : ℂ => occupation energy * z)
        (regularizedBastinTraceIntegrand_antisymm hamiltonian (current i) (current j)
          energy broadening)

/-- The symmetric projection of the full response is the overlap-free surface integral.
The conventional II terms cancel and the symmetric I primitive is identified by cyclicity. -/
theorem regularizedTracedBastinResponseMatrix_symm
    (hamiltonian : H →L[ℂ] H) (current : ι → H →L[ℂ] H)
    (broadening lowerEnergy upperEnergy : ℝ) (occupation occupationDerivative : ℝ → ℂ)
    (facts : TracedStredaKernelFacts hamiltonian broadening lowerEnergy upperEnergy
      occupation occupationDerivative)
    (boundary : ∀ k l, occupation upperEnergy *
        regularizedStredaSurfacePrimitiveTrace hamiltonian (current k) (current l)
          upperEnergy broadening -
      occupation lowerEnergy *
        regularizedStredaSurfacePrimitiveTrace hamiltonian (current k) (current l)
          lowerEnergy broadening = 0) (i j : ι) :
    let M := regularizedTracedBastinResponseMatrix hamiltonian current broadening
      lowerEnergy upperEnergy occupation
    (M i j + M j i) / 2 =
      -(∫ energy in lowerEnergy..upperEnergy,
        occupationDerivative energy * (-(1 / 2 : ℂ) * finiteDimensionalOperatorTrace
          (current i * retardedAdvancedResolventDifference hamiltonian energy broadening *
            current j * retardedAdvancedResolventDifference hamiltonian energy broadening))) := by
  let M := regularizedTracedBastinResponseMatrix hamiltonian current broadening
    lowerEnergy upperEnergy occupation
  let P (k l : ι) (energy : ℝ) :=
    regularizedStredaSurfacePrimitiveTrace hamiltonian (current k) (current l) energy broadening
  let Q (k l : ι) (energy : ℝ) :=
    regularizedStredaIITraceKernel hamiltonian (current k) (current l) energy broadening
  let d (k l : ι) : TracedStredaAnalyticData hamiltonian (current k) (current l) broadening
      lowerEnergy upperEnergy occupation occupationDerivative :=
    ⟨facts, boundary k l⟩
  have hsplit (k l : ι) : M k l =
      -(∫ energy in lowerEnergy..upperEnergy, occupationDerivative energy * P k l energy) +
        ∫ energy in lowerEnergy..upperEnergy, occupation energy * Q k l energy :=
    (d k l).regularizedBastinEnergyIntegral_eq_traced.symm.trans
      (regularizedBastinEnergyIntegral_eq_surface_add_sea (d k l).toRegularizedStredaIntegralData)
  have hq : (∫ energy in lowerEnergy..upperEnergy, occupation energy * Q j i energy) =
      -(∫ energy in lowerEnergy..upperEnergy, occupation energy * Q i j energy) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro energy _
    change occupation energy * regularizedStredaIITraceKernel hamiltonian (current j)
      (current i) energy broadening = -(occupation energy *
        regularizedStredaIITraceKernel hamiltonian (current i) (current j) energy broadening)
    rw [regularizedStredaIITraceKernel_swap]
    ring
  have hp (k l : ι) : IntervalIntegrable (fun energy => occupationDerivative energy * P k l energy)
      volume lowerEnergy upperEnergy :=
    facts.occupationDerivative_intervalIntegrable.mul_continuousOn
      (d k l).toRegularizedStredaIntegralData.surfacePrimitive_continuous
  change (M i j + M j i) / 2 = _
  rw [hsplit i j, hsplit j i, hq]
  calc
    _ = -(1 / 2 : ℂ) * ((∫ energy in lowerEnergy..upperEnergy,
        occupationDerivative energy * P i j energy) +
      ∫ energy in lowerEnergy..upperEnergy, occupationDerivative energy * P j i energy) := by ring
    _ = -(∫ energy in lowerEnergy..upperEnergy, (1 / 2 : ℂ) *
        (occupationDerivative energy * P i j energy +
          occupationDerivative energy * P j i energy)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hp i j) (hp j i)]
      ring
    _ = _ := by
      congr 1
      apply intervalIntegral.integral_congr
      intro energy _
      calc
        _ = occupationDerivative energy * ((P i j energy + P j i energy) / 2) := by ring
        _ = _ := by
          exact congrArg (fun z : ℂ => occupationDerivative energy * z)
            (regularizedStredaSurfacePrimitiveTrace_symm hamiltonian (current i) (current j)
              energy broadening)

end
end QuantumTheory.Transport
