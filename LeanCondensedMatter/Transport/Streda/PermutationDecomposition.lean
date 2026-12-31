import LeanCondensedMatter.Transport.Streda.TraceRepresentation
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Permutation decomposition of the traced Kubo–Bastin integral

Exchange the operators, not just their Cartesian labels (Bonbien–Manchon,
arXiv:2005.04678v1, Eqs. (9)–(10), (14)–(16)). These projections are not conventional I and II.
With vanishing boundary term, `∫ f U′ = −∫ f′ U` for `U = Tr[J(R−A)K(R−A)]`.
The printed Eq. (17) omits this minus; the result here agrees with Eq. (9).
-/

namespace QuantumTheory.Transport

open MeasureTheory ContinuousLinearMap

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

variable (hamiltonian J K : H →L[ℂ] H) (broadening lowerEnergy upperEnergy : ℝ)

/-- Antisymmetrizing the regularized trace preserves integrability for an
interval-integrable occupation, even across a jump in the occupation. -/
theorem intervalIntegrable_weighted_regularizedBastinTraceIntegrand_antisymm
    (occupation : ℝ → ℂ)
    (hself : IsSelfAdjoint hamiltonian) (hη : 0 < broadening)
    (hocc : IntervalIntegrable occupation volume lowerEnergy upperEnergy) :
    IntervalIntegrable (fun energy =>
      occupation energy * ((1 / 2 : ℂ) * finiteDimensionalOperatorTrace
        ((J * ((retardedResolvent hamiltonian energy broadening) ^ 2 +
          (advancedResolvent hamiltonian energy broadening) ^ 2) * K -
          K * ((retardedResolvent hamiltonian energy broadening) ^ 2 +
            (advancedResolvent hamiltonian energy broadening) ^ 2) * J) *
          retardedAdvancedResolventDifference hamiltonian energy broadening)))
      volume lowerEnergy upperEnergy := by
  simp_rw [← regularizedBastinTraceIntegrand_antisymm, ← mul_div_assoc, mul_sub]
  exact ((intervalIntegrable_weighted_regularizedBastinTraceIntegrand J K hself hη hocc).sub
    (intervalIntegrable_weighted_regularizedBastinTraceIntegrand K J hself hη hocc)).div_const 2

/-- The antisymmetric projection gives the overlap-free sea integral (Bonbien–Manchon,
arXiv:2005.04678, Eq. (10)). An integrable occupation, including a step, suffices:
neither its derivative nor an integration-by-parts boundary term enters. -/
theorem regularizedTracedBastinEnergyIntegral_antisymm
    (occupation : ℝ → ℂ)
    (hself : IsSelfAdjoint hamiltonian) (hη : 0 < broadening)
    (hocc : IntervalIntegrable occupation volume lowerEnergy upperEnergy) :
    (regularizedTracedBastinEnergyIntegral hamiltonian J K broadening lowerEnergy upperEnergy occupation hself hη hocc -
      regularizedTracedBastinEnergyIntegral hamiltonian K J broadening lowerEnergy upperEnergy occupation hself hη hocc) / 2 =
      ∫ energy in lowerEnergy..upperEnergy,
        occupation energy * ((1 / 2 : ℂ) * finiteDimensionalOperatorTrace
          ((J * ((retardedResolvent hamiltonian energy broadening) ^ 2 +
            (advancedResolvent hamiltonian energy broadening) ^ 2) * K -
            K * ((retardedResolvent hamiltonian energy broadening) ^ 2 +
              (advancedResolvent hamiltonian energy broadening) ^ 2) * J) *
            retardedAdvancedResolventDifference hamiltonian energy broadening)) := by
  have _hanti := intervalIntegrable_weighted_regularizedBastinTraceIntegrand_antisymm
    hamiltonian J K broadening lowerEnergy upperEnergy occupation hself hη hocc
  let B (k l : H →L[ℂ] H) (energy : ℝ) :=
    regularizedBastinTraceIntegrand hamiltonian k l energy broadening
  have hi (k l : H →L[ℂ] H) : IntervalIntegrable (fun energy => occupation energy * B k l energy)
      volume lowerEnergy upperEnergy :=
    intervalIntegrable_weighted_regularizedBastinTraceIntegrand k l hself hη hocc
  change ((∫ energy in lowerEnergy..upperEnergy, occupation energy * B J K energy) -
    (∫ energy in lowerEnergy..upperEnergy, occupation energy * B K J energy)) / 2 = _
  have _hi := ((hi J K).sub (hi K J)).div_const (2 : ℂ)
  rw [← intervalIntegral.integral_sub (hi J K) (hi K J), ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro energy _
  dsimp only [B]
  rw [← mul_sub, mul_div_assoc, regularizedBastinTraceIntegrand_antisymm]

/-- The symmetric surface integral exists for each integrable derivative weight. -/
theorem intervalIntegrable_weighted_regularizedStredaSurfacePrimitiveTrace_symm
    (occupationDerivative : ℝ → ℂ)
    (hself : IsSelfAdjoint hamiltonian) (hη : 0 < broadening)
    (hocc : IntervalIntegrable occupationDerivative volume lowerEnergy upperEnergy) :
    IntervalIntegrable (fun energy =>
      occupationDerivative energy * (-(1 / 2 : ℂ) * finiteDimensionalOperatorTrace
        (J * retardedAdvancedResolventDifference hamiltonian energy broadening *
          K * retardedAdvancedResolventDifference hamiltonian energy broadening)))
      volume lowerEnergy upperEnergy := by
  have hd : Continuous (fun E => retardedAdvancedResolventDifference hamiltonian E broadening) :=
    (continuous_spectralResolvent_energy .retarded hamiltonian hself broadening hη.ne').sub
      (continuous_spectralResolvent_energy .advanced hamiltonian hself broadening hη.ne')
  exact hocc.mul_continuousOn
    (continuous_const.mul (continuous_twoGreenVertexTraceKernel J K hd hd)).continuousOn

/-- The symmetric projection gives the surface integral in Eq. (9) plus the
projected cutoff term. The two ordered endpoint mismatches can cancel each other. -/
theorem regularizedTracedBastinEnergyIntegral_symm
    {occupation occupationDerivative : ℝ → ℂ}
    (data : TracedStredaKernelFacts hamiltonian broadening lowerEnergy upperEnergy
      occupation occupationDerivative) :
    (regularizedTracedBastinEnergyIntegral hamiltonian J K broadening lowerEnergy upperEnergy occupation
        data.hamiltonian_selfAdjoint data.broadening_pos data.occupation_continuous.intervalIntegrable +
      regularizedTracedBastinEnergyIntegral hamiltonian K J broadening lowerEnergy upperEnergy occupation
        data.hamiltonian_selfAdjoint data.broadening_pos data.occupation_continuous.intervalIntegrable) / 2 =
      (regularizedTracedStredaBoundaryTerm hamiltonian J K broadening lowerEnergy upperEnergy occupation +
        regularizedTracedStredaBoundaryTerm hamiltonian K J broadening lowerEnergy upperEnergy occupation) / 2 +
      -(∫ energy in lowerEnergy..upperEnergy,
        occupationDerivative energy * (-(1 / 2 : ℂ) * finiteDimensionalOperatorTrace
          (J * retardedAdvancedResolventDifference hamiltonian energy broadening *
            K * retardedAdvancedResolventDifference hamiltonian energy broadening))) := by
  let P (k l : H →L[ℂ] H) (energy : ℝ) :=
    regularizedStredaSurfacePrimitiveTrace hamiltonian k l energy broadening
  let Q (k l : H →L[ℂ] H) (energy : ℝ) :=
    regularizedStredaIITraceKernel hamiltonian k l energy broadening
  let Δ (k l : H →L[ℂ] H) :=
    regularizedTracedStredaBoundaryTerm hamiltonian k l broadening lowerEnergy upperEnergy occupation
  have _hs := intervalIntegrable_weighted_regularizedStredaSurfacePrimitiveTrace_symm
    hamiltonian J K broadening lowerEnergy upperEnergy occupationDerivative
    data.hamiltonian_selfAdjoint data.broadening_pos data.occupationDerivative_intervalIntegrable
  have _hsea (k l : H →L[ℂ] H) := data.sea_intervalIntegrable k l
  have hq : (∫ energy in lowerEnergy..upperEnergy, occupation energy * Q K J energy) =
      -(∫ energy in lowerEnergy..upperEnergy, occupation energy * Q J K energy) := by
    simp only [Q, regularizedStredaIITraceKernel_swap hamiltonian K J,
      mul_neg, intervalIntegral.integral_neg]
  have hp (k l : H →L[ℂ] H) :
      IntervalIntegrable (fun energy => occupationDerivative energy * P k l energy)
        volume lowerEnergy upperEnergy :=
    data.surface_intervalIntegrable k l
  have _hadd := ((hp J K).add (hp K J)).const_mul (1 / 2 : ℂ)
  have hsplit (k l : H →L[ℂ] H) :
      regularizedTracedBastinEnergyIntegral hamiltonian k l broadening lowerEnergy upperEnergy occupation
        data.hamiltonian_selfAdjoint data.broadening_pos data.occupation_continuous.intervalIntegrable =
        Δ k l + -(∫ energy in lowerEnergy..upperEnergy, occupationDerivative energy * P k l energy) +
          ∫ energy in lowerEnergy..upperEnergy, occupation energy * Q k l energy :=
    data.regularizedTracedBastinEnergyIntegral_eq_boundary_add_surface_add_sea k l
  rw [hsplit J K, hsplit K J, hq]
  change _ = (Δ J K + Δ K J) / 2 + _
  calc
    _ = (Δ J K + Δ K J) / 2 + -(1 / 2 : ℂ) * ((∫ energy in lowerEnergy..upperEnergy,
        occupationDerivative energy * P J K energy) +
      ∫ energy in lowerEnergy..upperEnergy, occupationDerivative energy * P K J energy) := by ring
    _ = (Δ J K + Δ K J) / 2 + -(∫ energy in lowerEnergy..upperEnergy, (1 / 2 : ℂ) *
        (occupationDerivative energy * P J K energy +
          occupationDerivative energy * P K J energy)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hp J K) (hp K J)]
      ring
    _ = _ := by
      apply congrArg ((Δ J K + Δ K J) / 2 + ·)
      congr 1
      apply intervalIntegral.integral_congr
      intro energy _
      calc
        _ = occupationDerivative energy * ((P J K energy + P K J energy) / 2) := by ring
        _ = _ := by
          dsimp only [P]
          rw [regularizedStredaSurfacePrimitiveTrace_eq_suppliedGreen,
            regularizedStredaSurfacePrimitiveTrace_eq_suppliedGreen,
            suppliedGreenStredaIPrimitiveTraceKernel_symm]
          rfl

end
end QuantumTheory.Transport
