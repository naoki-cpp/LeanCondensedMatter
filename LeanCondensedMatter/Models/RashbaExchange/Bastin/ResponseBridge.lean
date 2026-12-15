import LeanCondensedMatter.Models.RashbaExchange.Bastin.Bands
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Transport.Streda.OperatorKernel
import LeanCondensedMatter.Models.RashbaExchange.Response

set_option linter.style.header false

/-!
# Rashba-exchange Bastin finite-window response bridge

Connect the direction-indexed pointwise Bastin band-pair identities to the
existing clean finite-energy-window response and its antisymmetric Hall
projection. This module depends on both the algebraic `Bastin/Bands` layer
and the physical `Response` layer; neither layer imports this bridge.

For interval-integrable occupation and positive broadening, diagonal
cancellation is transported through the finite-window Hall integral. No
zero-broadening limit or momentum integration is asserted.
-/

namespace QuantumTheory.Models.RashbaExchange

noncomputable section

open QuantumTheory.Transport QuantumTheory.TwoBand
open ContinuousLinearMap

/-- The physical clean ordered Bastin energy integral equals the weighted
band-pair integral on any finite energy window. No limit interchange occurs. -/
theorem cleanBastinPointResponse_eq_integral_band_sum
    (params : Parameters) (μ ν : Fin 2)
    (px py lowerEnergy upperEnergy : ℝ) (occupation : ℝ → ℂ)
    (hE : spinOrbitEnergy params px py ≠ 0)
    (hbroadening : params.broadening ≠ 0) :
    cleanBastinPointResponse params μ ν px py lowerEnergy upperEnergy occupation =
      ∫ probeEnergy in lowerEnergy..upperEnergy,
        occupation probeEnergy *
          (∑ source : TwoBand, ∑ target : TwoBand,
            bastinBandPairContribution params μ ν source target
              px py probeEnergy params.broadening) := by
  unfold cleanBastinPointResponse regularizedTracedBastinEnergyIntegral
  apply intervalIntegral.integral_congr
  intro probeEnergy _
  dsimp only
  rw [regularizedBastinTraceIntegrand_eq_band_sum
    params μ ν px py probeEnergy params.broadening hE hbroadening]

/-- The weighted finite-window Bastin energy response retains diagonal and
interband contributions separately, for any ordered current directions. -/
theorem cleanBastinPointResponse_eq_integral_diagonal_add_interband
    (params : Parameters) (μ ν : Fin 2)
    (px py lowerEnergy upperEnergy : ℝ) (occupation : ℝ → ℂ)
    (hE : spinOrbitEnergy params px py ≠ 0)
    (hbroadening : params.broadening ≠ 0) :
    cleanBastinPointResponse params μ ν px py lowerEnergy upperEnergy occupation =
      ∫ probeEnergy in lowerEnergy..upperEnergy,
        occupation probeEnergy *
          (diagonalBastinTraceContribution params μ ν px py probeEnergy params.broadening +
           interbandBastinTraceContribution params μ ν px py probeEnergy params.broadening) := by
  unfold cleanBastinPointResponse regularizedTracedBastinEnergyIntegral
  apply intervalIntegral.integral_congr
  intro probeEnergy _
  exact congrArg (occupation probeEnergy * ·)
    (regularizedBastinTraceIntegrand_eq_diagonal_add_interband
      params μ ν px py probeEnergy params.broadening hE hbroadening)

/-- The antisymmetric clean Bastin response is exactly the difference of
the two direction-ordered finite-window band-pair integrals. -/
theorem antisymmetricCleanBastinPointResponse_eq_integral_band_sum
    (params : Parameters) (μ ν : Fin 2)
    (px py lowerEnergy upperEnergy : ℝ) (occupation : ℝ → ℂ)
    (hE : spinOrbitEnergy params px py ≠ 0)
    (hbroadening : params.broadening ≠ 0) :
    antisymmetricCleanBastinPointResponse params μ ν px py
        lowerEnergy upperEnergy occupation =
      (1 / 2 : ℂ) *
        ((∫ probeEnergy in lowerEnergy..upperEnergy,
            occupation probeEnergy *
              (∑ source : TwoBand, ∑ target : TwoBand,
                bastinBandPairContribution params μ ν source target
                  px py probeEnergy params.broadening)) -
         (∫ probeEnergy in lowerEnergy..upperEnergy,
            occupation probeEnergy *
              (∑ source : TwoBand, ∑ target : TwoBand,
                bastinBandPairContribution params ν μ source target
                  px py probeEnergy params.broadening))) := by
  unfold antisymmetricCleanBastinPointResponse
  rw [cleanBastinPointResponse_eq_integral_band_sum
      params μ ν px py lowerEnergy upperEnergy occupation hE hbroadening,
    cleanBastinPointResponse_eq_integral_band_sum
      params ν μ px py lowerEnergy upperEnergy occupation hE hbroadening]

/-- For a positive broadening and interval-integrable occupation, the Hall projection is
one energy integral of the antisymmetrized interband sector. Diagonal pairs cancel exactly
before integration. Compare the finite-width antisymmetrization of
[Bonbien–Manchon, Eq. (10)](https://arxiv.org/pdf/2005.04678#page=2).
No derivative of the occupation or zero-width limit is used. -/
theorem antisymmetricCleanBastinPointResponse_eq_integral_interband_sub
    (params : Parameters) (μ ν : Fin 2)
    (px py lowerEnergy upperEnergy : ℝ) (occupation : ℝ → ℂ)
    (hE : spinOrbitEnergy params px py ≠ 0) (hη : 0 < params.broadening)
    (hocc : IntervalIntegrable occupation MeasureTheory.volume lowerEnergy upperEnergy) :
    antisymmetricCleanBastinPointResponse params μ ν px py lowerEnergy upperEnergy occupation =
      (1 / 2 : ℂ) * (∫ energy in lowerEnergy..upperEnergy,
        occupation energy *
          (interbandBastinTraceContribution params μ ν px py energy params.broadening -
           interbandBastinTraceContribution params ν μ px py energy params.broadening)) := by
  let kernel (i j : Fin 2) (energy : ℝ) := ∑ source : TwoBand, ∑ target : TwoBand,
    bastinBandPairContribution params i j source target px py energy params.broadening
  have hi (i j : Fin 2) : IntervalIntegrable
      (fun energy => occupation energy * kernel i j energy)
      MeasureTheory.volume lowerEnergy upperEnergy := by
    apply hocc.mul_continuousOn
    have h (energy : ℝ) := regularizedBastinTraceIntegrand_eq_band_sum
      params i j px py energy params.broadening hE hη.ne'
    simp_rw [kernel, ← h]
    exact ((finiteDimensionalOperatorTrace (H := EuclideanSpace ℂ (Fin 2))).continuous.comp
      (continuous_regularizedBastinOperatorIntegrand_energy _ (hamiltonianOperator_isSelfAdjoint
        params px py) _ _ _ hη)).continuousOn
  rw [antisymmetricCleanBastinPointResponse_eq_integral_band_sum
    params μ ν px py lowerEnergy upperEnergy occupation hE hη.ne',
    ← intervalIntegral.integral_sub (hi μ ν) (hi ν μ)]
  congr 1
  apply intervalIntegral.integral_congr
  intro energy _
  simp only [kernel, ← mul_sub, antisymmetricBastinBandPairSum_eq_interband]

end

end QuantumTheory.Models.RashbaExchange
