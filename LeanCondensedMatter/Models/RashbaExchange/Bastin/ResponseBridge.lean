import LeanCondensedMatter.Models.RashbaExchange.Bastin.Bands
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Transport.Streda.OperatorKernel
import LeanCondensedMatter.Models.RashbaExchange.Operator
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

private theorem weighted_band_sum_integrable (params : Parameters) (μ ν : Fin 2)
    (px py a b : ℝ) (f : ℝ → ℂ) (hE : spinOrbitEnergy params px py ≠ 0)
    (hη : 0 < params.broadening) (hf : IntervalIntegrable f MeasureTheory.volume a b) :
    IntervalIntegrable (fun E => f E * (∑ s : TwoBand, ∑ t : TwoBand,
      bastinBandPairContribution params μ ν s t px py E params.broadening))
      MeasureTheory.volume a b := by
  simp_rw [← regularizedBastinTraceIntegrand_eq_band_sum params μ ν px py _ params.broadening hE]
  exact intervalIntegrable_weighted_bastinTrace params μ ν px py a b f hη hf

private theorem weighted_split_integrable (params : Parameters) (μ ν : Fin 2)
    (px py a b : ℝ) (f : ℝ → ℂ) (hE : spinOrbitEnergy params px py ≠ 0)
    (hη : 0 < params.broadening) (hf : IntervalIntegrable f MeasureTheory.volume a b) :
    IntervalIntegrable (fun E => f E *
      (diagonalBastinTraceContribution params μ ν px py E params.broadening +
        interbandBastinTraceContribution params μ ν px py E params.broadening))
      MeasureTheory.volume a b := by
  simp_rw [← regularizedBastinTraceIntegrand_eq_diagonal_add_interband
    params μ ν px py _ params.broadening hE]
  exact intervalIntegrable_weighted_bastinTrace params μ ν px py a b f hη hf

theorem weighted_interband_sub_integrable (params : Parameters) (μ ν : Fin 2)
    (px py a b : ℝ) (f : ℝ → ℂ) (hE : spinOrbitEnergy params px py ≠ 0)
    (hη : 0 < params.broadening) (hf : IntervalIntegrable f MeasureTheory.volume a b) :
    IntervalIntegrable (fun E => f E *
      (interbandBastinTraceContribution params μ ν px py E params.broadening -
        interbandBastinTraceContribution params ν μ px py E params.broadening))
      MeasureTheory.volume a b := by
  simp_rw [← antisymmetricBastinBandPairSum_eq_interband, mul_sub]
  exact (weighted_band_sum_integrable params μ ν px py a b f hE hη hf).sub
    (weighted_band_sum_integrable params ν μ px py a b f hE hη hf)

/-- The physical clean ordered Bastin energy integral equals the weighted
band-pair integral on any finite energy window. No limit interchange occurs. -/
theorem cleanBastinPointResponse_eq_integral_band_sum
    (params : Parameters) (μ ν : Fin 2)
    (px py lowerEnergy upperEnergy : ℝ) (occupation : ℝ → ℂ)
    (hE : spinOrbitEnergy params px py ≠ 0) (hη : 0 < params.broadening)
    (hocc : IntervalIntegrable occupation MeasureTheory.volume lowerEnergy upperEnergy) :
    cleanBastinPointResponse params μ ν px py lowerEnergy upperEnergy occupation hη hocc =
      ∫ probeEnergy in lowerEnergy..upperEnergy,
        occupation probeEnergy *
          (∑ source : TwoBand, ∑ target : TwoBand,
            bastinBandPairContribution params μ ν source target
              px py probeEnergy params.broadening) := by
  have _hi := weighted_band_sum_integrable params μ ν px py lowerEnergy upperEnergy occupation hE hη hocc
  have _hB := intervalIntegrable_weighted_bastinTrace params μ ν px py lowerEnergy upperEnergy occupation hη hocc
  unfold cleanBastinPointResponse regularizedTracedBastinEnergyIntegral
  apply intervalIntegral.integral_congr
  intro probeEnergy _
  dsimp only
  rw [regularizedBastinTraceIntegrand_eq_band_sum
    params μ ν px py probeEnergy params.broadening hE]

/-- The weighted finite-window Bastin energy response retains diagonal and
interband contributions separately, for any ordered current directions. -/
theorem cleanBastinPointResponse_eq_integral_diagonal_add_interband
    (params : Parameters) (μ ν : Fin 2)
    (px py lowerEnergy upperEnergy : ℝ) (occupation : ℝ → ℂ)
    (hE : spinOrbitEnergy params px py ≠ 0) (hη : 0 < params.broadening)
    (hocc : IntervalIntegrable occupation MeasureTheory.volume lowerEnergy upperEnergy) :
    cleanBastinPointResponse params μ ν px py lowerEnergy upperEnergy occupation hη hocc =
      ∫ probeEnergy in lowerEnergy..upperEnergy,
        occupation probeEnergy *
          (diagonalBastinTraceContribution params μ ν px py probeEnergy params.broadening +
           interbandBastinTraceContribution params μ ν px py probeEnergy params.broadening) := by
  have _hi := weighted_split_integrable params μ ν px py lowerEnergy upperEnergy occupation hE hη hocc
  have _hB := intervalIntegrable_weighted_bastinTrace params μ ν px py lowerEnergy upperEnergy occupation hη hocc
  unfold cleanBastinPointResponse regularizedTracedBastinEnergyIntegral
  apply intervalIntegral.integral_congr
  intro probeEnergy _
  exact congrArg (occupation probeEnergy * ·)
    (regularizedBastinTraceIntegrand_eq_diagonal_add_interband
      params μ ν px py probeEnergy params.broadening hE)

/-- The antisymmetric clean Bastin response is exactly the difference of
the two direction-ordered finite-window band-pair integrals. -/
theorem antisymmetricCleanBastinPointResponse_eq_integral_band_sum
    (params : Parameters) (μ ν : Fin 2)
    (px py lowerEnergy upperEnergy : ℝ) (occupation : ℝ → ℂ)
    (hE : spinOrbitEnergy params px py ≠ 0) (hη : 0 < params.broadening)
    (hocc : IntervalIntegrable occupation MeasureTheory.volume lowerEnergy upperEnergy) :
    antisymmetricCleanBastinPointResponse params μ ν px py
        lowerEnergy upperEnergy occupation hη hocc =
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
  have _hi := weighted_band_sum_integrable params μ ν px py lowerEnergy upperEnergy occupation hE hη hocc
  have _hj := weighted_band_sum_integrable params ν μ px py lowerEnergy upperEnergy occupation hE hη hocc
  unfold antisymmetricCleanBastinPointResponse
  rw [cleanBastinPointResponse_eq_integral_band_sum
      params μ ν px py lowerEnergy upperEnergy occupation hE hη hocc,
    cleanBastinPointResponse_eq_integral_band_sum
      params ν μ px py lowerEnergy upperEnergy occupation hE hη hocc]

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
    antisymmetricCleanBastinPointResponse params μ ν px py lowerEnergy upperEnergy occupation hη hocc =
      (1 / 2 : ℂ) * (∫ energy in lowerEnergy..upperEnergy,
        occupation energy *
          (interbandBastinTraceContribution params μ ν px py energy params.broadening -
           interbandBastinTraceContribution params ν μ px py energy params.broadening)) := by
  have _hi := weighted_interband_sub_integrable params μ ν px py lowerEnergy upperEnergy occupation hE hη hocc
  let H := hamiltonianOperator params px py
  let J (i : Fin 2) := currentBoundedOperator params i px py
  let B (i j : Fin 2) (energy : ℝ) : ℂ :=
    regularizedBastinTraceIntegrand H (J i) (J j) energy params.broadening
  have hi (i j : Fin 2) : IntervalIntegrable (fun energy => occupation energy * B i j energy)
      MeasureTheory.volume lowerEnergy upperEnergy :=
    intervalIntegrable_weighted_bastinTrace params i j px py lowerEnergy upperEnergy occupation hη hocc
  change (1 / 2 : ℂ) *
    ((∫ energy in lowerEnergy..upperEnergy, occupation energy * B μ ν energy) -
     (∫ energy in lowerEnergy..upperEnergy, occupation energy * B ν μ energy)) = _
  apply congrArg ((1 / 2 : ℂ) * ·)
  rw [← intervalIntegral.integral_sub (hi μ ν) (hi ν μ)]
  apply intervalIntegral.integral_congr
  intro energy _
  dsimp only [B, H, J]
  rw [← mul_sub, regularizedBastinTraceIntegrand_eq_band_sum
    params μ ν px py energy params.broadening hE,
    regularizedBastinTraceIntegrand_eq_band_sum
      params ν μ px py energy params.broadening hE,
    antisymmetricBastinBandPairSum_eq_interband]

end

end QuantumTheory.Models.RashbaExchange
