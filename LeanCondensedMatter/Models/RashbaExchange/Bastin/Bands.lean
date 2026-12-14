import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Transport.Resolvent.Spectral
import LeanCondensedMatter.Models.RashbaExchange.Bastin.Berry
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Transport.Streda.InterbandPole

set_option linter.style.header false

/-!
# Rashba-exchange finite-broadening Bastin band-pair decomposition

The finite-projector Bastin trace is an exact ordered sum over source and
target bands. The diagonal sector is retained at nonzero broadening; no
clean-limit or momentum-integral interchange is asserted here. The scalar
kinetic-energy shift remains explicit through the Rashba band energies.
At zero broadening, the algebraic coefficient uses Lean's totalized complex
inverse and is not the physical one-sided zero-broadening limit.
Finite-window integrals and Hall-response bridges are owned downstream by
`Bastin/ResponseBridge.lean`.
-/

namespace QuantumTheory.Models.RashbaExchange

noncomputable section

open QuantumTheory.Transport QuantumTheory.TwoBand
open ContinuousLinearMap

/-- Contribution from one ordered source/target band pair and two current
directions. The reversed current ordering remains part of the same block. -/
noncomputable def bastinBandPairContribution
    (params : Parameters) (μ ν : Fin 2) (source target : TwoBand)
    (px py probeEnergy broadening : ℝ) : ℂ :=
  scalarBastinBandPairContribution (bandEnergy params source px py)
    (bandEnergy params target px py) probeEnergy broadening
    (Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := EuclideanSpace ℂ (Fin 2)))
      (bandProjectorOperator params target px py) (currentBoundedOperator params μ px py)
      (bandProjectorOperator params source px py) (currentBoundedOperator params ν px py))
    (Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := EuclideanSpace ℂ (Fin 2)))
      (bandProjectorOperator params target px py) (currentBoundedOperator params ν px py)
      (bandProjectorOperator params source px py) (currentBoundedOperator params μ px py))

/-- Both diagonal band pairs of the ordered finite-broadening trace. -/
noncomputable def diagonalBastinTraceContribution
    (params : Parameters) (μ ν : Fin 2) (px py probeEnergy broadening : ℝ) : ℂ :=
  ∑ band : TwoBand,
    bastinBandPairContribution params μ ν band band px py probeEnergy broadening

/-- The two opposite-band pairs for the selected current directions. -/
noncomputable def interbandBastinTraceContribution
    (params : Parameters) (μ ν : Fin 2) (px py probeEnergy broadening : ℝ) : ℂ :=
  ∑ band : TwoBand,
    bastinBandPairContribution params μ ν band (oppositeBand band)
      px py probeEnergy broadening

/-- Exact ordered source/target band-pair expansion for arbitrary current directions. -/
theorem projectorBastinTraceIntegrand_eq_band_sum
    (params : Parameters) (μ ν : Fin 2) (px py probeEnergy broadening : ℝ)
    (hE : spinOrbitEnergy params px py ≠ 0) :
    projectorBastinTraceIntegrand params μ ν px py probeEnergy broadening =
      ∑ source : TwoBand, ∑ target : TwoBand,
        bastinBandPairContribution params μ ν source target
          px py probeEnergy broadening := by
  unfold projectorBastinTraceIntegrand projectorBastinOperatorIntegrand
    bastinOperatorKernelFromPropagators spectralProjectorResolvent
  simpa only [bastinBandPairContribution, scalarBastinBandPairContribution, Algebra.projectorBlockTrace,
    scalarSpectralDifferenceCoefficient] using
    (finiteProjectorBastinTrace_eq_band_sum
      (P := fun band : TwoBand => bandProjectorOperator params band px py)
      (bandProjectorOperator_completeOrthogonalIdempotents params px py hE).toOrthogonalIdempotents
      (fun band : TwoBand =>
        scalarResolventCoefficient
          (spectralParameter .retarded probeEnergy broadening)
          (bandEnergy params band px py))
      (fun band : TwoBand =>
        scalarResolventCoefficient
          (spectralParameter .advanced probeEnergy broadening)
          (bandEnergy params band px py))
      (currentBoundedOperator params μ px py)
      (currentBoundedOperator params ν px py))

/-- Exact finite-broadening diagonal/interband split of the projector trace. -/
theorem projectorBastinTraceIntegrand_eq_diagonal_add_interband
    (params : Parameters) (μ ν : Fin 2) (px py probeEnergy broadening : ℝ)
    (hE : spinOrbitEnergy params px py ≠ 0) :
    projectorBastinTraceIntegrand params μ ν px py probeEnergy broadening =
      diagonalBastinTraceContribution params μ ν px py probeEnergy broadening +
        interbandBastinTraceContribution params μ ν px py probeEnergy broadening := by
  exact (projectorBastinTraceIntegrand_eq_band_sum params μ ν px py probeEnergy broadening hE).trans
    (sum_band_pair_eq_diagonal_add_opposite _)

/-- Direction-indexed canonical Bastin trace equals the ordered band-pair sum. -/
theorem regularizedBastinTraceIntegrand_eq_band_sum
    (params : Parameters) (μ ν : Fin 2) (px py probeEnergy broadening : ℝ)
    (hE : spinOrbitEnergy params px py ≠ 0)
    (hbroadening : broadening ≠ 0) :
    regularizedBastinTraceIntegrand
        (hamiltonianOperator params px py)
        (currentBoundedOperator params μ px py)
        (currentBoundedOperator params ν px py)
        probeEnergy broadening =
      ∑ source : TwoBand, ∑ target : TwoBand,
        bastinBandPairContribution params μ ν source target
          px py probeEnergy broadening := by
  rw [regularizedBastinTraceIntegrand_eq_projectorBastinTraceIntegrand
    params μ ν px py probeEnergy broadening hE hbroadening]
  exact projectorBastinTraceIntegrand_eq_band_sum
    params μ ν px py probeEnergy broadening hE

/-- For a diagonal source/target band, the Bastin pair is symmetric in
its two current directions at every energy and broadening. This is a
finite-dimensional trace identity, not a clean-limit argument. -/
theorem bastinBandPairContribution_diagonal_swap
    (params : Parameters) (μ ν : Fin 2) (band : TwoBand)
    (px py probeEnergy broadening : ℝ) :
    bastinBandPairContribution params μ ν band band
        px py probeEnergy broadening =
      bastinBandPairContribution params ν μ band band
        px py probeEnergy broadening := by
  unfold bastinBandPairContribution scalarBastinBandPairContribution
  dsimp
  rw [Algebra.projectorBlockTrace_swap
      (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := EuclideanSpace ℂ (Fin 2)))
      ContinuousLinearMap.finiteDimensionalOperatorTrace_mul_comm
      (bandProjectorOperator params band px py) (currentBoundedOperator params ν px py)
      (bandProjectorOperator params band px py) (currentBoundedOperator params μ px py)]

/-- Diagonal Bastin band pairs cancel identically in the current-antisymmetric
Hall kernel, even at finite broadening. No energy-integrability assumption is used. -/
theorem antisymmetricBastinBandPairSum_eq_interband
    (params : Parameters) (μ ν : Fin 2)
    (px py probeEnergy broadening : ℝ) :
    (∑ source : TwoBand, ∑ target : TwoBand,
        bastinBandPairContribution params μ ν source target
          px py probeEnergy broadening) -
      (∑ source : TwoBand, ∑ target : TwoBand,
        bastinBandPairContribution params ν μ source target
          px py probeEnergy broadening) =
    interbandBastinTraceContribution params μ ν px py probeEnergy broadening -
      interbandBastinTraceContribution params ν μ px py probeEnergy broadening := by
  simp only [interbandBastinTraceContribution, sum_band_pair_eq_diagonal_add_opposite,
    bastinBandPairContribution_diagonal_swap params μ ν, add_sub_add_left_eq_sub]

/-- The regularized trace retains both sectors before antisymmetrization. -/
theorem regularizedBastinTraceIntegrand_eq_diagonal_add_interband
    (params : Parameters) (μ ν : Fin 2) (px py probeEnergy broadening : ℝ)
    (hE : spinOrbitEnergy params px py ≠ 0)
    (hbroadening : broadening ≠ 0) :
    regularizedBastinTraceIntegrand
        (hamiltonianOperator params px py)
        (currentBoundedOperator params μ px py)
        (currentBoundedOperator params ν px py)
        probeEnergy broadening =
      diagonalBastinTraceContribution params μ ν px py probeEnergy broadening +
        interbandBastinTraceContribution params μ ν px py probeEnergy broadening := by
  exact (regularizedBastinTraceIntegrand_eq_projectorBastinTraceIntegrand
    params μ ν px py probeEnergy broadening hE hbroadening).trans
    (projectorBastinTraceIntegrand_eq_diagonal_add_interband
      params μ ν px py probeEnergy broadening hE)

end

end QuantumTheory.Models.RashbaExchange
