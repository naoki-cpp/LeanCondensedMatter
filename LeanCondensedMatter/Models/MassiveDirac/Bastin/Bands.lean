import LeanCondensedMatter.Models.MassiveDirac.Model.OperatorSpectral
import LeanCondensedMatter.Transport.Streda.FiniteProjectorBastin
import LeanCondensedMatter.QuantumTheory.TwoBand

set_option linter.style.header false

/-!
# Massive-Dirac Bastin band-block decomposition

The finite-broadening Bastin trace is expanded as a finite sum over ordered band pairs using
gauge-independent spectral projectors, their resolvents, and ordered current band blocks.

The decomposition retains the direction order in Geng et al., arXiv:2105.12461, Eq. (14).
The diagonal pair is symmetric in the current directions, not zero in the ordered trace.
The interband sector gives the antisymmetric pole weight downstream.

The band sum tends pointwise to zero away from the band energies as broadening vanishes.
This does not justify exchanging the energy integral with the limit.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport QuantumTheory.TwoBand

/-- Contribution of one ordered pair `(source,target)` to the projector-expanded Bastin trace for
one ordered current-direction pair `(μ,ν)`. The reversed current ordering is kept in the same
canonical direction-indexed object. -/
noncomputable def bastinBandPairContribution
    (μ ν : Fin 2) (source target : TwoBand)
    (e v m px py probeEnergy broadening : ℝ) : ℂ :=
  scalarBastinBandPairContribution (bandEnergy source v m px py)
    (bandEnergy target v m px py) probeEnergy broadening
    (bandCurrentBlockTrace μ ν target source e v m px py)
    (bandCurrentBlockTrace ν μ target source e v m px py)

/-- Exchanging the current directions leaves each diagonal band pair unchanged. In-band terms
can be nonzero in the ordered trace, but cancel in the antisymmetric projection. -/
theorem bastinBandPairContribution_diagonal_swap
    (μ ν : Fin 2) (band : TwoBand) (e v m px py probeEnergy broadening : ℝ) :
    bastinBandPairContribution μ ν band band e v m px py probeEnergy broadening =
      bastinBandPairContribution ν μ band band e v m px py probeEnergy broadening := by
  unfold bastinBandPairContribution
  simp only [← bandCurrentBlockTrace_swap μ ν band band e v m px py]

/-- Exact finite-broadening separation into diagonal and interband sectors. -/
theorem regularizedBastinTraceIntegrand_eq_diagonal_add_interband
    (μ ν : Fin 2) (e v m px py probeEnergy broadening : ℝ)
    (hE : energy v m px py ≠ 0) :
    regularizedBastinTraceIntegrand (hamiltonianOperator v m px py)
        (currentOperator μ e v) (currentOperator ν e v) probeEnergy broadening =
      (∑ band : TwoBand, bastinBandPairContribution μ ν band band e v m px py probeEnergy broadening) +
      ∑ band : TwoBand, bastinBandPairContribution μ ν band (oppositeBand band)
        e v m px py probeEnergy broadening := by
  refine (regularizedBastinTraceIntegrand_eq_bandBlockSum _
    (hamiltonianOperator_isSelfAdjoint v m px py) _ (fun b => bandEnergy b v m px py)
    (bandProjectorOperator_completeOrthogonalIdempotents v m px py hE)
    (fun band => hamiltonianOperator_mul_bandProjectorOperator band v m px py hE)
    (currentOperator μ e v) (currentOperator ν e v) probeEnergy broadening).trans ?_
  exact sum_band_pair_eq_diagonal_add_opposite
    (fun s t => bastinBandPairContribution μ ν s t e v m px py probeEnergy broadening)

/-! ## Pointwise zero-broadening limit away from the poles -/

open Filter

/-- Away from the Dirac degeneracy and away from both band energies, the full projector-expanded
Bastin trace tends pointwise to zero as `η → 0`. -/
theorem tendsto_regularizedBastinTraceIntegrand_zero
    (μ ν : Fin 2) (e v m px py probeEnergy : ℝ)
    (hE : energy v m px py ≠ 0)
    (hlower : probeEnergy ≠ bandEnergy .lower v m px py)
    (hupper : probeEnergy ≠ bandEnergy .upper v m px py) :
    Tendsto
      (fun broadening : ℝ =>
        regularizedBastinTraceIntegrand (hamiltonianOperator v m px py)
          (currentOperator μ e v) (currentOperator ν e v) probeEnergy broadening)
      (nhds 0) (nhds 0) := by
  exact QuantumTheory.Transport.tendsto_regularizedBastinTraceIntegrand_zero _
    (hamiltonianOperator_isSelfAdjoint v m px py) _ (fun b => bandEnergy b v m px py)
    (bandProjectorOperator_completeOrthogonalIdempotents v m px py hE)
    (fun band => hamiltonianOperator_mul_bandProjectorOperator band v m px py hE)
    _ _ probeEnergy (by intro band; cases band <;> assumption)

end

end QuantumTheory.Models.MassiveDirac
