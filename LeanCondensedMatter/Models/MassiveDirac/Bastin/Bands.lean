import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Transport.Resolvent.Spectral
import Mathlib.Topology.Algebra.GroupWithZero
import LeanCondensedMatter.Models.MassiveDirac.Model.OperatorSpectral
import LeanCondensedMatter.Transport.Streda.FiniteProjectorBastin
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Transport.Streda.InterbandPole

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

open ContinuousLinearMap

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

/-- The regularized Bastin trace expands over all ordered band pairs. At exactly zero regulator
the two resolvents in the kernel coincide; this identity at zero is not the integral limit. -/
theorem regularizedBastinTraceIntegrand_eq_band_sum
    (μ ν : Fin 2) (e v m px py probeEnergy broadening : ℝ)
    (hE : energy v m px py ≠ 0) :
    regularizedBastinTraceIntegrand (hamiltonianOperator v m px py)
        (currentOperator μ e v) (currentOperator ν e v) probeEnergy broadening =
      ∑ source : TwoBand, ∑ target : TwoBand,
        bastinBandPairContribution μ ν source target e v m px py probeEnergy broadening := by
  by_cases hb : broadening = 0
  · subst broadening
    simp only [regularizedBastinTraceIntegrand, regularizedBastinOperatorIntegrand,
      bastinOperatorKernelFromPropagators, bastinBandPairContribution,
      scalarBastinBandPairContribution, scalarSpectralDifferenceCoefficient,
      retardedResolvent, advancedResolvent, spectralResolvent,
      spectralParameter_retarded_ofRegulator, spectralParameter_advanced_ofRegulator,
      neg_zero, sub_self, mul_zero, zero_mul, map_zero, Finset.sum_const_zero]
  let P := fun band : TwoBand => bandProjectorOperator band v m px py
  let E := fun band : TwoBand => bandEnergy band v m px py
  have hP := bandProjectorOperator_completeOrthogonalIdempotents v m px py hE
  rw [QuantumTheory.Transport.regularizedBastinTraceIntegrand_eq_projectorSum
      _ (hamiltonianOperator_isSelfAdjoint v m px py) P E hP.complete
      (fun band => hamiltonianOperator_mul_bandProjectorOperator band v m px py hE)
      _ _ _ _ hb]
  simpa only [P, E, spectralProjectorResolvent, bastinOperatorKernelFromPropagators,
    bastinBandPairContribution, scalarBastinBandPairContribution, bandCurrentBlockTrace,
    scalarSpectralDifferenceCoefficient] using
    (finiteProjectorBastinTrace_eq_band_sum P hP.toOrthogonalIdempotents
      (fun band => scalarResolventCoefficient (spectralParameter .retarded probeEnergy broadening) (E band))
      (fun band => scalarResolventCoefficient (spectralParameter .advanced probeEnergy broadening) (E band))
      (currentOperator μ e v) (currentOperator ν e v))

/-- Exact finite-broadening separation into diagonal and interband sectors. -/
theorem regularizedBastinTraceIntegrand_eq_diagonal_add_interband
    (μ ν : Fin 2) (e v m px py probeEnergy broadening : ℝ)
    (hE : energy v m px py ≠ 0) :
    regularizedBastinTraceIntegrand (hamiltonianOperator v m px py)
        (currentOperator μ e v) (currentOperator ν e v) probeEnergy broadening =
      (∑ band : TwoBand, bastinBandPairContribution μ ν band band e v m px py probeEnergy broadening) +
      ∑ band : TwoBand, bastinBandPairContribution μ ν band (oppositeBand band)
        e v m px py probeEnergy broadening := by
  rw [regularizedBastinTraceIntegrand_eq_band_sum μ ν e v m px py probeEnergy broadening hE]
  exact sum_band_pair_eq_diagonal_add_opposite _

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
  have havoid (band : TwoBand) : probeEnergy ≠ bandEnergy band v m px py := by
    cases band <;> assumption
  simp_rw [regularizedBastinTraceIntegrand_eq_band_sum μ ν e v m px py probeEnergy _ hE]
  have hsum : Tendsto
      (fun broadening : ℝ =>
        ∑ source : TwoBand, ∑ target : TwoBand,
          bastinBandPairContribution μ ν source target e v m px py probeEnergy broadening)
      (nhds 0) (nhds 0) := by
    simpa only [bastinBandPairContribution, Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ (fun (source : TwoBand) _ =>
        tendsto_finsetSum Finset.univ (fun (target : TwoBand) _ =>
          tendsto_scalarBastinBandPairContribution_zero
            (bandEnergy source v m px py) (bandEnergy target v m px py) probeEnergy
            (bandCurrentBlockTrace μ ν target source e v m px py)
            (bandCurrentBlockTrace ν μ target source e v m px py)
            (havoid source) (havoid target))))
  exact hsum

end

end QuantumTheory.Models.MassiveDirac
