import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Transport.Resolvent.Spectral
import Mathlib.Topology.Algebra.GroupWithZero
import LeanCondensedMatter.Models.MassiveDirac.Bastin.Berry
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Transport.Streda.InterbandPole

set_option linter.style.header false

/-!
# Massive-Dirac Bastin band-block decomposition

The finite-broadening Bastin trace is expanded as a finite sum over ordered band pairs using
gauge-independent spectral projectors, their resolvents, and ordered current band blocks.

The Bastin band-pair contributions remain direction-indexed. The concrete Hall trace specializes
them to `(x,y)` only when assembling the diagonal and interband sectors. In particular, no
finite-broadening diagonal term is discarded. The two interband traces connect to `e²` times the
clean Berry curvature downstream.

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
    (Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := DiracHilbert))
      (bandProjectorOperator target v m px py) (currentOperator μ e v)
      (bandProjectorOperator source v m px py) (currentOperator ν e v))
    (Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := DiracHilbert))
      (bandProjectorOperator target v m px py) (currentOperator ν e v)
      (bandProjectorOperator source v m px py) (currentOperator μ e v))

/-- Diagonal/intraband part of the finite-broadening projector Hall trace. -/
noncomputable def diagonalBastinTraceContribution
    (e v m px py probeEnergy broadening : ℝ) : ℂ :=
  ∑ band : TwoBand,
    bastinBandPairContribution 0 1 band band e v m px py probeEnergy broadening

/-- Interband part of the finite-broadening projector Hall trace. -/
noncomputable def interbandBastinTraceContribution
    (e v m px py probeEnergy broadening : ℝ) : ℂ :=
  ∑ band : TwoBand,
    bastinBandPairContribution 0 1 band (oppositeBand band)
      e v m px py probeEnergy broadening

/-- The full projector Bastin Hall trace is the finite sum over all ordered band pairs. -/
theorem projectorBastinTraceIntegrand_eq_band_sum
    (e v m px py probeEnergy broadening : ℝ)
    (hE : energy v m px py ≠ 0) :
    projectorBastinTraceIntegrand e v m px py probeEnergy broadening =
      ∑ source : TwoBand, ∑ target : TwoBand,
        bastinBandPairContribution 0 1 source target e v m px py probeEnergy broadening := by
  unfold projectorBastinTraceIntegrand
  dsimp only [projectorBastinOperatorIntegrand, bastinOperatorKernelFromPropagators]
  unfold spectralProjectorResolvent
  simpa only [bastinBandPairContribution, scalarBastinBandPairContribution, Algebra.projectorBlockTrace,
    scalarSpectralDifferenceCoefficient] using
    (finiteProjectorBastinTrace_eq_band_sum
      (P := fun band : TwoBand => bandProjectorOperator band v m px py)
      (bandProjectorOperator_completeOrthogonalIdempotents v m px py hE).toOrthogonalIdempotents
      (fun band : TwoBand =>
        scalarResolventCoefficient
          (spectralParameter .retarded probeEnergy broadening)
          (bandEnergy band v m px py))
      (fun band : TwoBand =>
        scalarResolventCoefficient
          (spectralParameter .advanced probeEnergy broadening)
          (bandEnergy band v m px py))
      (currentOperator 0 e v) (currentOperator 1 e v))

/-- Exact finite-broadening separation into diagonal and interband sectors. -/
theorem projectorBastinTraceIntegrand_eq_diagonal_add_interband
    (e v m px py probeEnergy broadening : ℝ)
    (hE : energy v m px py ≠ 0) :
    projectorBastinTraceIntegrand e v m px py probeEnergy broadening =
      diagonalBastinTraceContribution e v m px py probeEnergy broadening +
        interbandBastinTraceContribution e v m px py probeEnergy broadening := by
  rw [projectorBastinTraceIntegrand_eq_band_sum e v m px py probeEnergy broadening hE]
  exact sum_band_pair_eq_diagonal_add_opposite _

/-- Combining the generic Bastin bridge with the band decomposition gives the same diagonal plus
interband split directly for the repository's regularized Bastin Hall trace. -/
theorem regularizedBastinTraceIntegrand_eq_diagonal_add_interband
    (e v m px py probeEnergy broadening : ℝ)
    (hE : energy v m px py ≠ 0) (hbroadening : 0 < broadening) :
    regularizedBastinTraceIntegrand
        (hamiltonianOperator v m px py)
        (currentOperator 0 e v) (currentOperator 1 e v) probeEnergy broadening =
      diagonalBastinTraceContribution e v m px py probeEnergy broadening +
        interbandBastinTraceContribution e v m px py probeEnergy broadening := by
  rw [regularizedBastinTraceIntegrand_eq_projectorBastinTraceIntegrand
    e v m px py probeEnergy broadening hE (ne_of_gt hbroadening)]
  exact projectorBastinTraceIntegrand_eq_diagonal_add_interband
    e v m px py probeEnergy broadening hE


/-! ## Pointwise zero-broadening limit away from the poles -/

open Filter

/-- Away from the Dirac degeneracy and away from both band energies, the full projector-expanded
Bastin trace tends pointwise to zero as `η → 0`. -/
theorem tendsto_projectorBastinTraceIntegrand_zero
    (e v m px py probeEnergy : ℝ)
    (hE : energy v m px py ≠ 0)
    (hlower : probeEnergy ≠ bandEnergy .lower v m px py)
    (hupper : probeEnergy ≠ bandEnergy .upper v m px py) :
    Tendsto
      (fun broadening : ℝ =>
        projectorBastinTraceIntegrand e v m px py probeEnergy broadening)
      (nhds 0) (nhds 0) := by
  have havoid (band : TwoBand) : probeEnergy ≠ bandEnergy band v m px py := by
    cases band <;> assumption
  have hsum : Tendsto
      (fun broadening : ℝ =>
        ∑ source : TwoBand, ∑ target : TwoBand,
          bastinBandPairContribution 0 1 source target e v m px py probeEnergy broadening)
      (nhds 0) (nhds 0) := by
    simpa only [bastinBandPairContribution, Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ (fun (source : TwoBand) _ =>
        tendsto_finsetSum Finset.univ (fun (target : TwoBand) _ =>
          tendsto_scalarBastinBandPairContribution_zero
            (bandEnergy source v m px py) (bandEnergy target v m px py) probeEnergy
            (Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := DiracHilbert))
              (bandProjectorOperator target v m px py) (currentOperator 0 e v)
              (bandProjectorOperator source v m px py) (currentOperator 1 e v))
            (Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := DiracHilbert))
              (bandProjectorOperator target v m px py) (currentOperator 1 e v)
              (bandProjectorOperator source v m px py) (currentOperator 0 e v))
            (havoid source) (havoid target))))
  refine hsum.congr' ?_
  filter_upwards with broadening
  exact (projectorBastinTraceIntegrand_eq_band_sum
    e v m px py probeEnergy broadening hE).symm

end

end QuantumTheory.Models.MassiveDirac
