import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Transport.Resolvent.Spectral
import LeanCondensedMatter.Models.RashbaExchange.Model.OperatorSpectral
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Models.RashbaExchange.Current
import LeanCondensedMatter.Models.RashbaExchange.Model.Interband
import LeanCondensedMatter.Transport.Streda.FiniteProjectorBastin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-!
# Rashba-exchange Bastin projector blocks and Berry curvature

The finite-broadening Bastin kernel and the clean Berry-curvature layer are connected through the
same gauge-free two-band projectors.  The physical current is `j = q v`, so every interband
current block carries the explicit factor `q²`.
-/

namespace QuantumTheory.Models.RashbaExchange

noncomputable section

open ContinuousLinearMap
open QuantumTheory.Transport QuantumTheory.TwoBand

/-- An opposite-band ordered current block is `q²` times the gauge-independent velocity
force-matrix numerator. -/
theorem currentBandBlockTrace_interband_eq_chargeSq_forceMatrixTraceNumerator
    (params : Parameters) (μ ν : Fin 2) (band : TwoBand) (px py : ℝ) :
    Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := EuclideanSpace ℂ (Fin 2)))
      (bandProjectorOperator params (oppositeBand band) px py) (currentBoundedOperator params μ px py)
      (bandProjectorOperator params band px py) (currentBoundedOperator params ν px py) =
      (((params.signedCharge ^ 2 : ℝ) : ℂ)) *
        Algebra.projectorBlockTrace Matrix.trace
          (bandProjector params (oppositeBand band) px py) (velocityOperator params μ px py)
          (bandProjector params band px py) (velocityOperator params ν px py) := by
  unfold Algebra.projectorBlockTrace bandProjectorOperator currentBoundedOperator currentOperator
  rw [← map_mul, ← map_mul, ← map_mul, finiteDimensionalOperatorTrace_toEuclideanCLM]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, Matrix.trace_smul, smul_eq_mul,
    pow_two, Complex.ofReal_mul]

/-- Normalizing the interband current block by the squared energy gap reproduces `q²` times the
closed Rashba-exchange Berry curvature. -/
theorem two_mul_currentBandBlockTrace_interband_im_div_gap_sq_eq_chargeSq_berryCurvature
    (params : Parameters) (band : TwoBand) (px py : ℝ)
    (hE : spinOrbitEnergy params px py ≠ 0) :
    2 * (Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := EuclideanSpace ℂ (Fin 2)))
      (bandProjectorOperator params (oppositeBand band) px py) (currentBoundedOperator params 0 px py)
      (bandProjectorOperator params band px py) (currentBoundedOperator params 1 px py)).im /
        interbandEnergyGap params band px py ^ 2 =
      params.signedCharge ^ 2 * berryCurvature params band px py := by
  rw [currentBandBlockTrace_interband_eq_chargeSq_forceMatrixTraceNumerator
    params 0 1]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [← forceMatrixBerryCurvature_eq_berryCurvature params band px py hE]
  unfold forceMatrixBerryCurvature
  ring

/-- The antisymmetric imaginary current block for a target band, normalized
by its squared interband gap, is minus signed-charge-squared Berry curvature. -/
theorem interbandBlockDifference_im_div_gap_sq_eq_neg_chargeSq_berryCurvature
    (params : Parameters) (band : TwoBand) (px py : ℝ)
    (hE : spinOrbitEnergy params px py ≠ 0) :
    (Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := EuclideanSpace ℂ (Fin 2)))
      (bandProjectorOperator params band px py) (currentBoundedOperator params 0 px py)
      (bandProjectorOperator params (oppositeBand band) px py) (currentBoundedOperator params 1 px py) -
      Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := EuclideanSpace ℂ (Fin 2)))
        (bandProjectorOperator params band px py) (currentBoundedOperator params 1 px py)
        (bandProjectorOperator params (oppositeBand band) px py) (currentBoundedOperator params 0 px py)).im /
        interbandEnergyGap params band px py ^ 2 =
      -(params.signedCharge ^ 2 * berryCurvature params band px py) := by
  have hband :=
    two_mul_currentBandBlockTrace_interband_im_div_gap_sq_eq_chargeSq_berryCurvature
      params band px py hE
  have hopp :=
    two_mul_currentBandBlockTrace_interband_im_div_gap_sq_eq_chargeSq_berryCurvature
      params (oppositeBand band) px py hE
  simp only [oppositeBand_oppositeBand, interbandEnergyGap_oppositeBand,
    berryCurvature_oppositeBand, neg_sq] at hopp
  rw [Algebra.projectorBlockTrace_swap
      (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := EuclideanSpace ℂ (Fin 2)))
      ContinuousLinearMap.finiteDimensionalOperatorTrace_mul_comm
      (bandProjectorOperator params band px py) (currentBoundedOperator params 1 px py)
      (bandProjectorOperator params (oppositeBand band) px py) (currentBoundedOperator params 0 px py), Complex.sub_im, sub_div]
  rw [mul_div_assoc] at hband hopp
  linarith only [hband, hopp]

/-- Ordered-current kernel of Bonbien–Manchon, Eq. (5) (arXiv:2005.04678), with
projector resolvents at fixed broadening. Exchanging the two directions is a
separate operation, not part of the definition of the x-y entry. -/
noncomputable def projectorBastinOperatorIntegrand
    (params : Parameters) (μ ν : Fin 2) (px py probeEnergy broadening : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  bastinOperatorKernelFromPropagators
    (currentBoundedOperator params μ px py)
    (currentBoundedOperator params ν px py)
    (spectralProjectorResolvent (spectralParameter .retarded probeEnergy broadening)
        (fun band => bandProjectorOperator params band px py)
        (fun band => bandEnergy params band px py))
    (spectralProjectorResolvent (spectralParameter .advanced probeEnergy broadening)
        (fun band => bandProjectorOperator params band px py)
        (fun band => bandEnergy params band px py))

/-- Ordinary trace of the projector-expanded Bastin kernel. -/
noncomputable def projectorBastinTraceIntegrand
    (params : Parameters) (μ ν : Fin 2) (px py probeEnergy broadening : ℝ) : ℂ :=
  finiteDimensionalOperatorTrace
    (projectorBastinOperatorIntegrand params μ ν px py probeEnergy broadening)

/-- At nonzero broadening and away from the band degeneracy, the generic Bastin trace is exactly the
projector-expanded Rashba-exchange expression. -/
theorem regularizedBastinTraceIntegrand_eq_projectorBastinTraceIntegrand
    (params : Parameters) (μ ν : Fin 2) (px py probeEnergy broadening : ℝ)
    (hE : spinOrbitEnergy params px py ≠ 0)
    (hbroadening : broadening ≠ 0) :
    regularizedBastinTraceIntegrand
        (hamiltonianOperator params px py)
        (currentBoundedOperator params μ px py)
        (currentBoundedOperator params ν px py)
        probeEnergy broadening =
      projectorBastinTraceIntegrand params μ ν px py probeEnergy broadening := by
  simpa only [projectorBastinTraceIntegrand,
    projectorBastinOperatorIntegrand, bastinOperatorKernelFromPropagators,
    spectralProjectorResolvent] using
    (QuantumTheory.Transport.regularizedBastinTraceIntegrand_eq_projectorSum
      (hamiltonianOperator params px py) (hamiltonianOperator_isSelfAdjoint params px py)
      (fun band : TwoBand => bandProjectorOperator params band px py)
      (fun band : TwoBand => bandEnergy params band px py)
      (bandProjectorOperator_completeOrthogonalIdempotents params px py hE).complete
      (fun band : TwoBand => hamiltonianOperator_mul_bandProjectorOperator params band px py hE)
      (currentBoundedOperator params μ px py) (currentBoundedOperator params ν px py)
      probeEnergy broadening hbroadening)

end

end QuantumTheory.Models.RashbaExchange
