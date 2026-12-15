import LeanCondensedMatter.Math.Analysis.Inequalities.FiniteAverage
import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Transport.Disorder.Resolvent
import LeanCondensedMatter.Transport.Disorder.TwoGreen
import LeanCondensedMatter.Transport.Streda.RetardedAdvanced
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Abel

set_option linter.style.header false

/-!
# Two-Green current traces in a finite disorder ensemble

For fixed vertices `K, J`, averaging `Tr(K Gᴸ J Gᴿ)` before factorization retains the connected
insertion of [Šipr et al., Eq. (6)](https://arxiv.org/pdf/1909.06066#page=2) in the RA case.
For independent nonzero signed regulators and `‖Vω‖ ≤ M`, the mean-product error is bounded by
`dim(H) ‖K‖ ‖J‖ M² / (|γL|² |γR|²)`.

Against supplied propagators `P, Q` and vertex `Γ`, the bound instead uses both one-particle
mismatches and the connected insertion minus `P (Γ − J) Q`. Only the right regulator must
be nonzero here. Neither estimate combines the RA and same-side products in Eq. (2),
derives the coherent potential approximation, or takes a DC limit.
-/

namespace QuantumTheory
namespace Transport

open scoped BigOperators

noncomputable section

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [FiniteDimensional ℂ H] [Fintype Ω]

namespace FiniteDisorderEnsemble

variable (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))

/-- Average of the canonical two-Green trace kernel equals the trace of the canonical exact
two-operator insertion. This is valid for arbitrary operator families and a fixed source vertex. -/
theorem average_twoGreenVertexTraceKernel_eq_trace_insertion
    (measuredVertex sourceVertex : H →L[ℂ] H)
    (left right : Ω → H →L[ℂ] H) :
    ensemble.average (fun ω =>
        twoGreenVertexTraceKernel measuredVertex (left ω) sourceVertex (right ω)) =
      ContinuousLinearMap.finiteDimensionalOperatorTrace
        (measuredVertex * ensemble.averagedOperatorInsertion left right sourceVertex) := by
  simpa [twoGreenVertexTraceKernel, averagedOperatorInsertion, FiniteDisorderEnsemble.average,
    LinearMap.finiteWeightedAverage, mul_assoc] using
    (LinearMap.map_finiteWeightedSum (fun ω => (ensemble.probability ω : ℂ))
      ((ContinuousLinearMap.finiteDimensionalOperatorTrace (H := H)).toLinearMap.comp
        ((LinearMap.mul ℂ (H →L[ℂ] H)) measuredVertex))
      (fun ω => left ω * sourceVertex * right ω)).symm

/-- Exact ensemble average of the supplied two-Green Středa trace block. It is not a
conductivity and does not discard same-side or sea response terms. -/
noncomputable def averagedTwoGreenVertexTraceKernelOfRegulators
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (measuredVertex sourceVertex : H →L[ℂ] H) : ℂ :=
  ensemble.average (fun ω =>
    twoGreenVertexTraceKernel measuredVertex
      (ensemble.configurationGreenOfRegulator energyLeft regulatorLeft ω)
      sourceVertex
      (ensemble.configurationGreenOfRegulator energyRight regulatorRight ω))

/-- Exact decomposition of the averaged two-Green trace into the trace of mean Green operators
and the trace of the connected disorder insertion, with noncommutative operator order intact.
The retarded/advanced channel is obtained by supplying the corresponding signed regulators. -/
theorem averagedTwoGreenVertexTraceKernelOfRegulators_eq_mean_add_connected
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (measuredVertex sourceVertex : H →L[ℂ] H) :
    ensemble.averagedTwoGreenVertexTraceKernelOfRegulators
        energyLeft regulatorLeft energyRight regulatorRight measuredVertex sourceVertex =
      twoGreenVertexTraceKernel measuredVertex
        (ensemble.averagedGreenOfRegulator energyLeft regulatorLeft)
        sourceVertex
        (ensemble.averagedGreenOfRegulator energyRight regulatorRight) +
      ContinuousLinearMap.finiteDimensionalOperatorTrace
        (measuredVertex * ensemble.connectedTwoGreenInsertionOfRegulators
          energyLeft regulatorLeft energyRight regulatorRight sourceVertex) := by
  unfold averagedTwoGreenVertexTraceKernelOfRegulators
  rw [ensemble.average_twoGreenVertexTraceKernel_eq_trace_insertion measuredVertex sourceVertex
    (ensemble.configurationGreenOfRegulator energyLeft regulatorLeft)
    (ensemble.configurationGreenOfRegulator energyRight regulatorRight),
    ensemble.averagedOperatorInsertion_eq_mean_add_connected]
  simp only [mul_add, map_add, twoGreenVertexTraceKernel, mul_assoc, averagedGreenOfRegulator,
    connectedTwoGreenInsertionOfRegulators]

/-- Exact deviation of an averaged two-Green trace from a supplied dressed-vertex trace.
The three terms inside the trace respectively measure the left and right one-particle Green
mismatches and the connected vertex remainder. No equality between an exact disorder average
and a noncrossing or SCBA approximation is assumed. -/
theorem averagedTwoGreenVertexTraceKernelOfRegulators_sub_dressed_eq
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (measuredVertex bareSourceVertex : H →L[ℂ] H)
    (suppliedLeftGreen dressedSourceVertex suppliedRightGreen : H →L[ℂ] H) :
    ensemble.averagedTwoGreenVertexTraceKernelOfRegulators
        energyLeft regulatorLeft energyRight regulatorRight
        measuredVertex bareSourceVertex -
      twoGreenVertexTraceKernel
        measuredVertex suppliedLeftGreen dressedSourceVertex suppliedRightGreen =
      ContinuousLinearMap.finiteDimensionalOperatorTrace
        (measuredVertex *
          ((ensemble.averagedGreenOfRegulator energyLeft regulatorLeft -
              suppliedLeftGreen) * bareSourceVertex *
              ensemble.averagedGreenOfRegulator energyRight regulatorRight +
            suppliedLeftGreen * bareSourceVertex *
              (ensemble.averagedGreenOfRegulator energyRight regulatorRight -
                suppliedRightGreen) +
            ensemble.connectedTwoGreenInsertionOfRegulators
              energyLeft regulatorLeft energyRight regulatorRight bareSourceVertex -
            suppliedLeftGreen * (dressedSourceVertex - bareSourceVertex) *
              suppliedRightGreen)) := by
  rw [ensemble.averagedTwoGreenVertexTraceKernelOfRegulators_eq_mean_add_connected]
  simp only [twoGreenVertexTraceKernel, mul_add, mul_sub, sub_mul, mul_assoc, map_add, map_sub]
  abel

/-- The exact disorder-connected contribution to an averaged finite-dimensional two-Green
current trace is second order in a uniform impurity bound at fixed nonzero regulators.
The Hilbert-space dimension factor is explicit; no ladder approximation is assumed. -/
theorem norm_averagedTwoGreenTrace_sub_meanProduct_le_uniformPotential_sq
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (hregLeft : regulatorLeft ≠ 0) (hregRight : regulatorRight ≠ 0)
    (measuredVertex sourceVertex : H →L[ℂ] H)
    (potentialBound : ℝ)
    (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ potentialBound) :
    ‖ensemble.averagedTwoGreenVertexTraceKernelOfRegulators
        energyLeft regulatorLeft energyRight regulatorRight measuredVertex sourceVertex -
      twoGreenVertexTraceKernel measuredVertex
        (ensemble.averagedGreenOfRegulator energyLeft regulatorLeft)
        sourceVertex (ensemble.averagedGreenOfRegulator energyRight regulatorRight)‖ ≤
      ((Module.finrank ℂ H : ℝ) * ‖measuredVertex‖) *
        (((|regulatorLeft|⁻¹) ^ 2 * potentialBound) * ‖sourceVertex‖ *
          ((|regulatorRight|⁻¹) ^ 2 * potentialBound)) := by
  rw [ensemble.averagedTwoGreenVertexTraceKernelOfRegulators_eq_mean_add_connected,
    add_sub_cancel_left]
  exact (ContinuousLinearMap.norm_finiteDimensionalOperatorTrace_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left
      (ensemble.norm_connectedTwoGreenInsertion_le_uniformPotential_sq
        energyLeft regulatorLeft energyRight regulatorRight hregLeft hregRight
        sourceVertex potentialBound hpotential)
      (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))

/-- Explicit residual-norm stability of the finite-dimensional two-Green trace against
arbitrary supplied propagators and a dressed source vertex. This bounds the *actual*
connected-vertex mismatch, not the connected insertion alone. -/
theorem norm_averagedTwoGreenTrace_sub_dressed_le_residuals
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (hregRight : regulatorRight ≠ 0)
    (measuredVertex bareSourceVertex : H →L[ℂ] H)
    (suppliedLeftGreen dressedSourceVertex suppliedRightGreen : H →L[ℂ] H) :
    ‖ensemble.averagedTwoGreenVertexTraceKernelOfRegulators
        energyLeft regulatorLeft energyRight regulatorRight
        measuredVertex bareSourceVertex -
      twoGreenVertexTraceKernel
        measuredVertex suppliedLeftGreen dressedSourceVertex suppliedRightGreen‖ ≤
      ((Module.finrank ℂ H : ℝ) * ‖measuredVertex‖) *
        (‖ensemble.averagedGreenOfRegulator energyLeft regulatorLeft -
              suppliedLeftGreen‖ * ‖bareSourceVertex‖ * |regulatorRight|⁻¹ +
          ‖suppliedLeftGreen‖ * ‖bareSourceVertex‖ *
            ‖ensemble.averagedGreenOfRegulator energyRight regulatorRight -
              suppliedRightGreen‖ +
          ‖ensemble.connectedTwoGreenInsertionOfRegulators
                energyLeft regulatorLeft energyRight regulatorRight bareSourceVertex -
              suppliedLeftGreen * (dressedSourceVertex - bareSourceVertex) *
                suppliedRightGreen‖) := by
  let meanR := ensemble.averagedGreenOfRegulator energyRight regulatorRight
  have hmeanR : ‖meanR‖ ≤ |regulatorRight|⁻¹ := by
    unfold meanR averagedGreenOfRegulator
    refine LinearMap.norm_finiteWeightedAverage_le_of_forall ensemble.probability
      ensemble.probability_nonneg ensemble.probability_sum _ _ fun ω => ?_
    exact norm_resolvent_spectralParameterOfRegulator_le
      (ensemble.configurationHamiltonian ω).1
      (ensemble.configurationHamiltonian ω).2 energyRight regulatorRight hregRight
  rw [ensemble.averagedTwoGreenVertexTraceKernelOfRegulators_sub_dressed_eq, add_sub_assoc]
  refine (ContinuousLinearMap.norm_finiteDimensionalOperatorTrace_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))
  exact norm_add_le_of_le (norm_add_le_of_le
    (norm_mul_le_of_le (norm_mul_le _ _) hmeanR) norm_mul₃_le) le_rfl

end FiniteDisorderEnsemble

end
end Transport
end QuantumTheory
