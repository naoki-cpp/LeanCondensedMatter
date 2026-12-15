import LeanCondensedMatter.Math.Analysis.Inequalities.FiniteAverage
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Transport.Disorder.TraceBridge
import LeanCondensedMatter.Transport.Disorder.TwoGreen
import Mathlib.Analysis.Normed.Ring.Basic

set_option linter.style.header false

/-!
# Finite-dimensional error bound against a supplied dressed two-Green trace

The exact quenched two-Green trace is compared to a supplied pair of Green operators and a
supplied dressed source vertex. The error is bounded by three distinct nonnegative terms:

1. left one-particle Green mismatch, with the exact right Green operator bounded by |γR|⁻¹;
2. right one-particle Green mismatch;
3. the difference between the exact connected insertion and the supplied vertex dressing.

Unlike the purely algebraic bridge, this yields a quantitative (dimension-explicit) norm bound.
It is conditional on control of the actual approximation residuals: no assertion that the
Born–Dyson or noncrossing-ladder candidates control them follows here. The RA product
in Šipr et al. (arXiv:1909.06066, Eq. (6)) is one choice of signs. Only the right regulator
must be nonzero for the norm estimate; it does not assemble a conductivity or take a DC limit.
-/

namespace QuantumTheory.Transport

noncomputable section

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [FiniteDimensional ℂ H] [Fintype Ω]

namespace FiniteDisorderEnsemble

variable (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))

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
end QuantumTheory.Transport
