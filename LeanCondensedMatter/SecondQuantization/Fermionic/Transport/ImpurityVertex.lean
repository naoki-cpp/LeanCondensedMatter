import LeanCondensedMatter.QuantumTheory.Disorder.Finite
import LeanCondensedMatter.QuantumTheory.Disorder.Resolvent
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ImpurityGreen
import LeanCondensedMatter.Transport.Disorder.Born
import LeanCondensedMatter.Transport.Disorder.Ladder
import LeanCondensedMatter.Transport.Disorder.TwoGreenTrace
import LeanCondensedMatter.Transport.Streda.RetardedAdvanced

set_option linter.style.header false

/-!
# First Born vertex from connected Matsubara propagators

Both first-order coefficients use the same static potential. Thermal vacuum
cancellation takes place on each line before the disorder average. The two
fermionic frequencies are independent. The ladder map records the operator
order here, without continuation to real frequencies.
-/

namespace SecondQuantization.Fermionic.Transport

open QuantumTheory QuantumTheory.Transport

variable {Mode H Ω : Type*} [LinearOrder Mode] [Fintype Mode] [Fintype Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (D : FiniteDisorderEnsemble (H := H) (Ω := Ω))
  (U : Matrix Mode Mode ℂ ≃ₐ[ℂ] (H →L[ℂ] H)) (ε : Mode → ℝ) (μ β : ℝ)
  (hclean : U (Matrix.diagonal (fun k => (ε k : ℂ))) =
    D.baseHamiltonian.1 - algebraMap ℂ (H →L[ℂ] H) (μ : ℂ))
  (hβ : 0 < β) (mL mR : ℤ) (J : H →L[ℂ] H)

include hclean

/-- One impurity insertion on each line gives the first Born rung for any
fixed one-body vertex. The full average uses the raw second moment. -/
theorem average_impurityGreen_pair_eq_firstBornRung :
    let ν := fun m : ℤ => (2 * (m : ℝ) + 1) * Real.pi / β
    let L := D.freeGreenOfRegulator μ (ν mL)
    let R := D.freeGreenOfRegulator μ (ν mR)
    D.averagedOperatorInsertion (impurityGreenCoefficient D U ε β hβ mL 1)
      (impurityGreenCoefficient D U ε β hβ mR 1) J =
      L * retardedAdvancedLadderCLM D.secondMoment L R J * R := by
  intro ν L R
  have h (m : ℤ) : impurityGreenCoefficient D U ε β hβ m 1 =
      D.firstDysonInsertionOfRegulator μ (ν m) := by
    rw [impurityGreenCoefficient_eq_dyson D U ε μ β hclean hβ]
    funext ω
    simp only [FiniteDisorderEnsemble.firstDysonInsertionOfRegulator, ν, pow_one, mul_assoc]
  rw [h, h]
  exact (D.firstBornTwoGreenRungOfRegulators_eq_average_firstDyson μ (ν mL) μ (ν mR) J).symm

/-- Subtracting the product of means replaces the raw moment by the
covariance. The free propagators retain the original clean Hamiltonian. -/
theorem connected_impurityGreen_pair_eq_firstBornRung :
    let ν := fun m : ℤ => (2 * (m : ℝ) + 1) * Real.pi / β
    let G := fun m => D.freeGreenOfRegulator μ (ν m)
    D.connectedOperatorInsertion (impurityGreenCoefficient D U ε β hβ mL 1)
      (impurityGreenCoefficient D U ε β hβ mR 1) J =
      G mL * retardedAdvancedLadderCLM D.centered.secondMoment (G mL) (G mR) J * G mR := by
  intro ν G
  have hmean (m : ℤ) : D.average (impurityGreenCoefficient D U ε β hβ m 1) =
      G m * D.meanPotential.1 * G m := by
    rw [impurityGreenCoefficient_eq_dyson D U ε μ β hclean hβ]
    simpa only [pow_one, mul_assoc, FiniteDisorderEnsemble.meanPotential, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.mulLeftRight_apply] using
      (D.map_average (ContinuousLinearMap.mulLeftRight ℂ _ (G m) (G m)).toLinearMap
        (fun ω => (D.impurityPotential ω).1)).symm
  rw [← sub_eq_iff_eq_add'.mpr (D.averagedOperatorInsertion_eq_mean_add_connected _ _ J),
    average_impurityGreen_pair_eq_firstBornRung D U ε μ β hclean hβ, hmean, hmean]
  simp only [retardedAdvancedLadderCLM_apply, D.centered_secondMoment, mul_sub, sub_mul, mul_assoc]
  rfl

/-- The mixed contribution to the two-Green trace with independent measured
and source vertices, e.g. spin current and charge current. -/
theorem average_impurityGreen_pair_trace [FiniteDimensional ℂ H] (X : H →L[ℂ] H) :
    let ν := fun m : ℤ => (2 * (m : ℝ) + 1) * Real.pi / β
    let L := D.freeGreenOfRegulator μ (ν mL)
    let R := D.freeGreenOfRegulator μ (ν mR)
    D.average (fun ω => twoGreenVertexTraceKernel X (impurityGreenCoefficient D U ε β hβ mL 1 ω)
      J (impurityGreenCoefficient D U ε β hβ mR 1 ω)) =
      twoGreenVertexTraceKernel X L (retardedAdvancedLadderCLM D.secondMoment L R J) R := by
  intro ν L R
  rw [← D.trace_averagedOperatorInsertion, average_impurityGreen_pair_eq_firstBornRung D U ε μ β hclean hβ]
  simp only [twoGreenVertexTraceKernel, mul_assoc]
  rfl

end SecondQuantization.Fermionic.Transport
