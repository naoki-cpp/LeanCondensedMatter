import LeanCondensedMatter.Models.RashbaExchange.Model.OperatorSpectral
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Models.RashbaExchange.Model
import LeanCondensedMatter.Transport.Core.FiniteResponseParameters
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace

set_option linter.style.header false

/-!
# Charge-current operators and spectral current blocks of the Rashba-exchange model

The clean Hamiltonian, velocities, and projectors use `HamiltonianParameters` upstream.
Here `Parameters` attaches the signed charge to the current vertices. The same ordered
projector block supplies the Bastin band pairs and their Berry-curvature comparison.
-/

namespace QuantumTheory.Models.RashbaExchange

noncomputable section

open ContinuousLinearMap
open QuantumTheory.Transport

/-- Clean Hamiltonian parameters together with the common finite continuum response data. -/
structure Parameters extends HamiltonianParameters, QuantumTheory.Transport.FiniteResponseParameters

/-- Retain only the clean Hamiltonian data. -/
instance : Coe Parameters HamiltonianParameters where
  coe params := params.toHamiltonianParameters

/-- Regular finite-response parameters, including positive effective mass. -/
structure Parameters.IsRegular (params : Parameters) : Prop
    extends QuantumTheory.Transport.FiniteResponseParameters.IsRegular params.toFiniteResponseParameters where
  effectiveMass_pos : 0 < params.effectiveMass

/-- Charge-current matrix operator in the convention j_i = q v_i. -/
def currentOperator (params : Parameters) (direction : Fin 2) (px py : ℝ) : InternalSpace.PauliMatrix :=
  (((params.signedCharge : ℝ) : ℂ)) • velocityOperator params direction px py

/-- Bounded charge-current operator consumed by response kernels. -/
noncomputable def currentBoundedOperator
    (params : Parameters) (direction : Fin 2) (px py : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (currentOperator params direction px py)

@[simp] theorem currentBoundedOperator_eq_charge_smul_velocity
    (params : Parameters) (direction : Fin 2) (px py : ℝ) :
    currentBoundedOperator params direction px py =
      (((params.signedCharge : ℝ) : ℂ)) •
        velocityBoundedOperator params direction px py := by
  unfold currentBoundedOperator velocityBoundedOperator currentOperator
  rw [map_smul]

/-- The ordered charge-current trace `Tr[P_target j_measured P_source j_source]`.
The band labels specify the order of the two projectors, independently of the
order of the measured and source current vertices. -/
noncomputable def currentBandBlockTrace
    (params : Parameters) (measured source : Fin 2) (sourceBand targetBand : TwoBand)
    (px py : ℝ) : ℂ :=
  Algebra.projectorBlockTrace (finiteDimensionalOperatorTrace (H := EuclideanSpace ℂ (Fin 2)))
    (bandProjectorOperator params targetBand px py) (currentBoundedOperator params measured px py)
    (bandProjectorOperator params sourceBand px py) (currentBoundedOperator params source px py)

/-- Cyclicity swaps the two band labels together with the current order. -/
theorem currentBandBlockTrace_swap
    (params : Parameters) (μ ν : Fin 2) (s t : TwoBand) (px py : ℝ) :
    currentBandBlockTrace params μ ν s t px py = currentBandBlockTrace params ν μ t s px py :=
  Algebra.projectorBlockTrace_swap _ finiteDimensionalOperatorTrace_mul_comm _ _ _ _

/-- When the Rashba coupling vanishes, each in-plane charge-current vertex is a scalar multiple of
the identity. This is the operator-level degeneracy used by the Hall-response zero theorem. -/
theorem currentBoundedOperator_rashba_zero
    (params : Parameters) (direction : Fin 2) (px py : ℝ)
    (hAlpha : params.rashbaVelocity = 0) :
    currentBoundedOperator params direction px py =
      (((params.signedCharge *
        (if direction = 0 then px / params.effectiveMass else py / params.effectiveMass) : ℝ) : ℂ)) •
        (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  fin_cases direction <;>
    simp [currentBoundedOperator, currentOperator, velocityOperator, hAlpha,
      smul_smul]


end
end QuantumTheory.Models.RashbaExchange
