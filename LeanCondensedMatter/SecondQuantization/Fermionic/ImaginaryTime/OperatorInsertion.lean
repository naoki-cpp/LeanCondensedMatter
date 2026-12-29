import LeanCondensedMatter.SecondQuantization.Common.Algebra.LadderExchange
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.TimeOrdering
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.LadderProduct
import LeanCondensedMatter.Math.Algebra.QCommutator
import LeanCondensedMatter.Math.Algebra.ConnectedCorrelation
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationFieldEquivalence
import Mathlib.LinearAlgebra.Multilinear.Basic
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ImaginaryTimeEvolution

set_option linter.style.header false

/-!
# Fermionic operator insertions in imaginary time

This module connects the fermionic insertion labels to free imaginary-time evolved creation and
annihilation operators. It defines time ordering and the scalar exchange and evolution laws for time-labelled operators.

For `τ < τ'`, reordering two odd operator insertions uses `-1` in the symmetric ordering prescription.
-/

namespace SecondQuantization
namespace Fermionic

variable {Mode : Type*} [LinearOrder Mode]

/-- Evaluate a ladder label at its imaginary time. -/
noncomputable def evolvedLadderOperator (ε : Mode → ℝ)
    (insertion : ℝ × Common.LadderLabel Mode) : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  imaginaryTimeEvolve ε insertion.1 (insertion.2.ladderOperator create annihilate)

@[simp]
theorem evolvedLadderOperator_annihilation (ε : Mode → ℝ) (τ : ℝ) (i : Mode) :
    evolvedLadderOperator ε ⟨τ, .annihilation i⟩ = imaginaryTimeEvolve ε τ (annihilate i) :=
  rfl

@[simp]
theorem evolvedLadderOperator_creation (ε : Mode → ℝ) (τ : ℝ) (i : Mode) :
    evolvedLadderOperator ε ⟨τ, .creation i⟩ = imaginaryTimeEvolve ε τ (create i) :=
  rfl

/-- Total physical-to-effective-dispersion scalar of a finite family of operator insertions. -/
noncomputable def insertionChemicalPotentialFactor {ι : Type*} [Fintype ι]
    (μ : ℝ) (labels : ι → Common.LadderLabel Mode) (times : ι → ℝ) : ℂ :=
  ∏ i, Common.ladderChemicalPotentialFactor μ (times i) (labels i)

/-- A uniform energy shift contributes the scalar of the operator's particle-number charge. -/
theorem evolvedLadderOperator_eq_shiftedDispersion
    (ε : Mode → ℝ) (μ τ : ℝ) (label : Common.LadderLabel Mode) :
    evolvedLadderOperator ε ⟨τ, label⟩ =
      Common.ladderChemicalPotentialFactor μ τ label •
        evolvedLadderOperator (fun k => ε k - μ) ⟨τ, label⟩ := by
  cases label <;>
    simp only [Common.ladderChemicalPotentialFactor, Common.LadderLabel.energyShift,
      Complex.ofReal_neg, mul_neg, ← neg_mul, evolvedLadderOperator_annihilation,
      evolvedLadderOperator_creation, imaginaryTimeEvolve_annihilate, imaginaryTimeEvolve_create,
      smul_smul, ← Complex.exp_add, Complex.ofReal_sub, mul_sub, add_sub_cancel]

/-- One operator insertion or one full number-conserving interaction-picture vertex. -/
noncomputable def vertexEventOperator {E n k : ℕ}
    (ε : Mode → ℝ)
    (externalLabel : Fin (2 * E) → Common.LadderLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → Common.NumberConservingVertexLabel Mode k) (σ : Fin n → ℝ) :
    (Fin (2 * E) ⊕ Fin n) →
      OccupationFock Mode →ₗ[ℂ] OccupationFock Mode
  | .inl e => evolvedLadderOperator ε ⟨externalTime e, externalLabel e⟩
  | .inr v => Common.interactionPicture (fermionEnergy ε) (Common.ladderProduct create annihilate (List.ofFn (q v).localLeg)) (σ v)

/-- Time ordering of two odd operators with the symmetric equal-time prescription. -/
noncomputable def symmetricTimeOrderedInsertions (ε : Mode → ℝ)
    (A B : Common.LadderLabel Mode) (τA τB : ℝ) :
    OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  Common.symmetricTimeOrderedProduct (-1) τA τB
    (evolvedLadderOperator ε ⟨τA, A⟩) (evolvedLadderOperator ε ⟨τB, B⟩)

/-- The scalar coefficient in the zeta-commutator of two evolved operators. -/
noncomputable def evolvedLadderBracketCoeff (ε : Mode → ℝ)
    (A B : ℝ × Common.LadderLabel Mode) : ℂ :=
  Complex.exp (((A.1 * Common.LadderLabel.energyShift ε A.2 : ℝ) : ℂ)) *
    Complex.exp (((B.1 * Common.LadderLabel.energyShift ε B.2 : ℝ) : ℂ)) *
    Common.LadderLabel.exchangeValue Common.Statistics.fermion A.2 B.2

/-- A time-labelled operator has the expected scalar-times-bare normal form. -/
theorem evolvedLadderOperator_eq_smul (ε : Mode → ℝ) (insertion : ℝ × Common.LadderLabel Mode) :
    evolvedLadderOperator ε insertion =
      Complex.exp (((insertion.1 * Common.LadderLabel.energyShift ε insertion.2 : ℝ) : ℂ)) •
        insertion.2.ladderOperator create annihilate := by
  simpa only [evolvedLadderOperator, imaginaryTimeEvolve, Complex.ofReal_mul] using
    Common.heisenbergEvolve_ladderOperator
      (Common.heisenbergEvolve (Common.diagonalEvolutionEquiv (fermionEnergy ε)) insertion.1)
      ε create annihilate insertion.1 insertion.2
      (imaginaryTimeEvolve_create ε insertion.1) (imaginaryTimeEvolve_annihilate ε insertion.1)

/-- Two evolved operators satisfy the scalar zeta-commutator hypothesis. -/
theorem qCommutator_evolvedLadderOperator (ε : Mode → ℝ)
    (A B : ℝ × Common.LadderLabel Mode) :
    ScalarExchange.qCommutator ((Common.Statistics.fermion.zetaInt : ℤ) : ℂ)
        (evolvedLadderOperator ε A) (evolvedLadderOperator ε B) =
      evolvedLadderBracketCoeff ε A B •
        (LinearMap.id : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) := by
  rw [evolvedLadderOperator_eq_smul, evolvedLadderOperator_eq_smul,
    LinearMap.map_smul₂, map_smul, smul_smul]
  erw [exchangeAlgebra.qCommutator_ladderOperator A.2 B.2,
    smul_smul, evolvedLadderBracketCoeff, Module.End.one_eq_id]

/-- A operator evolved with physical dispersion `ε` remains an eigenoperator of the
Gibbs/KMS evolution at thermal dispersion `ξ`. The physical time coordinate is unchanged;
only the KMS eigenvalue shift uses `ξ`. -/
theorem heisenbergEvolve_evolvedLadderOperator (ε ξ : Mode → ℝ) (β : ℝ)
    (insertion : ℝ × Common.LadderLabel Mode) :
    Common.heisenbergEvolve (Common.diagonalEvolutionEquiv (fermionEnergy ξ)) (-β) (evolvedLadderOperator ε insertion) =
      Complex.exp (((Common.LadderLabel.energyShift ξ insertion.2 * (-β) : ℝ) : ℂ)) •
        evolvedLadderOperator ε insertion := by
  have hbare :
      Common.heisenbergEvolve (Common.diagonalEvolutionEquiv (fermionEnergy ξ)) (-β)
          (insertion.2.ladderOperator create annihilate) =
        Complex.exp (((Common.LadderLabel.energyShift ξ insertion.2 * (-β) : ℝ) : ℂ)) •
          insertion.2.ladderOperator create annihilate := by
    simpa only [evolvedLadderOperator, imaginaryTimeEvolve,
      mul_comm (-β) (Common.LadderLabel.energyShift ξ insertion.2)] using
      (evolvedLadderOperator_eq_smul ξ ⟨-β, insertion.2⟩)
  rw [evolvedLadderOperator_eq_smul, map_smul, hbare, smul_comm]

section OneBody

variable [Fintype Mode]

open AlgebraicFock (occupationDgamma)

/-- Free evolution of a finite one-particle matrix lifted by additive second quantization. -/
theorem imaginaryTimeEvolve_occupationDgamma_eq_sum (ε : Mode → ℝ) (τ : ℝ)
    (kernel : Mode → Mode → ℂ) :
    imaginaryTimeEvolve ε τ (occupationDgamma kernel) =
      ∑ i : Mode, ∑ j : Mode, kernel i j •
        (evolvedLadderOperator ε ⟨τ, .creation i⟩ * evolvedLadderOperator ε ⟨τ, .annihilation j⟩) := by
  rw [AlgebraicFock.occupationDgamma_eq_sum]
  simp only [imaginaryTimeEvolve, evolvedLadderOperator_creation,
    evolvedLadderOperator_annihilation, map_sum, map_smul, map_mul]

/-- Multiplying two finite bilinear observable insertions is exactly a sum
over four elementary fermionic operator insertions, with the order
inside each composite observable kept fixed. No four-point connectedness or
vacuum-bubble cancellation is claimed. -/
private theorem imaginaryTimeEvolve_occupationDgamma_mul_eq_four_ladders
    (ε : Mode → ℝ) (τ τ' : ℝ)
    (leftKernel rightKernel : Mode → Mode → ℂ) :
    (imaginaryTimeEvolve ε τ (occupationDgamma leftKernel) * imaginaryTimeEvolve ε τ' (occupationDgamma rightKernel)) =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        (leftKernel i j * rightKernel k l) •
          (((evolvedLadderOperator ε ⟨τ, .creation i⟩ * evolvedLadderOperator ε ⟨τ, .annihilation j⟩) * (evolvedLadderOperator ε ⟨τ', .creation k⟩ * evolvedLadderOperator ε ⟨τ', .annihilation l⟩))) := by
  simp only [imaginaryTimeEvolve_occupationDgamma_eq_sum]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]

/-- Time ordering is bilinear and exchanging two pairs of odd operators has positive sign
(Kugler, Lee and von Delft, arXiv:2101.00707, Eqs. (17), (32)–(34), for distinct times).
The symmetric tie is a separate prescription. The order inside each pair stays fixed. -/
theorem symmetricTimeOrderedProduct_occupationDgamma_eq_four_ladders
    (ε : Mode → ℝ) (leftKernel rightKernel : Mode → Mode → ℂ) (τ τ' : ℝ) :
    Common.symmetricTimeOrderedProduct 1 τ τ' (imaginaryTimeEvolve ε τ (occupationDgamma leftKernel))
        (imaginaryTimeEvolve ε τ' (occupationDgamma rightKernel)) =
      ∑ i, ∑ j, ∑ k, ∑ l, (leftKernel i j * rightKernel k l) •
        Common.symmetricTimeOrderedProduct 1 τ τ'
          (evolvedLadderOperator ε ⟨τ, .creation i⟩ * evolvedLadderOperator ε ⟨τ, .annihilation j⟩)
          (evolvedLadderOperator ε ⟨τ', .creation k⟩ * evolvedLadderOperator ε ⟨τ', .annihilation l⟩) := by
  simp only [imaginaryTimeEvolve_occupationDgamma_eq_sum]
  simp_rw [LinearMap.map_sum₂, LinearMap.map_smul₂, map_sum,
    map_smul, Finset.smul_sum, smul_smul]

/-- The connected two-observable subtraction is a four-point sum with only the
**disconnected observable-vertex product** removed. Wick contractions joining the
composite observable vertices survive even if four elementary operator legs are not
one cumulant component. No Wick assumption is used. -/
theorem connectedCorrelation_occupationDgamma_eq_four_ladders
    (ε : Mode → ℝ) (τ τ' : ℝ)
    (expectation : (OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) →ₗ[ℂ] ℂ)
    (leftKernel rightKernel : Mode → Mode → ℂ) :
    connectedCorrelation expectation
        (imaginaryTimeEvolve ε τ (occupationDgamma leftKernel))
        (imaginaryTimeEvolve ε τ' (occupationDgamma rightKernel)) =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        (leftKernel i j * rightKernel k l) *
          (expectation
              (((evolvedLadderOperator ε ⟨τ, .creation i⟩ * evolvedLadderOperator ε ⟨τ, .annihilation j⟩) * (evolvedLadderOperator ε ⟨τ', .creation k⟩ * evolvedLadderOperator ε ⟨τ', .annihilation l⟩))) -
            expectation
                ((evolvedLadderOperator ε ⟨τ, .creation i⟩ * evolvedLadderOperator ε ⟨τ, .annihilation j⟩)) *
              expectation
                ((evolvedLadderOperator ε ⟨τ', .creation k⟩ * evolvedLadderOperator ε ⟨τ', .annihilation l⟩))) := by
  unfold connectedCorrelation
  rw [imaginaryTimeEvolve_occupationDgamma_mul_eq_four_ladders]
  simp only [imaginaryTimeEvolve_occupationDgamma_eq_sum, map_sum, map_smul, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  exact mul_mul_mul_comm _ _ _ _

end OneBody

end Fermionic
end SecondQuantization
