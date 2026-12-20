import LeanCondensedMatter.SecondQuantization.Common.Algebra.LadderExchange
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.TimeOrdering
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.FieldProduct
import LeanCondensedMatter.Math.Algebra.QCommutator
import LeanCondensedMatter.Math.Algebra.ConnectedCorrelation
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationFieldEquivalence
import Mathlib.LinearAlgebra.Multilinear.Basic
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ImaginaryTimeEvolution

set_option linter.style.header false

/-!
# Fermionic external fields in imaginary time

This module connects the fermionic external-field labels to free imaginary-time evolved creation and
annihilation operators. It defines time ordering and the scalar exchange and evolution laws for time-labelled fields.

For `τ < τ'`, reordering two odd external fields uses `-1` in the symmetric ordering prescription.
-/

namespace SecondQuantization
namespace Fermionic

variable {Mode : Type*} [LinearOrder Mode]

/-- The imaginary-time evolved operator represented by an external field label. -/
noncomputable def externalFieldOperator (ε : Mode → ℝ) (τ : ℝ) :
    Common.FieldLabel Mode → OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  fun label => imaginaryTimeEvolve ε τ (label.ladderOperator create annihilate)

@[simp]
theorem externalFieldOperator_annihilation (ε : Mode → ℝ) (τ : ℝ) (i : Mode) :
    externalFieldOperator ε τ (.annihilation i) = imaginaryTimeEvolve ε τ (annihilate i) :=
  rfl

@[simp]
theorem externalFieldOperator_creation (ε : Mode → ℝ) (τ : ℝ) (i : Mode) :
    externalFieldOperator ε τ (.creation i) = imaginaryTimeEvolve ε τ (create i) :=
  rfl

/-- Scalar relating the physical dispersion to the dispersion shifted by μ for one
charged external field. -/
noncomputable def externalFieldChemicalPotentialFactor (μ τ : ℝ) :
    Common.FieldLabel Mode → ℂ
  | .annihilation _ => Complex.exp (-(τ : ℂ) * (μ : ℂ))
  | .creation _ => Complex.exp ((τ : ℂ) * (μ : ℂ))

/-- Total physical-to-effective-dispersion scalar of a finite family of external fields. -/
noncomputable def externalFieldFamilyChemicalPotentialFactor {ι : Type*} [Fintype ι]
    (μ : ℝ) (labels : ι → Common.FieldLabel Mode) (times : ι → ℝ) : ℂ :=
  ∏ i, externalFieldChemicalPotentialFactor μ (times i) (labels i)

/-- A uniform energy shift contributes the scalar of the field's particle-number charge. -/
theorem externalFieldOperator_eq_shiftedDispersion
    (ε : Mode → ℝ) (μ τ : ℝ) (label : Common.FieldLabel Mode) :
    externalFieldOperator ε τ label =
      externalFieldChemicalPotentialFactor μ τ label •
        externalFieldOperator (fun k => ε k - μ) τ label := by
  cases label <;>
    simp only [externalFieldChemicalPotentialFactor, externalFieldOperator_annihilation,
      externalFieldOperator_creation, imaginaryTimeEvolve_annihilate, imaginaryTimeEvolve_create,
      smul_smul, ← Complex.exp_add, Complex.ofReal_sub, mul_sub, add_sub_cancel]

/-- One external field or one full number-conserving interaction-picture vertex. -/
noncomputable def vertexEventOperator {E n k : ℕ}
    (ε : Mode → ℝ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → Common.NumberConservingVertexLabel Mode k) (σ : Fin n → ℝ) :
    (Fin (2 * E) ⊕ Fin n) →
      OccupationFock Mode →ₗ[ℂ] OccupationFock Mode
  | .inl e => externalFieldOperator ε (externalTime e) (externalLabel e)
  | .inr v => Common.interactionPicture (fermionEnergy ε) (Common.fieldVertexOperator create annihilate Common.NumberConservingVertexLabel.localLeg (q v)) (σ v)

/-- Time ordering of two odd fields with the symmetric equal-time prescription. -/
noncomputable def symmetricTimeOrderedExternalFields (ε : Mode → ℝ)
    (A B : Common.FieldLabel Mode) (τA τB : ℝ) :
    OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  Common.symmetricTimeOrderedProduct (-1) τA τB
    (externalFieldOperator ε τA A) (externalFieldOperator ε τB B)

/-- The bare creation or annihilation operator represented by an external field label. -/
noncomputable def bareExternalFieldOperator (label : Common.FieldLabel Mode) :
    OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  label.ladderOperator create annihilate

/-- A time-labelled field as an evolved linear operator. -/
noncomputable def timedFieldOperator (ε : Mode → ℝ)
    (field : Common.TimedField Mode) : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  externalFieldOperator ε field.time field.label

/-- Every evolved external field is its bare ladder operator times the expected exponential. -/
theorem externalFieldOperator_eq_smul_bare (ε : Mode → ℝ) (τ : ℝ)
    (label : Common.FieldLabel Mode) :
    externalFieldOperator ε τ label =
      Complex.exp (((τ * Common.FieldLabel.energyShift ε label : ℝ) : ℂ)) •
        bareExternalFieldOperator label := by
  simpa only [externalFieldOperator, imaginaryTimeEvolve, bareExternalFieldOperator,
    Complex.ofReal_mul] using
    Common.heisenbergEvolve_ladderOperator (fermionEnergy ε) ε create annihilate τ label
      (imaginaryTimeEvolve_create ε τ) (imaginaryTimeEvolve_annihilate ε τ)

/-- The scalar coefficient in the zeta-commutator of two evolved fields. -/
noncomputable def timedFieldCommutatorCoeff (ε : Mode → ℝ)
    (A B : Common.TimedField Mode) : ℂ :=
  Complex.exp (((A.time * Common.FieldLabel.energyShift ε A.label : ℝ) : ℂ)) *
    Complex.exp (((B.time * Common.FieldLabel.energyShift ε B.label : ℝ) : ℂ)) *
    Common.FieldLabel.exchangeValue Common.Statistics.fermion A.label B.label

/-- A time-labelled field has the expected scalar-times-bare normal form. -/
theorem timedFieldOperator_eq_smul (ε : Mode → ℝ) (field : Common.TimedField Mode) :
    timedFieldOperator ε field =
      Complex.exp (((field.time * Common.FieldLabel.energyShift ε field.label : ℝ) : ℂ)) •
        bareExternalFieldOperator field.label :=
  externalFieldOperator_eq_smul_bare ε field.time field.label

/-- Two evolved fields satisfy the scalar zeta-commutator hypothesis. -/
theorem qCommutator_timedFieldOperator (ε : Mode → ℝ)
    (A B : Common.TimedField Mode) :
    ScalarExchange.qCommutator ((Common.Statistics.fermion.zetaInt : ℤ) : ℂ)
        (timedFieldOperator ε A) (timedFieldOperator ε B) =
      timedFieldCommutatorCoeff ε A B •
        (LinearMap.id : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) := by
  rw [timedFieldOperator_eq_smul, timedFieldOperator_eq_smul,
    LinearMap.map_smul₂, map_smul, smul_smul]
  erw [Common.ExchangeAlgebra.qCommutator_ladderOperator .fermion (Occupation Mode) A.label B.label,
    smul_smul, timedFieldCommutatorCoeff]

/-- A field evolved with physical dispersion `ε` remains an eigenoperator of the
Gibbs/KMS evolution at thermal dispersion `ξ`. The physical time coordinate is unchanged;
only the KMS eigenvalue shift uses `ξ`. -/
theorem heisenbergEvolve_timedFieldOperator (ε ξ : Mode → ℝ) (β : ℝ)
    (field : Common.TimedField Mode) :
    Common.heisenbergEvolve (fermionEnergy ξ) (-β) (timedFieldOperator ε field) =
      Complex.exp (((Common.FieldLabel.energyShift ξ field.label * (-β) : ℝ) : ℂ)) •
        timedFieldOperator ε field := by
  have hbare :
      Common.heisenbergEvolve (fermionEnergy ξ) (-β)
          (bareExternalFieldOperator field.label) =
        Complex.exp (((Common.FieldLabel.energyShift ξ field.label * (-β) : ℝ) : ℂ)) •
          bareExternalFieldOperator field.label := by
    simpa only [externalFieldOperator, imaginaryTimeEvolve, bareExternalFieldOperator,
      mul_comm (-β) (Common.FieldLabel.energyShift ξ field.label)] using
      (externalFieldOperator_eq_smul_bare ξ (-β) field.label)
  rw [timedFieldOperator_eq_smul, map_smul, hbare, smul_comm]

section OneBody

variable [Fintype Mode]

open AlgebraicFock (occupationDgamma)

/-- Free evolution of a finite one-particle matrix lifted by additive second quantization. -/
theorem imaginaryTimeEvolve_occupationDgamma_eq_sum (ε : Mode → ℝ) (τ : ℝ)
    (kernel : Mode → Mode → ℂ) :
    imaginaryTimeEvolve ε τ (occupationDgamma kernel) =
      ∑ i : Mode, ∑ j : Mode, kernel i j •
        (externalFieldOperator ε τ (.creation i) * externalFieldOperator ε τ (.annihilation j)) := by
  rw [AlgebraicFock.occupationDgamma_eq_sum]
  simp only [imaginaryTimeEvolve, externalFieldOperator_creation,
    externalFieldOperator_annihilation, map_sum, map_smul, map_mul]

/-- Multiplying two finite bilinear observable insertions is exactly a sum
over four elementary fermionic external-field operators, with the order
inside each composite observable kept fixed. No four-field connectedness or
vacuum-bubble cancellation is claimed. -/
private theorem imaginaryTimeEvolve_occupationDgamma_mul_eq_four_fields
    (ε : Mode → ℝ) (τ τ' : ℝ)
    (leftKernel rightKernel : Mode → Mode → ℂ) :
    (imaginaryTimeEvolve ε τ (occupationDgamma leftKernel) * imaginaryTimeEvolve ε τ' (occupationDgamma rightKernel)) =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        (leftKernel i j * rightKernel k l) •
          (((externalFieldOperator ε τ (.creation i) * externalFieldOperator ε τ (.annihilation j)) * (externalFieldOperator ε τ' (.creation k) * externalFieldOperator ε τ' (.annihilation l)))) := by
  simp only [imaginaryTimeEvolve_occupationDgamma_eq_sum]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]

/-- Time ordering is bilinear and exchanging two pairs of odd fields has positive sign
(Kugler, Lee and von Delft, arXiv:2101.00707, Eqs. (17), (32)–(34), for distinct times).
The symmetric tie is a separate prescription. The order inside each pair stays fixed. -/
theorem symmetricTimeOrderedProduct_occupationDgamma_eq_four_fields
    (ε : Mode → ℝ) (leftKernel rightKernel : Mode → Mode → ℂ) (τ τ' : ℝ) :
    Common.symmetricTimeOrderedProduct 1 τ τ' (imaginaryTimeEvolve ε τ (occupationDgamma leftKernel))
        (imaginaryTimeEvolve ε τ' (occupationDgamma rightKernel)) =
      ∑ i, ∑ j, ∑ k, ∑ l, (leftKernel i j * rightKernel k l) •
        Common.symmetricTimeOrderedProduct 1 τ τ'
          (externalFieldOperator ε τ (.creation i) * externalFieldOperator ε τ (.annihilation j))
          (externalFieldOperator ε τ' (.creation k) * externalFieldOperator ε τ' (.annihilation l)) := by
  simp only [imaginaryTimeEvolve_occupationDgamma_eq_sum]
  simp_rw [LinearMap.map_sum₂, LinearMap.map_smul₂, map_sum,
    map_smul, Finset.smul_sum, smul_smul]

/-- Any complex-linear expectation of an observable insertion is the finite weighted sum of
two elementary fermionic fields. -/
theorem expectation_imaginaryTimeEvolve_occupationDgamma_eq_sum
    (ε : Mode → ℝ) (τ : ℝ)
    (expectation : (OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) →ₗ[ℂ] ℂ)
    (kernel : Mode → Mode → ℂ) :
    expectation
        (imaginaryTimeEvolve ε τ (occupationDgamma kernel)) =
      ∑ i : Mode, ∑ j : Mode,
        kernel i j *
          expectation
            ((externalFieldOperator ε τ (.creation i) * externalFieldOperator ε τ (.annihilation j))) := by
  simp only [imaginaryTimeEvolve_occupationDgamma_eq_sum, map_sum, map_smul, smul_eq_mul]

/-- The connected two-observable subtraction is a four-field sum with only the
**disconnected observable-vertex product** removed. Wick contractions joining the
composite observable vertices survive even if four elementary field legs are not
one cumulant component. No Wick assumption is used. -/
theorem connectedCorrelation_occupationDgamma_eq_four_fields
    (ε : Mode → ℝ) (τ τ' : ℝ)
    (expectation : (OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) →ₗ[ℂ] ℂ)
    (leftKernel rightKernel : Mode → Mode → ℂ) :
    connectedCorrelation expectation
        (imaginaryTimeEvolve ε τ (occupationDgamma leftKernel))
        (imaginaryTimeEvolve ε τ' (occupationDgamma rightKernel)) =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        (leftKernel i j * rightKernel k l) *
          (expectation
              (((externalFieldOperator ε τ (.creation i) * externalFieldOperator ε τ (.annihilation j)) * (externalFieldOperator ε τ' (.creation k) * externalFieldOperator ε τ' (.annihilation l)))) -
            expectation
                ((externalFieldOperator ε τ (.creation i) * externalFieldOperator ε τ (.annihilation j))) *
              expectation
                ((externalFieldOperator ε τ' (.creation k) * externalFieldOperator ε τ' (.annihilation l)))) := by
  unfold connectedCorrelation
  rw [imaginaryTimeEvolve_occupationDgamma_mul_eq_four_fields,
    expectation_imaginaryTimeEvolve_occupationDgamma_eq_sum,
    expectation_imaginaryTimeEvolve_occupationDgamma_eq_sum]
  simp only [map_sum, map_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  exact mul_mul_mul_comm _ _ _ _

end OneBody

end Fermionic
end SecondQuantization
