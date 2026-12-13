import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.TimeOrdering
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.FieldProduct
import LeanCondensedMatter.Math.Algebra.QCommutator
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ImaginaryTimeEvolution

set_option linter.style.header false

/-!
# Fermionic external fields in imaginary time

This module connects the fermionic external-field labels to free imaginary-time evolved creation and
annihilation operators. It defines time ordering and the scalar exchange and evolution laws for time-labelled fields.

For `τ < τ'`, reordering two odd external fields contributes the fermionic exchange sign through
`Common.timeOrderedProduct Statistics.fermion`.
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

/-- Explicit free evolution of an annihilation external field. -/
theorem externalFieldOperator_annihilation_eq_smul (ε : Mode → ℝ) (τ : ℝ) (i : Mode) :
    externalFieldOperator ε τ (.annihilation i) =
      Complex.exp (-(τ : ℂ) * (ε i : ℂ)) • annihilate i :=
  imaginaryTimeEvolve_annihilate ε τ i

/-- Explicit free evolution of a creation external field. -/
theorem externalFieldOperator_creation_eq_smul (ε : Mode → ℝ) (τ : ℝ) (i : Mode) :
    externalFieldOperator ε τ (.creation i) =
      Complex.exp ((τ : ℂ) * (ε i : ℂ)) • create i :=
  imaginaryTimeEvolve_create ε τ i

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
  cases label with
  | annihilation i =>
      change externalFieldOperator ε τ (.annihilation i) =
        Complex.exp (-(τ : ℂ) * (μ : ℂ)) •
          externalFieldOperator (fun k => ε k - μ) τ (.annihilation i)
      rw [externalFieldOperator_annihilation_eq_smul,
        externalFieldOperator_annihilation_eq_smul, smul_smul, ← Complex.exp_add]
      have h : -(τ : ℂ) * (μ : ℂ) +
          -(τ : ℂ) * ((ε i - μ : ℝ) : ℂ) = -(τ : ℂ) * (ε i : ℂ) := by
        rw [Complex.ofReal_sub]
        ring
      exact congrArg (fun z : ℂ => Complex.exp z • annihilate i) h.symm
  | creation i =>
      change externalFieldOperator ε τ (.creation i) =
        Complex.exp ((τ : ℂ) * (μ : ℂ)) •
          externalFieldOperator (fun k => ε k - μ) τ (.creation i)
      rw [externalFieldOperator_creation_eq_smul,
        externalFieldOperator_creation_eq_smul, smul_smul, ← Complex.exp_add]
      have h : (τ : ℂ) * (μ : ℂ) +
          (τ : ℂ) * ((ε i - μ : ℝ) : ℂ) = (τ : ℂ) * (ε i : ℂ) := by
        rw [Complex.ofReal_sub]
        ring
      exact congrArg (fun z : ℂ => Complex.exp z • create i) h.symm

/-- One external field or one full quartic interaction-picture vertex. -/
noncomputable def externalInsertionTimedEventOperator {E n : ℕ}
    (ε : Mode → ℝ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → Common.QuarticVertexLabel Mode) (σ : Fin n → ℝ) :
    (Fin (2 * E) ⊕ Fin n) →
      OccupationFock Mode →ₗ[ℂ] OccupationFock Mode
  | .inl e => externalFieldOperator ε (externalTime e) (externalLabel e)
  | .inr v => Common.interactionPicture (fermionEnergy ε) (Common.fieldVertexOperator create annihilate Common.quarticLocalLeg (q v)) (σ v)

/-- Fermionic time ordering of two labelled external fields. -/
noncomputable def timeOrderedExternalFields (ε : Mode → ℝ)
    (A B : Common.FieldLabel Mode) (τA τB : ℝ) :
    OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  Common.timeOrderedProduct Common.Statistics.fermion
    (externalFieldOperator ε τA A) (externalFieldOperator ε τB B) τA τB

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

/-- The bare fermionic zeta-commutator of two labelled fields is a scalar identity operator. -/
theorem qCommutator_bareExternalFieldOperator
    (A B : Common.FieldLabel Mode) :
    ScalarExchange.qCommutator ((Common.Statistics.fermion.zetaInt : ℤ) : ℂ)
        (bareExternalFieldOperator A) (bareExternalFieldOperator B) =
      (Common.FieldLabel.exchangeValue Common.Statistics.fermion A B) •
        (LinearMap.id : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) := by
  cases A <;> cases B <;>
    simp [bareExternalFieldOperator, Common.FieldLabel.exchangeValue,
      Common.Statistics.zetaInt_fermion, anticomm_annihilate_annihilate,
      anticomm_annihilate_create, anticomm_create_annihilate, anticomm_create_create]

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
    LinearMap.map_smul₂, map_smul, smul_smul, qCommutator_bareExternalFieldOperator, smul_smul,
    timedFieldCommutatorCoeff]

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

end Fermionic
end SecondQuantization
