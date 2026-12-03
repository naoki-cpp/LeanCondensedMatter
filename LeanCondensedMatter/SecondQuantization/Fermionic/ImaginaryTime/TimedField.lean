import LeanCondensedMatter.Algebra.ScalarExchange
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ExternalField

set_option linter.style.header false

/-!
# Time-labelled fermionic external fields

This module owns statistics-specific semantics for a single creation or annihilation field carrying
an imaginary-time coordinate. It packages the field label with its time, exposes the corresponding
free-evolved operator and energy shift, and proves the scalar zeta-commutator and free-evolution
eigenoperator laws used by thermal pairing expansions.

These declarations are independent of any particular two-point or diagram representation.
-/

namespace SecondQuantization
namespace Fermionic

open Common

variable {Mode : Type*} [LinearOrder Mode]

/-- A single creation or annihilation field together with its imaginary time. -/
structure TimedField (Mode : Type*) where
  /-- The imaginary time attached to the field. -/
  time : ℝ
  /-- The creation or annihilation label carried by the field. -/
  label : Common.FieldLabel Mode

/-- The mode carried by an external fermionic field label. -/
private def externalFieldLabelMode : Common.FieldLabel Mode → Mode
  | .annihilation i => i
  | .creation i => i

/-- Whether an external fermionic field label is a creation field. -/
private def externalFieldLabelIsCreate : Common.FieldLabel Mode → Bool
  | .annihilation _ => false
  | .creation _ => true

/-- The bare creation or annihilation operator represented by an external field label. -/
noncomputable def bareExternalFieldOperator (label : Common.FieldLabel Mode) :
    OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  label.ladderOperator create annihilate

/-- A time-labelled field as an evolved linear operator. -/
noncomputable def timedFieldOperator (ε : Mode → ℝ)
    (field : TimedField Mode) : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  externalFieldOperator ε field.time field.label

/-- Evolving a time-labelled field is the free evolution of its bare ladder operator. -/
theorem timedFieldOperator_eq_imaginaryTimeEvolve (ε : Mode → ℝ) (τ : ℝ)
    (label : Common.FieldLabel Mode) :
    timedFieldOperator ε ⟨τ, label⟩ =
      imaginaryTimeEvolve ε τ (label.ladderOperator create annihilate) := by
  cases label <;> rfl

/-- Every evolved external field is its bare ladder operator times the expected exponential. -/
theorem externalFieldOperator_eq_smul_bare (ε : Mode → ℝ) (τ : ℝ)
    (label : Common.FieldLabel Mode) :
    externalFieldOperator ε τ label =
      Complex.exp (((τ * Common.FieldLabel.energyShift ε label : ℝ) : ℂ)) •
        bareExternalFieldOperator label := by
  cases label with
  | annihilation i =>
      rw [externalFieldOperator_annihilation_eq_smul]
      change Complex.exp (-(τ : ℂ) * (ε i : ℂ)) • annihilate i =
        Complex.exp (((τ * -ε i : ℝ) : ℂ)) • annihilate i
      congr 2
      push_cast
      ring
  | creation i =>
      rw [externalFieldOperator_creation_eq_smul]
      change Complex.exp ((τ : ℂ) * (ε i : ℂ)) • create i =
        Complex.exp (((τ * ε i : ℝ) : ℂ)) • create i
      congr 2
      push_cast
      ring

/-- The bare fermionic zeta-commutator of two labelled fields is a scalar identity operator. -/
private theorem zetaCommutator_bareExternalFieldOperator
    (A B : Common.FieldLabel Mode) :
    ScalarExchange.zetaCommutator ((Common.Statistics.fermion.zetaInt : ℤ) : ℂ)
        (bareExternalFieldOperator A) (bareExternalFieldOperator B) =
      (if externalFieldLabelIsCreate A = externalFieldLabelIsCreate B then (0 : ℂ)
       else if externalFieldLabelMode A = externalFieldLabelMode B then 1 else 0) •
        (LinearMap.id : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) := by
  cases A <;> cases B <;>
    simp [bareExternalFieldOperator, externalFieldLabelIsCreate, externalFieldLabelMode,
      Common.Statistics.zetaInt_fermion, anticomm_annihilate_annihilate,
      anticomm_annihilate_create, anticomm_create_annihilate, anticomm_create_create] <;>
    split <;> simp_all

/-- The scalar coefficient in the zeta-commutator of two evolved fields. -/
noncomputable def timedFieldCommutatorCoeff (ε : Mode → ℝ)
    (A B : TimedField Mode) : ℂ :=
  Complex.exp (((A.time * Common.FieldLabel.energyShift ε A.label : ℝ) : ℂ)) *
    Complex.exp (((B.time * Common.FieldLabel.energyShift ε B.label : ℝ) : ℂ)) *
    (if externalFieldLabelIsCreate A.label = externalFieldLabelIsCreate B.label then (0 : ℂ)
     else if externalFieldLabelMode A.label = externalFieldLabelMode B.label then 1 else 0)

/-- A time-labelled field has the expected scalar-times-bare normal form. -/
theorem timedFieldOperator_eq_smul (ε : Mode → ℝ) (field : TimedField Mode) :
    timedFieldOperator ε field =
      Complex.exp (((field.time * Common.FieldLabel.energyShift ε field.label : ℝ) : ℂ)) •
        bareExternalFieldOperator field.label :=
  externalFieldOperator_eq_smul_bare ε field.time field.label

/-- Two evolved fields satisfy the scalar zeta-commutator hypothesis. -/
theorem zetaCommutator_timedFieldOperator (ε : Mode → ℝ)
    (A B : TimedField Mode) :
    ScalarExchange.zetaCommutator ((Common.Statistics.fermion.zetaInt : ℤ) : ℂ)
        (timedFieldOperator ε A) (timedFieldOperator ε B) =
      timedFieldCommutatorCoeff ε A B •
        (LinearMap.id : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) := by
  rw [timedFieldOperator_eq_smul, timedFieldOperator_eq_smul,
    LinearMap.map_smul₂, map_smul, smul_smul, zetaCommutator_bareExternalFieldOperator, smul_smul,
    timedFieldCommutatorCoeff]

/-- A field evolved with physical dispersion `ε` remains an eigenoperator of the
Gibbs/KMS evolution at thermal dispersion `ξ`. The physical time coordinate is unchanged;
only the KMS eigenvalue shift uses `ξ`. -/
theorem heisenbergEvolve_timedFieldOperator (ε ξ : Mode → ℝ) (β : ℝ)
    (field : TimedField Mode) :
    Common.heisenbergEvolve (fermionEnergy ξ) (-β) (timedFieldOperator ε field) =
      Complex.exp (((Common.FieldLabel.energyShift ξ field.label * (-β) : ℝ) : ℂ)) •
        timedFieldOperator ε field := by
  have hbare :
      Common.heisenbergEvolve (fermionEnergy ξ) (-β)
          (bareExternalFieldOperator field.label) =
        Complex.exp (((Common.FieldLabel.energyShift ξ field.label * (-β) : ℝ) : ℂ)) •
          bareExternalFieldOperator field.label := by
    cases field.label with
    | annihilation i =>
        simpa [bareExternalFieldOperator, Common.FieldLabel.energyShift,
          imaginaryTimeEvolve, Complex.ofReal_mul, Complex.ofReal_neg, mul_comm] using
          (imaginaryTimeEvolve_annihilate ξ (-β) i)
    | creation i =>
        simpa [bareExternalFieldOperator, Common.FieldLabel.energyShift,
          imaginaryTimeEvolve, Complex.ofReal_mul, Complex.ofReal_neg, mul_comm] using
          (imaginaryTimeEvolve_create ξ (-β) i)
  rw [timedFieldOperator_eq_smul, map_smul, hbare, smul_comm]

end Fermionic
end SecondQuantization
