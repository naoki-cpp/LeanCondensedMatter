import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Leg
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.Quartic
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.QuarticInteraction
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ImaginaryTimeEvolution
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.TimedField

set_option linter.style.header false

/-!
# Fermionic quartic leg families

This module owns the diagram-independent fermionic semantics of local quartic vertex legs and
flattened sequences of those legs: time-labelled fields, evolved operators, and free-evolution
energy shifts.

Dyson and Wick diagrammatics consume these declarations directly.
-/

namespace SecondQuantization
namespace Fermionic

open Common

variable {Mode : Type*} [LinearOrder Mode]

/-! ## Local-leg operator semantics -/

/-- The fermionic operator represented by a local leg of a quartic vertex. -/
noncomputable def quarticLocalLegOperator (q : QuarticVertexLabel Mode) :
    Fin 4 → OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  Common.quarticLocalLegOperator create annihilate q

/-! ## External-field compatibility -/

/-- View a quartic local leg as an external-style annihilation or creation field label. -/
def quarticLocalLegExternalFieldLabel (leg : Common.QuarticLocalLeg Mode) :
    ExternalFieldLabel Mode :=
  match leg with
  | .create i => .creation i
  | .annihilate i => .annihilation i

@[simp]
theorem bareExternalFieldOperator_quarticLocalLegExternalFieldLabel
    (leg : Common.QuarticLocalLeg Mode) :
    bareExternalFieldOperator (quarticLocalLegExternalFieldLabel leg) =
      leg.operator create annihilate := by
  cases leg <;> rfl

omit [LinearOrder Mode] in
@[simp]
theorem externalFieldLabelEnergyShift_quarticLocalLegExternalFieldLabel
    (ε : Mode → ℝ) (leg : Common.QuarticLocalLeg Mode) :
    externalFieldLabelEnergyShift ε (quarticLocalLegExternalFieldLabel leg) =
      leg.energyShift ε := by
  cases leg <;> rfl

/-- The time-labelled field corresponding to a quartic local leg has the same evolved-operator
semantics as that leg. -/
theorem timedFieldOperator_quarticLocalLeg (ε : Mode → ℝ) (τ : ℝ)
    (leg : Common.QuarticLocalLeg Mode) :
    timedFieldOperator ε ⟨τ, quarticLocalLegExternalFieldLabel leg⟩ =
      imaginaryTimeEvolve ε τ (leg.operator create annihilate) := by
  rw [timedFieldOperator_eq_smul,
    bareExternalFieldOperator_quarticLocalLegExternalFieldLabel,
    externalFieldLabelEnergyShift_quarticLocalLegExternalFieldLabel]
  symm
  simpa [imaginaryTimeEvolve] using
    (Common.QuarticLocalLeg.heisenbergEvolve_operator
      (fermionEnergy ε) ε create annihilate leg τ
      (fun i => imaginaryTimeEvolve_create ε τ i)
      (fun i => imaginaryTimeEvolve_annihilate ε τ i))

/-! ## Flattened leg families -/

variable [Fintype Mode]

/-- The time-labelled fermionic field at a flattened leg position for an arbitrary vertex-label
sequence and time assignment. -/
noncomputable def quarticLegFieldForSequence {n : ℕ}
    (q : Fin n → QuarticVertexLabel Mode) (τ : Fin n → ℝ) (p : Fin (2 * (2 * n))) :
    TimedField Mode :=
  let slotLeg := Common.orderedQuarticLegEquiv n p
  ⟨τ slotLeg.1, quarticLocalLegExternalFieldLabel
    (Common.quarticLocalLeg (q slotLeg.1) slotLeg.2)⟩

/-- The atomic operator at a flattened leg position for an arbitrary vertex-label sequence and time
assignment. -/
noncomputable def quarticLegOperatorForSequence (ε : Mode → ℝ) {n : ℕ}
    (q : Fin n → QuarticVertexLabel Mode) (τ : Fin n → ℝ) (p : Fin (2 * (2 * n))) :
    OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  let slotLeg := Common.orderedQuarticLegEquiv n p
  imaginaryTimeEvolve ε (τ slotLeg.1) (quarticLocalLegOperator (q slotLeg.1) slotLeg.2)

omit [Fintype Mode] in
/-- Mapping the canonical quartic leg field to its operator recovers the operator family. -/
theorem timedFieldOperator_quarticLegFieldForSequence (ε : Mode → ℝ) {n : ℕ}
    (q : Fin n → QuarticVertexLabel Mode) (τ : Fin n → ℝ) (p : Fin (2 * (2 * n))) :
    timedFieldOperator ε (quarticLegFieldForSequence q τ p) =
      quarticLegOperatorForSequence ε q τ p := by
  rw [quarticLegFieldForSequence, quarticLegOperatorForSequence]
  simpa [quarticLocalLegOperator, Common.quarticLocalLegOperator] using
    (timedFieldOperator_quarticLocalLeg ε
      (τ (Common.orderedQuarticLegEquiv n p).1)
      (Common.quarticLocalLeg
        (q (Common.orderedQuarticLegEquiv n p).1)
        (Common.orderedQuarticLegEquiv n p).2))

omit [Fintype Mode] in
/-- The free-evolution energy shift of a flattened quartic leg in an arbitrary vertex-label
sequence. -/
noncomputable def quarticLegEnergyShiftForSequence {n : ℕ} (ε : Mode → ℝ)
    (q : Fin n → QuarticVertexLabel Mode) (p : Fin (2 * (2 * n))) : ℝ :=
  quarticLocalLegEnergyShift ε (q (flatVertexIndex n p)) (flatLocalLeg n p)

omit [Fintype Mode] in
/-- Every flattened quartic leg operator is its bare local-leg operator multiplied by the expected
imaginary-time exponential. -/
theorem quarticLegOperatorForSequence_eq_smul {n : ℕ} (ε : Mode → ℝ)
    (q : Fin n → QuarticVertexLabel Mode) (τ : Fin n → ℝ) (p : Fin (2 * (2 * n))) :
    quarticLegOperatorForSequence ε q τ p =
      Complex.exp ((τ (flatVertexIndex n p) *
        quarticLegEnergyShiftForSequence ε q p : ℝ) : ℂ) •
        quarticLocalLegOperator (q (flatVertexIndex n p)) (flatLocalLeg n p) := by
  rw [quarticLegOperatorForSequence]
  simpa [imaginaryTimeEvolve, quarticLocalLegOperator, Common.quarticLocalLegOperator,
    quarticLegEnergyShiftForSequence, quarticLocalLegEnergyShift,
    Common.flatVertexIndex, Common.flatLocalLeg] using
    (Common.QuarticLocalLeg.heisenbergEvolve_operator
      (fermionEnergy ε) ε create annihilate
      (Common.quarticLocalLeg
        (q (Common.orderedQuarticLegEquiv n p).1)
        (Common.orderedQuarticLegEquiv n p).2)
      (τ (Common.orderedQuarticLegEquiv n p).1)
      (fun i => imaginaryTimeEvolve_create ε
        (τ (Common.orderedQuarticLegEquiv n p).1) i)
      (fun i => imaginaryTimeEvolve_annihilate ε
        (τ (Common.orderedQuarticLegEquiv n p).1) i))

end Fermionic
end SecondQuantization
