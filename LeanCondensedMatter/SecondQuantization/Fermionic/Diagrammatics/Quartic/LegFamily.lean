import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Leg
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.Quartic
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.QuarticInteraction
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ImaginaryTimeEvolution
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.TimedField

set_option linter.style.header false

/-!
# Fermionic quartic leg families

This module owns the diagram-independent fermionic semantics of local quartic vertex legs and
flattened sequences of those legs: time-labelled fields and evolved operators.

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

/-! ## Flattened leg families -/

variable [Fintype Mode]

/-- The time-labelled fermionic field at a flattened leg position for an arbitrary vertex-label
sequence and time assignment. -/
noncomputable def quarticLegFieldForSequence {n : ℕ}
    (q : Fin n → QuarticVertexLabel Mode) (τ : Fin n → ℝ) (p : Fin (2 * (2 * n))) :
    TimedField Mode :=
  let slotLeg := Common.orderedQuarticLegEquiv n p
  ⟨τ slotLeg.1, Common.quarticLocalLeg (q slotLeg.1) slotLeg.2⟩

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
    (timedFieldOperator_eq_imaginaryTimeEvolve ε
      (τ (Common.orderedQuarticLegEquiv n p).1)
      (Common.quarticLocalLeg
        (q (Common.orderedQuarticLegEquiv n p).1)
        (Common.orderedQuarticLegEquiv n p).2))

end Fermionic
end SecondQuantization
