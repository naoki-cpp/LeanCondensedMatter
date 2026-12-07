import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.FieldProduct
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.ExternalInsertionImaginaryTimeOrder

set_option linter.style.header false

/-!
# Timed fields on external-insertion legs

Field descriptors, mixed-time enumeration, and covariance under slot relabeling
are independent of particle statistics and the choice of Gibbs kernel.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {Mode : Type*}

/-- Time-labelled field carried by one canonical external-insertion leg. -/
def orderedExternalInsertionLegField {E n : ℕ}
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → Common.QuarticVertexLabel Mode) (σ : Fin n → ℝ) :
    OrderedExternalInsertionLeg E n → TimedField Mode
  | .inl e => ⟨externalTime e, externalLabel e⟩
  | .inr leg => ⟨σ leg.1.1, Common.quarticLocalLeg (q leg.1.1) leg.2⟩

/-- Mixed-time atomic field family obtained by reading the canonical leg represented at each mixed
position. -/
noncomputable def externalInsertionMixedTimeOrderedAtomicFieldFamily {E n : ℕ}
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → Common.QuarticVertexLabel Mode) (σ : Fin n → ℝ) :
    Fin (2 * (2 * n + E)) → TimedField Mode :=
  fun p => orderedExternalInsertionLegField externalLabel externalTime q σ
    (externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime σ p)

/-- Relabeling external and interaction slots preserves the concrete time-labelled field
on each canonical atomic leg. The maps need not be order preserving: this identity
concerns the identity of the field, not a permutation sign. -/
theorem orderedExternalInsertionLegField_map
    {E₁ E₂ m n : ℕ}
    (fExternal : Fin (2 * E₁) → Fin (2 * E₂))
    (fInteraction : Fin m → Fin n)
    (externalLabel : Fin (2 * E₂) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E₂) → ℝ)
    (q : Fin n → Common.QuarticVertexLabel Mode) (σ : Fin n → ℝ)
    (leg : OrderedExternalInsertionLeg E₁ m) :
    orderedExternalInsertionLegField
        (externalLabel ∘ fExternal) (externalTime ∘ fExternal)
        (q ∘ fInteraction) (σ ∘ fInteraction) leg =
      orderedExternalInsertionLegField externalLabel externalTime q σ
        (orderedExternalInsertionLegMap fExternal fInteraction leg) := by
  rcases leg with e | ⟨v, l⟩ <;> rfl

/-- Relabeling the interaction slots together with their times and labels leaves
the mixed-time field family unchanged when the interaction times are injective.
The external-first tie convention still allows equal external and interaction times. -/
theorem externalInsertionMixedTimeOrderedAtomicFieldFamily_perm_slots
    {E n : ℕ} (externalLabel : Fin (2 * E) → FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → QuarticVertexLabel Mode) (σ : Fin n → ℝ)
    (hσ : Function.Injective σ) (p : Equiv.Perm (Fin n)) :
    externalInsertionMixedTimeOrderedAtomicFieldFamily externalLabel externalTime
        (q ∘ p.symm) (σ ∘ p.symm) =
      externalInsertionMixedTimeOrderedAtomicFieldFamily externalLabel externalTime q σ := by
  funext i
  simp only [externalInsertionMixedTimeOrderedAtomicFieldFamily]
  rw [externalInsertionMixedTimeOrderedAtomicLegEquiv_perm_slots externalTime σ hσ p i]
  cases externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime σ i with
  | inl a => rfl
  | inr pair =>
      rcases pair with ⟨⟨v, hv⟩, l⟩
      simp [orderedExternalInsertionLegMap, orderedExternalInsertionLegField]

end Common
end SecondQuantization
