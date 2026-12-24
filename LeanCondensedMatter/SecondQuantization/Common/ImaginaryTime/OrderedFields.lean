import LeanCondensedMatter.Math.Combinatorics.Order.LegOrder
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.FieldProduct

set_option linter.style.header false

/-!
# Time-labelled fields in stable leg order

A source half-edge is paired in the Wick diagram and retains its external label.
An interaction half-edge carries the local field at its vertex time.
See [Kaufmann and Ward, §A.1.1](https://arxiv.org/pdf/1312.1269#page=116) for the
distinction between a half-edge and a fixed-point tail.
-/

namespace SecondQuantization.Common

open Combinatorics

variable {Mode : Type*}

/-- Time-labelled field carried by one canonical external-insertion leg. -/
def timedLegField {E n k : ℕ}
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → Common.NumberConservingVertexLabel Mode k) (σ : Fin n → ℝ) :
    Fin (2 * E) ⊕ (Fin n × Fin (2 * k)) → TimedField Mode
  | .inl e => ⟨externalTime e, externalLabel e⟩
  | .inr leg => ⟨σ leg.1, Common.NumberConservingVertexLabel.localLeg (q leg.1) leg.2⟩

/-- Mixed-time atomic field family obtained by reading the canonical leg represented at each mixed
position. -/
noncomputable def timeOrderedFields {E n k : ℕ}
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → Common.NumberConservingVertexLabel Mode k) (σ : Fin n → ℝ) :
    Fin (2 * (k * n + E)) → TimedField Mode :=
  fun p => timedLegField externalLabel externalTime q σ
    (timeOrderedLegEquiv (r := k) externalTime σ p)

/-- Relabeling external and interaction slots preserves the concrete time-labelled field
on each canonical atomic leg. The maps need not be order preserving: this identity
concerns the identity of the field, not a permutation sign. -/
theorem timedLegField_map
    {E₁ E₂ m n k : ℕ}
    (fExternal : Fin (2 * E₁) → Fin (2 * E₂))
    (fInteraction : Fin m → Fin n)
    (externalLabel : Fin (2 * E₂) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E₂) → ℝ)
    (q : Fin n → Common.NumberConservingVertexLabel Mode k) (σ : Fin n → ℝ)
    (leg : Fin (2 * E₁) ⊕ (Fin m × Fin (2 * k))) :
    timedLegField
        (externalLabel ∘ fExternal) (externalTime ∘ fExternal)
        (q ∘ fInteraction) (σ ∘ fInteraction) leg =
      timedLegField externalLabel externalTime q σ
        (Sum.map fExternal (Prod.map fInteraction id) leg) := by
  rcases leg with e | ⟨v, l⟩ <;> rfl

/-- Relabeling the interaction slots together with their times and labels leaves
the mixed-time field family unchanged when the interaction times are injective.
The external-first tie convention still allows equal external and interaction times. -/
theorem timeOrderedFields_perm_slots
    {E n k : ℕ} (externalLabel : Fin (2 * E) → FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → NumberConservingVertexLabel Mode k) (σ : Fin n → ℝ)
    (hσ : Function.Injective σ) (p : Equiv.Perm (Fin n)) :
    timeOrderedFields externalLabel externalTime
        (q ∘ p.symm) (σ ∘ p.symm) =
      timeOrderedFields externalLabel externalTime q σ := by
  funext i
  simp only [timeOrderedFields]
  rw [timeOrderedLegEquiv_perm_slots (r := k) externalTime σ hσ p i]
  simpa [Function.comp_def] using
    (timedLegField_map id p externalLabel externalTime
      (q ∘ p.symm) (σ ∘ p.symm)
      (timeOrderedLegEquiv (r := k) externalTime σ i)).symm

end SecondQuantization.Common
