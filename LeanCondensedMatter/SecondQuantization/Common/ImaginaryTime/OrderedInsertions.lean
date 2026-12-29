import LeanCondensedMatter.Math.Combinatorics.Order.LegOrder
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.LadderProduct

set_option linter.style.header false

/-!
# Time-labelled operators in stable leg order

A source half-edge is paired in the Wick diagram and retains its external label.
An interaction half-edge carries the local operator at its vertex time.
See [Kaufmann and Ward, §A.1.1](https://arxiv.org/pdf/1312.1269#page=116) for the
distinction between a half-edge and a fixed-point tail.
-/

namespace SecondQuantization.Common

open Combinatorics

variable {Mode : Type*}

/-- Time-labelled operator carried by one canonical external-insertion leg. -/
def legInsertion {E n k : ℕ}
    (externalLabel : Fin (2 * E) → Common.LadderLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → Common.NumberConservingVertexLabel Mode k) (σ : Fin n → ℝ) :
    Fin (2 * E) ⊕ (Fin n × Fin (2 * k)) → ℝ × Common.LadderLabel Mode
  | .inl e => ⟨externalTime e, externalLabel e⟩
  | .inr leg => ⟨σ leg.1, Common.NumberConservingVertexLabel.localLeg (q leg.1) leg.2⟩

/-- Mixed-time atomic operator family obtained by reading the canonical leg represented at each mixed
position. -/
noncomputable def timeOrderedInsertions {E n k : ℕ}
    (externalLabel : Fin (2 * E) → Common.LadderLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → Common.NumberConservingVertexLabel Mode k) (σ : Fin n → ℝ) :
    Fin (2 * (k * n + E)) → ℝ × Common.LadderLabel Mode :=
  fun p => legInsertion externalLabel externalTime q σ
    (timeOrderedLegEquiv (r := k) externalTime σ p)

/-- Relabeling external and interaction slots preserves the concrete time-labelled operator
on each canonical atomic leg. The maps need not be order preserving: this identity
concerns the identity of the operator, not a permutation sign. -/
theorem legInsertion_map
    {E₁ E₂ m n k : ℕ}
    (fExternal : Fin (2 * E₁) → Fin (2 * E₂))
    (fInteraction : Fin m → Fin n)
    (externalLabel : Fin (2 * E₂) → Common.LadderLabel Mode)
    (externalTime : Fin (2 * E₂) → ℝ)
    (q : Fin n → Common.NumberConservingVertexLabel Mode k) (σ : Fin n → ℝ)
    (leg : Fin (2 * E₁) ⊕ (Fin m × Fin (2 * k))) :
    legInsertion
        (externalLabel ∘ fExternal) (externalTime ∘ fExternal)
        (q ∘ fInteraction) (σ ∘ fInteraction) leg =
      legInsertion externalLabel externalTime q σ
        (Sum.map fExternal (Prod.map fInteraction id) leg) := by
  rcases leg with e | ⟨v, l⟩ <;> rfl

/-- Relabeling the interaction slots together with their times and labels leaves
the mixed-time operator family unchanged when the interaction times are injective.
The external-first tie convention still allows equal external and interaction times. -/
theorem timeOrderedInsertions_perm_slots
    {E n k : ℕ} (externalLabel : Fin (2 * E) → LadderLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → NumberConservingVertexLabel Mode k) (σ : Fin n → ℝ)
    (hσ : Function.Injective σ) (p : Equiv.Perm (Fin n)) :
    timeOrderedInsertions externalLabel externalTime
        (q ∘ p.symm) (σ ∘ p.symm) =
      timeOrderedInsertions externalLabel externalTime q σ := by
  funext i
  simp only [timeOrderedInsertions]
  rw [timeOrderedLegEquiv_perm_slots (r := k) externalTime σ hσ p i]
  simpa [Function.comp_def] using
    (legInsertion_map id p externalLabel externalTime
      (q ∘ p.symm) (σ ∘ p.symm)
      (timeOrderedLegEquiv (r := k) externalTime σ i)).symm

end SecondQuantization.Common
