import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.ExternalInsertionImaginaryTimeOrder
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

set_option linter.style.header false

/-!
# Finite signatures of imaginary-time event orders

A signature records all strict comparisons among `2 * E` external and `n` interaction events.
Its nonempty fibers partition interaction-time space into Borel sets. A tie contributes neither
comparison. The fixed rank gives a constant mixed-leg order on each fiber, independent of
particle statistics. This lets the Dyson integrand use a fixed permutation on each chamber.
-/

namespace SecondQuantization
namespace Common

/-- Finite truth table of strict comparisons between arbitrary external and interaction events. -/
abbrev ExternalInsertionOrderSignature (E n : ℕ) :=
  Finset (ExternalInsertionTimedEvent E n × ExternalInsertionTimedEvent E n)

/-- All strict comparisons true at a given interaction-time assignment. -/
noncomputable def externalInsertionOrderSignature {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    ExternalInsertionOrderSignature E n :=
  Finset.univ.filter fun p =>
    externalInsertionTimedEventTime externalTime σ p.1 <
      externalInsertionTimedEventTime externalTime σ p.2

/-- Equality of finite signatures is exactly agreement of all strict event-time comparisons
for arbitrary external insertions. -/
theorem externalInsertionOrderSignature_eq_iff {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ υ : Fin n → ℝ) :
    externalInsertionOrderSignature externalTime σ =
        externalInsertionOrderSignature externalTime υ ↔
      ∀ a b : ExternalInsertionTimedEvent E n,
        (externalInsertionTimedEventTime externalTime σ a <
            externalInsertionTimedEventTime externalTime σ b ↔
          externalInsertionTimedEventTime externalTime υ a <
            externalInsertionTimedEventTime externalTime υ b) := by
  simp only [Finset.ext_iff, Prod.forall, externalInsertionOrderSignature,
    Finset.mem_filter, Finset.mem_univ, true_and]

/-- The standard-to-mixed atomic-position permutation depends only on the finite
external-insertion order signature, including equal-time rank tie breaking. -/
theorem externalInsertionStandardToMixedAtomicPositionEquiv_eq_of_orderSignature_eq
    {E n : ℕ} (externalTime : Fin (2 * E) → ℝ) (σ υ : Fin n → ℝ)
    (h : externalInsertionOrderSignature externalTime σ =
      externalInsertionOrderSignature externalTime υ) :
    externalInsertionStandardToMixedAtomicPositionEquiv externalTime σ =
      externalInsertionStandardToMixedAtomicPositionEquiv externalTime υ := by
  have horder :=
    externalInsertionMixedTimeOrderedAtomicLegEquiv_eq_of_comparisons
      externalTime σ υ
      ((externalInsertionOrderSignature_eq_iff
        externalTime σ υ).mp h)
  unfold externalInsertionStandardToMixedAtomicPositionEquiv
  rw [horder]

/-- The interaction-time assignments realizing a fixed arbitrary-external order signature. -/
def externalInsertionOrderSignatureFiber {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ)
    (signature : ExternalInsertionOrderSignature E n) : Set (Fin n → ℝ) :=
  {σ | externalInsertionOrderSignature externalTime σ = signature}

/-- Every arbitrary-external finite order-signature fiber is Borel measurable. -/
theorem measurableSet_externalInsertionOrderSignatureFiber {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ)
    (signature : ExternalInsertionOrderSignature E n) :
    MeasurableSet (externalInsertionOrderSignatureFiber externalTime signature) := by
  refine (MeasurableSet.singleton signature).preimage
    (f := externalInsertionOrderSignature externalTime) ?_
  have htime (a : ExternalInsertionTimedEvent E n) :
      Measurable (fun σ : Fin n → ℝ => externalInsertionTimedEventTime externalTime σ a) := by
    cases a with
    | inl _ => exact measurable_const
    | inr v => exact measurable_pi_apply v
  rw [measurable_finset_iff]
  rintro ⟨a, b⟩
  simp only [externalInsertionOrderSignature, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (htime a).lt (htime b)

end Common
end SecondQuantization
