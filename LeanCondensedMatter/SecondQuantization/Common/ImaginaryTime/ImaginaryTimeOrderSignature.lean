import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.ExternalInsertionImaginaryTimeOrder
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

set_option linter.style.header false

/-!
# Finite signatures of imaginary-time event orders

Arbitrary-external imaginary-time event orders are classified by finite sets of strict
event-time comparisons. Equal-time configurations belong to signature fibers as well. These fibers
are Borel measurable; the construction does not depend on particle statistics.
-/

namespace SecondQuantization
namespace Common

/-! ## Finite strict-comparison signatures -/

/-- The truth table of all strict time comparisons in a finite event family. -/
private noncomputable def strictOrderSignature
    {Event X : Type*} [Fintype Event]
    (time : X → Event → ℝ) (x : X) : Finset (Event × Event) :=
  Finset.univ.filter fun p => time x p.1 < time x p.2

private theorem strictOrderSignature_eq_iff
    {Event X : Type*} [Fintype Event]
    (time : X → Event → ℝ) (x y : X) :
    strictOrderSignature time x = strictOrderSignature time y ↔
      ∀ a b : Event, (time x a < time x b ↔ time y a < time y b) := by
  classical
  constructor
  · intro h a b
    have hp :
        ((a, b) ∈ strictOrderSignature time x) ↔
          ((a, b) ∈ strictOrderSignature time y) := by
      rw [h]
    simpa [strictOrderSignature] using hp
  · intro h
    ext p
    rcases p with ⟨a, b⟩
    simpa [strictOrderSignature] using h a b

/-- A mixed family contains fixed external events and variable interaction times. -/
private theorem continuous_sumEventTime {External : Type*} {n : ℕ}
    (externalTime : External → ℝ) (event : External ⊕ Fin n) :
    Continuous (fun σ : Fin n → ℝ => Sum.elim externalTime σ event) := by
  cases event with
  | inl _ => exact continuous_const
  | inr v => exact continuous_apply v

private theorem measurable_strictOrderSignature
    {Event X : Type*} [Fintype Event] [MeasurableSpace X]
    (time : X → Event → ℝ)
    (htime : ∀ a : Event, Measurable (fun x : X => time x a)) :
    Measurable (strictOrderSignature time) := by
  rw [measurable_finset_iff_measurable_set, measurable_set_iff]
  rintro ⟨a, b⟩
  apply measurable_to_prop
  simpa [strictOrderSignature] using measurableSet_lt (htime a) (htime b)

/-!
## Arbitrary even external insertions

The `2 * E` external events and `n` interaction events are distinguished by a finite
strict-comparison signature. Its fibers form a measurable partition of the interaction-time
space, including all equal-time boundaries. This is the combinatorial input for analytic
regularity of arbitrary-external Dyson amplitudes.
-/

/-- Finite truth table of strict comparisons between arbitrary external and interaction events. -/
abbrev ExternalInsertionOrderSignature (E n : ℕ) :=
  Finset (ExternalInsertionTimedEvent E n × ExternalInsertionTimedEvent E n)

/-- All strict comparisons true at a given interaction-time assignment. -/
noncomputable def externalInsertionOrderSignature {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    ExternalInsertionOrderSignature E n :=
  strictOrderSignature
    (fun σ event => externalInsertionTimedEventTime externalTime σ event) σ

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
  exact strictOrderSignature_eq_iff
    (fun σ event => externalInsertionTimedEventTime externalTime σ event) σ υ

private theorem measurable_externalInsertionOrderSignature {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) :
    Measurable (externalInsertionOrderSignature externalTime :
      (Fin n → ℝ) → ExternalInsertionOrderSignature E n) := by
  exact measurable_strictOrderSignature
    (fun σ event => externalInsertionTimedEventTime externalTime σ event)
    (fun event => by
      convert (continuous_sumEventTime externalTime event).measurable using 1
      funext σ
      cases event <;> rfl)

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
  classical
  change MeasurableSet
    (externalInsertionOrderSignature externalTime ⁻¹'
      ({signature} : Set (ExternalInsertionOrderSignature E n)))
  exact measurable_externalInsertionOrderSignature externalTime
    (MeasurableSet.singleton signature)

end Common
end SecondQuantization
