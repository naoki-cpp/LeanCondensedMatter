import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.ExternalInsertionImaginaryTimeOrder
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

set_option linter.style.header false

/-!
# Measurable imaginary-time leg order

The stable mixed leg order partitions the interaction-time space into Borel fibers.
The order, not the times, selects a continuous branch of the Dyson integrand.
-/

namespace SecondQuantization.Common

/-- With external times fixed, the interaction-time assignments producing any
specified set of stable mixed leg orders form a Borel set, including on tie walls. -/
theorem measurableSet_preimage_externalInsertionMixedTimeOrderedAtomicLegEquiv {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ)
    (orders : Set (Fin (2 * (2 * n + E)) ≃ OrderedExternalInsertionLeg E n)) :
    MeasurableSet (externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime ⁻¹' orders) := by
  classical
  let time := externalInsertionTimedEventTime (n := n) externalTime
  let comparisons (σ : Fin n → ℝ) :=
    Finset.univ.filter fun p : ExternalInsertionTimedEvent E n × ExternalInsertionTimedEvent E n =>
      time σ p.1 < time σ p.2
  have htime (a : ExternalInsertionTimedEvent E n) : Measurable (fun σ => time σ a) := by
    cases a with
    | inl _ => exact measurable_const
    | inr v => exact measurable_pi_apply v
  have hmeas : Measurable comparisons := by
    rw [measurable_finset_iff]
    rintro ⟨a, b⟩
    simpa only [comparisons, Finset.mem_filter, Finset.mem_univ, true_and] using (htime a).lt (htime b)
  let s := externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime ⁻¹' orders
  have hs : s = comparisons ⁻¹' (comparisons '' s) := by
    ext σ
    constructor
    · exact fun h => ⟨σ, h, rfl⟩
    · rintro ⟨υ, hυ, h⟩
      have hc (a b : ExternalInsertionTimedEvent E n) : time υ a < time υ b ↔ time σ a < time σ b := by
        rw [Finset.ext_iff] at h
        simpa only [comparisons, Finset.mem_filter, Finset.mem_univ, true_and] using h (a, b)
      change externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime σ ∈ orders
      rwa [← externalInsertionMixedTimeOrderedAtomicLegEquiv_eq_of_comparisons externalTime υ σ hc]
  change MeasurableSet s
  rw [hs]
  exact hmeas (Set.to_countable _).measurableSet

end SecondQuantization.Common
