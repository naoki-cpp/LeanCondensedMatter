import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.Quartic.LegFamily
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.Quartic
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.MixedTimeOrdering

set_option linter.style.header false

/-!
# Flattening a two-point insertion with quartic vertices

This module refines the mixed event-level time ordering of a fermionic two-point function into its
atomic creation/annihilation operator list. Each external event contributes one atomic operator and
each quartic interaction event contributes its four local legs in the fixed
`create₁, create₂, annihilate₂, annihilate₁` order.

The resulting list has exactly `4n + 2 = 2 * (2n + 1)` entries, which is the even finite family
required by the existing Bloch--de Dominicis pairing theorem.
-/

namespace SecondQuantization
namespace Fermionic

open Common

variable {Mode : Type*} [LinearOrder Mode]

/-- The atomic operator list contributed by one time-ordered external or quartic interaction event. -/
noncomputable def twoPointTimedEventAtomicOperators {n : ℕ} (ε : Mode → ℝ) (i j : Mode)
    (τ τ' : ℝ) (q : Fin n → QuarticVertexLabel Mode) (σ : Fin n → ℝ) :
    TwoPointTimedEvent n → List (OccupationFock Mode →ₗ[ℂ] OccupationFock Mode)
  | .inl e =>
      [externalFieldOperator ε (twoPointExternalTimes τ τ' e) (Common.twoPointExternalLabels i j e)]
  | .inr v =>
      List.ofFn fun l : Fin 4 =>
        imaginaryTimeEvolve ε (σ v) (Common.quarticLocalLegOperator create annihilate (q v) l)

private theorem twoPointTimedEventAtomicOperators_external {n : ℕ} (ε : Mode → ℝ) (i j : Mode)
    (τ τ' : ℝ) (q : Fin n → QuarticVertexLabel Mode) (σ : Fin n → ℝ) (e : Fin 2) :
    twoPointTimedEventAtomicOperators ε i j τ τ' q σ (Sum.inl e) =
      [externalFieldOperator ε (twoPointExternalTimes τ τ' e) (Common.twoPointExternalLabels i j e)] :=
  rfl

@[simp]
theorem twoPointTimedEventAtomicOperators_interaction {n : ℕ} (ε : Mode → ℝ) (i j : Mode)
    (τ τ' : ℝ) (q : Fin n → QuarticVertexLabel Mode) (σ : Fin n → ℝ) (v : Fin n) :
    twoPointTimedEventAtomicOperators ε i j τ τ' q σ (Sum.inr v) =
      List.ofFn (fun l : Fin 4 =>
        imaginaryTimeEvolve ε (σ v) (Common.quarticLocalLegOperator create annihilate (q v) l)) :=
  rfl

/-- Expanding one mixed event into atomic operators preserves its represented operator product. -/
private theorem prod_twoPointTimedEventAtomicOperators {n : ℕ} (ε : Mode → ℝ) (i j : Mode)
    (τ τ' : ℝ) (q : Fin n → QuarticVertexLabel Mode) (σ : Fin n → ℝ)
    (event : TwoPointTimedEvent n) :
    List.prod (twoPointTimedEventAtomicOperators ε i j τ τ' q σ event) =
      twoPointTimedEventOperator ε i j τ τ' q σ event := by
  cases event with
  | inl e =>
      rw [twoPointTimedEventAtomicOperators_external]
      simp [twoPointTimedEventOperator, externalInsertionTimedEventOperator,
        Module.End.mul_eq_comp, Module.End.one_eq_id]
  | inr v =>
      rw [twoPointTimedEventAtomicOperators_interaction,
        twoPointTimedEventOperator_interaction]
      change
        (List.ofFn (fun l : Fin 4 =>
          Common.heisenbergEvolve (fermionEnergy ε) (σ v)
            (Common.quarticLocalLegOperator create annihilate (q v) l))).prod =
          Common.heisenbergEvolve (fermionEnergy ε) (σ v)
            (Common.quarticVertexOperator create annihilate (q v))
      simp only [Common.quarticVertexOperator, Common.FieldLabel.orderedProduct,
        map_list_prod, List.map_ofFn, Function.comp_def, Common.quarticLocalLegOperator]

/-- The complete atomic operator list in mixed imaginary-time order. -/
noncomputable def mixedTimeOrderedAtomicOperators {n : ℕ} (ε : Mode → ℝ) (i j : Mode)
    (τ τ' : ℝ) (q : Fin n → QuarticVertexLabel Mode) (σ : Fin n → ℝ) :
    List (OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) :=
  (orderedTwoPointTimedEvents τ τ' σ).flatMap
    (twoPointTimedEventAtomicOperators ε i j τ τ' q σ)

/-- The event-level mixed time-ordered product is exactly the fermionic external-order sign times
the composed product of its `4n + 2` atomic creation/annihilation operators. -/
theorem mixedTimeOrderedVertexComp_eq_prod_atomicOperators {n : ℕ}
    (ε : Mode → ℝ) (i j : Mode) (τ τ' : ℝ)
    (q : Fin n → QuarticVertexLabel Mode) (σ : Fin n → ℝ) :
    mixedTimeOrderedVertexComp ε i j τ τ' q σ =
      twoPointExternalOrderSign τ τ' •
        List.prod (mixedTimeOrderedAtomicOperators ε i j τ τ' q σ) := by
  simp only [mixedTimeOrderedVertexComp, mixedTimeOrderedAtomicOperators,
    List.flatMap_def, List.prod_flatten, List.map_map, Function.comp_def,
    prod_twoPointTimedEventAtomicOperators]

end Fermionic
end SecondQuantization
