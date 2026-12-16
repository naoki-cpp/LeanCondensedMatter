import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.MixedOrderData
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.ExternalInsertionImaginaryTimeOrder
import LeanCondensedMatter.Math.Combinatorics.Order.PermutationSign
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffle
import LeanCondensedMatter.Math.Combinatorics.Permutation.SigmaPermutationSign

set_option linter.style.header false

/-!
# Relative fixed/mixed component shuffles

The relative permutation compares component-local fixed and mixed positions. Its integer-unit
permutation sign is the ambient mixed-order sign times the component-local signs. This is a
statistics-independent permutation identity; fermionic scalar sign semantics are downstream.
-/

namespace SecondQuantization
namespace Common

open Combinatorics
open scoped BigOperators

variable {ExternalLabel InternalLabel : Type*}

/-- Relative permutation from fixed component-local atomic positions to mixed-time component-local
atomic positions. -/
noncomputable def ExternalInsertionDiagram.relativeComponentShuffle
    {E n : ℕ}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    Equiv.Perm (Fin (2 * (2 * n + E))) :=
  (FamilySlotShuffleTo.castTotalEquiv
      (m := 2 * (2 * (Finset.univ : Finset (Fin n)).card + E))
      (n := 2 * (2 * n + E)) (by simp) d.componentLegShuffle).ambientRelabel
    (d.componentMixedPositionShuffle externalTime σ)

/-- The relative component shuffle sign is the ambient mixed-time ordering sign times the product
of the component-local mixed-time ordering signs. This is the final permutation-sign bridge needed
to turn mixed-pairing factorization into a fixed-time amplitude factorization. -/
theorem ExternalInsertionDiagram.relativeComponentShuffle_sign_eq_mixedAtomic_mul_prod_components
    {E n : ℕ}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    Equiv.Perm.sign (d.relativeComponentShuffle externalTime σ) =
      Equiv.Perm.sign
          (externalInsertionStandardToMixedAtomicPositionEquiv externalTime σ) *
        ∏ B : d.vertexGraph.componentPartition.parts,
          Equiv.Perm.sign
            (externalInsertionStandardToMixedAtomicPositionEquiv
              (d.componentExternalTime externalTime B)
              (d.componentInteractionTime σ B)) := by
  classical
  let fixedShuffle :=
    FamilySlotShuffleTo.castTotalEquiv
      (m := 2 * (2 * (Finset.univ : Finset (Fin n)).card + E))
      (n := 2 * (2 * n + E)) (by simp) d.componentLegShuffle
  let globalPerm :=
    externalInsertionStandardToMixedAtomicPositionEquiv externalTime σ
  let localPerm := fun B : d.vertexGraph.componentPartition.parts =>
    (externalInsertionStandardToMixedAtomicPositionEquiv
      (d.componentExternalTime externalTime B)
      (d.componentInteractionTime σ B)).symm
  change Equiv.Perm.sign (fixedShuffle.slotEquiv.symm.trans
    ((Equiv.sigmaCongrRight localPerm).trans (fixedShuffle.slotEquiv.trans globalPerm))) = _
  rw [sign_relative_equiv_trans, Equiv.Perm.sign_sigmaCongrRight]
  simp only [localPerm, globalPerm, Equiv.Perm.sign_symm]

end Common
end SecondQuantization
