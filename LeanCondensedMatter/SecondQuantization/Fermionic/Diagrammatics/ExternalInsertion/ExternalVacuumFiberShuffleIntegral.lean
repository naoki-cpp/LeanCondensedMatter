import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Core.SlotCongr
import LeanCondensedMatter.Math.Analysis.OrderedSimplex.BinarySlotShuffle
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.SupportFiber
import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Integral
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ExternalVacuumFactorization
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.Integral
import LeanCondensedMatter.Math.Combinatorics.Shuffle.SlotShuffle
import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.Amplitude

set_option linter.style.header false

/-!
# Vacuum ordered data in binary support-slot shuffle coordinates

The vacuum factor inherited from a support-slot split is a standalone
zero-external diagram. Both factors use the general fixed-time Dyson amplitude
and the respective increasing slot embeddings, at arbitrary time assignments.
-/

namespace SecondQuantization
namespace Fermionic

open Common
open Combinatorics

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- A fixed standardized support fiber is the corresponding binary shuffle
integral, with the vacuum factor evaluated at correctly oriented pair endpoints.
This is the bridge from fixed-support integration to the shuffle sum. -/
theorem externalInsertionStandardizedSupportFiber_dysonAmplitude_eq_shuffleIntegral
    (ε : Mode → ℝ) (β : ℝ)
    (g : QuarticVertexLabel Mode → ℂ)
    {E m k : ℕ} (shuffle : SlotShuffle m k)
    (q : {ext : ExternalInsertionDiagram
          (Common.FieldLabel Mode) (QuarticVertexLabel Mode) E m
          (Finset.univ : Finset (Fin m)) //
          HasNoVacuumComponent ext.vertexGraph} ×
        Combinatorics.VertexDiagram.OrderedData (fun _ : QuarticVertexLabel Mode => Fin 4) k)
    (externalTime : Fin (2 * E) → ℝ) :
    let p := (ExternalInsertionDiagram.standardizedSupportFiberDataEquiv
      (E := E) shuffle).symm q
    let d := (ExternalInsertionDiagram.externalSupportFiberEquiv
      (Finset.subset_univ shuffle.leftSlots)).symm p
    ExternalInsertionWickDiagram.dysonAmplitude d.1 ε β g externalTime =
      intervalIntegral.orderedSimplexIntegral (m + k) β
        (shuffle.integrand
          (fun σ => ExternalInsertionWickDiagram.dysonFixedTimeAmplitude q.1.1 ε β g externalTime σ)
          (fun σ => (ExternalInsertionWickDiagram.ofOrderedVacuum q.2).dysonFixedTimeAmplitude
            ε β g (Fin.elim0 : Fin 0 → ℝ) σ)) := by
  classical
  dsimp only
  let p := (ExternalInsertionDiagram.standardizedSupportFiberDataEquiv
    (E := E) shuffle).symm q
  let d := (ExternalInsertionDiagram.externalSupportFiberEquiv
    (Finset.subset_univ shuffle.leftSlots)).symm p
  have hd :
      d.1 = ExternalInsertionDiagram.assembleExternalVacuum
        (Finset.subset_univ shuffle.leftSlots) p.1.1 p.2 := rfl
  rw [hd]
  rw [← ExternalInsertionWickDiagram.orderedSimplexIntegral_dysonFixedTimeAmplitude
    (ExternalInsertionDiagram.assembleExternalVacuum (Finset.subset_univ shuffle.leftSlots) p.1.1 p.2)
    ε β g externalTime]
  apply intervalIntegral.orderedSimplexIntegral_congr
  intro σ
  have hsplit := externalInsertionAssembleExternalVacuum_dysonFixedTimeAmplitude_eq_standalone_mul_zeroExternal
    ε β g shuffle.leftSlots (show shuffle.leftSlots.card = m by simp)
    shuffle.card_sdiff_leftSlots p.1.1 p.2 externalTime σ
  rw [hsplit]
  have hp := (ExternalInsertionDiagram.standardizedSupportFiberDataEquiv
    (E := E) shuffle).apply_symm_apply q
  have hpExt :
      (ExternalInsertionDiagram.standardizeVacuumFree
        shuffle.leftSlots (show shuffle.leftSlots.card = m by simp)) p.1 = q.1 :=
    congrArg Prod.fst hp
  have hpVac :
      VertexDiagram.orderedDataEquiv shuffle.sdiffLeftSlotsOrderEquiv p.2 = q.2 :=
    congrArg Prod.snd hp
  have hleft :
      (fun i : Fin m => σ ((shuffle.leftSlots.orderIsoOfFin
        (show shuffle.leftSlots.card = m by simp) i).1)) =
      (fun i => σ (shuffle.slotEquiv (Sum.inl i))) :=
    funext fun i => congrArg σ (shuffle.leftSlots_orderEmbOfFin i)
  have hright :
      (fun i : Fin k => σ ((((Finset.univ : Finset (Fin (m + k))) \
        shuffle.leftSlots).orderIsoOfFin shuffle.card_sdiff_leftSlots i).1)) =
      (fun i => σ (shuffle.slotEquiv (Sum.inr i))) :=
    funext fun i => congrArg σ (shuffle.sdiffLeftSlots_orderEmbOfFin i)
  dsimp only [SlotShuffle.integrand]
  change ExternalInsertionWickDiagram.dysonFixedTimeAmplitude
      ((ExternalInsertionDiagram.standardizeVacuumFree shuffle.leftSlots
        (show shuffle.leftSlots.card = m by simp)) p.1).1 ε β g externalTime
        (fun i => σ ((shuffle.leftSlots.orderIsoOfFin
          (show shuffle.leftSlots.card = m by simp) i).1)) *
      (ExternalInsertionWickDiagram.ofOrderedVacuum
        (VertexDiagram.orderedDataEquiv shuffle.sdiffLeftSlotsOrderEquiv p.2)).dysonFixedTimeAmplitude
          ε β g (Fin.elim0 : Fin 0 → ℝ)
          (fun i => σ ((((Finset.univ : Finset (Fin (m + k))) \
            shuffle.leftSlots).orderIsoOfFin shuffle.card_sdiff_leftSlots i).1)) = _
  rw [hpExt, hpVac, hleft, hright]

end Fermionic
end SecondQuantization
