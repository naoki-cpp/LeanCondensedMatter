import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.DysonSeries
import LeanCondensedMatter.Math.Analysis.OrderedSimplex.BinarySlotShuffle
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ExternalVacuumFactorization
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Set.PowersetCard
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Core.SlotCongr
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.SupportFiber
import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Integral
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.Integral
import LeanCondensedMatter.Math.Combinatorics.Shuffle.SlotShuffle
import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.Amplitude
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.OrderedVacuum

set_option linter.style.header false

/-!
# Support fibers and vacuum-free Dyson series

## Fixed-external Dyson coefficients over support fibers

The generic external-support fiber sum applies to arbitrary external field labels. For a
fixed-external Dyson coefficient, the label constraint is retained on the vacuum-free
external-bearing factor: the vacuum complement carries no external labels.

This is a finite reindexing of the integrated diagram amplitudes, not yet an analytic
factorization of the ordered-simplex integrals.

## Vacuum-free arbitrary-external Dyson series

Fixing the size of the external-support slots at interaction order m + k
separates the sum over diagram fibers into an order-m vacuum-free external
coefficient and an order-k normalized vacuum coefficient. Summing over all
support cardinalities gives the Cauchy convolution for Dyson coefficients.
The corresponding formal Dyson series factors into vacuum-free external
insertions and the normalized vacuum partition series. Cancelling the
vacuum factor removes only pure-vacuum components, not disconnected
components that each meet the external sector.
-/

namespace SecondQuantization
namespace Fermionic

open Common

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

open Combinatorics in
/-- A fixed standardized support fiber is the corresponding binary shuffle
integral, with the vacuum factor evaluated at correctly oriented pair endpoints.
This is the bridge from fixed-support integration to the shuffle sum. -/
private theorem externalInsertionStandardizedSupportFiber_dysonAmplitude_eq_shuffleIntegral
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


open Classical in
/-- Reindex the integrated arbitrary-external Dyson coefficient by the externally supported
interaction slots and the vacuum-free external / quartic diagram pair. Only the external
factor carries the fixed-label constraint. -/
theorem externalInsertionDysonCoefficient_eq_sum_externalSupportFiber
    {E : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (n : ℕ) :
    externalInsertionDysonCoefficient ε β g externalLabel externalTime n =
      ∑ T : {T : Finset (Fin n) // T ⊆ Finset.univ},
        ∑ p : {ext : ExternalInsertionDiagram
              (Common.FieldLabel Mode) (QuarticVertexLabel Mode) E n T.1 //
              HasNoVacuumComponent ext.vertexGraph} ×
              Combinatorics.VertexDiagram (fun _ : QuarticVertexLabel Mode => Fin 4)
                ((Finset.univ : Finset (Fin n)) \ T.1),
          if p.1.1.externalLabel = externalLabel then
            ExternalInsertionWickDiagram.dysonAmplitude
              (((ExternalInsertionDiagram.externalSupportFiberEquiv T.2).symm p).1 :
                ExternalInsertionWickDiagram Mode E n)
              ε β g externalTime
          else 0 := by
  classical
  have hfixed :
      (∑ d : FixedExternalInsertionWickDiagram Mode E n externalLabel,
        d.1.dysonAmplitude ε β g externalTime) =
        ∑ d : ExternalInsertionWickDiagram Mode E n,
          if d.externalLabel = externalLabel then
            d.dysonAmplitude ε β g externalTime
          else 0 := by
    simpa only [Finset.sum_filter] using
      (Finset.sum_subtype
        (p := fun d : ExternalInsertionWickDiagram Mode E n =>
          d.externalLabel = externalLabel)
        ((Finset.univ : Finset (ExternalInsertionWickDiagram Mode E n)).filter
          (fun d => d.externalLabel = externalLabel))
        (fun _ => by simp)
        (fun d => d.dysonAmplitude ε β g externalTime)).symm
  unfold externalInsertionDysonCoefficient
  rw [hfixed, ExternalInsertionDiagram.sum_eq_sum_externalSupportFiber]
  exact Finset.sum_congr rfl (fun T _ =>
    Finset.sum_congr rfl (fun p _ => rfl))

open Classical in
/-- Group the external-support fibers by their number of interaction vertices.

This is the fixed-external coefficient in the cardinality coordinates needed for the binary
external/vacuum slot-shuffle decomposition. No amplitude product is asserted here. -/
theorem externalInsertionDysonCoefficient_eq_sum_powersetCard_externalSupportFiber
    {E : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (n : ℕ) :
    externalInsertionDysonCoefficient ε β g externalLabel externalTime n =
      ∑ m ∈ Finset.range (n + 1),
        ∑ T ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
          ∑ p : {ext : ExternalInsertionDiagram
                (Common.FieldLabel Mode) (QuarticVertexLabel Mode) E n T //
                HasNoVacuumComponent ext.vertexGraph} ×
                Combinatorics.VertexDiagram (fun _ : QuarticVertexLabel Mode => Fin 4)
                  ((Finset.univ : Finset (Fin n)) \ T),
            if p.1.1.externalLabel = externalLabel then
              ExternalInsertionWickDiagram.dysonAmplitude
                (((ExternalInsertionDiagram.externalSupportFiberEquiv
                    (Finset.subset_univ T)).symm p).1 :
                    ExternalInsertionWickDiagram Mode E n)
                ε β g externalTime
            else 0 := by
  classical
  rw [externalInsertionDysonCoefficient_eq_sum_externalSupportFiber]
  have regroup (F : Finset (Fin n) → ℂ) :
      (∑ T : {T : Finset (Fin n) // T ⊆ Finset.univ}, F T.1) =
        ∑ m ∈ Finset.range (n + 1),
          ∑ T ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)), F T := by
    rw [← Finset.sum_subtype (p := fun T : Finset (Fin n) => T ⊆ Finset.univ)
      ((Finset.univ : Finset (Fin n)).powerset) (fun T => by simp) F,
      Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]
  rw [← regroup]

open Classical in
/-- Fixing external order `m` and vacuum order `k`, the integrated Dyson-amplitude
support fibers can be summed in standard coordinates independent of the shuffle.

The external-label constraint and the full integrated amplitude are retained; identifying
the shuffle sum with a product of separate integrals is the subsequent analytic step. -/
theorem externalInsertionDysonCoefficient_powersetCard_eq_sum_standardizedSupportShuffle
    {E : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (m k : ℕ) :
    (∑ T ∈ Finset.powersetCard m (Finset.univ : Finset (Fin (m + k))),
      ∑ p : {ext : ExternalInsertionDiagram
            (Common.FieldLabel Mode) (QuarticVertexLabel Mode) E (m + k) T //
            HasNoVacuumComponent ext.vertexGraph} ×
            Combinatorics.VertexDiagram (fun _ : QuarticVertexLabel Mode => Fin 4)
              ((Finset.univ : Finset (Fin (m + k))) \ T),
        if p.1.1.externalLabel = externalLabel then
          ExternalInsertionWickDiagram.dysonAmplitude
            (((ExternalInsertionDiagram.externalSupportFiberEquiv
                (Finset.subset_univ T)).symm p).1 :
                ExternalInsertionWickDiagram Mode E (m + k))
            ε β g externalTime
        else 0) =
      ∑ shuffle : Combinatorics.SlotShuffle m k,
        ∑ q : {ext : ExternalInsertionDiagram
              (Common.FieldLabel Mode) (QuarticVertexLabel Mode) E m
              (Finset.univ : Finset (Fin m)) //
              HasNoVacuumComponent ext.vertexGraph} ×
              Combinatorics.VertexDiagram.OrderedData (fun _ : QuarticVertexLabel Mode => Fin 4) k,
          let d : ExternalInsertionWickDiagram Mode E (m + k) :=
            ((ExternalInsertionDiagram.externalSupportFiberEquiv
              (Finset.subset_univ shuffle.leftSlots)).symm
              ((ExternalInsertionDiagram.standardizedSupportFiberDataEquiv
                (E := E) shuffle).symm q)).1
          if d.externalLabel = externalLabel then
            d.dysonAmplitude ε β g externalTime
          else 0 := by
  classical
  letI : Fintype {T : Finset (Fin (m + k)) // T.card = m} :=
    inferInstanceAs (Fintype (Set.powersetCard (Fin (m + k)) m))
  rw [Finset.sum_subtype
    (p := fun T : Finset (Fin (m + k)) => T.card = m)
    (Finset.powersetCard m (Finset.univ : Finset (Fin (m + k))))
    (fun T => by simp)]
  exact ExternalInsertionDiagram.sum_leftSlotSet_standardizedSupportFiber
    (F := fun d : ExternalInsertionWickDiagram Mode E (m + k) =>
      if d.externalLabel = externalLabel then
        d.dysonAmplitude ε β g externalTime else 0)

end Fermionic
end SecondQuantization

namespace SecondQuantization
namespace Fermionic

open Common
open Combinatorics

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

open Classical in
/-- A fixed-external-label vacuum-free diagram sum is the same as the
unrestricted vacuum-free sum with an exact external-label indicator.
The weight may already impose an independent condition, such as fixing
the physical external-component partition. -/
theorem sum_vacuumFreeFixedExternalInsertionWickDiagram_eq_sum_if
    {E m : ℕ} {M : Type*} [AddCommMonoid M]
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    [Fintype (VacuumFreeFixedExternalInsertionWickDiagram Mode E m externalLabel)]
    (weight : ExternalInsertionWickDiagram Mode E m → M) :
    (∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode E m externalLabel,
      weight d.1.1) =
      ∑ ext : {d : ExternalInsertionWickDiagram Mode E m //
        HasNoVacuumComponent d.vertexGraph},
        if ext.1.externalLabel = externalLabel then weight ext.1 else 0 := by
  classical
  let X := {d : ExternalInsertionWickDiagram Mode E m //
    HasNoVacuumComponent d.vertexGraph}
  let P : X → Prop := fun d => d.1.externalLabel = externalLabel
  let L (d : ExternalInsertionWickDiagram Mode E m) := d.externalLabel = externalLabel
  let V (d : ExternalInsertionWickDiagram Mode E m) := HasNoVacuumComponent d.vertexGraph
  let e : VacuumFreeFixedExternalInsertionWickDiagram Mode E m externalLabel ≃
      {d : X // P d} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter L V).trans
      ((Equiv.subtypeEquivRight (fun _ => and_comm)).trans
        (Equiv.subtypeSubtypeEquivSubtypeInter V L).symm)
  calc
    _ = ∑ d : {d : X // P d}, weight d.1.1 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      simpa only [Finset.sum_filter] using
        (Finset.sum_subtype
          (p := P) ((Finset.univ : Finset X).filter P)
          (fun _ => by simp) (fun ext : X => weight ext.1)).symm

open Classical in
theorem vacuumFreeExternalInsertionDysonCoefficient_eq_sum_if
    {E m : ℕ} (ε : Mode → ℝ) (β : ℝ)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) :
    vacuumFreeExternalInsertionDysonCoefficient ε β g externalLabel externalTime m =
      ∑ ext : {d : ExternalInsertionWickDiagram Mode E m //
        HasNoVacuumComponent d.vertexGraph},
        if ext.1.externalLabel = externalLabel then
          ext.1.dysonAmplitude ε β g externalTime else 0 := by
  unfold vacuumFreeExternalInsertionDysonCoefficient
  exact sum_vacuumFreeFixedExternalInsertionWickDiagram_eq_sum_if
    externalLabel (fun d => d.dysonAmplitude ε β g externalTime)

/-- The ordinary ordered vacuum coefficient is recovered at the integration boundary. -/
private theorem orderedQuarticVacuum_dysonAmplitude_eq_orderedContribution
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β) (g : QuarticVertexLabel Mode → ℂ)
    {k : ℕ} (x : VertexDiagram.OrderedData (fun _ : QuarticVertexLabel Mode => Fin 4) k) :
    (ExternalInsertionWickDiagram.ofOrderedVacuum x).dysonAmplitude
        ε β g (Fin.elim0 : Fin 0 → ℝ) =
      (-1 : ℂ) ^ k * (∏ q : Fin k, g (x.1 q)) *
        intervalIntegral.orderedSimplexIntegral k β
          (orderedVacuumPairingEvaluation Common.quarticLocalLeg ε β x) := by
  rw [← ExternalInsertionWickDiagram.orderedSimplexIntegral_dysonFixedTimeAmplitude
    (ExternalInsertionWickDiagram.ofOrderedVacuum x) ε β g (Fin.elim0 : Fin 0 → ℝ)]
  calc
    _ = intervalIntegral.orderedSimplexIntegral k β
        (orderedVacuumDysonIntegrand Common.quarticLocalLeg ε β g x) := by
      apply intervalIntegral.orderedSimplexIntegral_congr_of_strictAnti k β hβ
      intro σ hσ _
      exact ExternalInsertionWickDiagram.ofOrderedVacuum_dysonFixedTimeAmplitude x ε β g σ hσ
    _ = _ := by
      unfold orderedVacuumDysonIntegrand
      exact intervalIntegral.orderedSimplexIntegral_smul k β
        ((-1 : ℂ) ^ k * (∏ q : Fin k, g (x.1 q)))
        (orderedVacuumPairingEvaluation Common.quarticLocalLeg ε β x)

open Classical in
/-- The sum over all fixed-cardinality external-support fibers is one factor
of the Cauchy convolution with the normalized vacuum Dyson series. -/
theorem externalInsertionFixedCardinalityFiberSum_eq_cauchyFactor
    {E : ℕ} (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (m k : ℕ) :
    (∑ T ∈ Finset.powersetCard m (Finset.univ : Finset (Fin (m + k))),
      ∑ p : {ext : ExternalInsertionDiagram
        (Common.FieldLabel Mode) (QuarticVertexLabel Mode) E (m + k) T //
        HasNoVacuumComponent ext.vertexGraph} ×
        Combinatorics.VertexDiagram (fun _ : QuarticVertexLabel Mode => Fin 4)
          ((Finset.univ : Finset (Fin (m + k))) \ T),
        if p.1.1.externalLabel = externalLabel then
          ExternalInsertionWickDiagram.dysonAmplitude
            (((ExternalInsertionDiagram.externalSupportFiberEquiv
              (Finset.subset_univ T)).symm p).1 :
                ExternalInsertionWickDiagram Mode E (m + k))
            ε β g externalTime
        else 0) =
      vacuumFreeExternalInsertionDysonCoefficient
          ε β g externalLabel externalTime m *
        PowerSeries.coeff k (PowerSeries.normalizeByConstantCoeff (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g))) := by
  classical
  rw [externalInsertionDysonCoefficient_powersetCard_eq_sum_standardizedSupportShuffle]
  let X := {d : ExternalInsertionWickDiagram Mode E m //
    HasNoVacuumComponent d.vertexGraph}
  let Y := Combinatorics.VertexDiagram.OrderedData (fun _ : QuarticVertexLabel Mode => Fin 4) k
  let vacuum : Y → ℂ := fun x =>
    (ExternalInsertionWickDiagram.ofOrderedVacuum x).dysonAmplitude
      ε β g (Fin.elim0 : Fin 0 → ℝ)
  let shuffled : SlotShuffle m k → X → Y → ℂ := fun shuffle ext x =>
    intervalIntegral.orderedSimplexIntegral (m + k) β
      (shuffle.integrand
        (fun σ => ext.1.dysonFixedTimeAmplitude ε β g externalTime σ)
        (fun σ => (ExternalInsertionWickDiagram.ofOrderedVacuum x).dysonFixedTimeAmplitude
          ε β g (Fin.elim0 : Fin 0 → ℝ) σ))
  calc
    (∑ shuffle : SlotShuffle m k,
      ∑ q : X × Y,
        let d : ExternalInsertionWickDiagram Mode E (m + k) :=
          ((ExternalInsertionDiagram.externalSupportFiberEquiv
            (Finset.subset_univ shuffle.leftSlots)).symm
            ((ExternalInsertionDiagram.standardizedSupportFiberDataEquiv
              (E := E) shuffle).symm q)).1
        if d.externalLabel = externalLabel then
          d.dysonAmplitude ε β g externalTime else 0) =
        ∑ shuffle : SlotShuffle m k,
          ∑ ext : X, ∑ x : Y,
            if ext.1.externalLabel = externalLabel then
              shuffled shuffle ext x else 0 := by
      apply Finset.sum_congr rfl
      intro shuffle _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro ext _
      apply Finset.sum_congr rfl
      intro x _
      exact if_congr Iff.rfl
        (externalInsertionStandardizedSupportFiber_dysonAmplitude_eq_shuffleIntegral
          ε β g shuffle (ext, x) externalTime) rfl
    _ = ∑ ext : X, ∑ x : Y,
          ∑ shuffle : SlotShuffle m k,
            if ext.1.externalLabel = externalLabel then
              shuffled shuffle ext x else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ext _
      rw [Finset.sum_comm]
    _ = ∑ ext : X, ∑ x : Y,
          if ext.1.externalLabel = externalLabel then
            ext.1.dysonAmplitude ε β g externalTime * vacuum x else 0 := by
      apply Finset.sum_congr rfl
      intro ext _
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : ext.1.externalLabel = externalLabel
      · simp only [h, ite_true]
        let v := ExternalInsertionWickDiagram.ofOrderedVacuum x
        change (∑ shuffle : SlotShuffle m k,
          intervalIntegral.orderedSimplexIntegral (m + k) β
            (shuffle.integrand
              (fun σ => ext.1.dysonFixedTimeAmplitude ε β g externalTime σ)
              (fun σ => v.dysonFixedTimeAmplitude ε β g (Fin.elim0 : Fin 0 → ℝ) σ))) =
          ext.1.dysonAmplitude ε β g externalTime *
            v.dysonAmplitude ε β g (Fin.elim0 : Fin 0 → ℝ)
        rw [SlotShuffle.sum_orderedSimplexIntegral_integrand_eq_mul_of_measurableLocallyBounded
          m k β
          (fun σ => ext.1.dysonFixedTimeAmplitude ε β g externalTime σ)
          (fun σ => v.dysonFixedTimeAmplitude ε β g (Fin.elim0 : Fin 0 → ℝ) σ)
          (ext.1.measurableLocallyBounded_dysonFixedTimeAmplitude ε β g externalTime)
          (v.measurableLocallyBounded_dysonFixedTimeAmplitude ε β g (Fin.elim0 : Fin 0 → ℝ)),
          ext.1.orderedSimplexIntegral_dysonFixedTimeAmplitude ε β g externalTime,
          v.orderedSimplexIntegral_dysonFixedTimeAmplitude ε β g (Fin.elim0 : Fin 0 → ℝ)]
      · simp only [h, ite_false, Finset.sum_const_zero]
    _ = (∑ ext : X,
          if ext.1.externalLabel = externalLabel then
            ext.1.dysonAmplitude ε β g externalTime else 0) *
        (∑ x : Y, vacuum x) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ext _
      simp only [Finset.mul_sum, ite_mul, zero_mul]
    _ = vacuumFreeExternalInsertionDysonCoefficient
          ε β g externalLabel externalTime m *
        PowerSeries.coeff k (PowerSeries.normalizeByConstantCoeff (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g))) := by
      rw [← vacuumFreeExternalInsertionDysonCoefficient_eq_sum_if,
        show (∑ x : Y, vacuum x) =
          PowerSeries.coeff k (PowerSeries.normalizeByConstantCoeff (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g))) from by
            calc
              _ = ∑ x : Y, (-1 : ℂ) ^ k * (∏ q : Fin k, g (x.1 q)) *
                  intervalIntegral.orderedSimplexIntegral k β
                    (orderedVacuumPairingEvaluation Common.quarticLocalLeg ε β x) :=
                Finset.sum_congr rfl (fun x _ =>
                  orderedQuarticVacuum_dysonAmplitude_eq_orderedContribution ε β hβ g x)
              _ = _ := sum_orderedVacuumDysonContribution_eq_normalizedDysonPartitionCoeff
                (fun _ => dvd_mul_right 2 2) Common.quarticLocalLeg ε β g k]

open Classical in
/-- The arbitrary-external Dyson coefficient is the Cauchy convolution of
vacuum-free external-insertion coefficients and normalized vacuum coefficients. -/
theorem externalInsertionDysonCoefficient_eq_sum_vacuumFree_mul_normalizedDysonPartitionCoeff
    {E : ℕ} (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (n : ℕ) :
    externalInsertionDysonCoefficient ε β g externalLabel externalTime n =
      ∑ m ∈ Finset.range (n + 1),
        vacuumFreeExternalInsertionDysonCoefficient
          ε β g externalLabel externalTime m *
          PowerSeries.coeff (n - m) (PowerSeries.normalizeByConstantCoeff (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g))) := by
  classical
  rw [externalInsertionDysonCoefficient_eq_sum_powersetCard_externalSupportFiber]
  apply Finset.sum_congr rfl
  intro m hm
  have hmn : m ≤ n := by
    simpa [Nat.lt_succ_iff] using hm
  let k := n - m
  have hmk : m + k = n := Nat.add_sub_of_le hmn
  rw [← hmk]
  simpa only [Nat.add_sub_cancel_left] using
    (externalInsertionFixedCardinalityFiberSum_eq_cauchyFactor
      ε β hβ g externalLabel externalTime m k)

/-- The full arbitrary-external Dyson series is the product of its vacuum-free
part and the normalized vacuum partition series. -/
theorem externalInsertionDysonSeries_eq_vacuumFree_mul_normalizedDysonPartitionSeries
    {E : ℕ} (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) :
    externalInsertionDysonSeries ε β g externalLabel externalTime =
      vacuumFreeExternalInsertionDysonSeries ε β g externalLabel externalTime *
        PowerSeries.normalizeByConstantCoeff
          (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g)) := by
  ext n
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [externalInsertionDysonSeries, vacuumFreeExternalInsertionDysonSeries,
    PowerSeries.coeff_mk]
  exact externalInsertionDysonCoefficient_eq_sum_vacuumFree_mul_normalizedDysonPartitionCoeff
    ε β hβ g externalLabel externalTime n

/-- Partition-function normalization of the diagrammatic arbitrary-external Dyson series
removes exactly the pure-vacuum connected components. Distinct components
meeting the external sector need not be connected to one another. -/
theorem partitionFunctionNormalizedExternalInsertionDysonSeries_eq_vacuumFreeExternalInsertionDysonSeries
    {E : ℕ} (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) :
    partitionFunctionNormalizedExternalInsertionDysonSeries ε β g externalLabel externalTime =
      vacuumFreeExternalInsertionDysonSeries ε β g externalLabel externalTime := by
  rw [partitionFunctionNormalizedExternalInsertionDysonSeries]
  refine Eq.symm ((PowerSeries.eq_mul_inv_iff_mul_eq ?_).2 (Eq.symm ?_))
  · rw [PowerSeries.constantCoeff_normalizeByConstantCoeff
      (Common.constantCoeff_dysonTraceSeries_ne_zero (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g))]
    exact one_ne_zero
  · exact externalInsertionDysonSeries_eq_vacuumFree_mul_normalizedDysonPartitionSeries
      ε β hβ g externalLabel externalTime

end Fermionic
end SecondQuantization
