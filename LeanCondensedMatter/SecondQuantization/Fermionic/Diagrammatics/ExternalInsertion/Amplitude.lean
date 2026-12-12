import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Pairing.MixedOrder
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.VertexDysonAmplitude
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.ExternalInsertionImaginaryTimeOrder
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ImaginaryTimeEvolution
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.TimedFieldContraction
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Core.SlotCongr
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.MixedTimeOrdering
import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Integral
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.ImaginaryTimeOrderSignature

set_option linter.style.header false

/-!
# Fixed-time external-insertion amplitudes and their regularity

## Fermionic external-insertion diagrams

The concrete diagram uses external field labels and quartic vertex labels. Ordered coordinates,
component data, and mixed-order pairing transport are statistics-independent Common constructions.

## Timed-field semantics for arbitrary external insertions

The Common external-insertion field layer supplies the timed field at each mixed atomic
position. This module evaluates the finite-mode free-Gibbs pair contraction there.
Generic pairing transport and its partner coherence are owned by the Common mixed-order pairing module.

The external time-ordering sign and the scalar interaction weight are intentionally left to the
amplitude layer.

## Fixed-time amplitudes for arbitrary external insertions

The canonical fixed flattened leg order is transported to mixed imaginary-time order by
`externalInsertionStandardToMixedAtomicPositionEquiv`. Its permutation sign supplies the fermionic
ordering factor for the full atomic field list. Quartic interaction vertices contribute four
consecutive legs, so no separate interaction-order sign is introduced here.

The fixed-time amplitude is this ordering sign times the generic interaction-vertex weight and the
mixed-time pairing evaluation from the timed-field semantics above.

## Regularity of arbitrary-external fermionic Dyson integrands

At fixed external times, the mixed atomic-leg order is constant on each finite
strict-comparison chamber. Free-Gibbs contractions between fixed canonical legs
vary continuously with interaction times. These facts give continuous chamber
representatives and measurable local boundedness of the full Dyson integrand.
-/

namespace SecondQuantization
namespace Fermionic

/-- Fermionic external-insertion diagrams with ordered interaction slots. -/
abbrev ExternalInsertionWickDiagram (Mode : Type*) (E n : ℕ) : Type _ :=
  Common.ExternalInsertionDiagram (Common.FieldLabel Mode) (Common.QuarticVertexLabel Mode)
    E n (Finset.univ : Finset (Fin n))

end Fermionic
end SecondQuantization

namespace SecondQuantization
namespace Fermionic

open Combinatorics
open Common

variable {Mode : Type*} [LinearOrder Mode]

/-- Free Gibbs pair contraction on mixed-time atomic positions. -/
noncomputable def externalInsertionMixedTimeOrderedAtomicPairValue
    [Fintype Mode] {E n : ℕ}
    (ε : Mode → ℝ) (β : ℝ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → Common.QuarticVertexLabel Mode) (σ : Fin n → ℝ)
    (a b : Fin (2 * (2 * n + E))) : ℂ :=
  grandCanonicalTimedFieldPairContraction ε β 0
    (externalInsertionMixedTimeOrderedAtomicFieldFamily externalLabel externalTime q σ a)
    (externalInsertionMixedTimeOrderedAtomicFieldFamily externalLabel externalTime q σ b)


/-- The actual finite-mode free-Gibbs contraction is invariant under the induced
relabeling of atomic legs, with both times and field labels pulled back along the
same slot maps. The endpoints retain the order `a, b`; reversing an *ambient
normalized pair* is a separate issue when transporting fermionic signs. -/
theorem externalInsertionMixedTimeOrderedAtomicPairValue_map
    [Fintype Mode] {E₁ E₂ m n : ℕ}
    (ε : Mode → ℝ) (β : ℝ)
    (fExternal : Fin (2 * E₁) → Fin (2 * E₂))
    (fInteraction : Fin m → Fin n)
    (externalLabel : Fin (2 * E₂) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E₂) → ℝ)
    (q : Fin n → Common.QuarticVertexLabel Mode) (σ : Fin n → ℝ)
    (a b : OrderedExternalInsertionLeg E₁ m) :
    externalInsertionMixedTimeOrderedAtomicPairValue ε β
        externalLabel externalTime q σ
        (externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
          (orderedExternalInsertionLegMap fExternal fInteraction a))
        (externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
          (orderedExternalInsertionLegMap fExternal fInteraction b)) =
      externalInsertionMixedTimeOrderedAtomicPairValue ε β
        (externalLabel ∘ fExternal) (externalTime ∘ fExternal)
        (q ∘ fInteraction) (σ ∘ fInteraction)
        (externalInsertionMixedTimeOrderedAtomicLegPosition
          (externalTime ∘ fExternal) (σ ∘ fInteraction) a)
        (externalInsertionMixedTimeOrderedAtomicLegPosition
          (externalTime ∘ fExternal) (σ ∘ fInteraction) b) := by
  simp only [externalInsertionMixedTimeOrderedAtomicPairValue,
    externalInsertionMixedTimeOrderedAtomicFieldFamily,
    externalInsertionMixedTimeOrderedAtomicLegEquiv_position,
    orderedExternalInsertionLegField_map]

variable [Fintype Mode]

/-- Fermionic pairing evaluation of one external-insertion diagram in mixed-time atomic order.
Interaction couplings and the external time-ordering sign are not included here. -/
noncomputable def ExternalInsertionWickDiagram.mixedPairingValue {E n : ℕ}
    (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) : ℂ :=
  vertexPairingEvaluation Common.Statistics.fermion
    (ExternalInsertionDiagram.vertexDiagramEquiv d).1
    ((externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).trans
      d.vertexDiagramLegEquiv)
    (externalInsertionMixedTimeOrderedAtomicPairValue ε β
      d.externalLabel externalTime d.vertexLabelSequence σ)

/-- The general vertex evaluation in mixed-time coordinates recovers the
existing ordered Wick pairing, with no assumptions on equality of times. -/
theorem ExternalInsertionWickDiagram.mixedPairingValue_eq {E n : ℕ}
    (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    d.mixedPairingValue ε β externalTime σ =
      (d.pairingInMixedOrder externalTime σ).evaluation
        ((d.pairingInMixedOrder externalTime σ).weight Common.Statistics.fermion)
        (externalInsertionMixedTimeOrderedAtomicPairValue ε β
          d.externalLabel externalTime d.vertexLabelSequence σ) := by
  unfold ExternalInsertionWickDiagram.mixedPairingValue vertexPairingEvaluation
  rw [d.vertexDiagram_pairing, PairingOn.transport_trans]
  have h : (((externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).trans
      d.vertexDiagramLegEquiv).trans d.vertexDiagramLegEquiv.symm) =
        externalInsertionMixedTimeAmbientPositionEquiv externalTime σ := by
    apply Equiv.ext
    intro i
    exact d.vertexDiagramLegEquiv.symm_apply_apply _
  rw [h]
  rfl



end Fermionic
end SecondQuantization

namespace SecondQuantization
namespace Fermionic

open Common

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- Fixed-time amplitude of an arbitrary external-insertion Wick diagram. -/
noncomputable def ExternalInsertionWickDiagram.fixedTimeAmplitude {E n : ℕ}
    (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : Common.QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) : ℂ :=
  externalInsertionMixedAtomicOrderSign externalTime σ *
    d.vertexWeight g *
      d.mixedPairingValue ε β externalTime σ

/-- Dyson-signed fixed-time amplitude. The perturbative factor `(-1)^n` is kept separate from
the mixed-time ordering sign carried by `fixedTimeAmplitude`. -/
noncomputable def ExternalInsertionWickDiagram.dysonFixedTimeAmplitude {E n : ℕ}
    (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : Common.QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) : ℂ :=
  (-1 : ℂ) ^ n * d.fixedTimeAmplitude ε β g externalTime σ


/-- The complete fixed-time physical Wick diagram amplitude, including
its fermionic ordering sign, interaction coupling product, and oriented
free-Gibbs pairing evaluation, is invariant under any permutation of
quartic interaction vertices and their time/label assignments, provided
the interaction times are injective. -/
theorem ExternalInsertionWickDiagram.slotCongr_fixedTimeAmplitude_eq_of_injective
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (e : ↥(Finset.univ : Finset (Fin n)) ≃
      ↥(Finset.univ : Finset (Fin n)))
    (ε : Mode → ℝ) (β : ℝ) (g : Common.QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (hσ : Function.Injective σ) :
    ExternalInsertionWickDiagram.fixedTimeAmplitude (d.slotCongr e) ε β g externalTime
        (σ ∘ fun v => (e.symm ⟨v, Finset.mem_univ v⟩).1) =
      d.fixedTimeAmplitude ε β g externalTime σ := by
  simp only [ExternalInsertionWickDiagram.fixedTimeAmplitude,
    externalInsertionMixedAtomicOrderSign_eq_of_externalTimes externalTime
      (σ ∘ fun v => (e.symm ⟨v, Finset.mem_univ v⟩).1) σ,
    d.slotCongr_vertexWeight e g]
  simp only [ExternalInsertionWickDiagram.mixedPairingValue_eq]
  rw [d.slotCongr_pairingInMixedOrder_eq_of_injective e externalTime σ hσ]
  have hkernel :
      externalInsertionMixedTimeOrderedAtomicPairValue ε β
          (d.slotCongr e).externalLabel externalTime
          (d.slotCongr e).vertexLabelSequence
          (σ ∘ fun v => (e.symm ⟨v, Finset.mem_univ v⟩).1) =
        externalInsertionMixedTimeOrderedAtomicPairValue ε β
          d.externalLabel externalTime d.vertexLabelSequence σ := by
    funext a b
    unfold externalInsertionMixedTimeOrderedAtomicPairValue
    have hfields := externalInsertionMixedTimeOrderedAtomicFieldFamily_perm_slots
      d.externalLabel externalTime d.vertexLabelSequence σ hσ
      (externalInsertionInteractionSlotPerm e)
    change externalInsertionMixedTimeOrderedAtomicFieldFamily
        (d.slotCongr e).externalLabel externalTime
        (d.slotCongr e).vertexLabelSequence
        (σ ∘ fun v => (e.symm ⟨v, Finset.mem_univ v⟩).1) =
      externalInsertionMixedTimeOrderedAtomicFieldFamily
        d.externalLabel externalTime d.vertexLabelSequence σ at hfields
    rw [hfields]
  rw [hkernel]

end Fermionic
end SecondQuantization

namespace SecondQuantization
namespace Fermionic

open Combinatorics
open Common

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- Extend the Dyson integrand on a chamber to a globally continuous function by
freezing the mixed-leg permutation and pairing, but not the field times. -/
private noncomputable def ExternalInsertionWickDiagram.dysonFixedTimeChamberRepresentative
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : Common.QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) (σ₀ : Fin n → ℝ) :
    (Fin n → ℝ) → ℂ :=
  let p := d.pairingInMixedOrder externalTime σ₀
  let order := externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime σ₀
  fun σ =>
    let fields := (orderedExternalInsertionLegField d.externalLabel externalTime
      d.vertexLabelSequence σ) ∘ order
    ((-1 : ℂ) ^ n * externalInsertionMixedAtomicOrderSign externalTime σ₀ *
      d.vertexWeight g * p.weight Common.Statistics.fermion) *
    ∏ pr ∈ p.pairs,
      grandCanonicalTimedFieldPairContraction ε β 0 (fields pr.1) (fields pr.2)

private theorem ExternalInsertionWickDiagram.dysonFixedTimeChamberRepresentative_eq_of_sameChamber
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : Common.QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) (σ₀ σ : Fin n → ℝ)
    (hSignature : externalInsertionOrderSignature externalTime σ₀ =
      externalInsertionOrderSignature externalTime σ) :
    d.dysonFixedTimeChamberRepresentative ε β g externalTime σ₀ σ =
      d.dysonFixedTimeAmplitude ε β g externalTime σ := by
  have hlegs :=
    externalInsertionMixedTimeOrderedAtomicLegEquiv_eq_of_comparisons
      externalTime σ₀ σ
      ((externalInsertionOrderSignature_eq_iff externalTime σ₀ σ).mp hSignature)
  simp only [ExternalInsertionWickDiagram.dysonFixedTimeAmplitude,
    ExternalInsertionWickDiagram.fixedTimeAmplitude,
    ExternalInsertionWickDiagram.mixedPairingValue_eq]
  dsimp [ExternalInsertionWickDiagram.dysonFixedTimeChamberRepresentative,
    PairingOn.evaluation,
    externalInsertionMixedTimeOrderedAtomicPairValue,
    externalInsertionMixedTimeOrderedAtomicFieldFamily,
    externalInsertionMixedAtomicOrderSign,
    ExternalInsertionDiagram.pairingInMixedOrder,
    externalInsertionMixedTimeAmbientPositionEquiv,
    externalInsertionStandardToMixedAtomicPositionEquiv]
  rw [hlegs]
  ring

/-- The arbitrary-external fermionic Dyson fixed-time integrand is measurable
and uniformly bounded on each finite interaction-time cube. -/
theorem ExternalInsertionWickDiagram.measurableLocallyBounded_dysonFixedTimeAmplitude
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : Common.QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) :
    intervalIntegral.MeasurableLocallyBounded
      (fun σ : Fin n → ℝ => d.dysonFixedTimeAmplitude ε β g externalTime σ) := by
  apply intervalIntegral.measurableLocallyBounded_of_finite_continuous_signature
    (signature := externalInsertionOrderSignature externalTime)
    (branch := fun s =>
      d.dysonFixedTimeChamberRepresentative ε β g externalTime
        (intervalIntegral.finiteSignatureBase (externalInsertionOrderSignature externalTime) s))
  · intro s
    simpa [externalInsertionOrderSignatureFiber] using
      measurableSet_externalInsertionOrderSignatureFiber externalTime s
  · intro s
    let σ₀ := intervalIntegral.finiteSignatureBase (externalInsertionOrderSignature externalTime) s
    let p := d.pairingInMixedOrder externalTime σ₀
    let order := externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime σ₀
    let fields (σ : Fin n → ℝ) (a : Fin (2 * (2 * n + E))) :=
      orderedExternalInsertionLegField d.externalLabel externalTime d.vertexLabelSequence σ
        (order a)
    let weight : ℂ := (-1 : ℂ) ^ n * externalInsertionMixedAtomicOrderSign externalTime σ₀ *
      d.vertexWeight g * p.weight Common.Statistics.fermion
    have htime (a : Fin (2 * (2 * n + E))) :
        Continuous (fun σ : Fin n → ℝ => (fields σ a).time) := by
      dsimp only [fields]
      cases h : order a with
      | inl e => exact continuous_const
      | inr leg => exact continuous_apply leg.1.1
    have hfield (a : Fin (2 * (2 * n + E))) (σ : Fin n → ℝ) :
        (⟨(fields σ a).time, (fields 0 a).label⟩ : TimedField Mode) = fields σ a := by
      dsimp only [fields]
      cases order a <;> rfl
    change Continuous (fun σ : Fin n → ℝ => p.evaluation weight
      (fun a b => grandCanonicalTimedFieldPairContraction ε β 0 (fields σ a) (fields σ b)))
    simpa only [hfield] using
      (continuous_grandCanonicalTimedFieldPairingEvaluation
        (X := Fin n → ℝ) (α := Fin (2 * (2 * n + E))) ε β 0 p weight
        (fun a => (fields 0 a).label) (fun a σ => (fields σ a).time) htime)
  · intro σ
    symm
    apply d.dysonFixedTimeChamberRepresentative_eq_of_sameChamber
    exact intervalIntegral.finiteSignatureBase_signature_eq _ σ

end Fermionic
end SecondQuantization
