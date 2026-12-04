import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Pairing.MixedOrder
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.QuarticInteraction
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Leg
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.FieldProduct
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

This module is the first concrete fermionic consumer of the statistics-independent
`ExternalInsertionMixedOrder` layer.  It attaches a `TimedField` to each canonical external or
quartic leg, pulls that field family to mixed-time atomic positions, and evaluates the finite-mode
free-Gibbs pair contraction there. Generic pairing transport and its partner coherence are owned by
the Common mixed-order pairing module.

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
  Common.ExternalInsertionDiagram (Common.FieldLabel Mode) (QuarticVertexLabel Mode)
    E n (Finset.univ : Finset (Fin n))

end Fermionic
end SecondQuantization

namespace SecondQuantization
namespace Fermionic

open Combinatorics
open Common

variable {Mode : Type*} [LinearOrder Mode]

/-- Field label carried by one canonical external-insertion leg. -/
def orderedExternalInsertionLegFieldLabel {E n : ℕ}
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (q : Fin n → QuarticVertexLabel Mode) :
    OrderedExternalInsertionLeg E n → Common.FieldLabel Mode
  | .inl e => externalLabel e
  | .inr leg => (Common.quarticLocalLeg (q leg.1.1) leg.2)

/-- Imaginary time carried by one canonical external-insertion leg. -/
def orderedExternalInsertionLegTime {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    OrderedExternalInsertionLeg E n → ℝ
  | .inl e => externalTime e
  | .inr leg => σ leg.1.1

/-- Time-labelled field carried by one canonical external-insertion leg. -/
def orderedExternalInsertionLegField {E n : ℕ}
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → QuarticVertexLabel Mode) (σ : Fin n → ℝ)
    (leg : OrderedExternalInsertionLeg E n) : TimedField Mode :=
  ⟨orderedExternalInsertionLegTime externalTime σ leg,
    orderedExternalInsertionLegFieldLabel externalLabel q leg⟩

/-- Mixed-time atomic field family obtained by reading the canonical leg represented at each mixed
position. -/
noncomputable def externalInsertionMixedTimeOrderedAtomicFieldFamily {E n : ℕ}
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → QuarticVertexLabel Mode) (σ : Fin n → ℝ) :
    Fin (2 * (2 * n + E)) → TimedField Mode :=
  fun p => orderedExternalInsertionLegField externalLabel externalTime q σ
    (externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime σ p)

/-- Free Gibbs pair contraction on mixed-time atomic positions. -/
noncomputable def externalInsertionMixedTimeOrderedAtomicPairValue
    [Fintype Mode] {E n : ℕ}
    (ε : Mode → ℝ) (β : ℝ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → QuarticVertexLabel Mode) (σ : Fin n → ℝ)
    (a b : Fin (2 * (2 * n + E))) : ℂ :=
  grandCanonicalTimedFieldPairContraction ε β 0
    (externalInsertionMixedTimeOrderedAtomicFieldFamily externalLabel externalTime q σ a)
    (externalInsertionMixedTimeOrderedAtomicFieldFamily externalLabel externalTime q σ b)


omit [LinearOrder Mode] in
/-- Relabeling external and interaction slots preserves the concrete time-labelled field
on each canonical atomic leg. The maps need not be order preserving: this identity
concerns the identity of the field, not the fermionic permutation sign. -/
theorem orderedExternalInsertionLegField_map
    {E₁ E₂ m n : ℕ}
    (fExternal : Fin (2 * E₁) → Fin (2 * E₂))
    (fInteraction : Fin m → Fin n)
    (externalLabel : Fin (2 * E₂) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E₂) → ℝ)
    (q : Fin n → QuarticVertexLabel Mode) (σ : Fin n → ℝ)
    (leg : OrderedExternalInsertionLeg E₁ m) :
    orderedExternalInsertionLegField
        (externalLabel ∘ fExternal) (externalTime ∘ fExternal)
        (q ∘ fInteraction) (σ ∘ fInteraction) leg =
      orderedExternalInsertionLegField externalLabel externalTime q σ
        (orderedExternalInsertionLegMap fExternal fInteraction leg) := by
  rcases leg with e | ⟨v, l⟩ <;> rfl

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
    (q : Fin n → QuarticVertexLabel Mode) (σ : Fin n → ℝ)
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
  let pairing := d.pairingInMixedOrder externalTime σ
  pairing.evaluation (pairing.weight Common.Statistics.fermion)
    (externalInsertionMixedTimeOrderedAtomicPairValue ε β
      d.externalLabel externalTime d.vertexLabelSequence σ)


omit [LinearOrder Mode] [Fintype Mode] in
/-- Under an injective interaction-time assignment, the *actual*
mixed-time field at each atomic position is unchanged by a permutation
of quartic interaction vertices. External times may coincide with
interaction times: the mixed-time ordering is still preserved by the
external-first tie convention.

This is an identity of `TimedField` values, before Gibbs contraction
or fermionic crossing weights are applied. -/
theorem ExternalInsertionWickDiagram.slotCongr_mixedAtomicFieldFamily_eq_of_injective
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (e : ↥(Finset.univ : Finset (Fin n)) ≃
      ↥(Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (hσ : Function.Injective σ) :
    externalInsertionMixedTimeOrderedAtomicFieldFamily
        (d.slotCongr e).externalLabel externalTime
        (d.slotCongr e).vertexLabelSequence
        (σ ∘ fun v => (e.symm ⟨v, Finset.mem_univ v⟩).1) =
      externalInsertionMixedTimeOrderedAtomicFieldFamily
        d.externalLabel externalTime d.vertexLabelSequence σ := by
  let p := externalInsertionInteractionSlotPerm e
  have htime :
      (σ ∘ fun v : Fin n => (e.symm ⟨v, Finset.mem_univ v⟩).1) =
        σ ∘ p.symm := rfl
  have hlabel : (d.slotCongr e).externalLabel = d.externalLabel := rfl
  have hvertex :
      (d.slotCongr e).vertexLabelSequence = d.vertexLabelSequence ∘ p.symm := by
    funext v
    rfl
  funext i
  simp only [externalInsertionMixedTimeOrderedAtomicFieldFamily, htime, hlabel, hvertex]
  rw [externalInsertionMixedTimeOrderedAtomicLegEquiv_perm_slots
    externalTime σ hσ p i]
  cases hleg : externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime σ i with
  | inl a => rfl
  | inr pair =>
      rcases pair with ⟨⟨v, hv⟩, l⟩
      simp [orderedExternalInsertionLegMap, orderedExternalInsertionLegField,
        orderedExternalInsertionLegFieldLabel, orderedExternalInsertionLegTime]

/-- Under distinct interaction times, both the actual physical
mixed-time Wick pairing and its oriented free-Gibbs pair kernel agree
pointwise after arbitrary vertex reindexing. Consequently the full
fermionic pairing evaluation, including its crossing weight, agrees. -/
theorem ExternalInsertionWickDiagram.slotCongr_mixedPairingValue_eq_of_injective
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (e : ↥(Finset.univ : Finset (Fin n)) ≃
      ↥(Finset.univ : Finset (Fin n)))
    (ε : Mode → ℝ) (β : ℝ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (hσ : Function.Injective σ) :
    ExternalInsertionWickDiagram.mixedPairingValue (d.slotCongr e) ε β externalTime
        (σ ∘ fun v => (e.symm ⟨v, Finset.mem_univ v⟩).1) =
      d.mixedPairingValue ε β externalTime σ := by
  unfold ExternalInsertionWickDiagram.mixedPairingValue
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
    rw [d.slotCongr_mixedAtomicFieldFamily_eq_of_injective e externalTime σ hσ]
  rw [hkernel]

end Fermionic
end SecondQuantization

namespace SecondQuantization
namespace Fermionic

open Common

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- Fixed-time amplitude of an arbitrary external-insertion Wick diagram. -/
noncomputable def ExternalInsertionWickDiagram.fixedTimeAmplitude {E n : ℕ}
    (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) : ℂ :=
  externalInsertionMixedAtomicOrderSign externalTime σ *
    d.vertexWeight g *
      d.mixedPairingValue ε β externalTime σ

/-- Dyson-signed fixed-time amplitude. The perturbative factor `(-1)^n` is kept separate from
the mixed-time ordering sign carried by `fixedTimeAmplitude`. -/
noncomputable def ExternalInsertionWickDiagram.dysonFixedTimeAmplitude {E n : ℕ}
    (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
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
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (hσ : Function.Injective σ) :
    ExternalInsertionWickDiagram.fixedTimeAmplitude (d.slotCongr e) ε β g externalTime
        (σ ∘ fun v => (e.symm ⟨v, Finset.mem_univ v⟩).1) =
      d.fixedTimeAmplitude ε β g externalTime σ := by
  simp only [ExternalInsertionWickDiagram.fixedTimeAmplitude,
    externalInsertionMixedAtomicOrderSign_eq_of_externalTimes externalTime
      (σ ∘ fun v => (e.symm ⟨v, Finset.mem_univ v⟩).1) σ,
    d.slotCongr_vertexWeight e g,
    d.slotCongr_mixedPairingValue_eq_of_injective e ε β externalTime σ hσ]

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
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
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
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) (σ₀ σ : Fin n → ℝ)
    (hSignature : externalInsertionOrderSignature externalTime σ₀ =
      externalInsertionOrderSignature externalTime σ) :
    d.dysonFixedTimeChamberRepresentative ε β g externalTime σ₀ σ =
      d.dysonFixedTimeAmplitude ε β g externalTime σ := by
  have hlegs :=
    externalInsertionMixedTimeOrderedAtomicLegEquiv_eq_of_comparisons
      externalTime σ₀ σ
      ((externalInsertionOrderSignature_eq_iff externalTime σ₀ σ).mp hSignature)
  dsimp [ExternalInsertionWickDiagram.dysonFixedTimeChamberRepresentative,
    ExternalInsertionWickDiagram.dysonFixedTimeAmplitude,
    ExternalInsertionWickDiagram.fixedTimeAmplitude,
    ExternalInsertionWickDiagram.mixedPairingValue, PairingOn.evaluation,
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
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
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
    unfold ExternalInsertionWickDiagram.dysonFixedTimeChamberRepresentative
    apply continuous_const.mul
    apply continuous_finsetProd
    intro pr _
    simp only [grandCanonicalTimedFieldPairContraction_eq, Function.comp_apply,
      orderedExternalInsertionLegField, orderedExternalInsertionLegTime,
      orderedExternalInsertionLegFieldLabel]
    split <;> split <;> fun_prop
  · intro σ
    symm
    apply d.dysonFixedTimeChamberRepresentative_eq_of_sameChamber
    exact intervalIntegral.finiteSignatureBase_signature_eq _ σ

end Fermionic
end SecondQuantization
