import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.TwoPointDiagramExpansion.Semantics.Reindexing
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.TimedField

set_option linter.style.header false

/-!
# Mixed two-point density-state pair contractions

A fermionic atomic field at imaginary time is an explicit exponential scalar multiplying a bare
creation or annihilation operator. This module owns the two-point semantic pair-contraction API:
transport between mixed-order pairs and standard two-point legs using the general external-insertion
field descriptors.
The diagram-independent free-Gibbs contraction of time-labelled fields is owned by
`Fermionic.Thermal`.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics
open Common

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

omit [LinearOrder Mode] [Fintype Mode] in
private theorem map_externalInsertionLegField_twoPointTimedEventAtomicLegs
    {n : ℕ} (i j : Mode) (τ τ' : ℝ)
    (q : Fin n → QuarticVertexLabel Mode) (σ : Fin n → ℝ)
    (event : TwoPointTimedEvent n) :
    (twoPointTimedEventAtomicLegs event).map
        (orderedExternalInsertionLegField (E := 1)
          (Common.twoPointExternalLabels i j) (twoPointExternalTimes τ τ') q σ) =
      twoPointTimedEventAtomicFields i j τ τ' q σ event := by
  cases event with
  | inl e =>
      simp [twoPointTimedEventAtomicLegs, twoPointTimedEventAtomicFields,
        orderedExternalInsertionLegField, orderedExternalInsertionLegTime,
        orderedExternalInsertionLegFieldLabel]
  | inr v =>
      simp [twoPointTimedEventAtomicLegs, twoPointTimedEventAtomicFields,
        orderedExternalInsertionLegField, orderedExternalInsertionLegTime,
        orderedExternalInsertionLegFieldLabel]

omit [LinearOrder Mode] [Fintype Mode] in
private theorem map_externalInsertionLegField_mixedTimeOrderedAtomicLegs
    {n : ℕ} (i j : Mode) (τ τ' : ℝ)
    (q : Fin n → QuarticVertexLabel Mode) (σ : Fin n → ℝ) :
    (mixedTimeOrderedAtomicLegs τ τ' σ).map
        (orderedExternalInsertionLegField (E := 1)
          (Common.twoPointExternalLabels i j) (twoPointExternalTimes τ τ') q σ) =
      mixedTimeOrderedAtomicFields i j τ τ' q σ := by
  unfold mixedTimeOrderedAtomicLegs mixedTimeOrderedAtomicFields
  let events := orderedTwoPointTimedEvents τ τ' σ
  change (events.flatMap twoPointTimedEventAtomicLegs).map
      (orderedExternalInsertionLegField (E := 1)
          (Common.twoPointExternalLabels i j) (twoPointExternalTimes τ τ') q σ) =
    events.flatMap (twoPointTimedEventAtomicFields i j τ τ' q σ)
  induction events with
  | nil => rfl
  | cons event events ih =>
      rw [List.flatMap_cons, List.map_append, List.flatMap_cons,
        map_externalInsertionLegField_twoPointTimedEventAtomicLegs, ih]

omit [LinearOrder Mode] [Fintype Mode] in
/-- The mixed field family at an atomic position is exactly the descriptor of the fixed standard leg
represented at that position. -/
theorem mixedTimeOrderedAtomicFieldFamily_eq_externalInsertionLegField
    {n : ℕ} (i j : Mode) (τ τ' : ℝ)
    (q : Fin n → QuarticVertexLabel Mode) (σ : Fin n → ℝ)
    (p : Fin (2 * (2 * n + 1))) :
    mixedTimeOrderedAtomicFieldFamily i j τ τ' q σ p =
      orderedExternalInsertionLegField (E := 1)
          (Common.twoPointExternalLabels i j) (twoPointExternalTimes τ τ') q σ
        (mixedTimeOrderedAtomicLegEquiv τ τ' σ p) := by
  let fields := mixedTimeOrderedAtomicFields i j τ τ' q σ
  let legs := mixedTimeOrderedAtomicLegs τ τ' σ
  have hFieldsLen : fields.length = 2 * (2 * n + 1) := by
    exact mixedTimeOrderedAtomicFields_length i j τ τ' q σ
  have hLegsLen : legs.length = 2 * (2 * n + 1) := by
    exact mixedTimeOrderedAtomicLegs_length τ τ' σ
  have hpFields : p.1 < fields.length := by
    rw [hFieldsLen]
    exact p.2
  have hpLegs : p.1 < legs.length := by
    rw [hLegsLen]
    exact p.2
  have hMaps :
      fields = legs.map (orderedExternalInsertionLegField (E := 1)
          (Common.twoPointExternalLabels i j) (twoPointExternalTimes τ τ') q σ) := by
    exact (map_externalInsertionLegField_mixedTimeOrderedAtomicLegs i j τ τ' q σ).symm
  have hMappedAt :
      fields[p.1]'hpFields =
        (legs.map (orderedExternalInsertionLegField (E := 1)
          (Common.twoPointExternalLabels i j) (twoPointExternalTimes τ τ') q σ))[p.1]'(by
          simpa using hpLegs) := by
    have hOpt := congrArg (fun xs => xs[p.1]?) hMaps
    simpa [hpFields, hpLegs] using hOpt
  change fields[p.1]'hpFields = _
  calc
    fields[p.1]'hpFields =
        (legs.map (orderedExternalInsertionLegField (E := 1)
          (Common.twoPointExternalLabels i j) (twoPointExternalTimes τ τ') q σ))[p.1]'(by
          simpa using hpLegs) := hMappedAt
    _ = orderedExternalInsertionLegField (E := 1)
          (Common.twoPointExternalLabels i j) (twoPointExternalTimes τ τ') q σ (legs[p.1]'hpLegs) :=
      (List.getElem_map_rev (orderedExternalInsertionLegField (E := 1)
          (Common.twoPointExternalLabels i j) (twoPointExternalTimes τ τ') q σ)).symm
    _ = orderedExternalInsertionLegField (E := 1)
          (Common.twoPointExternalLabels i j) (twoPointExternalTimes τ τ') q σ
        (mixedTimeOrderedAtomicLegEquiv τ τ' σ p) := by
      rfl

omit [LinearOrder Mode] [Fintype Mode] in
/-- The two-point mixed-time fields coincide with the general external family
at each position, preserving the oriented Gibbs contraction. -/
theorem mixedTimeOrderedAtomicFieldFamily_eq_externalInsertion
    {n : ℕ} (i j : Mode) (τ τ' : ℝ)
    (q : Fin n → QuarticVertexLabel Mode) (σ : Fin n → ℝ) :
    mixedTimeOrderedAtomicFieldFamily i j τ τ' q σ =
      externalInsertionMixedTimeOrderedAtomicFieldFamily (E := 1)
        (Common.twoPointExternalLabels i j) (twoPointExternalTimes τ τ') q σ := by
  funext p
  simp only [mixedTimeOrderedAtomicFieldFamily_eq_externalInsertionLegField,
    mixedTimeOrderedAtomicLegEquiv_eq_externalInsertion,
    externalInsertionMixedTimeOrderedAtomicFieldFamily]

/-- Density-state contraction associated with two fixed standard two-point legs. -/
noncomputable def orderedTwoPointLegPairContraction
    {n : ℕ} (ε : Mode → ℝ) (β : ℝ) (i j : Mode) (τ τ' : ℝ)
    (q : Fin n → QuarticVertexLabel Mode) (σ : Fin n → ℝ)
    (x y : OrderedTwoPointLeg n) : ℂ :=
  grandCanonicalTimedFieldPairContraction ε β 0
    (orderedExternalInsertionLegField (E := 1)
          (Common.twoPointExternalLabels i j) (twoPointExternalTimes τ τ') q σ x)
    (orderedExternalInsertionLegField (E := 1)
          (Common.twoPointExternalLabels i j) (twoPointExternalTimes τ τ') q σ y)

/-- Canonical free Gibbs density-state contraction attached to one normalized pair in the actual
mixed-time pairing. -/
noncomputable def FixedExternalTwoPointWickDiagram.mixedPairContractionValue
    {n : ℕ} {i j : Mode} (d : FixedExternalTwoPointWickDiagram Mode n i j)
    (ε : Mode → ℝ) (β : ℝ) (τ τ' : ℝ) (σ : Fin n → ℝ)
    (pr : (d.1.pairingInMixedOrder τ τ' σ).NormalizedPair) : ℂ :=
  mixedTimeOrderedAtomicPairValue ε β i j τ τ' σ d.vertexLabelSequence
    pr.1.1 pr.1.2

/-- The contraction used by a normalized mixed pair is the density-state contraction of the two
fixed standard legs represented by its endpoints. -/
theorem FixedExternalTwoPointWickDiagram.mixedPairContractionValue_eq_orderedTwoPointLegPairContraction
    {n : ℕ} {i j : Mode} (d : FixedExternalTwoPointWickDiagram Mode n i j)
    (ε : Mode → ℝ) (β : ℝ) (τ τ' : ℝ) (σ : Fin n → ℝ)
    (pr : (d.1.pairingInMixedOrder τ τ' σ).NormalizedPair) :
    d.mixedPairContractionValue ε β τ τ' σ pr =
      orderedTwoPointLegPairContraction ε β i j τ τ' d.vertexLabelSequence σ
        (mixedTimeOrderedAtomicLegEquiv τ τ' σ pr.1.1)
        (mixedTimeOrderedAtomicLegEquiv τ τ' σ pr.1.2) := by
  unfold FixedExternalTwoPointWickDiagram.mixedPairContractionValue
    mixedTimeOrderedAtomicPairValue orderedTwoPointLegPairContraction
  rw [mixedTimeOrderedAtomicFieldFamily_eq_externalInsertionLegField,
    mixedTimeOrderedAtomicFieldFamily_eq_externalInsertionLegField]

end Fermionic
end SecondQuantization
