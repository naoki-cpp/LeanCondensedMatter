import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Pairing.MixedOrder
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.PairingWeight
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.TimeOrder
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ImaginaryTimeEvolution
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.TimedFieldContraction
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.MixedTimeOrdering
import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Integral

set_option linter.style.header false

/-!
# Fixed-time external-insertion amplitudes and their regularity

Evaluate the pairing in the same mixed-time coordinates as the free-Gibbs
contractions. The pairing weight, the sign for rearranging the full field list,
and the Dyson factor are distinct. Even quartic blocks contribute no extra
permutation sign.

At fixed external times, each atomic order selects a continuous branch, including
on its assigned ties. Only the relabelling law assumes distinct interaction times;
regularity does not require a globally continuous integrand.
-/

namespace SecondQuantization
namespace Fermionic

/-- Fermionic external-insertion diagrams with ordered interaction slots. -/
abbrev ExternalInsertionWickDiagram (Mode : Type*) (E n : ℕ) : Type _ :=
  Common.ExternalInsertionDiagram (Common.FieldLabel Mode) (Common.QuarticVertexLabel Mode)
    E n (Finset.univ : Finset (Fin n))

open Combinatorics Common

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
    (a b : Fin (2 * (2 * m + E₁))) :
    let localLeg := externalInsertionMixedTimeOrderedAtomicLegEquiv
      (externalTime ∘ fExternal) (σ ∘ fInteraction)
    externalInsertionMixedTimeOrderedAtomicPairValue ε β
        externalLabel externalTime q σ
        (externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
          (Sum.map fExternal (Prod.map fInteraction id) (localLeg a)))
        (externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
          (Sum.map fExternal (Prod.map fInteraction id) (localLeg b))) =
      externalInsertionMixedTimeOrderedAtomicPairValue ε β
        (externalLabel ∘ fExternal) (externalTime ∘ fExternal)
        (q ∘ fInteraction) (σ ∘ fInteraction) a b := by
  dsimp only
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
  let p := d.pairingInMixedOrder externalTime σ
  p.evaluation (p.weight .fermion)
    (externalInsertionMixedTimeOrderedAtomicPairValue ε β
      d.externalLabel externalTime d.vertexLabelSequence σ)

/-- Fixed-time amplitude of an arbitrary external-insertion Wick diagram. -/
noncomputable def ExternalInsertionWickDiagram.fixedTimeAmplitude {E n : ℕ}
    (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : Common.QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) : ℂ :=
  externalInsertionMixedAtomicOrderSign externalTime σ *
    d.vertexWeight g *
      d.mixedPairingValue ε β externalTime σ

/-- The Dyson-signed amplitude uses the negative coupling at each interaction vertex.
The external ordering sign is independent of the coupling. -/
noncomputable def ExternalInsertionWickDiagram.dysonFixedTimeAmplitude {E n : ℕ}
    (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : Common.QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) : ℂ :=
  d.fixedTimeAmplitude ε β (fun q => (-1 : ℂ) * g q) externalTime σ

/-- A product of Dyson signs over interaction vertices is the usual order-`n` sign. -/
theorem ExternalInsertionWickDiagram.dysonFixedTimeAmplitude_eq_sign_mul {E n : ℕ}
    (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : Common.QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    d.dysonFixedTimeAmplitude ε β g externalTime σ =
      (-1 : ℂ) ^ n * d.fixedTimeAmplitude ε β g externalTime σ := by
  simp only [ExternalInsertionWickDiagram.dysonFixedTimeAmplitude,
    ExternalInsertionWickDiagram.fixedTimeAmplitude, ExternalInsertionDiagram.vertexWeight,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Fintype.card_fin]
  ring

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
    d.slotCongr_vertexWeight e g, ExternalInsertionWickDiagram.mixedPairingValue,
    d.slotCongr_pairingInMixedOrder_eq_of_injective e externalTime σ hσ]
  apply congrArg (externalInsertionMixedAtomicOrderSign externalTime σ * d.vertexWeight g * ·)
  apply congrArg ((d.pairingInMixedOrder externalTime σ).evaluation _)
  exact congrArg (fun fields : Fin (2 * (2 * n + E)) → TimedField Mode =>
      fun a b => grandCanonicalTimedFieldPairContraction ε β 0 (fields a) (fields b))
    (externalInsertionMixedTimeOrderedAtomicFieldFamily_perm_slots
      d.externalLabel externalTime d.vertexLabelSequence σ hσ
      (externalInsertionInteractionSlotPerm e))

/-- The arbitrary-external fermionic Dyson fixed-time integrand is measurable
and uniformly bounded on each finite interaction-time cube. -/
theorem ExternalInsertionWickDiagram.measurableLocallyBounded_dysonFixedTimeAmplitude
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : Common.QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) :
    intervalIntegral.MeasurableLocallyBounded
      (fun σ : Fin n → ℝ => d.dysonFixedTimeAmplitude ε β g externalTime σ) := by
  let legEquiv := FiniteIndex.singletonBlockUnivEquiv (r := 2) E n
  let pairing (order : Fin (2 * (2 * n + E)) ≃ Fin (2 * E) ⊕ (Fin n × Fin 4)) :=
    d.pairing.transport (order.trans legEquiv.symm)
  let factor := externalInsertionMixedAtomicOrderSign externalTime (0 : Fin n → ℝ) *
    d.vertexWeight (fun q => (-1 : ℂ) * g q)
  let fields (order : Fin (2 * (2 * n + E)) ≃ Fin (2 * E) ⊕ (Fin n × Fin 4))
      (σ : Fin n → ℝ) (a : Fin (2 * (2 * n + E))) :=
    orderedExternalInsertionLegField d.externalLabel externalTime d.vertexLabelSequence σ (order a)
  apply intervalIntegral.measurableLocallyBounded_of_finite_continuous_signature
    (signature := externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime)
    (branch := fun order σ => factor * (pairing order).evaluation ((pairing order).weight .fermion)
      (fun a b => grandCanonicalTimedFieldPairContraction ε β 0 (fields order σ a) (fields order σ b)))
  · intro order
    refine intervalIntegral.measurableSet_preimage_of_finite_comparisons
      (fun σ (a : Fin (2 * E) ⊕ Fin n) => Sum.elim externalTime σ a) ?_
      (externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime)
      (externalInsertionMixedTimeOrderedAtomicLegEquiv_eq_of_comparisons externalTime) {order}
    rintro (e | v)
    · exact measurable_const
    · exact measurable_pi_apply v
  · intro order
    refine continuous_const.mul ?_
    have htime (a : Fin (2 * (2 * n + E))) :
        Continuous (fun σ : Fin n → ℝ => (fields order σ a).time) := by
      dsimp only [fields]
      cases h : order a with
      | inl _ => exact continuous_const
      | inr leg => exact continuous_apply leg.1
    have hfield (a : Fin (2 * (2 * n + E))) (σ : Fin n → ℝ) :
        (⟨(fields order σ a).time, (fields order 0 a).label⟩ : TimedField Mode) = fields order σ a := by
      dsimp only [fields]
      cases order a <;> rfl
    simpa only [hfield] using continuous_grandCanonicalTimedFieldPairingEvaluation
      (X := Fin n → ℝ) (α := Fin (2 * (2 * n + E))) ε β 0 (pairing order) ((pairing order).weight .fermion)
      (fun a => (fields order 0 a).label) (fun a σ => (fields order σ a).time) htime
  · intro σ
    unfold ExternalInsertionWickDiagram.dysonFixedTimeAmplitude ExternalInsertionWickDiagram.fixedTimeAmplitude
    rw [externalInsertionMixedAtomicOrderSign_eq_of_externalTimes externalTime σ (0 : Fin n → ℝ)]
    rfl

end Fermionic
end SecondQuantization
