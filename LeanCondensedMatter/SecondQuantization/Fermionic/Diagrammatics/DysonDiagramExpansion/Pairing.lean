import LeanCondensedMatter.Math.RingTheory.PowerSeries.ExponentialGeneratingFunction
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Core
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.Math.RingTheory.PowerSeries.Moment
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonTraceSeries
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.TimedFieldContraction

set_option linter.style.header false

/-!
# Dyson diagram expansion: canonical pairing evaluation

The fermionic operator-flattening identity is a proof-local step of the Dyson-moment endpoint.
Public Dyson pairing statements use the combinatorics-owned `PairingOn.evaluation` boundary with
the finite Gibbs expectation pair kernel at explicit μ = 0.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics
open Common

variable {Mode : Type*}

/-- The time-labelled fermionic field at a flattened leg position for an arbitrary vertex-label
sequence and time assignment. -/
noncomputable def legFieldForSequence {Label : Type*} (r : ℕ) (legs : Label → Fin (2 * r) → Common.FieldLabel Mode) {n : ℕ}
    (q : Fin n → Label) (τ : Fin n → ℝ) (p : Fin (2 * (r * n))) :
    TimedField Mode :=
  let slotLeg := FiniteIndex.evenBlockEquiv r n p
  ⟨τ slotLeg.1, legs (q slotLeg.1) slotLeg.2⟩

section PairEvaluation

variable [LinearOrder Mode] [Fintype Mode]

/-- μ = 0 grand-canonical contraction of two flattened field-vertex legs. -/
noncomputable def flatVertexLegPairValue {Label : Type*} (r : ℕ) (legs : Label → Fin (2 * r) → Common.FieldLabel Mode) {n : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (q : Fin n → Label)
    (τ : Fin n → ℝ) : Fin (2 * (r * n)) → Fin (2 * (r * n)) → ℂ :=
  fun a b => grandCanonicalTimedFieldPairContraction ε β 0
    (legFieldForSequence r legs q τ a) (legFieldForSequence r legs q τ b)

/-- Canonical scalar value of a flattened-leg pairing. -/
noncomputable def flatVertexLegPairingEvaluation {Label : Type*} (r : ℕ) (legs : Label → Fin (2 * r) → Common.FieldLabel Mode) {n : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (q : Fin n → Label)
    (τ : Fin n → ℝ) (pairing : Pairing (r * n)) : ℂ :=
  pairing.evaluation (pairing.weight Common.Statistics.fermion)
    (flatVertexLegPairValue r legs ε β q τ)

end PairEvaluation

variable [LinearOrder Mode]

/-! ## Even-width vertex flattening used by the pairing proof -/

/-- The ordered product of the flattened evolved field-vertex legs is exactly the Common
interaction-picture field-vertex sequence. The row-major `2rn` product decomposition is owned by
`Combinatorics.FiniteIndex.prod_ofFn_blockEquiv`; this theorem supplies only the fermionic
imaginary-time specialization. -/
private theorem prod_timedFieldOperator_legFieldForSequence
    {Label : Type*} (r : ℕ) (legs : Label → Fin (2 * r) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) :
    ∀ (n : ℕ) (q : Fin n → Label) (τ : Fin n → ℝ),
      List.prod (List.ofFn (fun p => timedFieldOperator ε (legFieldForSequence r legs q τ p))) =
        Common.sequenceInteractionPicture (fermionEnergy ε)
                (Common.fieldVertexOperator create annihilate legs) q τ := by
  intro n q τ
  simp_rw [legFieldForSequence, timedFieldOperator, externalFieldOperator]
  change
    (List.ofFn (FiniteIndex.evenBlockFamily r
      (fun i : Fin n => fun l : Fin (2 * r) =>
        Common.heisenbergEvolve (fermionEnergy ε) (τ i)
          ((legs (q i) l).ladderOperator create annihilate)))).prod =
      (List.ofFn (fun i : Fin n =>
        Common.heisenbergEvolve (fermionEnergy ε) (τ i)
          (Common.fieldVertexOperator create annihilate legs (q i)))).prod
  refine (Combinatorics.FiniteIndex.prod_ofFn_blockEquiv
    (show 2 * (r * n) = n * (2 * r) by ring)
    (fun i l => Common.heisenbergEvolve (fermionEnergy ε) (τ i)
      ((legs (q i) l).ladderOperator create annihilate))).trans ?_
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  simp only [Common.fieldVertexOperator, Common.orderedOperatorProduct,
        map_list_prod, List.map_ofFn, Function.comp_def]

variable [Fintype Mode]

/-- The Wick expansion of an interaction-picture vertex sequence in its dependent ordered
leg coordinates. Only the total number of legs needs to be even for this pointwise identity. -/
theorem finiteGibbsExpectation_sequenceInteractionPicture_eq_sum_pairingOn
    {Label : Type*} {width : Label → ℕ}
    (legs : ∀ q, Fin (width q) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β μ : ℝ) {n m : ℕ} (q : Fin n → Label)
    (e : Fin (2 * m) ≃o Lex (Σ i : Fin n, Fin (width (q i))))
    (τ : Fin n → ℝ) :
    Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
      (Common.sequenceInteractionPicture (fermionEnergy ε)
        (Common.fieldVertexOperator create annihilate legs) q τ) =
      ∑ p : PairingOn (Lex (Σ i : Fin n, Fin (width (q i)))),
        p.evaluation (p.weight .fermion)
          (fun a b => grandCanonicalTimedFieldPairContraction ε β μ
            ⟨τ a.1, legs (q a.1) a.2⟩ ⟨τ b.1, legs (q b.1) b.2⟩) := by
  let fields : Lex (Σ i : Fin n, Fin (width (q i))) → TimedField Mode :=
    fun p => ⟨τ p.1, legs (q p.1) p.2⟩
  have hprod :
      (List.ofFn (fun p => timedFieldOperator ε (fields (e.toEquiv p)))).prod =
        Common.sequenceInteractionPicture (fermionEnergy ε)
          (Common.fieldVertexOperator create annihilate legs) q τ := by
    calc
      _ = (List.ofFn fun i : Fin n =>
          (List.ofFn fun l : Fin (width (q i)) =>
            timedFieldOperator ε ⟨τ i, legs (q i) l⟩).prod).prod :=
        FiniteIndex.prod_ofFn_dependentBlockOrderIso e
          (fun i l => timedFieldOperator ε ⟨τ i, legs (q i) l⟩)
      _ = _ := by
        unfold Common.sequenceInteractionPicture Common.interactionPicture
        apply congrArg List.prod
        apply congrArg List.ofFn
        funext i
        simp only [timedFieldOperator, externalFieldOperator, imaginaryTimeEvolve,
          Common.fieldVertexOperator, Common.orderedOperatorProduct,
          map_list_prod, List.map_ofFn, Function.comp_def]
  rw [← hprod]
  exact grandCanonicalGibbsExpectation_prod_timedFieldOperator_eq_sum_pairingOn ε β μ e fields

/-! ## Integrating the pairing sum over the ordered simplex -/


/-- The order-n field-interaction Dyson coefficient has a grand-canonical Wick pairing
expansion at arbitrary μ. Physical imaginary-time evolution is generated by
fermionEnergy ε; only the finite Gibbs weight uses ε - μ.

Unlike dysonTraceSeries, whose single energy parameter controls both evolution
and the Boltzmann weight, this coefficient identity keeps the two roles separate. -/
theorem finiteGibbsExpectation_dysonCoeff_fieldInteraction_eq_sum_pairing_explicitMu
    {α Label : Type*} [Fintype Label] (r : ℕ)
    (legs : Label → Fin (2 * r) → Common.FieldLabel Mode) (ε : Mode → ℝ) (β μ : ℝ)
    (g : Label → ℂ) (S : Finset α) :
    Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
        (Common.dysonCoeff (fermionEnergy ε) (Common.fieldInteractionOn Finset.univ create annihilate legs g) S.card β) =
      (-1 : ℂ) ^ S.card *
        ∑ q : Fin S.card → Label, (∏ i, g (q i)) *
          ∑ pairing : Pairing (r * S.card),
            intervalIntegral.orderedSimplexIntegral S.card β
              (fun τ =>
                pairing.evaluation (pairing.weight Common.Statistics.fermion)
                  (fun a b => grandCanonicalTimedFieldPairContraction ε β μ
                    (legFieldForSequence r legs q τ a)
                    (legFieldForSequence r legs q τ b))) := by
  classical
  have hkey :=
    finiteGibbsExpectation_dysonCoeff_fieldInteraction
      legs ε (fermionEnergy (fun i => ε i - μ)) β g S.card β
  have hcontinuous (q : Fin S.card → Label)
      (pairing : Pairing (r * S.card)) :
      Continuous (fun τ : Fin S.card → ℝ =>
        pairing.evaluation (pairing.weight Common.Statistics.fermion)
          (fun a b => grandCanonicalTimedFieldPairContraction ε β μ
            (legFieldForSequence r legs q τ a)
            (legFieldForSequence r legs q τ b))) := by
    simpa only [legFieldForSequence] using
      (continuous_grandCanonicalTimedFieldPairingEvaluation ε β μ pairing
        (pairing.weight Common.Statistics.fermion)
        (fun p => legs (q (FiniteIndex.evenBlockEquiv r S.card p).1)
          (FiniteIndex.evenBlockEquiv r S.card p).2)
        (fun p (τ : Fin S.card → ℝ) => τ (FiniteIndex.evenBlockEquiv r S.card p).1)
        (fun p => continuous_apply _))
  have hsum :
      (∑ q : Fin S.card → Label, (∏ i, g (q i)) *
        intervalIntegral.orderedSimplexIntegral S.card β
          (fun τ => Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
            (Common.sequenceInteractionPicture (fermionEnergy ε)
                (Common.fieldVertexOperator create annihilate legs) q τ))) =
      ∑ q : Fin S.card → Label, (∏ i, g (q i)) *
        ∑ pairing : Pairing (r * S.card),
          intervalIntegral.orderedSimplexIntegral S.card β
            (fun τ =>
              pairing.evaluation (pairing.weight Common.Statistics.fermion)
                (fun a b => grandCanonicalTimedFieldPairContraction ε β μ
                  (legFieldForSequence r legs q τ a)
                  (legFieldForSequence r legs q τ b))) := by
    apply Finset.sum_congr rfl
    intro q _
    apply congrArg (fun z : ℂ => (∏ i, g (q i)) * z)
    have hpoint (τ : Fin S.card → ℝ) :
        Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
          (Common.sequenceInteractionPicture (fermionEnergy ε)
                (Common.fieldVertexOperator create annihilate legs) q τ) =
          ∑ pairing : Pairing (r * S.card),
            pairing.evaluation (pairing.weight Common.Statistics.fermion)
              (fun a b => grandCanonicalTimedFieldPairContraction ε β μ
                (legFieldForSequence r legs q τ a)
                (legFieldForSequence r legs q τ b)) := by
      rw [← prod_timedFieldOperator_legFieldForSequence]
      have hwick := grandCanonicalGibbsExpectation_prod_timedFieldOperator_eq_sum_pairing
        ε β μ (r * S.card) (legFieldForSequence r legs q τ)
      simpa only [grandCanonicalTimedFieldPairContraction,
        Combinatorics.PairingOn.evaluation] using hwick
    rw [intervalIntegral.orderedSimplexIntegral_congr hpoint,
      intervalIntegral.orderedSimplexIntegral_finsetSum _ S.card β _
        (fun pairing _ => hcontinuous q pairing)]
  rw [hkey, hsum]


/-- The generic normalized Dyson-series moment of the finite field interaction in the pairing-evaluator presentation. -/
theorem dysonVertexMoment_fieldInteraction_eq_sum_vertexLabel_pairingEvaluation
    {α Label : Type*} [Fintype Label] (r : ℕ)
    (legs : Label → Fin (2 * r) → Common.FieldLabel Mode) (ε : Mode → ℝ) (β : ℝ) (g : Label → ℂ) (S : Finset α) :
    PowerSeries.egfCoeff
      (PowerSeries.normalizeByConstantCoeff
        (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate legs g))) S.card =
      (S.card.factorial : ℂ) * (-1 : ℂ) ^ S.card *
        ∑ q : Fin S.card → Label, (∏ i, g (q i)) *
          ∑ pairing : Pairing (r * S.card),
            intervalIntegral.orderedSimplexIntegral S.card β
              (fun τ => flatVertexLegPairingEvaluation r legs ε β q τ pairing) := by
  classical
  rw [PowerSeries.egfCoeff,
    Common.coeff_normalizeByConstantCoeff_dysonTraceSeries_eq_finiteGibbsExpectation]
  have hgeneral :=
    finiteGibbsExpectation_dysonCoeff_fieldInteraction_eq_sum_pairing_explicitMu
      r legs ε β 0 g S
  simp only [sub_zero] at hgeneral
  rw [hgeneral]
  simp only [mul_assoc]
  apply congrArg (fun z : ℂ => (S.card.factorial : ℂ) * ((-1 : ℂ) ^ S.card * z))
  apply Finset.sum_congr rfl
  intro q _
  apply congrArg (fun z : ℂ => (∏ i, g (q i)) * z)
  apply Finset.sum_congr rfl
  intro pairing _
  apply intervalIntegral.orderedSimplexIntegral_congr
  intro τ
  simp only [flatVertexLegPairingEvaluation, flatVertexLegPairValue,
    Combinatorics.PairingOn.evaluation, grandCanonicalTimedFieldPairContraction,
    sub_zero]
end Fermionic
end SecondQuantization
