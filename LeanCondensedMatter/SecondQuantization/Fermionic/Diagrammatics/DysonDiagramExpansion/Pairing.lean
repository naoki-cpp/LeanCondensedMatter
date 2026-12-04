import LeanCondensedMatter.Math.RingTheory.PowerSeries.ExponentialGeneratingFunction
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Core
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Leg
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
noncomputable def quarticLegFieldForSequence {n : ℕ}
    (q : Fin n → QuarticVertexLabel Mode) (τ : Fin n → ℝ) (p : Fin (2 * (2 * n))) :
    TimedField Mode :=
  let slotLeg := Common.orderedQuarticLegEquiv n p
  ⟨τ slotLeg.1, Common.quarticLocalLeg (q slotLeg.1) slotLeg.2⟩

section PairEvaluation

variable [LinearOrder Mode] [Fintype Mode]

/-- μ = 0 grand-canonical contraction of two flattened quartic legs. -/
noncomputable def flatVertexLegPairValue {n : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (q : Fin n → QuarticVertexLabel Mode)
    (τ : Fin n → ℝ) (a b : Fin (2 * (2 * n))) : ℂ :=
  grandCanonicalTimedFieldPairContraction ε β 0
    (quarticLegFieldForSequence q τ a) (quarticLegFieldForSequence q τ b)

/-- Canonical scalar value of a flattened-leg pairing. -/
noncomputable def flatVertexLegPairingEvaluation {n : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (q : Fin n → QuarticVertexLabel Mode)
    (τ : Fin n → ℝ) (pairing : Pairing (2 * n)) : ℂ :=
  pairing.evaluation (pairing.weight Common.Statistics.fermion)
    (flatVertexLegPairValue ε β q τ)

/-! ## Pair-kernel regularity -/

/-- Continuity of a flattened-leg pairing at arbitrary chemical potential. -/
theorem continuous_quarticLegPairingEvaluation {n : ℕ}
    (ε : Mode → ℝ) (β μ : ℝ) (q : Fin n → QuarticVertexLabel Mode)
    (pairing : Pairing (2 * n)) :
    Continuous (fun τ : Fin n → ℝ =>
      pairing.evaluation (pairing.weight Common.Statistics.fermion)
        (fun a b => grandCanonicalTimedFieldPairContraction ε β μ
          (quarticLegFieldForSequence q τ a)
          (quarticLegFieldForSequence q τ b))) := by
  simpa only [quarticLegFieldForSequence] using
    (continuous_grandCanonicalTimedFieldPairingEvaluation ε β μ pairing
      (pairing.weight Common.Statistics.fermion)
      (fun p => Common.quarticLocalLeg (q (Common.orderedQuarticLegEquiv n p).1)
          (Common.orderedQuarticLegEquiv n p).2)
      (fun p (τ : Fin n → ℝ) => τ (Common.orderedQuarticLegEquiv n p).1)
      (fun p => continuous_apply _))

end PairEvaluation

variable [LinearOrder Mode]

/-! ## Quartic-vertex flattening used by the pairing proof -/

/-- The ordered product of the flattened evolved quartic legs is exactly the Common
interaction-picture quartic-vertex sequence. The row-major `4n` product decomposition is owned by
`Combinatorics.FiniteIndex.prod_ofFn_blockEquiv`; this theorem supplies only the fermionic
imaginary-time specialization. -/
private theorem prod_timedFieldOperator_quarticLegFieldForSequence
    (ε : Mode → ℝ) :
    ∀ (n : ℕ) (q : Fin n → QuarticVertexLabel Mode) (τ : Fin n → ℝ),
      List.prod (List.ofFn (fun p => timedFieldOperator ε (quarticLegFieldForSequence q τ p))) =
        Common.sequenceInteractionPicture (fermionEnergy ε)
                (Common.fieldVertexOperator create annihilate Common.quarticLocalLeg) q τ := by
  intro n q τ
  simp_rw [quarticLegFieldForSequence, timedFieldOperator_eq_imaginaryTimeEvolve]
  change
    (List.ofFn (Common.orderedQuarticLegFamily
      (fun i : Fin n => fun l : Fin 4 =>
        Common.heisenbergEvolve (fermionEnergy ε) (τ i)
          ((Common.quarticLocalLeg (q i) l).ladderOperator create annihilate)))).prod =
      (List.ofFn (fun i : Fin n =>
        Common.heisenbergEvolve (fermionEnergy ε) (τ i)
          (Common.fieldVertexOperator create annihilate Common.quarticLocalLeg (q i)))).prod
  refine (Combinatorics.FiniteIndex.prod_ofFn_blockEquiv
    (show 2 * (2 * n) = n * 4 by ring)
    (fun i l => Common.heisenbergEvolve (fermionEnergy ε) (τ i)
      ((Common.quarticLocalLeg (q i) l).ladderOperator create annihilate))).trans ?_
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  simp only [Common.fieldVertexOperator, Common.orderedOperatorProduct,
        map_list_prod, List.map_ofFn, Function.comp_def]

variable [Fintype Mode]

/-! ## Integrating the pairing sum over the ordered simplex -/


/-- The order-n quartic Dyson coefficient has a grand-canonical Wick pairing
expansion at arbitrary μ. Physical imaginary-time evolution is generated by
fermionEnergy ε; only the finite Gibbs weight uses ε - μ.

Unlike dysonTraceSeries, whose single energy parameter controls both evolution
and the Boltzmann weight, this coefficient identity keeps the two roles separate. -/
theorem finiteGibbsExpectation_dysonCoeff_quarticInteraction_eq_sum_pairing_explicitMu
    {α : Type*} (ε : Mode → ℝ) (β μ : ℝ)
    (g : QuarticVertexLabel Mode → ℂ) (S : Finset α) :
    Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
        (Common.dysonCoeff (fermionEnergy ε) (quarticInteraction g) S.card β) =
      (-1 : ℂ) ^ S.card *
        ∑ q : Fin S.card → QuarticVertexLabel Mode, (∏ i, g (q i)) *
          ∑ pairing : Pairing (2 * S.card),
            intervalIntegral.orderedSimplexIntegral S.card β
              (fun τ =>
                pairing.evaluation (pairing.weight Common.Statistics.fermion)
                  (fun a b => grandCanonicalTimedFieldPairContraction ε β μ
                    (quarticLegFieldForSequence q τ a)
                    (quarticLegFieldForSequence q τ b))) := by
  classical
  have hkey :=
    finiteGibbsExpectation_comp_dysonCoeff_quarticInteraction
      ε (fermionEnergy (fun i => ε i - μ)) β g S.card β LinearMap.id
  simp only [LinearMap.id_comp] at hkey
  have hcontinuous (q : Fin S.card → QuarticVertexLabel Mode)
      (pairing : Pairing (2 * S.card)) :
      Continuous (fun τ : Fin S.card → ℝ =>
        pairing.evaluation (pairing.weight Common.Statistics.fermion)
          (fun a b => grandCanonicalTimedFieldPairContraction ε β μ
            (quarticLegFieldForSequence q τ a)
            (quarticLegFieldForSequence q τ b))) := by
    exact continuous_quarticLegPairingEvaluation ε β μ q pairing
  have hsum :
      (∑ q : Fin S.card → QuarticVertexLabel Mode, (∏ i, g (q i)) *
        intervalIntegral.orderedSimplexIntegral S.card β
          (fun τ => Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
            (Common.sequenceInteractionPicture (fermionEnergy ε)
                (Common.fieldVertexOperator create annihilate Common.quarticLocalLeg) q τ))) =
      ∑ q : Fin S.card → QuarticVertexLabel Mode, (∏ i, g (q i)) *
        ∑ pairing : Pairing (2 * S.card),
          intervalIntegral.orderedSimplexIntegral S.card β
            (fun τ =>
              pairing.evaluation (pairing.weight Common.Statistics.fermion)
                (fun a b => grandCanonicalTimedFieldPairContraction ε β μ
                  (quarticLegFieldForSequence q τ a)
                  (quarticLegFieldForSequence q τ b))) := by
    apply Finset.sum_congr rfl
    intro q _
    apply congrArg (fun z : ℂ => (∏ i, g (q i)) * z)
    have hpoint (τ : Fin S.card → ℝ) :
        Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
          (Common.sequenceInteractionPicture (fermionEnergy ε)
                (Common.fieldVertexOperator create annihilate Common.quarticLocalLeg) q τ) =
          ∑ pairing : Pairing (2 * S.card),
            pairing.evaluation (pairing.weight Common.Statistics.fermion)
              (fun a b => grandCanonicalTimedFieldPairContraction ε β μ
                (quarticLegFieldForSequence q τ a)
                (quarticLegFieldForSequence q τ b)) := by
      rw [← prod_timedFieldOperator_quarticLegFieldForSequence]
      have hwick := grandCanonicalGibbsExpectation_prod_timedFieldOperator_eq_sum_pairing
        ε β μ (2 * S.card) (quarticLegFieldForSequence q τ)
      simpa only [grandCanonicalTimedFieldPairContraction,
        Combinatorics.PairingOn.evaluation] using hwick
    rw [intervalIntegral.orderedSimplexIntegral_congr hpoint,
      intervalIntegral.orderedSimplexIntegral_finsetSum _ S.card β _
        (fun pairing _ => hcontinuous q pairing)]
  rw [hkey, hsum]


/-- The generic normalized Dyson-series moment of the quartic interaction in the pairing-evaluator presentation. -/
theorem dysonVertexMoment_quarticInteraction_eq_sum_vertexLabel_pairingEvaluation {α : Type*}
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ) (S : Finset α) :
    PowerSeries.egfCoeff
      (PowerSeries.normalizeByConstantCoeff
        (Common.dysonTraceSeries (fermionEnergy ε) β (quarticInteraction g))) S.card =
      (S.card.factorial : ℂ) * (-1 : ℂ) ^ S.card *
        ∑ q : Fin S.card → QuarticVertexLabel Mode, (∏ i, g (q i)) *
          ∑ pairing : Pairing (2 * S.card),
            intervalIntegral.orderedSimplexIntegral S.card β
              (fun τ => flatVertexLegPairingEvaluation ε β q τ pairing) := by
  classical
  rw [PowerSeries.egfCoeff,
    Common.coeff_normalizeByConstantCoeff_dysonTraceSeries_eq_finiteGibbsExpectation]
  have hgeneral :=
    finiteGibbsExpectation_dysonCoeff_quarticInteraction_eq_sum_pairing_explicitMu
      ε β 0 g S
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
