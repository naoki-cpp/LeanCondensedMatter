import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Factorization.DysonAmplitude
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.FreeThermalField
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FieldLabel
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Leg
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonExpansion
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.FieldProduct
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Ordered
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.PairingWeight
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Analysis.InfiniteSum.FinsuppTrace
import LeanCondensedMatter.SecondQuantization.Bosonic.Perturbation.DysonGibbsSeries
import LeanCondensedMatter.SecondQuantization.Bosonic.Perturbation.QuarticDysonExpansion
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.BlochDeDominicis.ConcreteExpectationRecursion

set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-!
# Bosonic Dyson-to-Wick pairing and diagram expansion

Flattened thermal fields, ordered diagram amplitudes and the convergence-aware finite-order
Dyson expansion. The scalar sequence coefficient contains the ordered-simplex integration.
-/

namespace SecondQuantization
namespace Bosonic

open Common Combinatorics

noncomputable section

variable {Mode : Type*}

/-- File-local classical equality matches the concrete free-thermal pair kernel. -/
local instance instDecidableEqBosonicDysonPairing : DecidableEq Mode := Classical.decEq Mode

/-- Flatten `n` ordered quartic vertices into their `4 n` free thermal field labels. -/
noncomputable def quarticFreeThermalFieldFamily {n : ℕ}
    (q : Fin n → QuarticVertexLabel Mode) : Fin (2 * (2 * n)) → FreeThermalField Mode :=
  Common.orderedQuarticLegFamily fun i l => Common.quarticLocalLeg (q i) l

/-- Ordered algebraic product of all local legs of a finite list of quartic vertices. -/
private noncomputable def quarticFreeThermalOrderedProduct {n : ℕ}
    (q : Fin n → QuarticVertexLabel Mode) : FockSpace Mode →ₗ[ℂ] FockSpace Mode :=
  FreeThermalField.orderedProduct (List.ofFn (quarticFreeThermalFieldFamily q))

/-- The flattened bosonic free-thermal-field product is exactly the Common bare quartic
vertex-sequence operator. This is the operator bridge from the quartic Dyson expansion to the
bosonic Gibbs/Wick layer. -/
private theorem quarticFreeThermalOrderedProduct_eq_orderedOperatorProduct {n : ℕ}
    (q : Fin n → QuarticVertexLabel Mode) :
    quarticFreeThermalOrderedProduct q =
      Common.orderedOperatorProduct (Common.fieldVertexOperator Bosonic.create Bosonic.annihilate Common.quarticLocalLeg) q := by
  simp only [quarticFreeThermalOrderedProduct, FreeThermalField.orderedProduct, List.map_ofFn,
    quarticFreeThermalFieldFamily, Common.orderedOperatorProduct]
  exact Combinatorics.FiniteIndex.prod_ofFn_blockEquiv
    (show 2 * (2 * n) = n * 4 by ring)
    (fun i l => (Common.quarticLocalLeg (q i) l).ladderOperator Bosonic.create Bosonic.annihilate)

section

variable {N : ℕ}

/-! ## Time-integrated Dyson amplitudes -/

/-- Physical bosonic vacuum amplitude using the shared Dyson integral with static thermal fields. -/
noncomputable def QuarticDiagram.dysonThermalAmplitude
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    {N : ℕ} {S : Finset (Fin N)}
    (d : Common.QuarticDiagram (QuarticVertexLabel Mode) N S) (t : ℝ) : ℂ :=
  Common.vertexDysonAmplitude g (Common.vertexTimeFactor ε Common.quarticLocalLeg)
    .boson (fun q l (_ : ℝ) => Common.quarticLocalLeg q l)
    (freeThermalPairValue (fun i => ε i - μ) β) d t

end

variable [Finite Mode]

/-- Every finite Dyson coefficient of a finitely supported quartic interaction belongs to the
free-Gibbs domain. This is proved coefficientwise from the finite vertex-sequence expansion and does
not exchange the infinite Gibbs sum with the recursive Dyson integral. -/
theorem dysonCoeff_quarticInteractionOn_mem_grandCanonicalGibbsDomain
    (support : Finset (QuarticVertexLabel Mode))
    (ε : Mode → ℝ) (β μ : ℝ) (hpos : ∀ i, 0 < β * (ε i - μ))
    (g : QuarticVertexLabel Mode → ℂ) (n : ℕ) (t : ℝ) :
    Common.dysonCoeff (freeEigenvalue ε) (quarticInteractionOn support g) n t ∈
      grandCanonicalGibbsDomain ε β μ := by
  letI := Fintype.ofFinite Mode
  classical
  rw [dysonCoeff_quarticInteractionOn_eq_sum support ε g n t]
  exact Submodule.sum_mem (grandCanonicalGibbsDomain ε β μ) fun q _ =>
    (grandCanonicalGibbsDomain ε β μ).smul_mem _ (by
      rw [← quarticFreeThermalOrderedProduct_eq_orderedOperatorProduct]
      exact FreeThermalField.orderedProduct_mem_grandCanonicalGibbsDomain ε β μ hpos _)

/-- The convergence-aware Gibbs expectation of a finite-order quartic Dyson coefficient is a finite
sum over support-valued vertex sequences and bosonic pairings. The scalar
`dysonSequenceCoeff` carries the full ordered-simplex imaginary-time integration, while the
pairing evaluation is the existing static free-boson thermal Wick factor. -/
theorem grandCanonicalGibbsDysonCoeff_quarticInteractionOn_eq_sum_pairingEvaluation
    (support : Finset (QuarticVertexLabel Mode))
    (ε : Mode → ℝ) (β μ : ℝ) (hpos : ∀ i, 0 < β * (ε i - μ))
    (g : QuarticVertexLabel Mode → ℂ) (n : ℕ) (t : ℝ) :
    grandCanonicalGibbsDysonCoeff ε β μ (quarticInteractionOn support g) n t =
      ∑ q : Fin n → ↥support,
        Common.dysonSequenceCoeff (Common.vertexTimeFactor ε Common.quarticLocalLeg) g
            (fun i => (q i : QuarticVertexLabel Mode)) t *
          ∑ pairing : Pairing (2 * n),
            pairing.evaluation (pairing.weight .boson)
              (fun a b =>
                freeThermalPairValue (fun i => ε i - μ) β
                  (quarticFreeThermalFieldFamily
                    (fun i => (q i : QuarticVertexLabel Mode)) a)
                  (quarticFreeThermalFieldFamily
                    (fun i => (q i : QuarticVertexLabel Mode)) b)) := by
  letI := Fintype.ofFinite Mode
  classical
  rw [grandCanonicalGibbsDysonCoeff, dysonCoeff_quarticInteractionOn_eq_sum support ε g n t]
  have hsumm : ∀ q : Fin n → ↥support,
      Common.dysonSequenceCoeff (Common.vertexTimeFactor ε Common.quarticLocalLeg) g
          (fun i => (q i : QuarticVertexLabel Mode)) t •
        Common.orderedOperatorProduct (Common.fieldVertexOperator create annihilate Common.quarticLocalLeg)
          (fun i => (q i : QuarticVertexLabel Mode)) ∈
            grandCanonicalGibbsDomain ε β μ := by
    intro q
    refine (grandCanonicalGibbsDomain ε β μ).smul_mem _ ?_
    rw [← quarticFreeThermalOrderedProduct_eq_orderedOperatorProduct]
    exact FreeThermalField.orderedProduct_mem_grandCanonicalGibbsDomain ε β μ hpos _
  rw [grandCanonicalGibbsExpectation_sum_of_summable ε β μ _ hsumm]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [grandCanonicalGibbsExpectation, LinearMap.comp_smul,
    Finsupp.tsumTrace_smul, mul_div_assoc]
  rw [← quarticFreeThermalOrderedProduct_eq_orderedOperatorProduct,
    quarticFreeThermalOrderedProduct]
  have hwick := grandCanonicalGibbsExpectation_eq_sum_pairing_concrete ε β μ hpos
    (FreeThermalField.orderedProduct_mem_grandCanonicalGibbsDomain ε β μ hpos)
    (grandCanonicalAlgebraicPartition_ne_zero ε β μ hpos) (2 * n) (quarticFreeThermalFieldFamily
      (fun i => (q i : QuarticVertexLabel Mode)))
  simpa only [PairingOn.evaluation, grandCanonicalGibbsExpectation] using congrArg
    (fun z => Common.dysonSequenceCoeff (Common.vertexTimeFactor ε Common.quarticLocalLeg) g
      (fun i => (q i : QuarticVertexLabel Mode)) t * z) hwick


omit [Finite Mode] in
/-- The total physical quartic-diagram weight is the canonical vertex moment:
`|S|!` times the convergence-aware bosonic Dyson coefficient. The factorial counts the global
vertex orders; summing over them retains the ordered-simplex regions needed for subsequent
connected-component factorization. -/
theorem factorial_mul_grandCanonicalGibbsDysonCoeff_quarticInteraction_eq_sum_dysonThermalAmplitude
    [Fintype Mode]
    (ε : Mode → ℝ) (β μ : ℝ) (hpos : ∀ i, 0 < β * (ε i - μ))
    (g : QuarticVertexLabel Mode → ℂ) {N : ℕ} (S : Finset (Fin N)) (t : ℝ) :
    (S.card.factorial : ℂ) *
        grandCanonicalGibbsDysonCoeff ε β μ (quarticInteraction g) S.card t =
      ∑ d : Common.QuarticDiagram (QuarticVertexLabel Mode) N S,
        QuarticDiagram.dysonThermalAmplitude ε β μ g d t := by
  classical
  let e : (Fin S.card → ↥(Finset.univ : Finset (QuarticVertexLabel Mode))) ≃
      (Fin S.card → QuarticVertexLabel Mode) :=
    Equiv.arrowCongr (Equiv.refl (Fin S.card))
      (Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ x))
  have hcoeff :
      grandCanonicalGibbsDysonCoeff ε β μ (quarticInteraction g) S.card t =
        ∑ q : Fin S.card → QuarticVertexLabel Mode,
          Common.dysonSequenceCoeff (Common.vertexTimeFactor ε Common.quarticLocalLeg) g q t *
            ∑ pairing : Pairing (2 * S.card),
              pairing.evaluation (pairing.weight .boson)
                (fun a b => freeThermalPairValue (fun i => ε i - μ) β
                  (quarticFreeThermalFieldFamily q a) (quarticFreeThermalFieldFamily q b)) := by
    rw [← Equiv.sum_comp e]
    simpa [quarticInteraction, quarticInteractionOn, Common.fieldInteractionOn,
      e, Equiv.arrowCongr, Equiv.subtypeUnivEquiv, Function.comp_def] using
      (grandCanonicalGibbsDysonCoeff_quarticInteractionOn_eq_sum_pairingEvaluation
        (Finset.univ : Finset (QuarticVertexLabel Mode)) ε β μ hpos g S.card t)
  unfold QuarticDiagram.dysonThermalAmplitude
  rw [Common.sum_vertexDysonAmplitude_eq_factorial_mul_sum_orderedData, hcoeff,
    Fintype.sum_prod_type]
  apply congrArg (fun z : ℂ => (S.card.factorial : ℂ) * z)
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro pairing _
  unfold Common.dysonSequenceCoeff quarticFreeThermalFieldFamily
  rw [intervalIntegral.orderedSimplexIntegral_smul]
  ring

end
end Bosonic
end SecondQuantization
