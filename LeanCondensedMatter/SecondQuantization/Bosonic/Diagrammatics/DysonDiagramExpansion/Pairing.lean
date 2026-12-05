import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.VertexDysonAmplitude
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.FreeThermalField
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FieldLabel
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonExpansion
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.FieldProduct
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.PairingWeight
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Analysis.InfiniteSum.FinsuppTrace
import LeanCondensedMatter.SecondQuantization.Bosonic.Perturbation.DysonGibbsSeries
import LeanCondensedMatter.SecondQuantization.Bosonic.Perturbation.FieldDysonExpansion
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

/-- Flatten `n` ordered field-vertex vertices into their `2 r n` free thermal field labels. -/
noncomputable def freeThermalFieldFamily {Label : Type*} (r : ℕ) (legs : Label → Fin (2 * r) → Common.FieldLabel Mode) {n : ℕ}
    (q : Fin n → Label) : Fin (2 * (r * n)) → FreeThermalField Mode :=
  FiniteIndex.evenBlockFamily r fun i l => legs (q i) l

/-- Ordered algebraic product of all local legs of a finite list of field-vertex vertices. -/
private noncomputable def freeThermalOrderedProduct {Label : Type*} (r : ℕ) (legs : Label → Fin (2 * r) → Common.FieldLabel Mode) {n : ℕ}
    (q : Fin n → Label) : FockSpace Mode →ₗ[ℂ] FockSpace Mode :=
  FreeThermalField.orderedProduct (List.ofFn (freeThermalFieldFamily r legs q))

/-- The flattened bosonic free-thermal-field product is exactly the Common bare field-vertex
vertex-sequence operator. This is the operator bridge from the field-vertex Dyson expansion to the
bosonic Gibbs/Wick layer. -/
private theorem freeThermalOrderedProduct_eq_orderedOperatorProduct {Label : Type*} (r : ℕ) (legs : Label → Fin (2 * r) → Common.FieldLabel Mode) {n : ℕ}
    (q : Fin n → Label) :
    freeThermalOrderedProduct r legs q =
      Common.orderedOperatorProduct (Common.fieldVertexOperator Bosonic.create Bosonic.annihilate legs) q := by
  simp only [freeThermalOrderedProduct, FreeThermalField.orderedProduct, List.map_ofFn,
    freeThermalFieldFamily, Common.orderedOperatorProduct]
  exact Combinatorics.FiniteIndex.prod_ofFn_blockEquiv
    (show 2 * (r * n) = n * (2 * r) by ring)
    (fun i l => (legs (q i) l).ladderOperator Bosonic.create Bosonic.annihilate)

section

variable {N : ℕ}

/-! ## Time-integrated Dyson amplitudes -/

/-- Physical bosonic vacuum amplitude using the shared Dyson integral with static thermal fields. -/
noncomputable def dysonThermalAmplitude
    {Label : Type*} (r : ℕ) (legs : Label → Fin (2 * r) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β μ : ℝ) (g : Label → ℂ)
    {N : ℕ} {S : Finset (Fin N)}
    (d : Combinatorics.VertexDiagram (fun _ : Label => Fin (2 * r)) S) (t : ℝ) : ℂ :=
  Common.vertexDysonAmplitude g (Common.vertexTimeFactor ε legs)
    .boson (fun q l (_ : ℝ) => legs q l)
    (freeThermalPairValue (fun i => ε i - μ) β) d t

end

variable [Finite Mode]

/-- Every finite Dyson coefficient of a finitely supported field-vertex interaction belongs to the
free-Gibbs domain. This is proved coefficientwise from the finite vertex-sequence expansion and does
not exchange the infinite Gibbs sum with the recursive Dyson integral. -/
theorem dysonCoeff_fieldInteractionOn_mem_grandCanonicalGibbsDomain
    {Label : Type*} (r : ℕ) (legs : Label → Fin (2 * r) → Common.FieldLabel Mode)
    (support : Finset (Label))
    (ε : Mode → ℝ) (β μ : ℝ) (hpos : ∀ i, 0 < β * (ε i - μ))
    (g : Label → ℂ) (n : ℕ) (t : ℝ) :
    Common.dysonCoeff (freeEigenvalue ε) (Common.fieldInteractionOn support create annihilate legs g) n t ∈
      grandCanonicalGibbsDomain ε β μ := by
  letI := Fintype.ofFinite Mode
  classical
  rw [dysonCoeff_fieldInteractionOn_eq_sum legs support ε g n t]
  exact Submodule.sum_mem (grandCanonicalGibbsDomain ε β μ) fun q _ =>
    (grandCanonicalGibbsDomain ε β μ).smul_mem _ (by
      rw [← freeThermalOrderedProduct_eq_orderedOperatorProduct r legs]
      exact FreeThermalField.orderedProduct_mem_grandCanonicalGibbsDomain ε β μ hpos _)

/-- The convergence-aware Gibbs expectation of a finite-order field-vertex Dyson coefficient is a finite
sum over support-valued vertex sequences and bosonic pairings. The scalar
`dysonSequenceCoeff` carries the full ordered-simplex imaginary-time integration, while the
pairing evaluation is the existing static free-boson thermal Wick factor. -/
theorem grandCanonicalGibbsDysonCoeff_fieldInteractionOn_eq_sum_pairingEvaluation
    {Label : Type*} (r : ℕ) (legs : Label → Fin (2 * r) → Common.FieldLabel Mode)
    (support : Finset (Label))
    (ε : Mode → ℝ) (β μ : ℝ) (hpos : ∀ i, 0 < β * (ε i - μ))
    (g : Label → ℂ) (n : ℕ) (t : ℝ) :
    grandCanonicalGibbsDysonCoeff ε β μ (Common.fieldInteractionOn support create annihilate legs g) n t =
      ∑ q : Fin n → ↥support,
        Common.dysonSequenceCoeff (Common.vertexTimeFactor ε legs) g
            (fun i => (q i : Label)) t *
          ∑ pairing : Pairing (r * n),
            pairing.evaluation (pairing.weight .boson)
              (fun a b =>
                freeThermalPairValue (fun i => ε i - μ) β
                  (freeThermalFieldFamily r legs
                    (fun i => (q i : Label)) a)
                  (freeThermalFieldFamily r legs
                    (fun i => (q i : Label)) b)) := by
  letI := Fintype.ofFinite Mode
  classical
  rw [grandCanonicalGibbsDysonCoeff, dysonCoeff_fieldInteractionOn_eq_sum legs support ε g n t]
  have hsumm : ∀ q : Fin n → ↥support,
      Common.dysonSequenceCoeff (Common.vertexTimeFactor ε legs) g
          (fun i => (q i : Label)) t •
        Common.orderedOperatorProduct (Common.fieldVertexOperator create annihilate legs)
          (fun i => (q i : Label)) ∈
            grandCanonicalGibbsDomain ε β μ := by
    intro q
    refine (grandCanonicalGibbsDomain ε β μ).smul_mem _ ?_
    rw [← freeThermalOrderedProduct_eq_orderedOperatorProduct r legs]
    exact FreeThermalField.orderedProduct_mem_grandCanonicalGibbsDomain ε β μ hpos _
  rw [grandCanonicalGibbsExpectation_sum_of_summable ε β μ _ hsumm]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [grandCanonicalGibbsExpectation, LinearMap.comp_smul,
    Finsupp.tsumTrace_smul, mul_div_assoc]
  rw [← freeThermalOrderedProduct_eq_orderedOperatorProduct r legs,
    freeThermalOrderedProduct]
  have hwick := grandCanonicalGibbsExpectation_eq_sum_pairing_concrete ε β μ hpos
    (FreeThermalField.orderedProduct_mem_grandCanonicalGibbsDomain ε β μ hpos)
    (grandCanonicalAlgebraicPartition_ne_zero ε β μ hpos) (r * n) (freeThermalFieldFamily r legs
      (fun i => (q i : Label)))
  simpa only [PairingOn.evaluation, grandCanonicalGibbsExpectation] using congrArg
    (fun z => Common.dysonSequenceCoeff (Common.vertexTimeFactor ε legs) g
      (fun i => (q i : Label)) t * z) hwick


omit [Finite Mode] in
/-- The total physical field-vertex-diagram weight is the canonical vertex moment:
`|S|!` times the convergence-aware bosonic Dyson coefficient. The factorial counts the global
vertex orders; summing over them retains the ordered-simplex regions needed for subsequent
connected-component factorization. -/
theorem factorial_mul_grandCanonicalGibbsDysonCoeff_fieldInteraction_eq_sum_dysonThermalAmplitude
    [Fintype Mode] {Label : Type*} [Fintype Label] (r : ℕ)
    (legs : Label → Fin (2 * r) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β μ : ℝ) (hpos : ∀ i, 0 < β * (ε i - μ))
    (g : Label → ℂ) {N : ℕ} (S : Finset (Fin N)) (t : ℝ) :
    (S.card.factorial : ℂ) *
        grandCanonicalGibbsDysonCoeff ε β μ (Common.fieldInteractionOn Finset.univ create annihilate legs g) S.card t =
      ∑ d : Combinatorics.VertexDiagram (fun _ : Label => Fin (2 * r)) S,
        dysonThermalAmplitude r legs ε β μ g d t := by
  classical
  let e : (Fin S.card → ↥(Finset.univ : Finset (Label))) ≃
      (Fin S.card → Label) :=
    Equiv.arrowCongr (Equiv.refl (Fin S.card))
      (Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ x))
  have hcoeff :
      grandCanonicalGibbsDysonCoeff ε β μ (Common.fieldInteractionOn Finset.univ create annihilate legs g) S.card t =
        ∑ q : Fin S.card → Label,
          Common.dysonSequenceCoeff (Common.vertexTimeFactor ε legs) g q t *
            ∑ pairing : Pairing (r * S.card),
              pairing.evaluation (pairing.weight .boson)
                (fun a b => freeThermalPairValue (fun i => ε i - μ) β
                  (freeThermalFieldFamily r legs q a) (freeThermalFieldFamily r legs q b)) := by
    rw [← Equiv.sum_comp e]
    simpa [Common.fieldInteractionOn,
      e, Equiv.arrowCongr, Equiv.subtypeUnivEquiv, Function.comp_def] using
      (grandCanonicalGibbsDysonCoeff_fieldInteractionOn_eq_sum_pairingEvaluation
        r legs (Finset.univ : Finset (Label)) ε β μ hpos g S.card t)
  unfold dysonThermalAmplitude
  rw [Common.sum_vertexDysonAmplitude_eq_factorial_mul_sum_orderedData r, hcoeff,
    Fintype.sum_prod_type]
  apply congrArg (fun z : ℂ => (S.card.factorial : ℂ) * z)
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro pairing _
  unfold Common.dysonSequenceCoeff freeThermalFieldFamily
  rw [intervalIntegral.orderedSimplexIntegral_smul]
  ring

end
end Bosonic
end SecondQuantization
