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

Dependent ordered thermal fields, ordered diagram amplitudes and the convergence-aware finite-order
Dyson expansion. The scalar sequence coefficient contains the ordered-simplex integration.
-/

namespace SecondQuantization
namespace Bosonic

open Common Combinatorics

noncomputable section

variable {Mode : Type*}

/-- File-local classical equality matches the concrete free-thermal pair kernel. -/
local instance (priority := 1) instDecidableEqBosonicDysonPairing :
    DecidableEq Mode := Classical.decEq Mode

/-- Ordered product of the concatenated local field lists, with arbitrary vertex widths. -/
private theorem freeThermalOrderedProduct_eq_orderedOperatorProduct
    {Label : Type*} {width : Label → ℕ}
    (legs : ∀ q, Fin (width q) → Common.FieldLabel Mode) {n : ℕ} (q : Fin n → Label) :
    FreeThermalField.orderedProduct (List.ofFn fun i => List.ofFn (legs (q i))).flatten =
      Common.orderedOperatorProduct (Common.fieldVertexOperator create annihilate legs) q := by
  unfold FreeThermalField.orderedProduct Common.orderedOperatorProduct
  rw [List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_def, List.map_ofFn, FreeThermalField.operator,
    Common.fieldVertexOperator, Common.orderedOperatorProduct]

section

variable {N : ℕ}

/-! ## Time-integrated Dyson amplitudes -/

/-- Physical bosonic vacuum amplitude using the shared Dyson integral with static thermal fields. -/
noncomputable def dysonThermalAmplitude
    {Label : Type*} {width : Label → ℕ}
    (legs : ∀ q, Fin (width q) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β μ : ℝ) (g : Label → ℂ)
    {N : ℕ} {S : Finset (Fin N)}
    (d : VertexDiagram (fun q => Fin (width q)) S) (t : ℝ) : ℂ :=
  Common.vertexDysonAmplitude g (Common.vertexTimeFactor ε legs)
    .boson (fun q l (_ : ℝ) => legs q l)
    (Common.freeThermalPairValue .boson (fun i => ε i - μ) β) d t

end

variable [Finite Mode]

/-- Every finite Dyson coefficient of a finitely supported field-vertex interaction belongs to the
free-Gibbs domain. This is proved coefficientwise from the finite vertex-sequence expansion and does
not exchange the infinite Gibbs sum with the recursive Dyson integral. -/
theorem dysonCoeff_fieldInteractionOn_mem_grandCanonicalGibbsDomain
    {Label : Type*} {width : Label → ℕ}
    (legs : ∀ q, Fin (width q) → Common.FieldLabel Mode)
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
      rw [← freeThermalOrderedProduct_eq_orderedOperatorProduct legs]
      exact FreeThermalField.orderedProduct_mem_grandCanonicalGibbsDomain ε β μ hpos _)

/-- The convergence-aware Gibbs expectation of a finite-order field-vertex Dyson coefficient is a finite
sum over support-valued vertex sequences and bosonic pairings. The scalar
`dysonSequenceCoeff` carries the full ordered-simplex imaginary-time integration, while the
pairing evaluation is the existing static free-boson thermal Wick factor. -/
theorem grandCanonicalGibbsDysonCoeff_fieldInteractionOn_eq_sum_pairingEvaluation
    {Label : Type*} {width : Label → ℕ} (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → Common.FieldLabel Mode)
    (support : Finset Label)
    (ε : Mode → ℝ) (β μ : ℝ) (hpos : ∀ i, 0 < β * (ε i - μ))
    (g : Label → ℂ) (n : ℕ) (t : ℝ) :
    grandCanonicalGibbsDysonCoeff ε β μ (Common.fieldInteractionOn support create annihilate legs g) n t =
      ∑ q : Fin n → ↥support,
        Common.dysonSequenceCoeff (Common.vertexTimeFactor ε legs) g
            (fun i => (q i : Label)) t *
          ∑ p : PairingOn (Lex (Σ i : Fin n, Fin (width (q i : Label)))),
            p.evaluation (p.weight .boson)
              (fun a b => Common.freeThermalPairValue .boson (fun i => ε i - μ) β
                (legs (q (ofLex a).1 : Label) (ofLex a).2)
                (legs (q (ofLex b).1 : Label) (ofLex b).2)) := by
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
    rw [← freeThermalOrderedProduct_eq_orderedOperatorProduct legs]
    exact FreeThermalField.orderedProduct_mem_grandCanonicalGibbsDomain ε β μ hpos _
  rw [grandCanonicalGibbsExpectation_sum_of_summable ε β μ _ hsumm]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [grandCanonicalGibbsExpectation, LinearMap.comp_smul,
    Finsupp.tsumTrace_smul, mul_div_assoc]
  rw [← freeThermalOrderedProduct_eq_orderedOperatorProduct legs]
  obtain ⟨m, hm⟩ : 2 ∣ ∑ i : Fin n, width (q i : Label) :=
    Finset.dvd_sum fun i _ => heven (q i)
  let e := FiniteIndex.dependentBlockOrderIso (fun i => width (q i : Label)) hm
  rw [← FiniteIndex.ofFn_dependentBlockOrderIso e (fun i => legs (q i : Label))]
  have hwick := grandCanonicalGibbsExpectation_eq_sum_pairing_concrete ε β μ hpos
    (FreeThermalField.orderedProduct_mem_grandCanonicalGibbsDomain ε β μ hpos)
    (grandCanonicalAlgebraicPartition_ne_zero ε β μ hpos) e
      (fun a => legs (q (ofLex a).1 : Label) (ofLex a).2)
  change Common.dysonSequenceCoeff (Common.vertexTimeFactor ε legs) g
      (fun i => (q i : Label)) t *
      grandCanonicalGibbsExpectation ε β μ
        (FreeThermalField.orderedProduct (List.ofFn fun i =>
          legs (q (ofLex (e.toEquiv i)).1 : Label) (ofLex (e.toEquiv i)).2)) = _
  exact congrArg
    (fun z => Common.dysonSequenceCoeff (Common.vertexTimeFactor ε legs) g
      (fun i => (q i : Label)) t * z) hwick


omit [Finite Mode] in
/-- The total physical field-vertex-diagram weight is the canonical vertex moment:
`|S|!` times the convergence-aware bosonic Dyson coefficient. The factorial counts the global
vertex orders; summing over them retains the ordered-simplex regions needed for subsequent
connected-component factorization. -/
theorem factorial_mul_grandCanonicalGibbsDysonCoeff_fieldInteraction_eq_sum_dysonThermalAmplitude
    [Fintype Mode] {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β μ : ℝ) (hpos : ∀ i, 0 < β * (ε i - μ))
    (g : Label → ℂ) {N : ℕ} (S : Finset (Fin N)) (t : ℝ) :
    (S.card.factorial : ℂ) *
        grandCanonicalGibbsDysonCoeff ε β μ (Common.fieldInteractionOn Finset.univ create annihilate legs g) S.card t =
      ∑ d : VertexDiagram (fun q => Fin (width q)) S,
        dysonThermalAmplitude legs ε β μ g d t := by
  classical
  let e : (Fin S.card → ↥(Finset.univ : Finset Label)) ≃ (Fin S.card → Label) :=
    Equiv.arrowCongr (Equiv.refl _) (Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ x))
  have hcoeff :
      grandCanonicalGibbsDysonCoeff ε β μ (Common.fieldInteractionOn Finset.univ create annihilate legs g) S.card t =
        ∑ q : Fin S.card → Label,
          Common.dysonSequenceCoeff (Common.vertexTimeFactor ε legs) g q t *
            ∑ p : PairingOn (Lex (Σ i : Fin S.card, Fin (width (q i)))),
              p.evaluation (p.weight .boson)
                (fun a b => Common.freeThermalPairValue .boson (fun i => ε i - μ) β
                  (legs (q (ofLex a).1) (ofLex a).2)
                  (legs (q (ofLex b).1) (ofLex b).2)) := by
    rw [← Equiv.sum_comp e]
    change _ = ∑ q : Fin S.card → ↥(Finset.univ : Finset Label),
      Common.dysonSequenceCoeff (Common.vertexTimeFactor ε legs) g
        (fun i => (q i : Label)) t *
        ∑ p : PairingOn (Lex (Σ i : Fin S.card, Fin (width (q i : Label)))),
          p.evaluation (p.weight .boson)
            (fun a b => Common.freeThermalPairValue .boson (fun i => ε i - μ) β
              (legs (q (ofLex a).1 : Label) (ofLex a).2)
              (legs (q (ofLex b).1 : Label) (ofLex b).2))
    exact grandCanonicalGibbsDysonCoeff_fieldInteractionOn_eq_sum_pairingEvaluation
      heven legs (Finset.univ : Finset Label) ε β μ hpos g S.card t
  unfold dysonThermalAmplitude
  rw [Common.sum_vertexDysonAmplitude_eq_factorial_mul_sum_dependentOrderedData, hcoeff,
    Fintype.sum_sigma]
  apply congrArg (fun z : ℂ => (S.card.factorial : ℂ) * z)
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro pairing _
  let P : ℂ := pairing.evaluation (pairing.weight .boson)
    (fun a b => Common.freeThermalPairValue .boson (fun i => ε i - μ) β
      (legs (q (ofLex a).1) (ofLex a).2)
      (legs (q (ofLex b).1) (ofLex b).2))
  let I := intervalIntegral.orderedSimplexIntegral S.card t
    (sequenceTimeFactor (vertexTimeFactor ε legs) q)
  unfold Common.dysonSequenceCoeff
  rw [intervalIntegral.orderedSimplexIntegral_smul]
  change ((-1 : ℂ) ^ S.card * (∏ i, g (q i))) * I * P =
    ((-1 : ℂ) ^ S.card * (∏ i, g (q i))) * (P * I)
  ac_rfl

end
end Bosonic
end SecondQuantization
