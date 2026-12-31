import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.BlochDeDominicis.OrderedProductSummable
import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.VertexDysonAmplitude
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.LadderProducts
import LeanCondensedMatter.SecondQuantization.Common.Algebra.LadderLabel
import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.SecondQuantization.Common.Thermal.Occupation
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonExpansion
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.LadderProduct
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.PairingWeight
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.GrandCanonicalGibbs
import LeanCondensedMatter.SecondQuantization.Bosonic.Perturbation.DysonGibbsSeries
import LeanCondensedMatter.SecondQuantization.Bosonic.Perturbation.InteractionExpansion
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.BlochDeDominicis.ConcreteExpectationRecursion

set_option linter.style.header false

/-!
# Bosonic Dyson-to-Wick pairing and diagram expansion

Dependent ordered thermal operators, ordered diagram amplitudes and the convergence-aware finite-order
Dyson expansion. The scalar sequence coefficient contains the ordered-simplex integration.
-/

namespace SecondQuantization
namespace Bosonic

open Common Combinatorics

noncomputable section

variable {Mode : Type*} [DecidableEq Mode]

/-- Physical bosonic vacuum amplitude using the shared Dyson integral with static thermal operators. -/
noncomputable def dysonThermalAmplitude
    {Label : Type*} {width : Label → ℕ}
    (legs : ∀ q, Fin (width q) → Common.LadderLabel Mode)
    (ε : Mode → ℝ) (β μ : ℝ)
    (hs : QuantumTheory.EigenbasisGibbsSummable (freeEigenvalue (fun i => ε i - μ)) β)
    (g : Label → ℂ)
    {N : ℕ} {S : Finset (Fin N)}
    (d : VertexDiagram (fun q => Fin (width q)) S) (t : ℝ) : ℂ :=
  Common.vertexDysonAmplitude g (Common.vertexTimeFactor ε legs)
    .boson (fun q l (_ : ℝ) => legs q l)
    (fun C D => Common.freeThermalPairValue .boson (fun i => ε i - μ) β C D
      (fun _ => scaled_energyShift_ne_zero_of_gibbsSummable hs C)) d t

/-- The convergence-aware Gibbs expectation of a finite-order interaction-vertex Dyson coefficient is a finite
sum over support-valued vertex sequences and bosonic pairings. The scalar
`dysonSequenceCoeff` carries the full ordered-simplex imaginary-time integration, while the
pairing evaluation is the existing static free-boson thermal Wick factor. -/
theorem grandCanonicalGibbsDysonCoeff_ladderInteractionOn_eq_sum_pairingEvaluation
    {Label : Type*} {width : Label → ℕ}
    (legs : ∀ q, Fin (width q) → Common.LadderLabel Mode)
    (support : Finset Label)
    (ε : Mode → ℝ) (β μ : ℝ)
    (hs : QuantumTheory.EigenbasisGibbsSummable (freeEigenvalue (fun i => ε i - μ)) β)
    (g : Label → ℂ) (n : ℕ) (t : ℝ) :
    grandCanonicalGibbsDysonCoeff ε β μ hs
          (Common.ladderInteractionOn support create annihilate legs g) n t
          (dysonCoeff_ladderInteractionOn_mem_grandCanonicalGibbsDomain legs support ε β μ hs g n t) =
      ∑ q : Fin n → ↥support,
        Common.dysonSequenceCoeff (Common.vertexTimeFactor ε legs) g
            (fun i => (q i : Label)) t *
          ∑ p : PairingOn (Lex (Σ i : Fin n, Fin (width (q i : Label)))),
            p.evaluation (p.weight .boson)
              (fun a b => Common.freeThermalPairValue .boson (fun i => ε i - μ) β
                (legs (q (ofLex a).1 : Label) (ofLex a).2)
                (legs (q (ofLex b).1 : Label) (ofLex b).2)
                (fun _ => scaled_energyShift_ne_zero_of_gibbsSummable hs _)) := by
  classical
  let word (l : List (Common.LadderLabel Mode)) : grandCanonicalGibbsDomain ε β μ :=
    ⟨Common.ladderProduct create annihilate l,
      orderedProduct_mem_grandCanonicalGibbsDomain ε β μ hs l⟩
  trans grandCanonicalGibbsExpectation ε β μ hs
    (∑ q : Fin n → ↥support, Common.dysonSequenceCoeff (Common.vertexTimeFactor ε legs) g
      (fun i => (q i : Label)) t • word (List.ofFn fun i => List.ofFn (legs (q i : Label))).flatten)
  · unfold grandCanonicalGibbsDysonCoeff
    apply congrArg (grandCanonicalGibbsExpectation ε β μ hs)
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact dysonCoeff_ladderInteractionOn_eq_sum legs support ε g n t
  · simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    let e := FiniteIndex.dependentBlockOrderIso (fun i => width (q i : Label)) rfl
    rw [← FiniteIndex.ofFn_dependentBlockOrderIso e (fun i => legs (q i : Label))]
    apply congrArg (fun z => Common.dysonSequenceCoeff (Common.vertexTimeFactor ε legs) g
      (fun i => (q i : Label)) t * z)
    exact grandCanonicalGibbsExpectation_eq_sum_pairing_concrete ε β μ hs e
      (fun a => legs (q (ofLex a).1 : Label) (ofLex a).2)

/-- The total physical interaction-vertex-diagram weight is the canonical vertex moment:
`|S|!` times the convergence-aware bosonic Dyson coefficient. The factorial counts the global
vertex orders; summing over them retains the ordered-simplex regions needed for subsequent
connected-component factorization. -/
theorem factorial_mul_grandCanonicalGibbsDysonCoeff_ladderInteraction_eq_sum_dysonThermalAmplitude
    {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (legs : ∀ q, Fin (width q) → Common.LadderLabel Mode)
    (ε : Mode → ℝ) (β μ : ℝ)
    (hs : QuantumTheory.EigenbasisGibbsSummable (freeEigenvalue (fun i => ε i - μ)) β)
    (g : Label → ℂ) {N : ℕ} (S : Finset (Fin N)) (t : ℝ) :
    (S.card.factorial : ℂ) *
        grandCanonicalGibbsDysonCoeff ε β μ hs
          (Common.ladderInteractionOn Finset.univ create annihilate legs g) S.card t
          (dysonCoeff_ladderInteractionOn_mem_grandCanonicalGibbsDomain legs Finset.univ ε β μ hs g S.card t) =
      ∑ d : VertexDiagram (fun q => Fin (width q)) S,
        dysonThermalAmplitude legs ε β μ hs g d t := by
  classical
  let e : (Fin S.card → ↥(Finset.univ : Finset Label)) ≃ (Fin S.card → Label) :=
    Equiv.arrowCongr (Equiv.refl _) (Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ x))
  unfold dysonThermalAmplitude
  rw [Common.sum_vertexDysonAmplitude_eq_factorial_mul_sum_dependentOrderedData,
    grandCanonicalGibbsDysonCoeff_ladderInteractionOn_eq_sum_pairingEvaluation
      legs Finset.univ ε β μ hs g S.card t, Fintype.sum_sigma]
  apply congrArg (fun z : ℂ => (S.card.factorial : ℂ) * z)
  refine Fintype.sum_equiv e _ _ fun q => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold Combinatorics.VertexDiagram.orderedDataPairingEvaluation
  have htime := intervalIntegral.Continuous.measurableLocallyBounded
    (Common.continuous_sequenceTimeFactor _ (Common.continuous_vertexTimeFactor ε legs) (e q))
  rw [Common.dysonSequenceCoeff, intervalIntegral.orderedSimplexIntegral_smul S.card t _ _ htime]
  exact (mul_right_comm _ _ _).trans (mul_assoc _ _ _)

end
end Bosonic
end SecondQuantization
