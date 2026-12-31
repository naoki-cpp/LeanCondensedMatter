import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonExpansion
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.LadderProduct
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.CanonicalAnticommutationRelations
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsExpectationBridge
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ImaginaryTimeEvolution
import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.PairingWeight
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.OperatorInsertion
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.ThermalContraction

set_option linter.style.header false

/-!
# Dyson diagram expansion: canonical pairing evaluation

The physical evolution uses ε throughout. The finite Gibbs functional can use any
occupation energy in the sequence expansion; the Wick contraction specializes
it to the free energy with dispersion ε - μ, including nonzero μ.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics
open Common

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- The interaction-vertex Dyson coefficient expansion against a finite Gibbs expectation with arbitrary
configuration energy. Dyson evolution continues to use the physical `fermionEnergy ε`;
the Gibbs energy is an independent input, permitting explicit-μ specializations. -/
theorem finiteGibbsExpectation_dysonCoeff_ladderInteraction
    {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (legs : ∀ q : Label, Fin (width q) → Common.LadderLabel Mode)
    (ε : Mode → ℝ) (energy : Occupation Mode → ℝ) (β : ℝ)
    (g : Label → ℂ) :
    ∀ (n : ℕ) (t : ℝ),
      Common.finiteGibbsExpectation energy β
          (Common.dysonCoeff (fermionEnergy ε) (Common.ladderInteractionOn Finset.univ create annihilate legs g) n t) =
        (-1 : ℂ) ^ n * ∑ q : Fin n → Label,
          (∏ i, g (q i)) * intervalIntegral.orderedSimplexIntegral n t
            (fun τ => Common.finiteGibbsExpectation energy β
              (Common.sequenceInteractionPicture (fermionEnergy ε)
                (fun v => Common.ladderProduct create annihilate (List.ofFn (legs v))) q τ)) := by
  intro n t
  have hevolve (τ : ℝ) (a : Label) := Common.heisenbergEvolve_ladderProduct
    (Common.heisenbergEvolve (Common.diagonalEvolutionEquiv (fermionEnergy ε)) τ) ε create annihilate legs a τ
    ((exchangeAlgebra (Mode := Mode)).heisenbergEvolve_ladderOperator
      create_comp_annihilate_eq_numberOperator ε τ)
  unfold Common.ladderInteractionOn
  rw [Common.dysonCoeff_sum_smul_eq_sum_sequences _ _ _ _
    (Common.continuous_vertexTimeFactor ε legs) hevolve, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have htime := intervalIntegral.Continuous.measurableLocallyBounded
    (Common.continuous_sequenceTimeFactor _ (Common.continuous_vertexTimeFactor ε legs) q)
  rw [map_smul, smul_eq_mul, Common.dysonSequenceCoeff, mul_assoc,
    mul_comm (intervalIntegral.orderedSimplexIntegral _ _ _), ← mul_assoc ((-1 : ℂ) ^ n),
    ← intervalIntegral.orderedSimplexIntegral_smul n t _ _ htime]
  apply congrArg (fun z : ℂ => (-1 : ℂ) ^ n * (∏ i, g (q i)) * z)
  apply intervalIntegral.orderedSimplexIntegral_congr
  intro τ
  rw [Common.sequenceInteractionPicture_eq_smul _ _ _ hevolve, map_smul, smul_eq_mul, mul_comm]

/-- The Wick expansion of an interaction-picture vertex sequence in its dependent ordered
leg coordinates. Only the total number of legs needs to be even for this pointwise identity. -/
theorem finiteGibbsExpectation_sequenceInteractionPicture_eq_sum_pairingOn
    {Label : Type*} {width : Label → ℕ}
    (legs : ∀ q, Fin (width q) → Common.LadderLabel Mode)
    (ε : Mode → ℝ) (β μ : ℝ) {n m : ℕ} (q : Fin n → Label)
    (e : Fin (2 * m) ≃o Lex (Σ i : Fin n, Fin (width (q i))))
    (τ : Fin n → ℝ) :
    Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
      (Common.sequenceInteractionPicture (fermionEnergy ε)
        (fun v => Common.ladderProduct create annihilate (List.ofFn (legs v))) q τ) =
      ∑ p : PairingOn (Lex (Σ i : Fin n, Fin (width (q i)))),
        p.evaluation (p.weight .fermion)
          (fun a b => grandCanonicalContraction ε β μ
            ⟨τ (ofLex a).1, legs (q (ofLex a).1) (ofLex a).2⟩
            ⟨τ (ofLex b).1, legs (q (ofLex b).1) (ofLex b).2⟩) := by
  let fields : Lex (Σ i : Fin n, Fin (width (q i))) → ℝ × Common.LadderLabel Mode :=
    fun p => ⟨τ (ofLex p).1, legs (q (ofLex p).1) (ofLex p).2⟩
  have hprod :
      (List.ofFn (fun p => evolvedLadderOperator ε (fields (e.toEquiv p)))).prod =
        Common.sequenceInteractionPicture (fermionEnergy ε)
          (fun v => Common.ladderProduct create annihilate (List.ofFn (legs v))) q τ := by
    calc
      _ = (List.ofFn fun i : Fin n =>
          (List.ofFn fun l : Fin (width (q i)) =>
            evolvedLadderOperator ε ⟨τ i, legs (q i) l⟩).prod).prod :=
        FiniteIndex.prod_ofFn_dependentBlockOrderIso e
          (fun i l => evolvedLadderOperator ε ⟨τ i, legs (q i) l⟩)
      _ = _ := by
        unfold Common.sequenceInteractionPicture Common.interactionPicture
        apply congrArg List.prod
        apply congrArg List.ofFn
        funext i
        simp only [evolvedLadderOperator, imaginaryTimeEvolve,
          Common.ladderProduct,
          map_list_prod, List.map_ofFn, Function.comp_def]
  rw [← hprod]
  exact grandCanonicalGibbsExpectation_prod_evolvedLadderOperator_eq_sum_pairingOn ε β μ e fields

/-! ## Integrating the dependent pairing sum over the ordered simplex -/

/-- The operator-interaction Dyson coefficient is a sum over dependent ordered Wick data.
Physical evolution uses ε; the Gibbs weight uses ε - μ. -/
theorem finiteGibbsExpectation_dysonCoeff_ladderInteraction_eq_sum_pairing_explicitMu
    {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → Common.LadderLabel Mode) (ε : Mode → ℝ) (β μ : ℝ)
    (g : Label → ℂ) (n : ℕ) :
    Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
      (Common.dysonCoeff (fermionEnergy ε) (Common.ladderInteractionOn Finset.univ create annihilate legs g) n β) =
      ∑ x : (Σ q : Fin n → Label, PairingOn (Lex (Σ i : Fin n, Fin (width (q i))))),
        (-1 : ℂ) ^ n * (∏ i, g (x.1 i)) *
          intervalIntegral.orderedSimplexIntegral n β
            (fun τ => x.2.evaluation (x.2.weight .fermion)
              (fun a b => grandCanonicalContraction ε β μ
                ⟨τ (ofLex a).1, legs (x.1 (ofLex a).1) (ofLex a).2⟩
                ⟨τ (ofLex b).1, legs (x.1 (ofLex b).1) (ofLex b).2⟩)) := by
  classical
  rw [finiteGibbsExpectation_dysonCoeff_ladderInteraction
    legs ε (fermionEnergy (fun i => ε i - μ)) β g n β, Fintype.sum_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  let I := Lex (Σ i : Fin n, Fin (width (q i)))
  dsimp only
  rw [← mul_assoc, ← Finset.mul_sum]
  apply congrArg (fun z : ℂ => (-1 : ℂ) ^ n * (∏ i, g (q i)) * z)
  obtain ⟨m, hm⟩ : 2 ∣ ∑ i : Fin n, width (q i) :=
    Finset.dvd_sum fun i _ => heven (q i)
  let e := FiniteIndex.dependentBlockOrderIso (fun i => width (q i)) hm
  rw [intervalIntegral.orderedSimplexIntegral_congr
    (finiteGibbsExpectation_sequenceInteractionPicture_eq_sum_pairingOn legs ε β μ q e),
    intervalIntegral.orderedSimplexIntegral_finsetSum _ n β _]
  intro p _
  exact continuous_grandCanonicalPairingEvaluation
    (X := Fin n → ℝ) (α := I) ε β μ p (p.weight .fermion)
    (fun a => legs (q (ofLex a).1) (ofLex a).2)
    (fun a τ => τ (ofLex a).1) (fun a => continuous_apply (ofLex a).1)

end Fermionic
end SecondQuantization
