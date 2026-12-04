import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.TwoPointDiagramExpansion.Integration.DiagramSumIntegral
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.InteractionPictureVertexDyson

set_option linter.style.header false

/-!
# Ordered-simplex two-point Dyson coefficients

The explicit-μ operator coefficient uses physical imaginary-time evolution at ε
and finite Gibbs expectations at ε - μ. The equality with integrated two-point
diagram amplitudes follows from the general external-insertion Dyson coefficient
theorem and the fixed-external diagram equivalence at E = 1.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics Common

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- Order-`n` perturbative two-point coefficient at explicit chemical potential μ.
The finite Gibbs weight uses ε - μ, while the physical vertex and external-field
imaginary-time evolution uses ε. -/
noncomputable def twoPointDysonCoefficient {n : ℕ}
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (i j : Mode) (τ τ' : ℝ) : ℂ :=
  (-1 : ℂ) ^ n * intervalIntegral.orderedSimplexIntegral n β
    (fun σ =>
      ∑ q : Fin n → QuarticVertexLabel Mode,
        orderedTwoPointVertexWeight g q *
          Common.finiteGibbsExpectation (fermionEnergy (fun k => ε k - μ)) β
            (mixedTimeOrderedVertexComp ε i j τ τ' q σ))

/-- The physical two-point Dyson coefficient is the two-external specialization
of the general vertex Dyson coefficient at arbitrary real μ and β. -/
theorem twoPointDysonCoefficient_eq_externalInsertionVertexDysonCoefficient
    {n : ℕ} (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (i j : Mode) (τ τ' : ℝ) :
    twoPointDysonCoefficient (n := n) ε β μ g i j τ τ' =
      externalInsertionVertexDysonCoefficient (E := 1) ε β μ g
        (Common.twoPointExternalLabels i j) (twoPointExternalTimes τ τ') n := by
  unfold twoPointDysonCoefficient externalInsertionVertexDysonCoefficient
  rw [← intervalIntegral.orderedSimplexIntegral_smul]
  apply intervalIntegral.orderedSimplexIntegral_congr
  intro σ
  simp only [mixedTimeOrderedVertexComp_eq_externalInsertion, orderedTwoPointVertexWeight]

/-- At every perturbative order, the physical-H explicit-μ two-point
coefficient equals its effective-dispersion zero-μ coefficient times the
external-field factor. No sign or positivity assumption on μ or β is needed. -/
theorem twoPointDysonCoefficient_eq_shiftedDispersion {n : ℕ}
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (i j : Mode) (τ τ' : ℝ) :
    twoPointDysonCoefficient (n := n) ε β μ g i j τ τ' =
      twoPointChemicalPotentialFactor μ τ τ' *
        twoPointDysonCoefficient (n := n) (fun k => ε k - μ) β 0 g i j τ τ' := by
  rw [twoPointDysonCoefficient_eq_externalInsertionVertexDysonCoefficient,
    externalInsertionVertexDysonCoefficient_eq_shiftedDispersion,
    externalFieldFamilyChemicalPotentialFactor_twoPoint,
    ← twoPointDysonCoefficient_eq_externalInsertionVertexDysonCoefficient]

/-- The ordered-simplex external-leg diagram coefficient equals the mixed time-ordered Dyson
coefficient at every perturbation order. -/
theorem twoPointDiagramCoefficient_eq_twoPointDysonCoefficient {n : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (i j : Mode) (τ τ' : ℝ) :
    twoPointDiagramCoefficient (n := n) ε β g i j τ τ' =
      twoPointDysonCoefficient (n := n) ε β 0 g i j τ τ' := by
  classical
  rw [twoPointDiagramCoefficient_eq_sum_dysonAmplitude,
    twoPointDysonCoefficient_eq_externalInsertionVertexDysonCoefficient,
    externalInsertionVertexDysonCoefficient_eq_externalInsertionDysonCoefficient]
  unfold externalInsertionDysonCoefficient
  let e : FixedExternalTwoPointWickDiagram Mode n i j ≃
      FixedExternalInsertionWickDiagram Mode 1 n (Common.twoPointExternalLabels i j) :=
    (twoPointDiagramExternalInsertionEquiv (Finset.univ : Finset (Fin n))).subtypeEquiv
      (fun d => Iff.rfl)
  exact Fintype.sum_equiv e _ _ (fun d =>
    d.dysonAmplitude_eq_externalInsertion ε β g τ τ')

end Fermionic
end SecondQuantization
