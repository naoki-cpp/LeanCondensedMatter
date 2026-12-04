import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Integral
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.FieldProduct
import LeanCondensedMatter.SecondQuantization.Common.Interaction.Quartic
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Leg
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonExpansion

set_option linter.style.header false

/-!
# Quartic Dyson sequence helpers

Statistics-independent scalar and ordered-simplex identities used when a quartic Dyson expansion is
resolved into fixed vertex-label sequences. Particle-statistics-specific layers provide the concrete
interaction operators whose Dyson coefficients consume these helpers.
-/

namespace SecondQuantization
namespace Common

noncomputable section

variable {Mode Config : Type*}

/-- The finite-order Dyson coefficient of a finitely supported quartic interaction is the sum over
support-valued vertex sequences of their scalar ordered-simplex coefficients multiplying the
corresponding bare vertex products. This is statistics-independent once the ladder operators obey
the stated free imaginary-time eigenoperator laws. -/
theorem dysonCoeff_quarticInteractionOn_eq_sum
    (energy : Config → ℝ) (ε : Mode → ℝ)
    (create annihilate : Mode → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (support : Finset (QuarticVertexLabel Mode)) (g : QuarticVertexLabel Mode → ℂ)
    (hcreate : ∀ τ i, heisenbergEvolve energy τ (create i) =
      Complex.exp ((τ : ℂ) * (ε i : ℂ)) • create i)
    (hannihilate : ∀ τ i, heisenbergEvolve energy τ (annihilate i) =
      Complex.exp (-(τ : ℂ) * (ε i : ℂ)) • annihilate i) :
    ∀ (n : ℕ) (t : ℝ),
      dysonCoeff energy (quarticInteractionOn support create annihilate g) n t =
        ∑ q : Fin n → ↥support,
          dysonSequenceCoeff (vertexTimeFactor ε quarticLocalLeg) g
              (fun i => (q i : QuarticVertexLabel Mode)) t •
            orderedOperatorProduct (quarticVertexOperator create annihilate)
              (fun i => (q i : QuarticVertexLabel Mode)) := by
  classical
  unfold quarticInteractionOn
  rw [Finset.sum_subtype support (fun _ => Iff.rfl)
    (fun q => g q • quarticVertexOperator create annihilate q)]
  exact dysonCoeff_sum_smul_eq_sum_sequences energy
    (fun q : ↥support => quarticVertexOperator create annihilate q)
    (fun q : ↥support => vertexTimeFactor ε quarticLocalLeg q) (fun q : ↥support => g q)
    (fun q => continuous_vertexTimeFactor ε quarticLocalLeg q)
    (fun τ q => heisenbergEvolve_fieldProduct energy ε create annihilate
      quarticLocalLeg q τ (hcreate τ) (hannihilate τ))

/-- On a finite mode type, the quartic Dyson coefficient is the sum over all vertex-label
sequences of the statistics-independent scalar ordered-simplex coefficient times the bare vertex
product. -/
theorem dysonCoeff_quarticInteraction_eq_sum [Fintype Mode]
    (energy : Config → ℝ) (ε : Mode → ℝ)
    (create annihilate : Mode → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (g : QuarticVertexLabel Mode → ℂ)
    (hcreate : ∀ τ i, heisenbergEvolve energy τ (create i) =
      Complex.exp ((τ : ℂ) * (ε i : ℂ)) • create i)
    (hannihilate : ∀ τ i, heisenbergEvolve energy τ (annihilate i) =
      Complex.exp (-(τ : ℂ) * (ε i : ℂ)) • annihilate i)
    (n : ℕ) (t : ℝ) :
    dysonCoeff energy (quarticInteraction create annihilate g) n t =
      ∑ q : Fin n → QuarticVertexLabel Mode,
        dysonSequenceCoeff (vertexTimeFactor ε quarticLocalLeg) g q t •
          orderedOperatorProduct (quarticVertexOperator create annihilate) q := by
  classical
  exact dysonCoeff_sum_smul_eq_sum_sequences energy
    (quarticVertexOperator create annihilate) (vertexTimeFactor ε quarticLocalLeg) g
    (continuous_vertexTimeFactor ε quarticLocalLeg)
    (fun τ q => heisenbergEvolve_fieldProduct energy ε create annihilate
      quarticLocalLeg q τ (hcreate τ) (hannihilate τ)) n t

end
end Common
end SecondQuantization
