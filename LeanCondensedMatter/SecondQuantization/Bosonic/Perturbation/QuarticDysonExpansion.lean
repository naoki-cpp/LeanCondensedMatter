import LeanCondensedMatter.SecondQuantization.Bosonic.Diagrammatics.Quartic.Interaction
import LeanCondensedMatter.SecondQuantization.Bosonic.ImaginaryTime.ImaginaryTimeEvolution
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonExpansion
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.FieldProduct

set_option linter.style.header false

/-!
# Quartic bosonic Dyson expansion

For a finitely supported bosonic quartic interaction, each vertex is an eigenoperator of the free
imaginary-time evolution. The statistics-independent ordered-simplex expansion is owned by
`SecondQuantization.Common.Perturbation.DysonExpansion`; this module supplies the bosonic
free-energy and ladder-evolution specialization.

The resulting operator identity is proved before any Gibbs expectation is taken, so it does not
require interchanging an infinite bosonic Gibbs sum with an interval integral.
-/

namespace SecondQuantization
namespace Bosonic

open Common

noncomputable section

variable {Mode : Type*}

/-- The actual arbitrary-occupation-space Dyson coefficient of a finitely supported bosonic quartic
interaction is a finite sum over support-valued vertex-label sequences. Each summand is a static
bare operator product multiplied by its scalar ordered-simplex Dyson coefficient.

The ambient mode type need not be finite, and no infinite Gibbs sum/integral interchange is used. -/
theorem dysonCoeff_quarticInteractionOn_eq_sum
    (support : Finset (QuarticVertexLabel Mode))
    (ε : Mode → ℝ) (g : QuarticVertexLabel Mode → ℂ) :
    ∀ (n : ℕ) (t : ℝ),
      Common.dysonCoeff (freeEigenvalue ε) (quarticInteractionOn support g) n t =
        ∑ q : Fin n → ↥support,
          Common.dysonSequenceCoeff (Common.vertexTimeFactor ε Common.quarticLocalLeg) g
              (fun i => (q i : QuarticVertexLabel Mode)) t •
            Common.orderedOperatorProduct (Common.fieldVertexOperator create annihilate Common.quarticLocalLeg)
              (fun i => (q i : QuarticVertexLabel Mode)) := by
  exact Common.dysonCoeff_finset_sum_smul_eq_sum_sequences (freeEigenvalue ε)
    (Common.fieldVertexOperator create annihilate Common.quarticLocalLeg) support
    (Common.vertexTimeFactor ε Common.quarticLocalLeg) g
    (Common.continuous_vertexTimeFactor ε Common.quarticLocalLeg)
    (fun τ q => Common.heisenbergEvolve_fieldProduct (freeEigenvalue ε) ε
      create annihilate Common.quarticLocalLeg q τ
      (imaginaryTimeEvolve_create ε τ) (imaginaryTimeEvolve_annihilate ε τ))

end
end Bosonic
end SecondQuantization
