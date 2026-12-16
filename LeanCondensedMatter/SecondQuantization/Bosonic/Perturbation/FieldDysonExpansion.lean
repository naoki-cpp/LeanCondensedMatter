import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.CreationAnnihilation
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FieldLabel
import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.FreeHamiltonian
import LeanCondensedMatter.SecondQuantization.Bosonic.ImaginaryTime.FreeEvolution
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonExpansion
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.FieldProduct
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.BlochDeDominicis.OrderedProductSummable
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.GrandCanonicalGibbs

set_option linter.style.header false

/-!
# Field-vertex bosonic Dyson expansion

For a finitely supported bosonic field-vertex interaction, each vertex is an eigenoperator of the free
imaginary-time evolution. The statistics-independent ordered-simplex expansion is owned by
`SecondQuantization.Common.Perturbation.DysonExpansion`; this module supplies the bosonic
specialization to occupation energies and ladder evolution.

The resulting operator identity is proved before any Gibbs expectation is taken, so it does not
require interchanging an infinite bosonic Gibbs sum with an interval integral.
-/

namespace SecondQuantization
namespace Bosonic

open Common

noncomputable section

variable {Mode : Type*}

/-- The actual arbitrary-occupation-space Dyson coefficient of a finitely supported bosonic field-vertex
interaction is a finite sum over support-valued vertex-label sequences. Each summand is a static
bare operator product multiplied by its scalar ordered-simplex Dyson coefficient.

The ambient mode type need not be finite, and no infinite Gibbs sum/integral interchange is used. -/
theorem dysonCoeff_fieldInteractionOn_eq_sum
    {Label : Type*} {width : Label → ℕ} (legs : ∀ q : Label, Fin (width q) → Common.FieldLabel Mode)
    (support : Finset Label)
    (ε : Mode → ℝ) (g : Label → ℂ) :
    ∀ (n : ℕ) (t : ℝ),
      Common.dysonCoeff (freeEigenvalue ε) (Common.fieldInteractionOn support create annihilate legs g) n t =
        ∑ q : Fin n → ↥support,
          Common.dysonSequenceCoeff (Common.vertexTimeFactor ε legs) g
              (fun i => (q i : Label)) t •
            Common.orderedOperatorProduct (Common.fieldVertexOperator create annihilate legs)
              (fun i => (q i : Label)) := by
  exact Common.dysonCoeff_finset_sum_smul_eq_sum_sequences (freeEigenvalue ε)
    (Common.fieldVertexOperator create annihilate legs) support
    (Common.vertexTimeFactor ε legs) g
    (Common.continuous_vertexTimeFactor ε legs)
    (fun τ q => Common.heisenbergEvolve_fieldProduct (freeEigenvalue ε) ε
      create annihilate legs q τ
      (imaginaryTimeEvolve_create ε τ) (imaginaryTimeEvolve_annihilate ε τ))

/-- Every finitely supported bosonic field interaction belongs to the free-Gibbs domain. -/
theorem fieldInteractionOn_mem_grandCanonicalGibbsDomain
    {Label : Type*} {width : Label → ℕ}
    (legs : ∀ q : Label, Fin (width q) → Common.FieldLabel Mode)
    (support : Finset Label)
    (ε : Mode → ℝ) (β μ : ℝ)
    (hs : QuantumTheory.EigenbasisGibbsSummable (freeEigenvalue (fun i => ε i - μ)) β)
    (g : Label → ℂ) :
    Common.fieldInteractionOn support create annihilate legs g ∈ grandCanonicalGibbsDomain ε β μ := by
  classical
  change (∑ q ∈ support, g q • Common.fieldVertexOperator create annihilate legs q) ∈ grandCanonicalGibbsDomain ε β μ
  exact Submodule.sum_mem (grandCanonicalGibbsDomain ε β μ) fun q hq =>
    (grandCanonicalGibbsDomain ε β μ).smul_mem (g q) (by
      simpa only [FreeThermalField.orderedProduct, List.map_ofFn, Function.comp_def,
        FreeThermalField.operator, Common.fieldVertexOperator,
        Common.orderedOperatorProduct] using
        (FreeThermalField.orderedProduct_mem_grandCanonicalGibbsDomain ε β μ hs
          (List.ofFn (legs q))))

end
end Bosonic
end SecondQuantization
