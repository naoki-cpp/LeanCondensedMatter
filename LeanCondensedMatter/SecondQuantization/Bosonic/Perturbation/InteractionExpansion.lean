import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.CreationAnnihilation
import LeanCondensedMatter.SecondQuantization.Common.Algebra.LadderLabel
import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.FreeHamiltonian
import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.CCR
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonExpansion
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.LadderProduct
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.BlochDeDominicis.OrderedProductSummable
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.GrandCanonicalGibbs
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.LadderProducts

set_option linter.style.header false

/-!
# Interaction-vertex bosonic Dyson expansion

For a finitely supported bosonic interaction-vertex interaction, each vertex is an eigenoperator of the free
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

/-- The actual arbitrary-occupation-space Dyson coefficient of a finitely supported bosonic interaction-vertex
interaction is a finite sum over support-valued vertex-label sequences. Each summand is a static
ordered operator word multiplied by its scalar ordered-simplex Dyson coefficient.

The ambient mode type need not be finite, and no infinite Gibbs sum/integral interchange is used. -/
theorem dysonCoeff_ladderInteractionOn_eq_sum
    {Label : Type*} {width : Label → ℕ} (legs : ∀ q : Label, Fin (width q) → Common.LadderLabel Mode)
    (support : Finset Label)
    (ε : Mode → ℝ) (g : Label → ℂ) :
    ∀ (n : ℕ) (t : ℝ),
      Common.dysonCoeff (freeEigenvalue ε) (Common.ladderInteractionOn support create annihilate legs g) n t =
        ∑ q : Fin n → ↥support,
          Common.dysonSequenceCoeff (Common.vertexTimeFactor ε legs) g
              (fun i => (q i : Label)) t •
            Common.ladderProduct create annihilate
              (List.ofFn fun i => List.ofFn (legs (q i : Label))).flatten := by
  classical
  intro n t
  simpa only [ladderInteractionOn, Common.ladderProduct, List.map_flatten,
    List.prod_flatten, List.map_ofFn, Function.comp_def] using
    Common.dysonCoeff_finset_sum_smul_eq_sum_sequences (freeEigenvalue ε)
      (fun v => Common.ladderProduct create annihilate (List.ofFn (legs v))) support
      (Common.vertexTimeFactor ε legs) g
      (Common.continuous_vertexTimeFactor ε legs)
      (fun τ q => Common.heisenbergEvolve_ladderProduct
        (Common.heisenbergEvolve (Common.diagonalEvolutionEquiv (freeEigenvalue ε)) τ) ε
        create annihilate legs q τ
        ((exchangeAlgebra (Mode := Mode)).heisenbergEvolve_ladderOperator
          numberOperator_eq_diagonalOperator ε τ)) n t

/-- Every finitely supported bosonic operator interaction belongs to the free-Gibbs domain. -/
theorem ladderInteractionOn_mem_grandCanonicalGibbsDomain
    {Label : Type*} {width : Label → ℕ}
    (legs : ∀ q : Label, Fin (width q) → Common.LadderLabel Mode)
    (support : Finset Label)
    (ε : Mode → ℝ) (β μ : ℝ)
    (hs : QuantumTheory.EigenbasisGibbsSummable (freeEigenvalue (fun i => ε i - μ)) β)
    (g : Label → ℂ) :
    Common.ladderInteractionOn support create annihilate legs g ∈ grandCanonicalGibbsDomain ε β μ := by
  classical
  change (∑ q ∈ support, g q • Common.ladderProduct create annihilate (List.ofFn (legs q))) ∈ grandCanonicalGibbsDomain ε β μ
  exact Submodule.sum_mem (grandCanonicalGibbsDomain ε β μ) fun q hq =>
    (grandCanonicalGibbsDomain ε β μ).smul_mem (g q)
      (orderedProduct_mem_grandCanonicalGibbsDomain ε β μ hs (List.ofFn (legs q)))

/-- Every finite Dyson coefficient of a finitely supported interaction-vertex interaction belongs to the
free-Gibbs domain. This is proved coefficientwise from the finite vertex-sequence expansion and does
not exchange the infinite Gibbs sum with the recursive Dyson integral. -/
theorem dysonCoeff_ladderInteractionOn_mem_grandCanonicalGibbsDomain
    {Label : Type*} {width : Label → ℕ}
    (legs : ∀ q, Fin (width q) → Common.LadderLabel Mode)
    (support : Finset (Label))
    (ε : Mode → ℝ) (β μ : ℝ)
    (hs : QuantumTheory.EigenbasisGibbsSummable (freeEigenvalue (fun i => ε i - μ)) β)
    (g : Label → ℂ) (n : ℕ) (t : ℝ) :
    Common.dysonCoeff (freeEigenvalue ε) (Common.ladderInteractionOn support create annihilate legs g) n t ∈
      grandCanonicalGibbsDomain ε β μ := by
  classical
  rw [dysonCoeff_ladderInteractionOn_eq_sum legs support ε g n t]
  exact Submodule.sum_mem (grandCanonicalGibbsDomain ε β μ) fun q _ =>
    (grandCanonicalGibbsDomain ε β μ).smul_mem _
      (orderedProduct_mem_grandCanonicalGibbsDomain ε β μ hs _)

end
end Bosonic
end SecondQuantization
