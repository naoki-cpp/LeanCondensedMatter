import LeanCondensedMatter.Analysis.OrderedSimplex.FamilyShuffle
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Factorization.ComponentEvaluation

set_option linter.style.header false

/-!
# Integrated quartic diagram factorization

The Dyson prefactor and the shuffle-integrated scalar amplitude factor over connected components
for any compatible family of integrands. The result does not depend on a Fock realization,
a thermal state, or particle statistics.
-/

namespace SecondQuantization
namespace Common

variable {Label : Type*} {N : ℕ}

/-- Vertex-order integration preserves multiplicativity of a component-local integrand,
including the Dyson sign and vertex weights. -/
theorem QuarticDiagram.integratedAmplitude_eq_prod_components
    (β : ℝ) (g : Label → ℂ)
    (I : ∀ {T : Finset (Fin N)}, QuarticDiagram Label N T →
      QuarticVertexOrder T → (Fin T.card → ℝ) → ℂ)
    {S : Finset (Fin N)} (d : QuarticDiagram Label N S)
    (hshuffle : ∀ (orders : d.ComponentVertexOrders) (shuffle : d.ComponentShuffle)
        (τ : Fin S.card → ℝ),
      I d (d.assembleVertexOrder orders shuffle) τ =
        ∏ B : d.vertexGraph.componentPartitionOn.parts,
          I (d.restrictComponentConnected B.2).1 (orders B) (shuffle.timeAssignment τ B))
    (hlocal : ∀ B : d.vertexGraph.componentPartitionOn.parts,
      ∀ order : QuarticVertexOrder (B : Finset (Fin N)),
        intervalIntegral.MeasurableLocallyBounded (I (d.restrictComponentConnected B.2).1 order)) :
    (-1 : ℂ) ^ S.card * d.vertexWeight g *
      (∑ order : QuarticVertexOrder S, intervalIntegral.orderedSimplexIntegral S.card β (I d order)) =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        ((-1 : ℂ) ^ (B : Finset (Fin N)).card *
          (d.restrictComponentConnected B.2).1.vertexWeight g *
          ∑ order : QuarticVertexOrder (B : Finset (Fin N)),
            intervalIntegral.orderedSimplexIntegral (B : Finset (Fin N)).card β
              (I (d.restrictComponentConnected B.2).1 order)) := by
  classical
  have hsum :=
    Finpartition.sum_order_orderedSimplexIntegral_eq_prod_sum_partOrders
      d.vertexGraph.componentPartitionOn β
      (fun order => I d order)
      (fun B order => I (d.restrictComponentConnected B.2).1 order)
      (fun orders shuffle => funext (hshuffle orders shuffle))
      hlocal
  rw [d.dysonSign_mul_vertexWeight_eq_prod_components g, hsum, ← Finset.prod_mul_distrib]

end Common
end SecondQuantization
