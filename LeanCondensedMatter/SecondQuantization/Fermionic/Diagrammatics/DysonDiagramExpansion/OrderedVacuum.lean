import LeanCondensedMatter.Math.RingTheory.PowerSeries.ExponentialGeneratingFunction
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Pairing
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonTraceSeries
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Ordered

import LeanCondensedMatter.Math.Analysis.OrderedSimplex.FamilyShuffle
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Factorization.ComponentEvaluation

set_option linter.style.header false

/-!
# Ordered quartic vacuum contributions

A vacuum diagram in fixed ordered coordinates consists of a quartic label sequence
and a pairing. Its Dyson integrand and the sum of its integrated contributions
use no external insertion data. The sum agrees with the normalized Dyson
partition coefficient and is shared by two-point and arbitrary-external fibers.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics Common

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode] {N : ℕ}

/-- The Dyson-signed vacuum integrand written only in fixed ordered quartic data. -/
noncomputable def orderedVacuumDysonIntegrand
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ) {k : ℕ}
    (x : Common.OrderedQuarticDiagramData (QuarticVertexLabel Mode) k)
    (σ : Fin k → ℝ) : ℂ :=
  (-1 : ℂ) ^ k * (∏ q : Fin k, g (x.1 q)) *
    flatVertexLegPairingEvaluation ε β x.1 σ x.2

/-- Summing the fixed-order Dyson contribution over ordered vacuum data gives the normalized vacuum
Dyson coefficient, independently of any ambient interaction vertex set. -/
theorem sum_orderedVacuumDysonContribution_eq_normalizedDysonPartitionCoeff
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ) (k : ℕ) :
    (∑ x : Common.OrderedQuarticDiagramData (QuarticVertexLabel Mode) k,
      (-1 : ℂ) ^ k * (∏ q : Fin k, g (x.1 q)) *
        intervalIntegral.orderedSimplexIntegral k β
          (fun σ => flatVertexLegPairingEvaluation ε β x.1 σ x.2)) =
      PowerSeries.coeff k (PowerSeries.normalizeByConstantCoeff (Common.dysonTraceSeries (fermionEnergy ε) β (quarticInteraction g))) := by
  classical
  have hkey :=
    dysonVertexMoment_quarticInteraction_eq_sum_vertexLabel_pairingEvaluation
      ε β g (Finset.univ : Finset (Fin k))
  rw [Finset.card_univ, Fintype.card_fin] at hkey
  calc
    (∑ x : Common.OrderedQuarticDiagramData (QuarticVertexLabel Mode) k,
      (-1 : ℂ) ^ k * (∏ q : Fin k, g (x.1 q)) *
        intervalIntegral.orderedSimplexIntegral k β
          (fun σ => flatVertexLegPairingEvaluation ε β x.1 σ x.2)) =
        (-1 : ℂ) ^ k *
          ∑ q : Fin k → QuarticVertexLabel Mode,
            (∏ i, g (q i)) *
              ∑ pairing : Combinatorics.Pairing (2 * k),
                intervalIntegral.orderedSimplexIntegral k β
                  (fun σ => flatVertexLegPairingEvaluation ε β q σ pairing) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.mul_sum, Finset.mul_sum]
      simp only [mul_assoc]
    _ = PowerSeries.coeff k (PowerSeries.normalizeByConstantCoeff (Common.dysonTraceSeries (fermionEnergy ε) β (quarticInteraction g))) := by
      have hfac : ((k.factorial : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero k
      apply mul_left_cancel₀ hfac
      simpa only [PowerSeries.egfCoeff, mul_assoc, mul_comm,
        mul_left_comm] using hkey.symm

/-! ## Labelled vacuum diagrams and connected components -/

/-- The quartic Wick-diagram amplitude, including the Dyson sign and all vertex orders. -/
noncomputable def quarticWickDiagramAmplitude (ε : Mode → ℝ) (β : ℝ)
    (g : QuarticVertexLabel Mode → ℂ) {S : Finset (Fin N)} (d : Common.QuarticDiagram (QuarticVertexLabel Mode) N S) : ℂ :=
  (-1 : ℂ) ^ S.card * d.vertexWeight g *
    ∑ order : Common.QuarticVertexOrder S, intervalIntegral.orderedSimplexIntegral S.card β
      (fun τ => flatVertexLegPairingEvaluation ε β (fun i => d.vertexLabel (order i)) τ
        (d.pairingInOrder order))

/-- A quartic Wick-diagram amplitude is the product of the amplitudes of its connected components. -/
theorem quarticWickDiagramAmplitude_eq_prod_components
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    {S : Finset (Fin N)} (d : Common.QuarticDiagram (QuarticVertexLabel Mode) N S) :
    quarticWickDiagramAmplitude ε β g d =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        quarticWickDiagramAmplitude ε β g (d.restrictComponent B.2) := by
  classical
  have hsum :=
    Finpartition.sum_order_orderedSimplexIntegral_eq_prod_sum_partOrders
      d.vertexGraph.componentPartitionOn β
      (fun order τ => flatVertexLegPairingEvaluation ε β
        (fun i => d.vertexLabel (order i)) τ (d.pairingInOrder order))
      (fun B order τ => flatVertexLegPairingEvaluation ε β
        (fun i => (d.restrictComponent B.2).vertexLabel (order i)) τ
        (Common.QuarticDiagram.pairingInOrder (d.restrictComponent B.2) order))
      (fun orders shuffle => by
        funext τ
        simpa only [flatVertexLegPairingEvaluation, FamilySlotShuffleTo.ambientIntegrand] using
          d.pairingInOrder_evaluation_eq_prod_components Common.Statistics.fermion orders shuffle
            (flatVertexLegPairValue ε β (fun i => d.vertexLabel (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle i)) τ)
            (fun B => flatVertexLegPairValue ε β
              (fun i => (d.restrictComponent B.2).vertexLabel (orders B i))
              (shuffle.timeAssignment τ B))
            (fun B a b => by
              dsimp only
              unfold flatVertexLegPairValue quarticLegFieldForSequence
              simp only [SecondQuantization.Common.orderedQuarticLegEquiv,
                Combinatorics.FiniteIndex.blockEquiv_blockMap,
                Combinatorics.FamilySlotShuffleTo.timeAssignment_apply,
                d.restrictComponent_vertexLabel_assembleOrder orders shuffle B]))
      (fun B order => intervalIntegral.Continuous.measurableLocallyBounded
        (continuous_quarticLegPairingEvaluation ε β 0
          (fun i => (d.restrictComponent B.2).vertexLabel (order i))
          (Common.QuarticDiagram.pairingInOrder (d.restrictComponent B.2) order)))
  unfold quarticWickDiagramAmplitude
  rw [d.pow_card_mul_vertexWeight_eq_prod_components (-1 : ℂ) g, hsum, ← Finset.prod_mul_distrib]

/-- Empty-vertex normalization follows from the same component factorization. -/
@[simp]
theorem quarticWickDiagramAmplitude_empty (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (d : Common.QuarticDiagram (QuarticVertexLabel Mode) N (∅ : Finset (Fin N))) :
    quarticWickDiagramAmplitude ε β g d = 1 := by
  classical
  let π := d.vertexGraph.componentPartitionOn
  letI : IsEmpty (↥π.parts) := ⟨fun B => by
    obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts B.2
    exact Finset.notMem_empty x (π.subset B.2 hx)⟩
  rw [quarticWickDiagramAmplitude_eq_prod_components]
  exact Finset.prod_of_isEmpty _

/-! ## Multiplicative weight for connected components -/

/-- The fermionic quartic Wick amplitude as a multiplicative weight on the shared connected
quartic-diagram decomposition. -/
noncomputable def quarticWickDiagramMultiplicativeWeight
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ) :
    Combinatorics.MultiplicativeWeight
      (Combinatorics.VertexDiagram.connectedDecomposition (α := Fin N)
        (fun _ : QuarticVertexLabel Mode => Fin 4)) ℂ :=
  Combinatorics.VertexDiagram.multiplicativeWeight
    (α := Fin N) (Leg := fun _ : QuarticVertexLabel Mode => Fin 4)
    (fun d => quarticWickDiagramAmplitude ε β g d)
    (fun d => quarticWickDiagramAmplitude_eq_prod_components ε β g d)

end Fermionic
end SecondQuantization
