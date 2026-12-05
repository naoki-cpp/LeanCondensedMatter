import LeanCondensedMatter.Math.RingTheory.PowerSeries.ExponentialGeneratingFunction
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Pairing
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonTraceSeries
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram

import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.VertexDysonAmplitude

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
    (x : Combinatorics.VertexDiagram.FlatOrderedData 2 (QuarticVertexLabel Mode) k)
    (σ : Fin k → ℝ) : ℂ :=
  (-1 : ℂ) ^ k * (∏ q : Fin k, g (x.1 q)) *
    flatVertexLegPairingEvaluation 2 Common.quarticLocalLeg ε β x.1 σ x.2

/-- Summing the fixed-order Dyson contribution over ordered vacuum data gives the normalized vacuum
Dyson coefficient, independently of any ambient interaction vertex set. -/
theorem sum_orderedVacuumDysonContribution_eq_normalizedDysonPartitionCoeff
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ) (k : ℕ) :
    (∑ x : Combinatorics.VertexDiagram.FlatOrderedData 2 (QuarticVertexLabel Mode) k,
      (-1 : ℂ) ^ k * (∏ q : Fin k, g (x.1 q)) *
        intervalIntegral.orderedSimplexIntegral k β
          (fun σ => flatVertexLegPairingEvaluation 2 Common.quarticLocalLeg ε β x.1 σ x.2)) =
      PowerSeries.coeff k (PowerSeries.normalizeByConstantCoeff (Common.dysonTraceSeries (fermionEnergy ε) β (quarticInteraction g))) := by
  classical
  have hkey :=
    dysonVertexMoment_fieldInteraction_eq_sum_vertexLabel_pairingEvaluation
      2 Common.quarticLocalLeg ε β g (Finset.univ : Finset (Fin k))
  rw [Finset.card_univ, Fintype.card_fin] at hkey
  calc
    (∑ x : Combinatorics.VertexDiagram.FlatOrderedData 2 (QuarticVertexLabel Mode) k,
      (-1 : ℂ) ^ k * (∏ q : Fin k, g (x.1 q)) *
        intervalIntegral.orderedSimplexIntegral k β
          (fun σ => flatVertexLegPairingEvaluation 2 Common.quarticLocalLeg ε β x.1 σ x.2)) =
        (-1 : ℂ) ^ k *
          ∑ q : Fin k → QuarticVertexLabel Mode,
            (∏ i, g (q i)) *
              ∑ pairing : Combinatorics.Pairing (2 * k),
                intervalIntegral.orderedSimplexIntegral k β
                  (fun σ => flatVertexLegPairingEvaluation 2 Common.quarticLocalLeg ε β q σ pairing) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.mul_sum, Finset.mul_sum]
      simp only [mul_assoc]
    _ = PowerSeries.coeff k (PowerSeries.normalizeByConstantCoeff (Common.dysonTraceSeries (fermionEnergy ε) β (quarticInteraction g))) := by
      have hfac : ((k.factorial : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero k
      apply mul_left_cancel₀ hfac
      simpa only [quarticInteraction, PowerSeries.egfCoeff, mul_assoc, mul_comm,
        mul_left_comm] using hkey.symm

/-! ## Labelled vacuum diagrams and connected components -/

/-- The quartic Wick-diagram amplitude, including the Dyson sign and all vertex orders. -/
noncomputable def quarticWickDiagramAmplitude (ε : Mode → ℝ) (β : ℝ)
    (g : QuarticVertexLabel Mode → ℂ) {S : Finset (Fin N)} (d : Combinatorics.VertexDiagram (fun _ : QuarticVertexLabel Mode => Fin 4) S) : ℂ :=
  Common.vertexDysonAmplitude g (fun _ _ => 1)
    .fermion (fun q l τ => (⟨τ, Common.quarticLocalLeg q l⟩ : TimedField Mode))
    (grandCanonicalTimedFieldPairContraction ε β 0) d β

/-- The fermionic quartic Wick amplitude as a multiplicative weight on the shared connected
quartic-diagram decomposition. -/
noncomputable def quarticWickDiagramMultiplicativeWeight
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ) :
    Combinatorics.MultiplicativeWeight
      (Combinatorics.VertexDiagram.connectedDecomposition (α := Fin N)
        (fun _ : QuarticVertexLabel Mode => Fin 4)) ℂ :=
  Common.dysonAmplitudeMultiplicativeWeight
    (Leg := fun _ : QuarticVertexLabel Mode => Fin 4) (fun _ => by decide)
    g (fun _ _ => 1) (fun _ => continuous_const)
    .fermion (fun q l τ => (⟨τ, Common.quarticLocalLeg q l⟩ : TimedField Mode))
    (grandCanonicalTimedFieldPairContraction ε β 0)
    (fun {_} d order => by
      change Continuous (fun τ => Common.orderedVertexPairingEvaluation .fermion
        (fun q l τ => (⟨τ, Common.quarticLocalLeg q l⟩ : TimedField Mode))
        (grandCanonicalTimedFieldPairContraction ε β 0) d order τ)
      simp_rw [Common.orderedVertexPairingEvaluation_eq_quartic]
      exact continuous_flatVertexLegPairingEvaluation 2 Common.quarticLocalLeg ε β 0
        (fun i => d.vertexLabel (order i)) (Combinatorics.VertexDiagram.pairingInOrder 2 d order)) β

end Fermionic
end SecondQuantization
