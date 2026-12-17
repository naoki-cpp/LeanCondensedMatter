import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalComponents
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.FieldProduct
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Amplitude
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Series
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.VertexCoefficients
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.PartitionFactorization
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.SourceCumulants
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.MixedTimeOrdering

set_option linter.style.header false

/-!
# Fermionic two-point Dyson series

Vacuum normalization leaves connected two-point diagrams. The one-particle
irreducible restriction retains the two external propagators and is not a
self-energy. The physical external fields retain their chemical-potential factor.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics

open Common
open scoped BigOperators

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- The physical two-point coefficient is the two-external specialization of the vertex Dyson
coefficient at explicit chemical potential. -/
noncomputable def twoPointDysonCoefficient {n : ℕ}
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (i j : Mode) (τ τ' : ℝ) : ℂ :=
  sourceVertexDysonCoefficient (E := 1) ε β μ g
    (twoPointExternalLabels i j) (twoPointExternalTimes τ τ') n

/-- Physical two-point coefficients at arbitrary chemical potential. -/
theorem twoPointDysonCoefficient_eq_shiftedDispersion {n : ℕ}
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (i j : Mode) (τ τ' : ℝ) :
    twoPointDysonCoefficient (n := n) ε β μ g i j τ τ' =
      twoPointChemicalPotentialFactor μ τ τ' *
        twoPointDysonCoefficient (n := n) (fun k => ε k - μ) β 0 g i j τ τ' := by
  unfold twoPointDysonCoefficient
  rw [sourceVertexDysonCoefficient_eq_shiftedDispersion,
    externalFieldFamilyChemicalPotentialFactor_twoPoint]

/-- The connected two-point coefficient, including the physical external-field factor. -/
noncomputable def connectedTwoPointDysonCoefficient (ε : Mode → ℝ) (β μ : ℝ)
    (g : QuarticVertexLabel Mode → ℂ) (i j : Mode) (τ τ' : ℝ) (n : ℕ) : ℂ :=
  twoPointChemicalPotentialFactor μ τ τ' *
    connectedSourceDysonCoefficient (K := 1) (fun k => ε k - μ) β g
      (twoPointExternalLabels i j) (twoPointExternalTimes τ τ') n

/-- The physical unnormalized two-point series. -/
noncomputable def twoPointDysonSeries (ε : Mode → ℝ) (β μ : ℝ)
    (g : QuarticVertexLabel Mode → ℂ) (i j : Mode) (τ τ' : ℝ) : PowerSeries ℂ :=
  sourceVertexDysonSeries (E := 1) ε β μ g
    (twoPointExternalLabels i j) (twoPointExternalTimes τ τ')

/-- The connected two-point series obtained from the general connected diagram sum. -/
noncomputable def connectedTwoPointDysonSeries (ε : Mode → ℝ) (β μ : ℝ)
    (g : QuarticVertexLabel Mode → ℂ) (i j : Mode) (τ τ' : ℝ) : PowerSeries ℂ :=
  PowerSeries.C (twoPointChemicalPotentialFactor μ τ τ') *
    connectedSourceDysonSeries (K := 1) (fun k => ε k - μ) β g
      (twoPointExternalLabels i j) (twoPointExternalTimes τ τ')

/-- The physical two-point series divided by the free-state-normalized vacuum series. -/
noncomputable def partitionFunctionNormalizedTwoPointDysonSeries (ε : Mode → ℝ) (β μ : ℝ)
    (g : QuarticVertexLabel Mode → ℂ) (i j : Mode) (τ τ' : ℝ) : PowerSeries ℂ :=
  twoPointDysonSeries ε β μ g i j τ τ' *
    (PowerSeries.normalizeByConstantCoeff
      (Common.dysonTraceSeries (fermionEnergy (fun k => ε k - μ)) β (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g)))⁻¹

/-- The full physical two-point series factors into the connected and vacuum series. -/
theorem twoPointDysonSeries_eq_connectedTwoPointDysonSeries_mul_normalizedDysonPartitionSeries
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ) (i j : Mode) (τ τ' : ℝ) :
    twoPointDysonSeries ε β μ g i j τ τ' =
      connectedTwoPointDysonSeries ε β μ g i j τ τ' *
        PowerSeries.normalizeByConstantCoeff
          (Common.dysonTraceSeries (fermionEnergy (fun k => ε k - μ)) β (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g)) := by
  unfold twoPointDysonSeries connectedTwoPointDysonSeries
  rw [sourceVertexDysonSeries_eq_shiftedVacuumFree_mul_normalizedDysonPartitionSeries
      ε β μ hβ, externalFieldFamilyChemicalPotentialFactor_twoPoint,
    vacuumFreeSourceDysonSeries_eq_connected_two]

/-- Coefficientwise two-point linked-cluster identity. -/
theorem twoPointDysonCoefficient_eq_sum_connectedTwoPointDysonCoefficient_mul_normalizedDysonPartitionCoeff
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ) (i j : Mode) (τ τ' : ℝ) (n : ℕ) :
    twoPointDysonCoefficient (n := n) ε β μ g i j τ τ' =
      ∑ m ∈ Finset.range (n + 1),
        connectedTwoPointDysonCoefficient ε β μ g i j τ τ' m *
          PowerSeries.coeff (n - m)
            (PowerSeries.normalizeByConstantCoeff
              (Common.dysonTraceSeries (fermionEnergy (fun k => ε k - μ))
                β (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g))) := by
  have h := congrArg (PowerSeries.coeff n)
    (twoPointDysonSeries_eq_connectedTwoPointDysonSeries_mul_normalizedDysonPartitionSeries
      ε β μ hβ g i j τ τ')
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa only [twoPointDysonSeries, connectedTwoPointDysonSeries,
    sourceVertexDysonSeries, connectedSourceDysonSeries,
    twoPointDysonCoefficient, connectedTwoPointDysonCoefficient,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mk] using h

/-- The finite-mode two-point linked-cluster theorem. -/
theorem partitionFunctionNormalizedTwoPointDysonSeries_eq_connectedTwoPointDysonSeries
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ) (i j : Mode) (τ τ' : ℝ) :
    partitionFunctionNormalizedTwoPointDysonSeries ε β μ g i j τ τ' =
      connectedTwoPointDysonSeries ε β μ g i j τ τ' := by
  rw [partitionFunctionNormalizedTwoPointDysonSeries,
    Common.mul_inv_normalizedDysonTraceSeries_eq_iff]
  exact twoPointDysonSeries_eq_connectedTwoPointDysonSeries_mul_normalizedDysonPartitionSeries
    ε β μ hβ g i j τ τ'

/-- The two-point connected series equals the full two-external source cumulant, for any β. -/
theorem connectedTwoPointDysonSeries_eq_grandCanonicalSourceCumulant
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (i j : Mode) (τ τ' : ℝ) :
    connectedTwoPointDysonSeries ε β μ g i j τ τ' =
      externalSubsetSourceCumulantSeries (E := 1)
        (grandCanonicalExternalSubsetMomentSeries (E := 1) ε β μ g
          (twoPointExternalLabels i j) (twoPointExternalTimes τ τ')) Finset.univ := by
  rw [grandCanonicalExternalSubsetSourceCumulantSeries_eq_connectedDiagramSeries
      (E := 1) ε β μ g _ _ Finset.univ (by simp),
    connectedTwoPointDysonSeries,
    grandCanonicalExternalSubsetConnectedDiagramSeries_univ (by decide : 0 < 1),
    externalFieldFamilyChemicalPotentialFactor_twoPoint]

/-- Two-point Dyson series restricted to one-particle irreducible diagrams.
The Wick amplitudes retain both external propagators: this is not the self-energy. -/
noncomputable def unamputatedOneParticleIrreducibleTwoPointDysonSeries
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (i j : Mode) (τ τ' : ℝ) : PowerSeries ℂ := by
  classical
  exact PowerSeries.mk fun n =>
    ∑ d : FixedQuarticWickDiagram Mode 1 n (twoPointExternalLabels i j),
      if IsOneParticleIrreducible d.1.pairing
          (FiniteIndex.singletonBlockVertex (r := 2) (E := 1) (S := (Finset.univ : Finset (Fin n)))) then
        d.1.dysonAmplitude ε β g (twoPointExternalTimes τ τ') else 0

end Fermionic
end SecondQuantization
