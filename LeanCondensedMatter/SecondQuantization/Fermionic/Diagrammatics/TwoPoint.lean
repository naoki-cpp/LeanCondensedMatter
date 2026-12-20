import LeanCondensedMatter.Math.Combinatorics.SetPartition.GraphComponents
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

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode] {r : ℕ}

/-- The physical two-point coefficient is the two-external specialization of the vertex Dyson
coefficient at explicit chemical potential. -/
noncomputable def twoPointDysonCoefficient {n : ℕ}
    (ε : Mode → ℝ) (β μ : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (i j : Mode) (τ τ' : ℝ) : ℂ :=
  sourceVertexDysonCoefficient (E := 1) ε β μ g
    (twoPointExternalLabels i j) (twoPointExternalTimes τ τ') n

/-- The connected two-point coefficient, including the physical external-field factor. -/
noncomputable def connectedTwoPointDysonCoefficient (ε : Mode → ℝ) (β μ : ℝ)
    (g : NumberConservingVertexLabel Mode r → ℂ) (i j : Mode) (τ τ' : ℝ) (n : ℕ) : ℂ :=
  twoPointChemicalPotentialFactor μ τ τ' *
    connectedSourceDysonCoefficient (K := 1) (fun k => ε k - μ) β g
      (twoPointExternalLabels i j) (twoPointExternalTimes τ τ') n

/-- The physical unnormalized two-point series. -/
noncomputable def twoPointDysonSeries (ε : Mode → ℝ) (β μ : ℝ)
    (g : NumberConservingVertexLabel Mode r → ℂ) (i j : Mode) (τ τ' : ℝ) : PowerSeries ℂ :=
  sourceVertexDysonSeries (E := 1) ε β μ g
    (twoPointExternalLabels i j) (twoPointExternalTimes τ τ')

/-- The connected two-point series obtained from the general connected diagram sum. -/
noncomputable def connectedTwoPointDysonSeries (ε : Mode → ℝ) (β μ : ℝ)
    (g : NumberConservingVertexLabel Mode r → ℂ) (i j : Mode) (τ τ' : ℝ) : PowerSeries ℂ :=
  PowerSeries.C (twoPointChemicalPotentialFactor μ τ τ') *
    connectedSourceDysonSeries (K := 1) (fun k => ε k - μ) β g
      (twoPointExternalLabels i j) (twoPointExternalTimes τ τ')

/-- The physical two-point series divided by the free-state-normalized vacuum series. -/
noncomputable def partitionFunctionNormalizedTwoPointDysonSeries (ε : Mode → ℝ) (β μ : ℝ)
    (g : NumberConservingVertexLabel Mode r → ℂ) (i j : Mode) (τ τ' : ℝ) : PowerSeries ℂ :=
  twoPointDysonSeries ε β μ g i j τ τ' *
    (PowerSeries.normalizeByConstantCoeff
      (Common.dysonTraceSeries (fermionEnergy (fun k => ε k - μ)) β (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g)))⁻¹

/-- The full physical two-point series factors into the connected and vacuum series. -/
theorem twoPointDysonSeries_eq_connectedTwoPointDysonSeries_mul_normalizedDysonPartitionSeries
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β)
    (g : NumberConservingVertexLabel Mode r → ℂ) (i j : Mode) (τ τ' : ℝ) :
    twoPointDysonSeries ε β μ g i j τ τ' =
      connectedTwoPointDysonSeries ε β μ g i j τ τ' *
        PowerSeries.normalizeByConstantCoeff
          (Common.dysonTraceSeries (fermionEnergy (fun k => ε k - μ)) β (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g)) := by
  unfold twoPointDysonSeries connectedTwoPointDysonSeries
  rw [sourceVertexDysonSeries_eq_shiftedVacuumFree_mul_normalizedDysonPartitionSeries
      ε β μ hβ, externalFieldFamilyChemicalPotentialFactor_twoPoint,
    vacuumFreeSourceDysonSeries_eq_connected_two]

/-- Coefficientwise two-point linked-cluster identity. -/
theorem twoPointDysonCoefficient_eq_sum_connectedTwoPointDysonCoefficient_mul_normalizedDysonPartitionCoeff
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β)
    (g : NumberConservingVertexLabel Mode r → ℂ) (i j : Mode) (τ τ' : ℝ) (n : ℕ) :
    twoPointDysonCoefficient (n := n) ε β μ g i j τ τ' =
      ∑ m ∈ Finset.range (n + 1),
        connectedTwoPointDysonCoefficient ε β μ g i j τ τ' m *
          PowerSeries.coeff (n - m)
            (PowerSeries.normalizeByConstantCoeff
              (Common.dysonTraceSeries (fermionEnergy (fun k => ε k - μ))
                β (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g))) := by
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
    (g : NumberConservingVertexLabel Mode r → ℂ) (i j : Mode) (τ τ' : ℝ) :
    partitionFunctionNormalizedTwoPointDysonSeries ε β μ g i j τ τ' =
      connectedTwoPointDysonSeries ε β μ g i j τ τ' := by
  rw [partitionFunctionNormalizedTwoPointDysonSeries,
    Common.mul_inv_normalizedDysonTraceSeries_eq_iff]
  exact twoPointDysonSeries_eq_connectedTwoPointDysonSeries_mul_normalizedDysonPartitionSeries
    ε β μ hβ g i j τ τ'

/-- The two-point connected series equals the full two-external source cumulant, for any β. -/
theorem connectedTwoPointDysonSeries_eq_grandCanonicalSourceCumulant
    (ε : Mode → ℝ) (β μ : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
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

private theorem oneParticleIrreducible_selector_iff_preconnected_of_unique_internal
    {Leg External Internal : Type*} [Nonempty Internal] [Subsingleton Internal] (P : PairingOn Leg)
    (vertex : Leg → External ⊕ Internal) :
    (Nonempty Internal ∧ P.IsBridgeFreeOn vertex (fun v => ∃ i : Internal, v = Sum.inr i)) ↔
      (P.vertexGraph vertex).Preconnected := by
  refine ⟨fun h => h.2.1, fun h => ⟨inferInstance, h, ?_⟩⟩
  rintro cut ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  apply (P.preconnected_withoutPair_iff_reachable_endpoints vertex h cut).2
  rw [hi, hj, Subsingleton.elim i j]

/-- Two-point Dyson series restricted to one-particle irreducible diagrams at positive interaction
order. Only internal lines are eligible to be cut, as in Etingof, §3.13, Def. 3.19.
The Wick amplitudes retain both external propagators: this is not the amputated self-energy. -/
noncomputable def unamputatedOneParticleIrreducibleTwoPointDysonSeries
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (i j : Mode) (τ τ' : ℝ) : PowerSeries ℂ := by
  classical
  exact PowerSeries.mk fun n =>
    ∑ d : FixedWickDiagram Mode r 1 n (twoPointExternalLabels i j),
      if Nonempty ↥(Finset.univ : Finset (Fin n)) ∧ d.1.pairing.IsBridgeFreeOn
          (FiniteIndex.singletonBlockVertex (r := r) (E := 1) (S := (Finset.univ : Finset (Fin n))))
          (fun v => ∃ i, v = Sum.inr i) then
        d.1.dysonAmplitude ε β g (twoPointExternalTimes τ τ') else 0

/-- The bare propagator has no internal vertex, so it contributes no constant term to
the unamputated 1PI series. -/
@[simp] theorem coeff_zero_unamputatedOneParticleIrreducibleTwoPointDysonSeries
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (i j : Mode) (τ τ' : ℝ) :
    PowerSeries.coeff 0
      (unamputatedOneParticleIrreducibleTwoPointDysonSeries ε β g i j τ τ') = 0 := by
  classical
  have hempty : ¬ Nonempty (Fin 0) := fun ⟨v⟩ => Fin.elim0 v
  simp [unamputatedOneParticleIrreducibleTwoPointDysonSeries, hempty]

/-- At first interaction order every connected two-point diagram is 1PI:
an internal-line cut can remove only a loop. Both sides retain their external propagators.
No sign convention for an amputated self-energy is needed. -/
theorem coeff_one_unamputatedOneParticleIrreducibleTwoPointDysonSeries
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (i j : Mode) (τ τ' : ℝ) :
    PowerSeries.coeff 1
      (unamputatedOneParticleIrreducibleTwoPointDysonSeries ε β g i j τ τ') =
      connectedTwoPointDysonCoefficient ε β 0 g i j τ τ' 1 := by
  classical
  let D := FixedWickDiagram Mode r 1 1 (twoPointExternalLabels i j)
  let V (d : D) := HasNoVacuumComponent d.1.vertexGraph
  let C (d : D) := d.1.vertexGraph.PairwiseReachable Sum.inl
  let w (d : D) := d.1.dysonAmplitude ε β g (twoPointExternalTimes τ τ')
  haveI : Nonempty ↥(Finset.univ : Finset (Fin 1)) := ⟨⟨0, Finset.mem_univ _⟩⟩
  simp only [unamputatedOneParticleIrreducibleTwoPointDysonSeries, PowerSeries.coeff_mk,
    connectedTwoPointDysonCoefficient, twoPointChemicalPotentialFactor, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, one_mul, sub_zero, connectedSourceDysonCoefficient]
  calc
    _ = ∑ d : D, if V d then (if C d then w d else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      have hpre : d.1.vertexGraph.Preconnected ↔ V d ∧ C d :=
        d.1.vertexGraph.preconnected_iff_surjective_and_pairwiseReachable Sum.inl
      have hselector :=
        oneParticleIrreducible_selector_iff_preconnected_of_unique_internal d.1.pairing
          (FiniteIndex.singletonBlockVertex (r := r) (E := 1)
            (S := (Finset.univ : Finset (Fin 1))))
      rw [← VertexDiagram.EvenBlocks.vertexGraph_eq_ordered d.1] at hselector
      rw [← ite_and]
      exact ite_congr (propext (hselector.trans hpre)) (fun _ => rfl) (fun _ => rfl)
    _ = _ := by
      rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]

end Fermionic
end SecondQuantization
