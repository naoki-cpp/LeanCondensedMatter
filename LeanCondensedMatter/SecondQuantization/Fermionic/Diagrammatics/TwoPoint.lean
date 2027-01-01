import LeanCondensedMatter.Math.Combinatorics.SetPartition.GraphComponents
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.LadderProduct
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Amplitude
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Series
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.PartitionFactorization
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.MixedTimeOrdering

set_option linter.style.header false

/-!
# Unamputated fermionic one-particle irreducible diagrams

The two external propagators remain in the amplitudes. At first interaction order
the restricted sum agrees with the general connected source coefficient.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics

open Common
open scoped BigOperators

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode] {r : ℕ}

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
      connectedSourceDysonCoefficient (K := 1) ε β g
        (twoPointExternalLabels i j) (twoPointExternalTimes τ τ') 1 := by
  classical
  let D := FixedWickDiagram Mode r 1 1 (twoPointExternalLabels i j)
  let V (d : D) := Function.Surjective (d.1.vertexGraph.connectedComponentMk ∘ Sum.inl)
  let C (d : D) := (Set.range (d.1.vertexGraph.connectedComponentMk ∘ Sum.inl)).Subsingleton
  let w (d : D) := d.1.dysonAmplitude ε β g (twoPointExternalTimes τ τ')
  haveI : Nonempty ↥(Finset.univ : Finset (Fin 1)) := ⟨⟨0, Finset.mem_univ _⟩⟩
  simp only [unamputatedOneParticleIrreducibleTwoPointDysonSeries, PowerSeries.coeff_mk,
    connectedSourceDysonCoefficient]
  calc
    _ = ∑ d : D, if V d then (if C d then w d else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      have hpre : d.1.vertexGraph.Preconnected ↔ V d ∧ C d :=
        d.1.vertexGraph.preconnected_iff_surjective_and_subsingleton_range Sum.inl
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
