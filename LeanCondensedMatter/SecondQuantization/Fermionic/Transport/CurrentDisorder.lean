import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.CurrentInsertions
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ExternalSubsetMoment
import LeanCondensedMatter.Transport.Disorder.Finite
import LeanCondensedMatter.Analysis.Algebra.FiniteAverage

set_option linter.style.header false

/-!
# Finite quenched current Dyson expansion

The normalized connected composite-current series is formed separately for
each configuration before taking the finite disorder average. Coefficient
extraction commutes with this linear average. The configuration-dependent
fermionic dispersion, interaction and current kernels are supplied data;
their identification with the ensemble's bounded Hamiltonians is a separate
model/response boundary. No Gaussian disorder or analytic convergence is
assumed.
-/

namespace SecondQuantization.Fermionic.Transport

open QuantumTheory.Transport
open scoped BigOperators

variable {H Ω Mode : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype Ω] [LinearOrder Mode] [Fintype Mode]

open Classical in
/-- At every perturbative order the quenched connected-current coefficient
is the finite ensemble average of the signed external-component sum with
the separated current partition removed. Both partition-function
normalization and the disconnected-current subtraction occur within each
configuration. The current kernels may themselves depend on the configuration. -/
theorem coeff_averagedConnectedBilinearCurrentDysonSeries_eq_partitionSum
    (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))
    (ε : Ω → Mode → ℝ) (β μ τ τ' : ℝ) (hβ : 0 ≤ β)
    (g : Ω → QuarticVertexLabel Mode → ℂ)
    (jx jy : Ω → Mode → Mode → ℂ) (n : ℕ) :
    PowerSeries.coeff n (ensemble.average (fun ω =>
      connectedBilinearCurrentDysonSeries (ε ω) β μ τ τ' (g ω) (jx ω) (jy ω))) =
      ensemble.average (fun ω =>
        ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
          (jx ω i j * jy ω k l) *
            (∑ π ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 4)))).erase
              currentPairPartition,
              externalPartitionSourceSign (E := 2) π *
                PowerSeries.coeff n (Finpartition.partitionProduct
                  (externalSubsetConnectedDiagramSeries (E := 2) (fun m => ε ω m - μ) β (g ω)
                    (pairedCurrentExternalLabels i j k l) (Common.pairedExternalTimes τ τ')) π))) := by
  calc
    _ = ensemble.average (fun ω => PowerSeries.coeff n
        (connectedBilinearCurrentDysonSeries (ε ω) β μ τ τ' (g ω) (jx ω) (jy ω))) :=
      LinearMap.map_finiteWeightedSum (fun ω => (ensemble.probability ω : ℂ))
        (PowerSeries.coeff n) _
    _ = _ := by
      apply congrArg (ensemble.average (E := ℂ))
      funext ω
      rw [connectedBilinearCurrentDysonSeries_eq_partitionSum (ε ω) β μ τ τ' hβ]
      simp only [map_sum, PowerSeries.coeff_C_mul]

end SecondQuantization.Fermionic.Transport
