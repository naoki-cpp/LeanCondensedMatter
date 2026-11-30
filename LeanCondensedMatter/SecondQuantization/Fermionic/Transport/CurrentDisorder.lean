import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.CurrentInsertions
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ExternalSubsetMoment
import LeanCondensedMatter.Transport.Disorder.Finite
import LeanCondensedMatter.Analysis.Algebra.FiniteAverage
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationFieldEquivalence
import Mathlib.Analysis.InnerProductSpace.Spectrum

set_option linter.style.header false

/-!
# Finite quenched current Dyson expansion

The normalized connected composite-current series is formed separately for
each configuration before taking the finite disorder average. Coefficient
extraction commutes with this linear average. The configuration-dependent
fermionic parameters may be supplied directly. For finite-dimensional
one-particle systems, the configuration energy eigenbasis identifies the
actual second-quantized Hamiltonian and current insertion in occupation
coordinates. A separate quartic interaction may be supplied; static one-body
disorder is not a quartic vertex. No Gaussian disorder or analytic convergence
is assumed.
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


/-- Diagonalize the actual configuration Hamiltonian before lifting it to
fermionic Fock space. Static one-body disorder is included in the mode
energies, not in the quartic interaction. -/
omit [LinearOrder Mode] [Fintype Mode] in
theorem configurationHamiltonian_occupationConjugate_dGamma
    [FiniteDimensional ℂ H]
    (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω)) (ω : Ω) :
    let h := ensemble.configurationHamiltonian ω
    let b := h.2.isSymmetric.eigenvectorBasis rfl
    let ε := h.2.isSymmetric.eigenvalues rfl
    AlgebraicFock.occupationConjugate b.toBasis
      (AlgebraicFock.dGamma H h.1.toLinearMap) = freeHamiltonian ε := by
  dsimp only
  apply AlgebraicFock.occupationConjugate_dGamma_eq_freeHamiltonian
  intro i
  exact (ensemble.configurationHamiltonian ω).2.isSymmetric.apply_eigenvectorBasis rfl i

/-- The actual one-body observable, lifted in the configuration energy
basis and evolved by the free occupation energy, is the existing bilinear
current insertion with the observable's matrix elements in that basis. -/
omit [LinearOrder Mode] [Fintype Mode] in
theorem configurationImaginaryTimeCurrent_eq_bilinearCurrentInsertion
    [FiniteDimensional ℂ H]
    (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω)) (ω : Ω)
    (A : H →L[ℂ] H) (τ : ℝ) :
    let h := ensemble.configurationHamiltonian ω
    let b := h.2.isSymmetric.eigenvectorBasis rfl
    let ε := h.2.isSymmetric.eigenvalues rfl
    imaginaryTimeEvolve ε τ (AlgebraicFock.occupationConjugate b.toBasis
      (AlgebraicFock.dGamma H A.toLinearMap)) =
      bilinearCurrentInsertion ε τ (fun i j => inner ℂ (b i) (A (b j))) := by
  dsimp only
  let h := ensemble.configurationHamiltonian ω
  let b : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H :=
    h.2.isSymmetric.eigenvectorBasis rfl
  let ε : Fin (Module.finrank ℂ H) → ℝ := h.2.isSymmetric.eigenvalues rfl
  change imaginaryTimeEvolve ε τ (AlgebraicFock.occupationConjugate b.toBasis
    (AlgebraicFock.dGamma H A.toLinearMap)) =
      bilinearCurrentInsertion ε τ (fun i j => inner ℂ (b i) (A (b j)))
  rw [AlgebraicFock.occupationConjugate_dGamma_eq_sum]
  simp only [imaginaryTimeEvolve, bilinearCurrentInsertion, externalFieldOperator_creation,
    externalFieldOperator_annihilation, ← Module.End.mul_eq_comp, map_sum, map_smul, map_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  change b.toBasis.repr (A (b j)) i = inner ℂ (b i) (A (b j))
  rw [b.coe_toBasis_repr_apply, b.repr_apply_apply]

end SecondQuantization.Fermionic.Transport
