import LeanCondensedMatter.Transport.Streda.TraceRepresentation
import LeanCondensedMatter.Transport.Streda.InterbandPole
import LeanCondensedMatter.Transport.Streda.FiniteProjectorBastin
import LeanCondensedMatter.Math.FunctionalAnalysis.InnerProductSpace.HilbertBasis

set_option linter.style.header false

/-!
# Eigenbasis spectral expansion of the canonical Středa trace

The ordinary trace runs over an orthonormal eigenbasis, counting degeneracies.
It is not a normalized expectation. Occupation weights only the energy integral;
see García, Covaci and Rappoport, arXiv:1410.8140v2, Eq. (1) and the spectral
resolution (8). We use the exact finite sum, not their Chebyshev approximation.
Positive width gives the physical retarded/advanced convention. Changing its sign
exchanges the two sides. The energy integral requires nonzero width.
This is the rank-one specialization of the finite-projector
Bastin trace, with vertex order from Bonbien–Manchon, Eq. (5).

No contact cancellation, physical normalization or zero-broadening limit is assumed.
-/

namespace QuantumTheory
namespace Transport

open scoped BigOperators
open ContinuousLinearMap MeasureTheory

noncomputable section

variable {H ι : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [Fintype ι]

variable (basis : OrthonormalBasis ι ℂ H) (eigenvalue : ι → ℝ)
  (current₁ current₂ : H →L[ℂ] H)

/-- Finite eigenbasis sum for the canonical static Bastin trace integrand. -/
noncomputable def regularizedBastinSpectralTraceSum
    (energy broadening : ℝ) : ℂ :=
  let F (i j : ι) := inner ℂ (basis i) (current₁ (basis j)) * inner ℂ (basis j) (current₂ (basis i))
  ∑ p : ι × ι, scalarBastinBandPairContribution (eigenvalue p.2) (eigenvalue p.1)
    energy broadening (F p.1 p.2) (F p.2 p.1)

/-- With nonzero width the spectral sum is continuous, including at repeated eigenvalues. -/
theorem continuous_regularizedBastinSpectralTraceSum (Γ : ℝ) (hΓ : Γ ≠ 0) :
    Continuous (fun E => regularizedBastinSpectralTraceSum basis eigenvalue current₁ current₂ E Γ) := by
  unfold regularizedBastinSpectralTraceSum
  exact continuous_finsetSum _ fun _ _ =>
    continuous_scalarBastinBandPairContribution_energy _ _ _ _ _ hΓ

/-- Occupation-weighted finite eigenbasis spectral energy integral associated with the canonical
ordinary-trace Bastin kernel. -/
noncomputable def regularizedBastinSpectralEnergyIntegral
    (broadening lowerEnergy upperEnergy : ℝ)
    (occupation : ℝ → ℂ) (hΓ : broadening ≠ 0)
    (hf : IntervalIntegrable occupation volume lowerEnergy upperEnergy) : ℂ :=
  have _hi := hf.mul_continuousOn
    (continuous_regularizedBastinSpectralTraceSum basis eigenvalue current₁ current₂ broadening hΓ).continuousOn
  ∫ energy in lowerEnergy..upperEnergy,
    occupation energy *
      regularizedBastinSpectralTraceSum
        basis eigenvalue current₁ current₂ energy broadening

variable [CompleteSpace H] [FiniteDimensional ℂ H] {hamiltonian : H →L[ℂ] H}
  (hself : IsSelfAdjoint hamiltonian)
  (hdiag : ∀ n, hamiltonian (basis n) = (eigenvalue n : ℂ) • basis n)

include hself hdiag

/-- Finite eigenbasis spectral expansion of the canonical ordinary-trace Bastin integrand. -/
theorem regularizedBastinTraceIntegrand_eq_spectral_sum
    (energy broadening : ℝ) :
    regularizedBastinTraceIntegrand
        hamiltonian current₁ current₂ energy broadening =
      regularizedBastinSpectralTraceSum
        basis eigenvalue current₁ current₂ energy broadening := by
  classical
  let P (i : ι) := InnerProductSpace.rankOne ℂ (basis i) (basis i)
  have haction (i : ι) : hamiltonian * P i = (eigenvalue i : ℂ) • P i := by
    simp only [P, ContinuousLinearMap.mul_def, InnerProductSpace.comp_rankOne, hdiag,
      map_smul, smul_apply]
  refine (regularizedBastinTraceIntegrand_eq_bandBlockSum hamiltonian hself P eigenvalue
    basis.completeOrthogonalIdempotents_rankOne haction current₁ current₂ energy broadening).trans ?_
  rw [regularizedBastinSpectralTraceSum, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [P, projectorBlockTrace_rankOne_self, scalarBastinBandPairContribution,
    scalarSpectralDifferenceCoefficient]
  congr 1
  ext i
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The finite-window occupation-weighted integral obeys the same exact spectral identity
at every fixed nonzero width for an interval-integrable occupation. -/
theorem regularizedTracedBastinEnergyIntegral_eq_spectral
    (broadening lowerEnergy upperEnergy : ℝ)
    (occupation : ℝ → ℂ) (hΓ : broadening ≠ 0)
    (hf : IntervalIntegrable occupation volume lowerEnergy upperEnergy) :
    regularizedTracedBastinEnergyIntegral
        hamiltonian current₁ current₂ broadening
          lowerEnergy upperEnergy occupation =
      regularizedBastinSpectralEnergyIntegral
        basis eigenvalue current₁ current₂ broadening
          lowerEnergy upperEnergy occupation hΓ hf := by
  have hi := hf.mul_continuousOn
    (continuous_regularizedBastinSpectralTraceSum basis eigenvalue current₁ current₂ broadening hΓ).continuousOn
  have _ht : IntervalIntegrable (fun E => occupation E *
      regularizedBastinTraceIntegrand hamiltonian current₁ current₂ E broadening)
      volume lowerEnergy upperEnergy := by
    simp_rw [regularizedBastinTraceIntegrand_eq_spectral_sum
      basis eigenvalue current₁ current₂ hself hdiag _ broadening]
    exact hi
  unfold regularizedTracedBastinEnergyIntegral
    regularizedBastinSpectralEnergyIntegral
  simp_rw [regularizedBastinTraceIntegrand_eq_spectral_sum
    basis eigenvalue current₁ current₂ hself hdiag _ broadening]

end
end Transport
end QuantumTheory
