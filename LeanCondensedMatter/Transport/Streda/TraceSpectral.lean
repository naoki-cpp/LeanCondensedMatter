import LeanCondensedMatter.Transport.Streda.TraceRepresentation
import LeanCondensedMatter.Transport.Streda.FiniteProjectorBastin
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option linter.style.header false

/-!
# Eigenbasis spectral expansion of the canonical Středa trace

The ordinary trace runs over an orthonormal eigenbasis, counting degeneracies.
It is not a normalized expectation. Occupation weights only the energy integral;
see García, Covaci and Rappoport, arXiv:1410.8140v2, Eq. (1) and the spectral
resolution (8). We use the exact finite sum, not their Chebyshev approximation.
Positive width gives the physical retarded/advanced convention; changing its sign
exchanges the two sides. At literal zero the difference vanishes, not its one-sided limit. This is the rank-one specialization of the finite-projector
Bastin trace, with vertex order from Bonbien–Manchon, Eq. (5).

No contact cancellation, physical normalization or zero-broadening limit is assumed.
-/

namespace QuantumTheory
namespace Transport

open scoped BigOperators
open ContinuousLinearMap

noncomputable section

variable {H ι : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [Fintype ι]

variable (basis : OrthonormalBasis ι ℂ H) (eigenvalue : ι → ℝ)
  (current₁ current₂ : H →L[ℂ] H)

/-- Finite eigenbasis sum for the canonical static Bastin trace integrand. -/
noncomputable def regularizedBastinSpectralTraceSum
    (energy broadening : ℝ) : ℂ :=
  let c (side : SpectralSide) (i : ι) :=
    scalarResolventCoefficient (spectralParameter side energy broadening) (eigenvalue i)
  let F (i j : ι) := inner ℂ (basis i) (current₁ (basis j)) * inner ℂ (basis j) (current₂ (basis i))
  ∑ p : ι × ι, let d := c .retarded p.1 - c .advanced p.1
    c .retarded p.2 ^ 2 * d * F p.1 p.2 - c .advanced p.2 ^ 2 * d * F p.2 p.1

/-- Occupation-weighted finite eigenbasis spectral energy integral associated with the canonical
ordinary-trace Bastin kernel. -/
noncomputable def regularizedBastinSpectralEnergyIntegral
    (broadening lowerEnergy upperEnergy : ℝ)
    (occupation : ℝ → ℂ) : ℂ :=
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
  have hP : OrthogonalIdempotents P := by
    refine OrthogonalIdempotents.iff_mul_eq.mpr fun i j => ?_
    simp only [P, ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne,
      basis.inner_eq_ite, ite_smul, one_smul, zero_smul]
    by_cases h : i = j <;> simp [h]
  have haction (i : ι) : hamiltonian * P i = (eigenvalue i : ℂ) • P i := by
    apply ContinuousLinearMap.ext
    intro x
    change hamiltonian (inner ℂ (basis i) x • basis i) =
      (eigenvalue i : ℂ) • (inner ℂ (basis i) x • basis i)
    rw [map_smul, hdiag]
    simp only [smul_smul, mul_comm (inner ℂ (basis i) x)]
  rw [regularizedBastinTraceIntegrand_eq_projectorSum hamiltonian hself P eigenvalue
    basis.sum_rankOne_eq_id haction current₁ current₂ energy broadening]
  unfold spectralProjectorResolvent bastinOperatorKernelFromPropagators
  let r i := scalarResolventCoefficient (spectralParameter .retarded energy broadening) (eigenvalue i)
  let a i := scalarResolventCoefficient (spectralParameter .advanced energy broadening) (eigenvalue i)
  refine (finiteProjectorBastinTrace_eq_band_sum P hP r a current₁ current₂).trans ?_
  rw [regularizedBastinSpectralTraceSum, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [P, r, a, projectorBlockTrace_rankOne_self]
  congr 1
  ext i
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The finite-window occupation-weighted integral obeys the same exact spectral identity
for every fixed real width, independently of any limiting procedure. -/
theorem regularizedTracedBastinEnergyIntegral_eq_spectral
    (broadening lowerEnergy upperEnergy : ℝ)
    (occupation : ℝ → ℂ) :
    regularizedTracedBastinEnergyIntegral
        hamiltonian current₁ current₂ broadening
          lowerEnergy upperEnergy occupation =
      regularizedBastinSpectralEnergyIntegral
        basis eigenvalue current₁ current₂ broadening
          lowerEnergy upperEnergy occupation := by
  unfold regularizedTracedBastinEnergyIntegral
    regularizedBastinSpectralEnergyIntegral
  simp_rw [regularizedBastinTraceIntegrand_eq_spectral_sum
    basis eigenvalue current₁ current₂ hself hdiag _ broadening]

end
end Transport
end QuantumTheory
