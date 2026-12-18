import LeanCondensedMatter.Transport.Streda.TraceRepresentation
import LeanCondensedMatter.Transport.Streda.FiniteProjectorBastin
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option linter.style.header false

/-!
# Eigenbasis spectral expansion of the canonical Středa trace

The ordinary trace runs over an orthonormal eigenbasis, counting degeneracies.
It is not a normalized expectation. Occupation weights only the energy integral;
see García, Covaci and Rappoport, arXiv:1410.8140v2, Eq. (1) and the spectral
resolution (8). We use the exact finite sum at positive broadening, not their
Chebyshev approximation. This is the rank-one specialization of the finite-projector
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
  ∑ m : ι,
    (scalarResolventCoefficient (spectralParameter .retarded energy broadening) (eigenvalue m) -
      scalarResolventCoefficient (spectralParameter .advanced energy broadening) (eigenvalue m)) *
      ((∑ n : ι,
          (scalarResolventCoefficient (spectralParameter .retarded energy broadening) (eigenvalue n)) ^ 2 *
            inner ℂ (basis m) (current₁ (basis n)) *
            inner ℂ (basis n) (current₂ (basis m))) -
        ∑ n : ι,
          (scalarResolventCoefficient (spectralParameter .advanced energy broadening) (eigenvalue n)) ^ 2 *
            inner ℂ (basis m) (current₂ (basis n)) *
            inner ℂ (basis n) (current₁ (basis m)))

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
    (energy broadening : ℝ) (hbroadening : 0 < broadening) :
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
    change hamiltonian (P i x) = (eigenvalue i : ℂ) • P i x
    simp [P, hdiag, smul_smul, mul_comm]
  have hside (side : SpectralSide) : spectralResolvent side hamiltonian energy broadening =
      spectralProjectorResolvent (spectralParameter side energy broadening) P eigenvalue :=
    resolvent_spectralParameterOfRegulator_eq_sum hamiltonian hself P eigenvalue
      basis.sum_rankOne_eq_id haction energy (side.regulator broadening)
      (side.regulator_ne_zero hbroadening.ne')
  unfold regularizedBastinTraceIntegrand regularizedBastinOperatorIntegrand
    retardedResolvent advancedResolvent
  rw [hside .retarded, hside .advanced]
  unfold spectralProjectorResolvent bastinOperatorKernelFromPropagators
  rw [finiteProjectorBastinTrace_eq_band_sum P hP, Finset.sum_comm]
  simp only [regularizedBastinSpectralTraceSum, P, projectorBlockTrace_rankOne_self]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> ring

/-- At positive broadening, the canonical traced Bastin energy integral is exactly its finite
eigenbasis spectral energy integral. -/
theorem regularizedTracedBastinEnergyIntegral_eq_spectral
    (broadening lowerEnergy upperEnergy : ℝ)
    (occupation : ℝ → ℂ) (hbroadening : 0 < broadening) :
    regularizedTracedBastinEnergyIntegral
        hamiltonian current₁ current₂ broadening
          lowerEnergy upperEnergy occupation =
      regularizedBastinSpectralEnergyIntegral
        basis eigenvalue current₁ current₂ broadening
          lowerEnergy upperEnergy occupation := by
  unfold regularizedTracedBastinEnergyIntegral
    regularizedBastinSpectralEnergyIntegral
  simp_rw [regularizedBastinTraceIntegrand_eq_spectral_sum
    basis eigenvalue current₁ current₂ hself hdiag _ broadening hbroadening]

end
end Transport
end QuantumTheory
