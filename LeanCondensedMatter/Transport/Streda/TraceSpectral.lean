import LeanCondensedMatter.Transport.Streda.TraceRepresentation
import LeanCondensedMatter.Transport.Resolvent.Spectral
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option linter.style.header false

/-!
# Eigenbasis spectral expansion of the canonical Středa trace

The ordinary trace runs over an orthonormal eigenbasis, counting degeneracies.
It is not a normalized expectation. Occupation weights only the energy integral;
see García, Covaci and Rappoport, arXiv:1410.8140v2, Eq. (1) and the spectral
resolution (8). We use the exact finite sum at positive broadening, not their
Chebyshev approximation. Vertex order follows Bonbien–Manchon, Eq. (5).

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

/-- Matrix elements of a product with two diagonal factors in any finite orthonormal basis. -/
private theorem inner_mul_diagonal_mul_mul_diagonal
    (b : OrthonormalBasis ι ℂ H)
    (left middle right terminal : H →L[ℂ] H)
    (middleFactor terminalFactor : ι → ℂ)
    (hmiddle : ∀ n, middle (b n) = middleFactor n • b n)
    (hterminal : ∀ n, terminal (b n) = terminalFactor n • b n)
    (m k : ι) :
    inner ℂ (b m) ((left * middle * right * terminal) (b k)) =
      terminalFactor k * ∑ n : ι,
        middleFactor n * inner ℂ (b m) (left (b n)) * inner ℂ (b n) (right (b k)) := by
  change inner ℂ (b m) (left (middle (right (terminal (b k))))) = _
  rw [hterminal]
  simp only [map_smul, inner_smul_right]
  congr 1
  have hrepr := b.sum_repr' (right (b k))
  conv_lhs => rw [← hrepr]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right]
  apply Finset.sum_congr rfl
  intro n _
  rw [hmiddle n, map_smul, inner_smul_right]
  ring_nf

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
  unfold regularizedBastinTraceIntegrand
  rw [finiteDimensionalOperatorTrace_apply,
    LinearMap.trace_eq_sum_inner _ basis]
  simp only [ContinuousLinearMap.coe_coe]
  unfold regularizedBastinSpectralTraceSum
  apply Finset.sum_congr rfl
  intro m _
  rw [regularizedBastinOperatorIntegrand, bastinOperatorKernelFromPropagators,
    ← retardedAdvancedResolventDifference, sub_mul, sub_apply, inner_sub_right]
  have hside (side : SpectralSide) (n : ι) :
      spectralResolvent side hamiltonian energy broadening (basis n) =
        scalarResolventCoefficient (spectralParameter side energy broadening) (eigenvalue n) • basis n := by
    exact resolvent_spectralParameterOfRegulator_apply_eigenvector
      hamiltonian hself (hdiag n) energy (side.regulator broadening)
      (side.regulator_ne_zero hbroadening.ne')
  have hmiddle (side : SpectralSide) (n : ι) :
      ((spectralResolvent side hamiltonian energy broadening) ^ 2) (basis n) =
        (scalarResolventCoefficient (spectralParameter side energy broadening) (eigenvalue n)) ^ 2 • basis n := by
    rw [pow_two]
    change spectralResolvent side hamiltonian energy broadening
      (spectralResolvent side hamiltonian energy broadening (basis n)) = _
    rw [hside side n, map_smul, hside side n, smul_smul, pow_two]
  have hterminal : ∀ n : ι,
      retardedAdvancedResolventDifference hamiltonian energy broadening
          (basis n) =
        (scalarResolventCoefficient (spectralParameter .retarded energy broadening) (eigenvalue n) -
          scalarResolventCoefficient (spectralParameter .advanced energy broadening) (eigenvalue n)) • basis n := by
    intro n
    unfold retardedAdvancedResolventDifference
    rw [sub_apply]
    change spectralResolvent .retarded hamiltonian energy broadening (basis n) -
      spectralResolvent .advanced hamiltonian energy broadening (basis n) = _
    rw [hside .retarded n, hside .advanced n, sub_smul]
  rw [inner_mul_diagonal_mul_mul_diagonal basis current₁
        ((retardedResolvent hamiltonian energy broadening) ^ 2) current₂ _ _ _
        (hmiddle .retarded) hterminal m m,
      inner_mul_diagonal_mul_mul_diagonal basis current₂
        ((advancedResolvent hamiltonian energy broadening) ^ 2) current₁ _ _ _
        (hmiddle .advanced) hterminal m m]
  ring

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
