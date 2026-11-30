import LeanCondensedMatter.Transport.Streda.TraceRepresentation
import LeanCondensedMatter.Transport.Spectral.Eigenbasis
import LeanCondensedMatter.Transport.Streda.TraceKernel

set_option linter.style.header false

/-!
# Eigenbasis spectral expansion of the canonical Středa trace

The canonical static Bastin integrand is an ordinary finite-dimensional trace of a product of
currents and retarded/advanced resolvents. This module expands that trace in a supplied finite
eigenbasis Hamiltonian basis.

The expansion keeps the real integration energy and positive broadening explicit. It is a property
of the canonical traced integrand and its occupation-weighted energy integral: no Peierls contact cancellation,
electric-field normalization, zero-broadening limit, or equality with the static conductivity
response is claimed here.
-/

namespace QuantumTheory
namespace Transport

open scoped BigOperators
open ContinuousLinearMap
open QuantumTheory.LinearResponse

noncomputable section

variable {H ι : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype ι] [FiniteDimensional ℂ H]

variable
  (system : BoundedFreeSystem H)
  (data : EnergyEigenbasisLehmannData system ι)

/-- Side-indexed scalar resolvent factor on the `n`th energy eigenvector. -/
noncomputable def stredaSpectralFactor
    (side : SpectralSide) (energy broadening : ℝ) (n : ι) : ℂ :=
  (spectralParameter side energy broadening - (data.energy n : ℂ))⁻¹

/-- Ordinary finite-dimensional trace written as the diagonal sum in the supplied eigenbasis
basis. -/
private theorem finiteDimensionalOperatorTrace_eq_sum_inner_energyEigenbasis
    (operator : H →L[ℂ] H) :
    finiteDimensionalOperatorTrace (H := H) operator =
      ∑ m : ι, inner ℂ (data.basis m) (operator (data.basis m)) := by
  rw [finiteDimensionalOperatorTrace_apply]
  rw [LinearMap.trace_eq_sum_inner
    (operator : H →ₗ[ℂ] H) data.basis.toOrthonormalBasis]
  apply Finset.sum_congr rfl
  intro m _
  rw [show data.basis.toOrthonormalBasis m = data.basis m by
    exact congrFun (HilbertBasis.coe_toOrthonormalBasis data.basis) m]
  rfl

omit [FiniteDimensional ℂ H] in
/-- Matrix element of `left * diagonal * right` when the middle operator is diagonal in the
supplied eigenbasis basis. -/
private theorem inner_energyEigenbasis_mul_diagonal_mul
    (left diagonal right : H →L[ℂ] H) (diagonalFactor : ι → ℂ)
    (hdiagonal : ∀ n, diagonal (data.basis n) = diagonalFactor n • data.basis n)
    (m : ι) :
    inner ℂ (data.basis m) ((left * diagonal * right) (data.basis m)) =
      ∑ n : ι,
        diagonalFactor n *
          inner ℂ (data.basis m) (left (data.basis n)) *
          inner ℂ (data.basis n) (right (data.basis m)) := by
  change inner ℂ (data.basis m)
    (left (diagonal (right (data.basis m)))) = _
  have hb : ∀ n : ι, data.basis.toOrthonormalBasis n = data.basis n :=
    fun n => congrFun (HilbertBasis.coe_toOrthonormalBasis data.basis) n
  have hrepr := data.basis.toOrthonormalBasis.sum_repr' (right (data.basis m))
  conv_lhs => rw [← hrepr]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right]
  apply Finset.sum_congr rfl
  intro n _
  rw [hb n, hdiagonal n, map_smul, inner_smul_right]
  ring_nf

omit [FiniteDimensional ℂ H] in
/-- Matrix element of `left * middle * right * terminal` when both inserted operators are diagonal
in the supplied eigenbasis basis. -/
private theorem inner_energyEigenbasis_mul_diagonal_mul_mul_diagonal
    (left middle right terminal : H →L[ℂ] H)
    (middleFactor terminalFactor : ι → ℂ)
    (hmiddle : ∀ n, middle (data.basis n) = middleFactor n • data.basis n)
    (hterminal : ∀ n, terminal (data.basis n) = terminalFactor n • data.basis n)
    (m : ι) :
    inner ℂ (data.basis m)
        ((left * middle * right * terminal) (data.basis m)) =
      terminalFactor m *
        ∑ n : ι,
          middleFactor n *
            inner ℂ (data.basis m) (left (data.basis n)) *
            inner ℂ (data.basis n) (right (data.basis m)) := by
  change inner ℂ (data.basis m)
    (left (middle (right (terminal (data.basis m))))) = _
  rw [hterminal]
  simp only [map_smul, inner_smul_right]
  change terminalFactor m *
      inner ℂ (data.basis m) ((left * middle * right) (data.basis m)) = _
  rw [inner_energyEigenbasis_mul_diagonal_mul
    system data left middle right middleFactor hmiddle m]

/-- Nested finite eigenbasis sum for the canonical static Bastin trace integrand. -/
noncomputable def regularizedBastinSpectralTraceSum
    (current₁ current₂ : H →L[ℂ] H)
    (energy broadening : ℝ) : ℂ :=
  ∑ m : ι,
    (stredaSpectralFactor system data .retarded energy broadening m -
      stredaSpectralFactor system data .advanced energy broadening m) *
      ((∑ n : ι,
          (stredaSpectralFactor system data .retarded energy broadening n) ^ 2 *
            inner ℂ (data.basis m) (current₁ (data.basis n)) *
            inner ℂ (data.basis n) (current₂ (data.basis m))) -
        ∑ n : ι,
          (stredaSpectralFactor system data .advanced energy broadening n) ^ 2 *
            inner ℂ (data.basis m) (current₂ (data.basis n)) *
            inner ℂ (data.basis n) (current₁ (data.basis m)))

omit [FiniteDimensional ℂ H] in
/-- The canonical Bastin operator integrand in a form with all noncommutative signs expanded. -/
private theorem regularizedBastinOperatorIntegrand_eq_expanded
    (current₁ current₂ : H →L[ℂ] H) (energy broadening : ℝ) :
    regularizedBastinOperatorIntegrand
        system.hamiltonian.1 current₁ current₂ energy broadening =
      current₁ * (retardedResolvent system.hamiltonian.1 energy broadening) ^ 2 * current₂ *
          retardedAdvancedResolventDifference system.hamiltonian.1 energy broadening -
        current₂ * (advancedResolvent system.hamiltonian.1 energy broadening) ^ 2 * current₁ *
          retardedAdvancedResolventDifference system.hamiltonian.1 energy broadening := by
  unfold regularizedBastinOperatorIntegrand
  noncomm_ring

/-- Finite eigenbasis spectral expansion of the canonical ordinary-trace Bastin integrand. -/
theorem regularizedBastinTraceIntegrand_eq_spectral_sum
    (current₁ current₂ : H →L[ℂ] H)
    (energy broadening : ℝ) (hbroadening : 0 < broadening) :
    regularizedBastinTraceIntegrand
        system.hamiltonian.1 current₁ current₂ energy broadening =
      regularizedBastinSpectralTraceSum
        system data current₁ current₂ energy broadening := by
  unfold regularizedBastinTraceIntegrand
  rw [finiteDimensionalOperatorTrace_eq_sum_inner_energyEigenbasis
    system data
    (regularizedBastinOperatorIntegrand
      system.hamiltonian.1 current₁ current₂ energy broadening)]
  unfold regularizedBastinSpectralTraceSum
  apply Finset.sum_congr rfl
  intro m _
  rw [regularizedBastinOperatorIntegrand_eq_expanded
    system current₁ current₂ energy broadening]
  rw [sub_apply, inner_sub_right]
  have hretardedMiddle : ∀ n : ι,
      ((retardedResolvent system.hamiltonian.1 energy broadening) ^ 2) (data.basis n) =
        (stredaSpectralFactor system data .retarded energy broadening n) ^ 2 • data.basis n := by
    intro n
    simpa only [retardedResolvent, spectralResolvent_retarded_ofRegulator,
      stredaSpectralFactor, spectralParameter_retarded_ofRegulator] using
      resolvent_spectralParameterOfRegulator_sq_apply_energyEigenbasis_at_energy
        system data energy broadening (ne_of_gt hbroadening) n
  have hadvancedMiddle : ∀ n : ι,
      ((advancedResolvent system.hamiltonian.1 energy broadening) ^ 2) (data.basis n) =
        (stredaSpectralFactor system data .advanced energy broadening n) ^ 2 • data.basis n := by
    intro n
    simpa only [advancedResolvent, spectralResolvent_advanced_ofRegulator,
      stredaSpectralFactor, spectralParameter_advanced_ofRegulator] using
      resolvent_spectralParameterOfRegulator_sq_apply_energyEigenbasis_at_energy
        system data energy (-broadening) (neg_ne_zero.mpr (ne_of_gt hbroadening)) n
  have hterminal : ∀ n : ι,
      retardedAdvancedResolventDifference system.hamiltonian.1 energy broadening
          (data.basis n) =
        (stredaSpectralFactor system data .retarded energy broadening n -
          stredaSpectralFactor system data .advanced energy broadening n) • data.basis n := by
    intro n
    unfold retardedAdvancedResolventDifference
    rw [sub_apply]
    have hretarded :
        retardedResolvent system.hamiltonian.1 energy broadening (data.basis n) =
          stredaSpectralFactor system data .retarded energy broadening n • data.basis n := by
      simpa only [retardedResolvent, spectralResolvent_retarded_ofRegulator,
        stredaSpectralFactor, spectralParameter_retarded_ofRegulator] using
        resolvent_spectralParameterOfRegulator_apply_energyEigenbasis_at_energy
          system data energy broadening (ne_of_gt hbroadening) n
    have hadvanced :
        advancedResolvent system.hamiltonian.1 energy broadening (data.basis n) =
          stredaSpectralFactor system data .advanced energy broadening n • data.basis n := by
      simpa only [advancedResolvent, spectralResolvent_advanced_ofRegulator,
        stredaSpectralFactor, spectralParameter_advanced_ofRegulator] using
        resolvent_spectralParameterOfRegulator_apply_energyEigenbasis_at_energy
          system data energy (-broadening)
          (neg_ne_zero.mpr (ne_of_gt hbroadening)) n
    rw [hretarded, hadvanced, sub_smul]
  rw [inner_energyEigenbasis_mul_diagonal_mul_mul_diagonal
    system data current₁
      ((retardedResolvent system.hamiltonian.1 energy broadening) ^ 2)
      current₂
      (retardedAdvancedResolventDifference system.hamiltonian.1 energy broadening)
      (fun n => (stredaSpectralFactor system data .retarded energy broadening n) ^ 2)
      (fun n => stredaSpectralFactor system data .retarded energy broadening n -
        stredaSpectralFactor system data .advanced energy broadening n)
      hretardedMiddle hterminal m]
  rw [inner_energyEigenbasis_mul_diagonal_mul_mul_diagonal
    system data current₂
      ((advancedResolvent system.hamiltonian.1 energy broadening) ^ 2)
      current₁
      (retardedAdvancedResolventDifference system.hamiltonian.1 energy broadening)
      (fun n => (stredaSpectralFactor system data .advanced energy broadening n) ^ 2)
      (fun n => stredaSpectralFactor system data .retarded energy broadening n -
        stredaSpectralFactor system data .advanced energy broadening n)
      hadvancedMiddle hterminal m]
  ring


end

/-! ## Occupation-weighted spectral energy integral -/

noncomputable section

variable {H ι : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype ι] [FiniteDimensional ℂ H]

/-- Occupation-weighted finite eigenbasis spectral energy integral associated with the canonical
ordinary-trace Bastin kernel. -/
noncomputable def regularizedBastinSpectralEnergyIntegral
    (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι)
    (current₁ current₂ : H →L[ℂ] H)
    (broadening lowerEnergy upperEnergy : ℝ)
    (occupation : ℝ → ℂ) : ℂ :=
  ∫ energy in lowerEnergy..upperEnergy,
    occupation energy *
      regularizedBastinSpectralTraceSum
        system data current₁ current₂ energy broadening

/-- At positive broadening, the canonical traced Bastin energy integral is exactly its finite
eigenbasis spectral energy integral. -/
theorem regularizedTracedBastinEnergyIntegral_eq_spectral
    (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι)
    (current₁ current₂ : H →L[ℂ] H)
    (broadening lowerEnergy upperEnergy : ℝ)
    (occupation : ℝ → ℂ) (hbroadening : 0 < broadening) :
    regularizedTracedBastinEnergyIntegral
        system.hamiltonian.1 current₁ current₂ broadening
          lowerEnergy upperEnergy occupation =
      regularizedBastinSpectralEnergyIntegral
        system data current₁ current₂ broadening
          lowerEnergy upperEnergy occupation := by
  unfold regularizedTracedBastinEnergyIntegral
    regularizedBastinSpectralEnergyIntegral
  simp_rw [regularizedBastinTraceIntegrand_eq_spectral_sum
    system data current₁ current₂ _ broadening hbroadening]

end
end Transport
end QuantumTheory
