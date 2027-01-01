import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Transport.Streda.OperatorKernel
import LeanCondensedMatter.Transport.Streda.InterbandPole
import Mathlib.Topology.Algebra.GroupWithZero
import LeanCondensedMatter.Transport.Streda.TraceKernel
import LeanCondensedMatter.Math.OperatorTheory.Spectral.Resolvent
import LeanCondensedMatter.Math.RingTheory.Idempotents.WeightedSum
import LeanCondensedMatter.QuantumTheory.GreenFunction.Spectral

set_option linter.style.header false

/-!
# Finite-projector expansion of the Bastin trace

The expansion of a finite-broadening Bastin trace into ordered source/target
projector blocks depends only on an orthogonal family of idempotents and
ordinary finite-dimensional trace cyclicity. No Hamiltonian, eigenvector
gauge, band geometry, occupation, conductivity normalization, or limiting
procedure enters this algebraic theorem.

Concrete models supply their spectral projectors and scalar resolvent
coefficients. The identity holds for any finite index type, not just two
bands.
-/

namespace QuantumTheory.Transport

noncomputable section

open ContinuousLinearMap

variable {H ι : Type*}
variable [NormedAddCommGroup H] [Fintype ι]

section Algebraic

variable [NormedSpace ℂ H] [FiniteDimensional ℂ H]

/-- Expand a traced product containing two independently weighted finite
projector sums. Moving the terminal projector to the front uses ordinary
finite-dimensional cyclicity, not any assumption on the projectors. -/
private theorem finiteProjectorTraceDoubleSum
    (P : ι → H →L[ℂ] H) (c d : ι → ℂ)
    (J K : H →L[ℂ] H) :
    finiteDimensionalOperatorTrace (H := H)
        (J * (∑ s, c s • P s) * K * (∑ t, d t • P t)) =
      ∑ s, ∑ t, c s * d t *
        Algebra.projectorBlockTrace (finiteDimensionalOperatorTrace (H := H)) (P t) J (P s) K := by
  rw [finiteDimensionalOperatorTrace_mul_comm]
  simp only [Algebra.projectorBlockTrace, Finset.mul_sum, Finset.sum_mul, map_sum,
    mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc]

/-- The finite-broadening projector Bastin trace is an exact sum of ordered
source/target band blocks. Neither completeness nor band energies are needed;
orthogonal idempotence is sufficient to square the spectral sums. -/
theorem finiteProjectorBastinTrace_eq_band_sum
    (P : ι → H →L[ℂ] H) (hP : OrthogonalIdempotents P)
    (r a : ι → ℂ) (J K : H →L[ℂ] H) :
    finiteDimensionalOperatorTrace (H := H)
      ((J * (∑ s, r s • P s) ^ 2 * K -
          K * (∑ s, a s • P s) ^ 2 * J) *
        ((∑ t, r t • P t) - (∑ t, a t • P t))) =
      ∑ s, ∑ t,
        (r s ^ 2 * (r t - a t) *
            Algebra.projectorBlockTrace (finiteDimensionalOperatorTrace (H := H)) (P t) J (P s) K -
          a s ^ 2 * (r t - a t) *
            Algebra.projectorBlockTrace (finiteDimensionalOperatorTrace (H := H)) (P t) K (P s) J) := by
  have hdiff :
      (∑ t, r t • P t) - (∑ t, a t • P t) =
        ∑ t, (r t - a t) • P t := by
    rw [← Finset.sum_sub_distrib]
    simp only [sub_smul]
  rw [Algebra.sum_smul_sq_of_orthogonalIdempotents P hP r,
    Algebra.sum_smul_sq_of_orthogonalIdempotents P hP a, hdiff]
  rw [sub_mul, map_sub]
  rw [finiteProjectorTraceDoubleSum P (fun s => r s ^ 2) (fun t => r t - a t) J K,
    finiteProjectorTraceDoubleSum P (fun s => a s ^ 2) (fun t => r t - a t) K J]
  simp only [← Finset.sum_sub_distrib]

end Algebraic

/-- A finite real-energy spectral resolution replaces the canonical retarded
and advanced resolvents throughout the traced Bastin kernel. This is
representation-independent: model consumers need only the completeness and
diagonal Hamiltonian action of their projector family. At exactly zero broadening,
both kernels vanish because retarded and advanced arguments coincide. This is not
a statement about a one-sided limit or either individual resolvent at a pole. -/
theorem regularizedBastinTraceIntegrand_eq_projectorSum
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]
    (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (P : ι → H →L[ℂ] H) (eigenvalue : ι → ℝ)
    (hcomplete : ∑ i, P i = 1)
    (haction : ∀ i, hamiltonian * P i = (eigenvalue i : ℂ) • P i)
    (J K : H →L[ℂ] H)
    (probeEnergy broadening : ℝ) :
    regularizedBastinTraceIntegrand hamiltonian J K probeEnergy broadening =
      let r := spectralProjectorResolvent
        (spectralParameter .retarded probeEnergy broadening) P eigenvalue
      let a := spectralProjectorResolvent
        (spectralParameter .advanced probeEnergy broadening) P eigenvalue
      finiteDimensionalOperatorTrace (bastinOperatorKernelFromPropagators J K r a) := by
  by_cases hbroadening : broadening = 0
  · subst broadening
    simp only [regularizedBastinTraceIntegrand, regularizedBastinOperatorIntegrand,
      bastinOperatorKernelFromPropagators, retardedResolvent, advancedResolvent, spectralResolvent,
      spectralParameter_retarded_ofRegulator, spectralParameter_advanced_ofRegulator,
      neg_zero, sub_self, mul_zero, map_zero]
  have hside (side : SpectralSide) :
      spectralResolvent side hamiltonian probeEnergy broadening =
        spectralProjectorResolvent (spectralParameter side probeEnergy broadening) P eigenvalue := by
    simpa only [spectralResolvent, spectralParameter] using
      (resolvent_spectralParameterOfRegulator_eq_sum
        hamiltonian hself P eigenvalue hcomplete haction
        probeEnergy (side.regulator broadening) (side.regulator_ne_zero hbroadening))
  unfold regularizedBastinTraceIntegrand regularizedBastinOperatorIntegrand
    retardedResolvent advancedResolvent
  rw [hside .retarded, hside .advanced]

/-- Ordered band-block expansion of the ordinary trace for a finite spectral resolution.
The retarded square multiplies the forward block, the advanced square the reversed block,
as in [Bonbien–Manchon, Eq. (5)](https://arxiv.org/pdf/2005.04678#page=2). At literal
zero width their common difference vanishes; no energy-integral limit is taken. -/
theorem regularizedBastinTraceIntegrand_eq_bandBlockSum
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]
    (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (P : ι → H →L[ℂ] H) (eigenvalue : ι → ℝ) (hP : CompleteOrthogonalIdempotents P)
    (haction : ∀ i, hamiltonian * P i = (eigenvalue i : ℂ) • P i)
    (J K : H →L[ℂ] H) (energy width : ℝ) :
    regularizedBastinTraceIntegrand hamiltonian J K energy width =
      ∑ s, ∑ t, scalarBastinBandPairContribution (eigenvalue s) (eigenvalue t) energy width
        (Algebra.projectorBlockTrace (finiteDimensionalOperatorTrace (H := H)) (P t) J (P s) K)
        (Algebra.projectorBlockTrace (finiteDimensionalOperatorTrace (H := H)) (P t) K (P s) J) := by
  rw [regularizedBastinTraceIntegrand_eq_projectorSum hamiltonian hself P eigenvalue hP.complete
    haction J K energy width]
  exact finiteProjectorBastinTrace_eq_band_sum P hP.toOrthogonalIdempotents _ _ J K

open Filter

/-- For any finite spectral resolution, the trace vanishes pointwise as the width
tends to zero away from every pole. This gives no interchange with energy integration. -/
theorem tendsto_regularizedBastinTraceIntegrand_zero
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]
    (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (P : ι → H →L[ℂ] H) (eigenvalue : ι → ℝ) (hP : CompleteOrthogonalIdempotents P)
    (haction : ∀ i, hamiltonian * P i = (eigenvalue i : ℂ) • P i)
    (J K : H →L[ℂ] H) (energy : ℝ) (havoid : ∀ i, energy ≠ eigenvalue i) :
    Tendsto (fun width => regularizedBastinTraceIntegrand hamiltonian J K energy width)
      (nhds 0) (nhds 0) := by
  simp_rw [regularizedBastinTraceIntegrand_eq_bandBlockSum hamiltonian hself P eigenvalue
    hP haction J K energy _]
  let F i j A B := Algebra.projectorBlockTrace (finiteDimensionalOperatorTrace (H := H)) (P i) A (P j) B
  simpa only [Finset.sum_const_zero, F] using
    (tendsto_finsetSum Finset.univ fun (s : ι) _ =>
      tendsto_finsetSum Finset.univ fun (t : ι) _ =>
        tendsto_scalarBastinBandPairContribution_zero (eigenvalue s) (eigenvalue t) energy
          (F t s J K) (F t s K J) (havoid s) (havoid t))

end

end QuantumTheory.Transport
