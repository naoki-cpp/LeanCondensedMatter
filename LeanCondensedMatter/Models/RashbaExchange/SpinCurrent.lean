import LeanCondensedMatter.QuantumTheory.ConservationLaw
import LeanCondensedMatter.Models.RashbaExchange.Current
import LeanCondensedMatter.QuantumTheory.SpinHalf
import LeanCondensedMatter.QuantumTheory.LinearResponse.Dynamics.Free
import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.Channel
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Finite two-level Rashba spin/charge response

At a fixed momentum the clean Rashba-exchange Hamiltonian acts on a two-level spin space.
A measured conventional spin current is the anticommutator
`J_i^(S(n)) = {v_i, S(n)}/2`, and the electric source is the signed charge vertex
`q v_j`. The spin direction is an arbitrary real spin-space vector.

With the physical momentum and velocity conventions of this model, the
Rashba term in the conventional current is a scalar matrix. It vanishes
for z polarization but need not vanish for in-plane polarization. It drops
out of the retarded commutator for every polarization.
See E. I. Rashba, Phys. Rev. B 68, 241315(R) (2003), Eqs. (1), (3), (6)
(https://arxiv.org/abs/cond-mat/0311110). Here the spin includes a factor
`ℏ_spin/2`, unlike the Pauli matrices in that current tensor. The
momentum-independent exchange splitting does not modify the velocity.

This is a **single momentum-sector**, finite-dimensional response with a fixed measured
observable and no explicit source-dependent contact term. It is not a finite spinful
real-space Fock/lattice response, a proper-current/torque-dipole identification, or
a thermodynamic, zero-broadening, or finite-device spin Hall conductivity.
-/

namespace QuantumTheory.Models.RashbaExchange

open QuantumTheory.LinearResponse

noncomputable section

/-- The conventional current splits into a drift term and a central Rashba term.
The latter is proportional to the flow component of `ẑ × n`. -/
theorem conventionalSpinCurrentMatrix_eq
    (params : HamiltonianParameters) (direction : Fin 2)
    (px py spinScale : ℝ) (n : SpinHalf.SpinSpace) :
    ConservationLaw.conventionalCurrent
        (velocityOperator params direction px py) (SpinHalf.spinMatrix spinScale n) =
      (((if direction = 0 then px else py) / params.effectiveMass : ℝ) : ℂ) •
        SpinHalf.spinMatrix spinScale n +
      ((spinScale / 2 * params.rashbaVelocity *
        (if direction = 0 then -n 1 else n 0) : ℝ) : ℂ) • (1 : InternalSpace.PauliMatrix) := by
  have hs : SpinHalf.spinMatrix spinScale n = ((spinScale / 2 : ℝ) : ℂ) •
      ((n 0 : ℂ) • InternalSpace.pauliX + (n 1 : ℂ) • InternalSpace.pauliY +
        (n 2 : ℂ) • InternalSpace.pauliZ) := by
    simp only [SpinHalf.spinMatrix, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.smul_apply, InternalSpace.pauliCombination_eq_components]
    rfl
  rw [hs]
  fin_cases direction <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [ConservationLaw.conventionalCurrent, LinearMap.symmetrizedProduct_eq,
      velocityOperator, InternalSpace.pauliX, InternalSpace.pauliY, InternalSpace.pauliZ,
      smul_eq_mul] <;> ring_nf
  all_goals simp only [Complex.I_sq]
  all_goals ring

/-- The actual clean two-level Rashba Hamiltonian with its positive time scale. -/
noncomputable def rashbaPointFreeSystem
    (params : Parameters) (px py : ℝ) (hhbar : 0 < params.hbar) :
    BoundedFreeSystem (EuclideanSpace ℂ (Fin 2)) where
  hamiltonian := ⟨hamiltonianOperator params px py,
    hamiltonianOperator_isSelfAdjoint params px py⟩
  hbar := params.hbar
  hbar_pos := hhbar

/-- Finite two-level spin-current / charge-source cross-response channel.
The source is the charge-current vertex `q v_j`; the measured current is
`{v_i,S(n)}/2`. The observable is fixed under the source, so its contact
variation is zero by construction. -/
noncomputable def rashbaSpinChargePointChannel
    (params : Parameters) (spinScale : ℝ)
    (component : QuantumTheory.SpinHalf.SpinSpace)
    (measured source : Fin 2) (px py : ℝ) :
    ResponseChannel (EuclideanSpace ℂ (Fin 2)) :=
  ResponseChannel.fixed
    ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (ConservationLaw.conventionalCurrent
      (velocityOperator params measured px py)
      (QuantumTheory.SpinHalf.spinMatrix spinScale component)))
    (currentBoundedOperator params source px py)

/-- Only the drift part of the measured current contributes to the retarded
kernel. In particular, the kernel vanishes whenever the momentum component
along the measured flow is zero, even for a nonzero scalar spin current. -/
theorem rashbaSpinChargePointChannel_retardedKernel_eq
    (params : Parameters) (hhbar : 0 < params.hbar)
    (spinScale : ℝ) (n : SpinHalf.SpinSpace) (measured source : Fin 2) (px py : ℝ)
    (expectation : NormalizedFunctional (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
    (t s : ℝ) :
    (rashbaSpinChargePointChannel params spinScale n measured source px py).retardedKernel
      (freePropagatorGroup (rashbaPointFreeSystem params px py hhbar))
      params.hbar expectation t s =
    (((if measured = 0 then px else py) / params.effectiveMass : ℝ) : ℂ) *
      retardedSusceptibility (freePropagatorGroup (rashbaPointFreeSystem params px py hhbar))
        params.hbar expectation
        ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (SpinHalf.spinMatrix spinScale n))
        (currentBoundedOperator params source px py) t s := by
  simp only [ResponseChannel.retardedKernel, rashbaSpinChargePointChannel,
    ResponseChannel.fixed, conventionalSpinCurrentMatrix_eq, map_add, map_smul, map_one]
  by_cases h : s ≤ t
  · simp only [retardedSusceptibility, commutatorSusceptibility, ite_eq_left h,
      map_add, map_smul, map_one,
      LieRing.of_associative_ring_bracket, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, add_sub_add_right_eq_sub, ← smul_sub, smul_eq_mul]
    ring
  · simp [retardedSusceptibility, h]

end
end QuantumTheory.Models.RashbaExchange
