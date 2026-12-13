import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.Models.RashbaExchange.Operator
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.FiniteHilbertRealization
import LeanCondensedMatter.QuantumTheory.SpinfulModes
import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.Channel
import LeanCondensedMatter.QuantumTheory.ConservationLaw
import LeanCondensedMatter.QuantumTheory.LinearResponse.Dynamics.Free

set_option linter.style.header false

/-!
# Finite Rashba momentum-grid spin/charge response on full fermionic Fock space

A finite index set supplies explicitly selected physical two-momenta. At each momentum the
one-particle Hamiltonian and in-plane velocity are the actual Rashba-exchange Pauli matrices.
Their block-diagonal direct sum acts on `SpinfulMode Grid`, whose mode type includes the spin
index. The canonical bounded one-body second-quantization lift produces full-Fock operators;
the measured conventional spin current is the bounded lift of the symmetrized velocity/spin product
and the electric source is the bounded lift of the signed charge velocity `q v_j`.

Unlike a real-space Peierls-bond source, the electric source in the momentum representation is
`q v_j`. The explicit first-order variation of the measured current is supplied independently.
The assembled Fock Hamiltonian is self-adjoint because every Rashba block is Hermitian,
without an additional model-level Hermiticity assumption. This model is finite but does not
derive a Ward identity, a stationary Gibbs state, a nonzero transverse Kubo value, or the
proper/torque-dipole current.
-/

namespace QuantumTheory.Models.RashbaExchange

open QuantumTheory.SpinfulModes
open QuantumTheory.LinearResponse
open SecondQuantization SecondQuantization.Fermionic

noncomputable section

variable {Grid : Type*} [LinearOrder Grid] [Fintype Grid]

/-- A finite grid of clean Rashba-exchange Hamiltonian blocks. -/
noncomputable def finiteRashbaMomentumHamiltonian
    (params : HamiltonianParameters) (momentum : Grid → ℝ × ℝ) :
    (SpinfulMode Grid →₀ ℂ) →ₗ[ℂ] (SpinfulMode Grid →₀ ℂ) :=
  Finsupp.blockDiagonalLinear (toLex : Grid × Fin 2 ≃ SpinfulMode Grid) (fun k =>
    hamiltonian params (momentum k).1 (momentum k).2)

/-- Directional velocity obtained from the momentum derivative of the Rashba Hamiltonian,
with exactly the same finite momentum blocks as the Hamiltonian. -/
noncomputable def finiteRashbaMomentumVelocity
    (params : HamiltonianParameters) (momentum : Grid → ℝ × ℝ)
    (direction : Fin 2) :
    (SpinfulMode Grid →₀ ℂ) →ₗ[ℂ] (SpinfulMode Grid →₀ ℂ) :=
  Finsupp.blockDiagonalLinear (toLex : Grid × Fin 2 ≃ SpinfulMode Grid) (fun k =>
    velocityOperator params direction (momentum k).1 (momentum k).2)

/-- The full-Fock Rashba Hamiltonian is the direct second quantization of
its sampled one-body Hamiltonian; no artificial hopping representation is needed. -/
noncomputable def finiteRashbaMomentumFockHamiltonian
    (params : HamiltonianParameters) (momentum : Grid → ℝ × ℝ) :
    Common.FiniteHilbertFock (Occupation (SpinfulMode Grid)) →L[ℂ]
      Common.FiniteHilbertFock (Occupation (SpinfulMode Grid)) :=
  boundedOneBodyOperator (finiteRashbaMomentumHamiltonian params momentum)

/-- The sampled Rashba Hamiltonian is self-adjoint on the entire finite
Fock space, for arbitrary real Rashba, exchange, and mass parameters. -/
theorem finiteRashbaMomentumFockHamiltonian_selfAdjoint
    (params : HamiltonianParameters) (momentum : Grid → ℝ × ℝ) :
    IsSelfAdjoint (finiteRashbaMomentumFockHamiltonian params momentum) := by
  rw [isSelfAdjoint_iff]
  apply AlgebraicFock.star_finiteHilbertOperator_dGamma_of_matrix
  intro i j
  let A := finiteRashbaMomentumHamiltonian params momentum
  change star (A (Finsupp.single j 1) i) = A (Finsupp.single i 1) j
  obtain ⟨⟨x, a⟩, rfl⟩ := (toLex : Grid × Fin 2 ≃ SpinfulMode Grid).surjective i
  obtain ⟨⟨y, b⟩, rfl⟩ := (toLex : Grid × Fin 2 ≃ SpinfulMode Grid).surjective j
  dsimp [A, finiteRashbaMomentumHamiltonian]
  rw [Finsupp.blockDiagonalLinear_entry, Finsupp.blockDiagonalLinear_entry]
  by_cases h : x = y
  · subst y
    have he := congrArg (fun M : InternalSpace.PauliMatrix => M b a)
      (hamiltonian_isHermitian params (momentum x).1 (momentum x).2).star_eq
    simpa [Matrix.conjTranspose_apply] using he
  · simp [h, Ne.symm h]

/-- Finite-momentum spin/charge response channel: conventional spin current
`dΓ({v_i,S(n)}/2)`, signed electric source `dΓ(q v_j)`, and a supplied
observable-variation/contact operator. The contact is not silently set to zero. -/
noncomputable def finiteRashbaMomentumSpinChargeChannel
    (params : HamiltonianParameters) (momentum : Grid → ℝ × ℝ)
    (spinScale : ℝ) (component : QuantumTheory.SpinHalf.SpinSpace)
    (measured source : Fin 2) (charge : ℂ)
    (observableVariation :
      Common.FiniteHilbertFock (Occupation (SpinfulMode Grid)) →L[ℂ]
        Common.FiniteHilbertFock (Occupation (SpinfulMode Grid))) :
    ResponseChannel (Common.FiniteHilbertFock (Occupation (SpinfulMode Grid))) where
  measured :=
    boundedOneBodyOperator (ConservationLaw.conventionalCurrent
      (finiteRashbaMomentumVelocity params momentum measured)
      (spinOneBodyLinear spinScale component))
  source :=
    boundedOneBodyOperator
      (charge • finiteRashbaMomentumVelocity params momentum source)
  observableVariation := observableVariation

/-- Bounded free dynamics from the directly second-quantized Rashba Hamiltonian,
using the proved self-adjointness of each momentum block. -/
noncomputable def finiteRashbaMomentumFreeSystem
    (params : HamiltonianParameters) (momentum : Grid → ℝ × ℝ)
    (hbar : ℝ) (hhbar : 0 < hbar) :
    BoundedFreeSystem (Common.FiniteHilbertFock (Occupation (SpinfulMode Grid))) where
  hamiltonian := ⟨finiteRashbaMomentumFockHamiltonian params momentum,
    finiteRashbaMomentumFockHamiltonian_selfAdjoint params momentum⟩
  hbar := hbar
  hbar_pos := hhbar

end
end QuantumTheory.Models.RashbaExchange
