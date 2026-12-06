import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.QuantumTheory.DensityOperator.Finite
import LeanCondensedMatter.QuantumTheory.LinearResponse.Dynamics.ConservationLaws
import LeanCondensedMatter.Math.OperatorAlgebra.Conjugation.Antiunitary

set_option linter.style.header false

/-!
# Microscopic operator time-reversal data for transport

The input is an operator-level, conjugate-linear time-reversal action on
bounded observables. Hamiltonians, density operators, observables, and contact
operators are transformed as physical operators. In particular there is
no same-label pairing of energy eigenvectors. The induced action on
observables can be involutive even if the antiunitary on state vectors
has square minus the identity.

The ordinary finite trace gives the physical equilibrium expectation.
Kubo reciprocity is derived from antiunitary conjugation of correlations,
stationarity of the density matrix, and Hermiticity of the observables.
No DC, infinite-time, or thermodynamic limit is claimed.
-/

namespace QuantumTheory.Transport

open QuantumTheory.LinearResponse
open ContinuousLinearMap

noncomputable section

/-- Finite-dimensional data for microscopic time reversal.

The operator action is constructed from an actual Hilbert-space
antiunitary. Its multiplicativity, conjugate-linearity, exponential
covariance and trace conjugation follow from separately proved theorems,
not additional assumptions about the response or conductivity tensor.

The equilibrium state commutes with the Hamiltonian. Each observable has
its own real time-reversal sign. The contact operator transforms with the
product of the two signs and exchanged measured/source indices. The index
type may include different kinds of observables as well as directions. -/
structure KuboTimeReversalData (M d H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] where
  /-- Reversal of the time-reversal-odd control parameters. -/
  reverse : M → M
  /-- Bounded Hamiltonian and free evolution at each control parameter. -/
  system : M → BoundedFreeSystem H
  /-- Common reduced Planck constant across the parameter family. -/
  hbar : ℝ
  system_hbar : ∀ m, (system m).hbar = hbar
  /-- Positive normalized equilibrium density operator. -/
  density : M → DensityOperator H
  density_stationary : ∀ m, Commute (system m).hamiltonian.1 (density m).op
  /-- Microscopic antiunitary on Hilbert-space vectors; no square constraint. -/
  timeReversal : H ≃ₗᵢ⋆[ℂ] H
  hamiltonian_reverse : ∀ m,
    timeReversal.conjugateOperator (system m).hamiltonian.1 =
      (system (reverse m)).hamiltonian.1
  density_reverse : ∀ m,
    timeReversal.conjugateOperator (density m).op = (density (reverse m)).op
  /-- Independently selectable measured/source observables, indexed by kind and direction. -/
  observable : M → d → Observable H
  /-- Time-reversal parity of each observable: even (+1) or odd (-1). -/
  parity : d → ℝ
  parity_sign : ∀ i, parity i = 1 ∨ parity i = -1
  observable_reverse : ∀ m i,
    timeReversal.conjugateOperator (observable m i).1 =
      (parity i : ℂ) • (observable (reverse m) i).1
  /-- Explicit observable-variation/contact operator for each ordered pair. -/
  contact : M → d → d → Observable H
  contact_reverse : ∀ m i j,
    timeReversal.conjugateOperator (contact m i j).1 =
      ((parity i * parity j : ℝ) : ℂ) • (contact (reverse m) j i).1

namespace KuboTimeReversalData

variable {M d H : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [CompleteSpace H] [FiniteDimensional ℂ H]
variable (data : KuboTimeReversalData M d H)

/-- Microscopic density covariance and the conjugate-linearity of the
finite trace imply the transformation law for arbitrary expectations. -/
theorem expectation_reverse (m : M) (A : H →L[ℂ] H) :
    (data.density (data.reverse m)).expectation (data.timeReversal.conjugateOperator A) =
      star ((data.density m).expectation A) := by
  rw [(data.density (data.reverse m)).expectation_eq_linearMap_trace,
    (data.density m).expectation_eq_linearMap_trace]
  change finiteDimensionalOperatorTrace
      ((data.density (data.reverse m)).op * data.timeReversal.conjugateOperator A) =
    star (finiteDimensionalOperatorTrace ((data.density m).op * A))
  rw [← data.density_reverse m, ← data.timeReversal.conjugateOperator_mul]
  exact data.timeReversal.conjugateOperator_trace _

end KuboTimeReversalData

end
end QuantumTheory.Transport
